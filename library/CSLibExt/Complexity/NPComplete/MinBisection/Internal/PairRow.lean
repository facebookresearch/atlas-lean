/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.EmitEdge
public import CSLibExt.Complexity.NPComplete.MinBisection.Internal.Correct

/-! # Emitting one row of Group 1 edges from the reverse CLIQUE adjacency stream -/

@[expose] public section

namespace Cslib.Complexity.MinBisection.Internal.PairRow

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp
open Cslib.Complexity.SatVerifier (Sym)
open Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.MinBisection.Internal.Correct (pairEdges)

/- Adjacency bit stream, vertex count `n`, row `i`, column `j`, remaining count, scratch,
and the embedded edge emitter. -/
inductive K | bits | n | i | j | left | temp | edge (k : EmitEdge.K)
  deriving DecidableEq

instance instFintypeK : Fintype K where
  elems := {K.bits, .n, .i, .j, .left, .temp} ∪ Finset.univ.image K.edge
  complete k := by cases k <;> simp

/- Raw bit stream, unary counters, and the edge emitter stacks. -/
@[reducible] def Γ : K → Type
  | .bits => Bool
  | .edge k => EmitEdge.Γ k
  | _ => Sym

/- Three call sites of `EmitEdge`: true edge `(i, j)`, first false edge `(i, n + j)`,
and second false edge `(j, n + i)`. -/
inductive Mode | trueEdge | falseFirst | falseSecond
  deriving DecidableEq

instance instFintypeMode : Fintype Mode :=
  Fintype.ofList [.trueEdge, .falseFirst, .falseSecond] (by intro m; cases m <;> decide)

/- Row-loop labels. -/
inductive Lab
  | head | bit
  | tCopyI | tRestoreI | tCopyJ | tRestoreJ
  | f1CopyI | f1RestoreI | f1CopyN | f1RestoreN | f1CopyJ | f1RestoreJ
  | f2CopyJ | f2RestoreJ | f2CopyN | f2RestoreN | f2CopyI | f2RestoreI
  | emit (m : Mode) (l : EmitEdge.Lab) | next | done
  deriving DecidableEq

instance instFintypeLab : Fintype Lab where
  elems := {Lab.head, .bit, .tCopyI, .tRestoreI, .tCopyJ, .tRestoreJ,
    .f1CopyI, .f1RestoreI, .f1CopyN, .f1RestoreN, .f1CopyJ, .f1RestoreJ,
    .f2CopyJ, .f2RestoreJ, .f2CopyN, .f2RestoreN, .f2CopyI, .f2RestoreI, .next, .done} ∪
    Finset.univ.image (fun p : Mode × EmitEdge.Lab => Lab.emit p.1 p.2)
  complete l := by cases l <;> simp

/- Disjoint stack embedding for `EmitEdge`. -/
def emb : SEmb EmitEdge.Γ Γ where
  e := K.edge
  inj _ _ h := K.edge.inj h
  ι _ := Equiv.refl _

/- Continuation after each `EmitEdge` call. -/
def redirect (m : Mode) : EmitEdge.Lab → Lab
  | .done => match m with
    | .trueEdge => .next
    | .falseFirst => .f2CopyJ
    | .falseSecond => .next
  | l => .emit m l

/- Row walker emitting `(i, j)` on `true` and `(i, n + j)`, then `(j, n + i)` on `false`. -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .head => decr .left .done .bit
  | .bit => .pop .bits (fun _ o => o.getD false) <| .branch id
      (.goto fun _ => .tCopyI) (.goto fun _ => .f1CopyI)
  | .tCopyI => xfer .i [⟨.edge (.local .A), EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .tCopyI .tRestoreI
  | .tRestoreI => xfer .temp [⟨.i, EmitSS.U⟩] .tRestoreI .tCopyJ
  | .tCopyJ => xfer .j [⟨.edge .second, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .tCopyJ .tRestoreJ
  | .tRestoreJ => xfer .temp [⟨.j, EmitSS.U⟩] .tRestoreJ
      (.emit .trueEdge (.code false (.emit .hv)))
  | .f1CopyI => xfer .i [⟨.edge (.local .A), EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .f1CopyI .f1RestoreI
  | .f1RestoreI => xfer .temp [⟨.i, EmitSS.U⟩] .f1RestoreI .f1CopyN
  | .f1CopyN => xfer .n [⟨.edge .second, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .f1CopyN .f1RestoreN
  | .f1RestoreN => xfer .temp [⟨.n, EmitSS.U⟩] .f1RestoreN .f1CopyJ
  | .f1CopyJ => xfer .j [⟨.edge .second, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .f1CopyJ .f1RestoreJ
  | .f1RestoreJ => xfer .temp [⟨.j, EmitSS.U⟩] .f1RestoreJ
      (.emit .falseFirst (.code false (.emit .hv)))
  | .f2CopyJ => xfer .j [⟨.edge (.local .A), EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .f2CopyJ .f2RestoreJ
  | .f2RestoreJ => xfer .temp [⟨.j, EmitSS.U⟩] .f2RestoreJ .f2CopyN
  | .f2CopyN => xfer .n [⟨.edge .second, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .f2CopyN .f2RestoreN
  | .f2RestoreN => xfer .temp [⟨.n, EmitSS.U⟩] .f2RestoreN .f2CopyI
  | .f2CopyI => xfer .i [⟨.edge .second, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .f2CopyI .f2RestoreI
  | .f2RestoreI => xfer .temp [⟨.i, EmitSS.U⟩] .f2RestoreI
      (.emit .falseSecond (.code false (.emit .hv)))
  | .emit m l => mapS emb (redirect m) (EmitEdge.prog l)
  | .next => incr .j EmitSS.U .head
  | .done => .halt

private theorem embeds (m : Mode) : Embeds emb (redirect m) EmitEdge.prog prog := by
  intro l
  cases l with
  | code | frame | write => exact Or.inl rfl
  | done => exact Or.inr rfl

/- Canonical stack layout between row steps. -/
def st (bits : List Bool) (n i j left : ℕ) (out : List Bool) : (k : K) → List (Γ k)
  | .bits => bits
  | .n => cnt EmitSS.U n
  | .i => cnt EmitSS.U i
  | .j => cnt EmitSS.U j
  | .left => cnt EmitSS.U left
  | .temp => []
  | .edge k => match k with | .output => out | _ => []

/- Pure row specification matching the stack order of emitted edge frames. -/
def row (n i : ℕ) : ℕ → List Bool → List Bool → List Bool
  | _, [], out => out
  | j, b :: bs, out =>
    let out' := if b
      then delimit (bitEncode (i, j)) ++ out
      else delimit (bitEncode (j, n + i)) ++ delimit (bitEncode (i, n + j)) ++ out
    row n i (j + 1) bs out'

private def inEdge (u v : ℕ) (out : List Bool) : (k : EmitEdge.K) → List (EmitEdge.Γ k)
  | .local .A => cnt EmitSS.U u
  | .second => cnt EmitSS.U v
  | .output => out
  | _ => []

private theorem run_bit (n i j left : ℕ) (b : Bool) (r out : List Bool) (v : Bool) :
    Run prog 1 ⟨some .bit, v, st (b :: r) n i j left out⟩
      ⟨some (if b then .tCopyI else .f1CopyI), b, st r n i j left out⟩ := by
  have h : update (st (b :: r) n i j left out) K.bits r = st r n i j left out := by
    funext k; cases k <;> simp [st]
  apply Run.single
  cases b <;> simp [prog, TM2.stepAux, st, h]

private theorem run_inc (n i j left : ℕ) (r out : List Bool) (v : Bool) :
    Run prog 1 ⟨some .next, v, st r n i j left out⟩
      ⟨some .head, v, st r n i (j + 1) left out⟩ := by
  have h : update (st r n i j left out) K.j (EmitSS.U :: cnt EmitSS.U j) =
      st r n i (j + 1) left out := by
    funext k; cases k <;> simp [st, cnt_succ]
  exact h ▸ incr_run (M := prog) (self := .next) rfl v (st r n i j left out)

private theorem run_emit (m : Mode) (u v n i j left : ℕ) (r out : List Bool) (flag : Bool) :
    ∃ w, RunLe prog (714 * (u + v) + 616)
      ⟨some (.emit m (.code false (.emit .hv))), flag,
        update (update (st r n i j left out) (.edge (.local .A)) (cnt EmitSS.U u))
          (.edge .second) (cnt EmitSS.U v)⟩
      ⟨some (redirect m .done), w,
        st r n i j left (delimit (bitEncode (u, v)) ++ out)⟩ := by
  let S₃ := update (update (st r n i j left out) (.edge (.local .A)) (cnt EmitSS.U u))
    (.edge .second) (cnt EmitSS.U v)
  obtain ⟨w, T, hr, ho, ha, hs, hh, ht, hx, hO, hb, hf⟩ :=
    EmitEdge.run u v out flag (inEdge u v out) rfl rfl rfl rfl rfl rfl rfl rfl
  have hA : Agree emb (inEdge u v out) S₃ := by
    intro k
    change S₃ (.edge k) = List.map id (inEdge u v out k)
    rw [List.map_id]
    cases k with
    | second | buffer | output => rfl
    | «local» k => cases k <;> rfl
  obtain ⟨R, r₃, hR, hFrame⟩ := runLe_embed (redirect m) (embeds m) hr hA
  have hfinal : R = st r n i j left (delimit (bitEncode (u, v)) ++ out) := by
    funext k
    cases k with
    | bits | n | i | j | left | temp => exact hFrame _ (by intro l; decide +revert)
    | edge k =>
      have he : R (.edge k) = T k := (hR k).trans (List.map_id _)
      rw [he]
      cases k with
      | second => exact hs
      | output => exact ho
      | buffer => exact hb
      | «local» k =>
        cases k <;> first | exact ha | exact hh | exact ht | exact hx | exact hO |
          exact hf _ (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨w, hfinal ▸ r₃⟩

private theorem row_true (n i j left : ℕ) (r out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (716 * (i + j) + 620) ⟨some .tCopyI, v, st r n i j left out⟩
      ⟨some .next, w, st r n i j left (delimit (bitEncode (i, j)) ++ out)⟩ := by
  let S := st r n i j left out
  let S₂ := update S (.edge (.local .A)) (cnt EmitSS.U i)
  let S₃ := update S₂ (.edge .second) (cnt EmitSS.U j)
  have r₁ : Run prog (2 * i + 2) ⟨some .tCopyI, v, S⟩ ⟨some .tCopyJ, false, S₂⟩ :=
    copy_run (M := prog) (l₁ := .tCopyI) (l₂ := .tRestoreI) (next := .tCopyJ)
      rfl rfl (by decide) (by decide) (by decide) i 0 v S rfl rfl rfl
  have r₂ : Run prog (2 * j + 2) ⟨some .tCopyJ, false, S₂⟩
      ⟨some (.emit .trueEdge (.code false (.emit .hv))), false, S₃⟩ :=
    copy_run (M := prog) (l₁ := .tCopyJ) (l₂ := .tRestoreJ)
      (next := .emit .trueEdge (.code false (.emit .hv)))
      rfl rfl (by decide) (by decide) (by decide) j 0 false S₂ rfl rfl rfl
  obtain ⟨w, r₃⟩ := run_emit .trueEdge i j n i j left r out false
  exact ⟨w, (((r₁.trans r₂).le le_rfl).trans r₃).mono (by omega)⟩

private theorem row_false (n i j left : ℕ) (r out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (1432 * (n + i + j) + 1244) ⟨some .f1CopyI, v, st r n i j left out⟩
      ⟨some .next, w, st r n i j left
        (delimit (bitEncode (j, n + i)) ++ delimit (bitEncode (i, n + j)) ++ out)⟩ := by
  let S := st r n i j left out
  let S₁ := update S (.edge (.local .A)) (cnt EmitSS.U i)
  let S₂ := update S₁ (.edge .second) (cnt EmitSS.U n)
  let S₃ := update S₁ (.edge .second) (cnt EmitSS.U (n + j))
  have r₁ : Run prog (2 * i + 2) ⟨some .f1CopyI, v, S⟩ ⟨some .f1CopyN, false, S₁⟩ :=
    copy_run (M := prog) (l₁ := .f1CopyI) (l₂ := .f1RestoreI) (next := .f1CopyN)
      rfl rfl (by decide) (by decide) (by decide) i 0 v S rfl rfl rfl
  have r₂ : Run prog (2 * n + 2) ⟨some .f1CopyN, false, S₁⟩ ⟨some .f1CopyJ, false, S₂⟩ :=
    copy_run (M := prog) (l₁ := .f1CopyN) (l₂ := .f1RestoreN) (next := .f1CopyJ)
      rfl rfl (by decide) (by decide) (by decide) n 0 false S₁ rfl rfl rfl
  have r₃ : Run prog (2 * j + 2) ⟨some .f1CopyJ, false, S₂⟩
      ⟨some (.emit .falseFirst (.code false (.emit .hv))), false, S₃⟩ := by
    have h := copy_run (M := prog) (l₁ := .f1CopyJ) (l₂ := .f1RestoreJ)
      (next := .emit .falseFirst (.code false (.emit .hv)))
      rfl rfl (by decide) (by decide) (by decide) j n false S₂ rfl rfl rfl
    rwa [update_idem, show j + n = n + j by omega] at h
  obtain ⟨w₁, r₄⟩ := run_emit .falseFirst i (n + j) n i j left r out false
  let out₁ := delimit (bitEncode (i, n + j)) ++ out
  let T := st r n i j left out₁
  let T₁ := update T (.edge (.local .A)) (cnt EmitSS.U j)
  let T₂ := update T₁ (.edge .second) (cnt EmitSS.U n)
  let T₃ := update T₁ (.edge .second) (cnt EmitSS.U (n + i))
  have r₅ : Run prog (2 * j + 2) ⟨some .f2CopyJ, w₁, T⟩ ⟨some .f2CopyN, false, T₁⟩ :=
    copy_run (M := prog) (l₁ := .f2CopyJ) (l₂ := .f2RestoreJ) (next := .f2CopyN)
      rfl rfl (by decide) (by decide) (by decide) j 0 w₁ T rfl rfl rfl
  have r₆ : Run prog (2 * n + 2) ⟨some .f2CopyN, false, T₁⟩ ⟨some .f2CopyI, false, T₂⟩ :=
    copy_run (M := prog) (l₁ := .f2CopyN) (l₂ := .f2RestoreN) (next := .f2CopyI)
      rfl rfl (by decide) (by decide) (by decide) n 0 false T₁ rfl rfl rfl
  have r₇ : Run prog (2 * i + 2) ⟨some .f2CopyI, false, T₂⟩
      ⟨some (.emit .falseSecond (.code false (.emit .hv))), false, T₃⟩ := by
    have h := copy_run (M := prog) (l₁ := .f2CopyI) (l₂ := .f2RestoreI)
      (next := .emit .falseSecond (.code false (.emit .hv)))
      rfl rfl (by decide) (by decide) (by decide) i n false T₂ rfl rfl rfl
    rwa [update_idem, show i + n = n + i by omega] at h
  obtain ⟨w₂, r₈⟩ := run_emit .falseSecond j (n + i) n i j left r out₁ false
  have htot := (((((r₁.trans r₂).trans r₃).le le_rfl |>.trans r₄).trans
    (((r₅.trans r₆).trans r₇).le le_rfl)).trans r₈)
  dsimp only [out₁] at htot
  rw [← List.append_assoc] at htot
  refine ⟨w₂, htot.mono ?_⟩
  omega

private theorem head_step (n i j left : ℕ) (r out : List Bool) (v : Bool) :
    Run prog 1 ⟨some .head, v, st r n i j (left + 1) out⟩
      ⟨some .bit, true, st r n i j left out⟩ := by
  have he : update (st r n i j (left + 1) out) K.left (cnt EmitSS.U left) =
      st r n i j left out := by
    funext k; cases k <;> simp [st]
  exact he ▸ decr_run_cnt (M := prog) (self := .head) rfl v (S := st r n i j (left + 1) out) rfl

/- Run one contiguous row of length `bs.length`, emitting `row n i j bs out`. -/
public theorem run (n i j : ℕ) (bs rest out : List Bool) (v : Bool) :
    ∃ w, RunLe prog (bs.length * (1432 * (n + i + j + bs.length) + 1247) + 1)
      ⟨some .head, v, st (bs ++ rest) n i j bs.length out⟩
      ⟨some .done, w, st rest n i (j + bs.length) 0 (row n i j bs out)⟩ := by
  induction bs generalizing j out v with
  | nil =>
    refine ⟨Flag.tag false, ?_⟩
    simpa only [List.length_nil, List.nil_append, Nat.zero_mul, Nat.zero_add, Nat.add_zero, row]
      using (decr_run_zero (M := prog) (self := .head) rfl v
        (S := st rest n i j 0 out) rfl).le le_rfl
  | cons b bs ih =>
    have hr₁ := (head_step n i j bs.length (b :: (bs ++ rest)) out v).trans
      (run_bit n i j bs.length b (bs ++ rest) out true)
    let out' := if b
      then delimit (bitEncode (i, j)) ++ out
      else delimit (bitEncode (j, n + i)) ++ delimit (bitEncode (i, n + j)) ++ out
    obtain ⟨w, hr₂⟩ : ∃ w, RunLe prog (1432 * (n + i + j) + 1244)
        ⟨some (if b then .tCopyI else .f1CopyI), b, st (bs ++ rest) n i j bs.length out⟩
        ⟨some .next, w, st (bs ++ rest) n i j bs.length out'⟩ := by
      cases b with
      | true =>
        obtain ⟨w, h⟩ := row_true n i j bs.length (bs ++ rest) out true
        exact ⟨w, h.mono (by omega)⟩
      | false =>
        exact row_false n i j bs.length (bs ++ rest) out false
    have hr₃ := run_inc n i j bs.length (bs ++ rest) out' w
    obtain ⟨w', last⟩ := ih (j + 1) out' w
    have he : j + 1 + bs.length = j + (b :: bs).length := by simp; omega
    rw [he] at last
    refine ⟨w', (((hr₁.le le_rfl).trans hr₂).trans (hr₃.le le_rfl) |>.trans last).mono ?_⟩
    rw [List.length_cons, Nat.succ_mul bs.length]
    have hfac : 1432 * (n + i + (j + 1) + bs.length) + 1247 =
        1432 * (n + i + j + (bs.length + 1)) + 1247 := by omega
    rw [hfac]
    omega

end Cslib.Complexity.MinBisection.Internal.PairRow
