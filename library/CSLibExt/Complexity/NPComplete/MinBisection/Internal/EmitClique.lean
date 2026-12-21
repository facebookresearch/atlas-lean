/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.EmitEdge
public import CSLibExt.Complexity.NPComplete.MinBisection.Internal.Correct

/-! # Emitting all clique edges on a contiguous vertex interval `[u, u + m)` -/

@[expose] public section

namespace Cslib.Complexity.MinBisection.Internal.EmitClique

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp
open Cslib.Complexity.SatVerifier (Sym)
open Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.MinBisection.Internal.Correct (rowEdges cliqueEdges bitEncode_list_append)

/- Counters for the outer vertex `u`, inner vertex `v`, remaining outer/inner counts, scratch,
and the embedded per-edge emitter workspace. -/
inductive K | u | v | rem | inner | temp | edge (k : EmitEdge.K)
  deriving DecidableEq

instance instFintypeK : Fintype K where
  elems := {K.u, .v, .rem, .inner, .temp} ∪ Finset.univ.image K.edge
  complete k := by cases k <;> simp

/- Unary counters on `Sym` and the heterogeneous edge emitter stacks. -/
@[reducible] def Γ : K → Type
  | .edge k => EmitEdge.Γ k
  | _ => Sym

/- Outer loop over `u` and inner loop over `v > u`, emitting `(u, v)` via `EmitEdge`. -/
inductive Lab
  | outerHead | initV | restoreU | incV | initInner | restoreRem
  | innerHead | copyU | restoreU2 | copyV | restoreV
  | emit (l : EmitEdge.Lab) | innerNext | outerReset | outerInc | done
  deriving DecidableEq

instance instFintypeLab : Fintype Lab where
  elems := {Lab.outerHead, .initV, .restoreU, .incV, .initInner, .restoreRem,
    .innerHead, .copyU, .restoreU2, .copyV, .restoreV, .innerNext, .outerReset, .outerInc, .done} ∪
    Finset.univ.image Lab.emit
  complete l := by cases l <;> simp

/- Disjoint stack embedding for `EmitEdge`. -/
def emb : SEmb EmitEdge.Γ Γ where
  e := K.edge
  inj _ _ h := K.edge.inj h
  ι _ := Equiv.refl _

/- Return from `EmitEdge` to incrementing `v`. -/
def redirect : EmitEdge.Lab → Lab
  | .done => .innerNext
  | l => .emit l

/- Machine program emitting `cliqueEdges u m` onto `.edge .output`. -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .outerHead => decr .rem .done .initV
  | .initV => xfer .u [⟨.v, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .initV .restoreU
  | .restoreU => xfer .temp [⟨.u, EmitSS.U⟩] .restoreU .incV
  | .incV => incr .v EmitSS.U .initInner
  | .initInner => xfer .rem [⟨.inner, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .initInner .restoreRem
  | .restoreRem => xfer .temp [⟨.rem, EmitSS.U⟩] .restoreRem .innerHead
  | .innerHead => decr .inner .outerReset .copyU
  | .copyU => xfer .u [⟨.edge (.local .A), EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .copyU .restoreU2
  | .restoreU2 => xfer .temp [⟨.u, EmitSS.U⟩] .restoreU2 .copyV
  | .copyV => xfer .v [⟨.edge .second, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .copyV .restoreV
  | .restoreV => xfer .temp [⟨.v, EmitSS.U⟩] .restoreV (.emit (.code false (.emit .hv)))
  | .emit l => mapS emb redirect (EmitEdge.prog l)
  | .innerNext => incr .v EmitSS.U .innerHead
  | .outerReset => xfer .v [] .outerReset .outerInc
  | .outerInc => incr .u EmitSS.U .outerHead
  | .done => .halt

private theorem embeds : Embeds emb redirect EmitEdge.prog prog := by
  intro l
  cases l with
  | code | frame | write => exact Or.inl rfl
  | done => exact Or.inr rfl

/- Canonical stack layout between iterations. -/
def st (u v rem inner : ℕ) (out : List Bool) : (k : K) → List (Γ k)
  | .u => cnt EmitSS.U u
  | .v => cnt EmitSS.U v
  | .rem => cnt EmitSS.U rem
  | .inner => cnt EmitSS.U inner
  | .temp => []
  | .edge k => match k with | .output => out | _ => []

private def inEdge (u v : ℕ) (out : List Bool) : (k : EmitEdge.K) → List (EmitEdge.Γ k)
  | .local .A => cnt EmitSS.U u
  | .second => cnt EmitSS.U v
  | .output => out
  | _ => []

private theorem bitEncode_singleton (e : ℕ × ℕ) :
    bitEncode ([e] : List (ℕ × ℕ)) = delimit (bitEncode e) := by
  change delimit (bitEncode e) ++ [] = _
  exact List.append_nil _

private theorem st_update_u (u u' v rem inner : ℕ) (out : List Bool) :
    update (st u v rem inner out) .u (cnt EmitSS.U u') = st u' v rem inner out := by
  funext k; cases k <;> simp [st]

private theorem st_update_v (u v v' rem inner : ℕ) (out : List Bool) :
    update (st u v rem inner out) .v (cnt EmitSS.U v') = st u v' rem inner out := by
  funext k; cases k <;> simp [st]

private theorem st_update_rem (u v rem rem' inner : ℕ) (out : List Bool) :
    update (st u v rem inner out) .rem (cnt EmitSS.U rem') = st u v rem' inner out := by
  funext k; cases k <;> simp [st]

private theorem st_update_inner (u v rem inner inner' : ℕ) (out : List Bool) :
    update (st u v rem inner out) .inner (cnt EmitSS.U inner') = st u v rem inner' out := by
  funext k; cases k <;> simp [st]

private theorem emit_one (u v rem inner : ℕ) (out : List Bool) (flag : Bool) :
    ∃ w, RunLe prog (716 * (u + v) + 620) ⟨some .copyU, flag, st u v rem inner out⟩
      ⟨some .innerNext, w, st u v rem inner (delimit (bitEncode (u, v)) ++ out)⟩ := by
  let S := st u v rem inner out
  let S₂ := update S (.edge (.local .A)) (cnt EmitSS.U u)
  let S₃ := update S₂ (.edge .second) (cnt EmitSS.U v)
  have r₁ : Run prog (2 * u + 2) ⟨some .copyU, flag, S⟩ ⟨some .copyV, false, S₂⟩ :=
    copy_run (M := prog) (l₁ := .copyU) (l₂ := .restoreU2) (next := .copyV)
      rfl rfl (by decide) (by decide) (by decide) u 0 flag S rfl rfl rfl
  have r₂ : Run prog (2 * v + 2) ⟨some .copyV, false, S₂⟩
      ⟨some (.emit (.code false (.emit .hv))), false, S₃⟩ :=
    copy_run (M := prog) (l₁ := .copyV) (l₂ := .restoreV)
      (next := .emit (.code false (.emit .hv)))
      rfl rfl (by decide) (by decide) (by decide) v 0 false S₂ rfl rfl rfl
  obtain ⟨w, T, hr, ho, ha, hs, hh, ht, hx, hO, hb, hf⟩ :=
    EmitEdge.run u v out false (inEdge u v out) rfl rfl rfl rfl rfl rfl rfl rfl
  have hA : Agree emb (inEdge u v out) S₃ := by
    intro k
    change S₃ (.edge k) = List.map id (inEdge u v out k)
    rw [List.map_id]
    cases k with
    | second | buffer | output => rfl
    | «local» k => cases k <;> rfl
  obtain ⟨R, r₃, hR, hFrame⟩ := runLe_embed redirect embeds hr hA
  have hfinal : R = st u v rem inner (delimit (bitEncode (u, v)) ++ out) := by
    funext k
    cases k with
    | u | v | rem | inner | temp => exact hFrame _ (by intro l; decide +revert)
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
  exact ⟨w, hfinal ▸ (((r₁.trans r₂).le le_rfl).trans r₃).mono (by omega)⟩

private theorem inner_run (u v rem m : ℕ) (out : List Bool) (flag : Bool) :
    ∃ w, RunLe prog (m * (716 * (u + v + m) + 622) + 1)
      ⟨some .innerHead, flag, st u v rem m out⟩
      ⟨some .outerReset, w, st u (v + m) rem 0 (bitEncode (rowEdges u v m) ++ out)⟩ := by
  induction m generalizing v out flag with
  | zero =>
    refine ⟨Flag.tag false, ?_⟩
    have hnil : bitEncode ([] : List (ℕ × ℕ)) = [] := rfl
    simpa only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, rowEdges, hnil, List.nil_append] using
      (decr_run_zero (M := prog) (self := .innerHead) rfl flag
        (S := st u v rem 0 out) rfl).le le_rfl
  | succ m ih =>
    have r₁ : Run prog 1 ⟨some .innerHead, flag, st u v rem (m + 1) out⟩
        ⟨some .copyU, true, st u v rem m out⟩ := by
      rw [← st_update_inner u v rem (m + 1) m out]
      exact decr_run_cnt (M := prog) (self := .innerHead) rfl flag rfl
    obtain ⟨w₁, r₂⟩ := emit_one u v rem m out true
    have r₃ : Run prog 1 ⟨some .innerNext, w₁, st u v rem m (delimit (bitEncode (u, v)) ++ out)⟩
        ⟨some .innerHead, w₁, st u (v + 1) rem m (delimit (bitEncode (u, v)) ++ out)⟩ := by
      have h := incr_run_cnt (M := prog) (self := .innerNext) rfl w₁
        (S := st u v rem m (delimit (bitEncode (u, v)) ++ out)) rfl
      rwa [st_update_v] at h
    obtain ⟨w₂, r₄⟩ := ih (v + 1) (delimit (bitEncode (u, v)) ++ out) w₁
    have hout : bitEncode (rowEdges u (v + 1) m) ++ (delimit (bitEncode (u, v)) ++ out) =
        bitEncode (rowEdges u v (m + 1)) ++ out := by
      rw [rowEdges, bitEncode_list_append, bitEncode_singleton, List.append_assoc]
    rw [show v + 1 + m = v + (m + 1) by omega, hout] at r₄
    refine ⟨w₂, (((r₁.le le_rfl).trans r₂).trans (r₃.le le_rfl) |>.trans r₄).mono ?_⟩
    have hfac : 716 * (u + (v + 1) + m) + 622 = 716 * (u + v + (m + 1)) + 622 := by omega
    rw [hfac, Nat.succ_mul m (716 * (u + v + (m + 1)) + 622)]
    omega

/- Run `EmitClique` on `[u, u + m)`, prepending `bitEncode (cliqueEdges u m)` onto `out`. -/
public theorem run (u m : ℕ) (out : List Bool) (flag : Bool) :
    ∃ w, RunLe prog (m * (m * (1432 * (u + m) + 1340) + 3 * (u + m) + 10) + 1)
      ⟨some .outerHead, flag, st u 0 m 0 out⟩
      ⟨some .done, w, st (u + m) 0 0 0 (bitEncode (cliqueEdges u m) ++ out)⟩ := by
  induction m generalizing u out flag with
  | zero =>
    refine ⟨Flag.tag false, ?_⟩
    have hnil : bitEncode ([] : List (ℕ × ℕ)) = [] := rfl
    simpa only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, cliqueEdges, hnil, List.nil_append] using
      (decr_run_zero (M := prog) (self := .outerHead) rfl flag (S := st u 0 0 0 out) rfl).le le_rfl
  | succ m ih =>
    have r₁ : Run prog 1 ⟨some .outerHead, flag, st u 0 (m + 1) 0 out⟩
        ⟨some .initV, true, st u 0 m 0 out⟩ := by
      rw [← st_update_rem u 0 (m + 1) m 0 out]
      exact decr_run_cnt (M := prog) (self := .outerHead) rfl flag rfl
    have r₂ := copy_run (M := prog) (l₁ := .initV) (l₂ := .restoreU) (next := .incV)
      rfl rfl (by decide) (by decide) (by decide) u 0 true (st u 0 m 0 out) rfl rfl rfl
    rw [show u + 0 = u from rfl, st_update_v] at r₂
    have r₃ := incr_run_cnt (M := prog) (self := .incV) rfl false (S := st u u m 0 out) rfl
    rw [st_update_v] at r₃
    have r₄ := copy_run (M := prog) (l₁ := .initInner) (l₂ := .restoreRem) (next := .innerHead)
      rfl rfl (by decide) (by decide) (by decide) m 0 false (st u (u + 1) m 0 out) rfl rfl rfl
    rw [show m + 0 = m from rfl, st_update_inner] at r₄
    obtain ⟨w₁, r₅⟩ := inner_run u (u + 1) m m out false
    let out' := bitEncode (rowEdges u (u + 1) m) ++ out
    have r₆ := xfer_run (M := prog) (self := .outerReset) rfl (by simp) (by simp)
      EmitSS.U (u + 1 + m) w₁ (st u (u + 1 + m) m 0 out') rfl
    change Run prog (u + 1 + m + 1) _ ⟨some .outerInc, Flag.tag false,
      update (st u (u + 1 + m) m 0 out') .v (cnt EmitSS.U 0)⟩ at r₆
    rw [st_update_v] at r₆
    have r₇ := incr_run_cnt (M := prog) (self := .outerInc) rfl false
      (S := st u 0 m 0 out') rfl
    rw [st_update_u] at r₇
    obtain ⟨w₂, r₈⟩ := ih (u + 1) out' false
    rw [show u + 1 + m = u + (m + 1) by omega] at r₈
    rw [show bitEncode (cliqueEdges (u + 1) m) ++ out' =
        bitEncode (cliqueEdges u (m + 1)) ++ out by
      dsimp only [out']
      rw [cliqueEdges, bitEncode_list_append, List.append_assoc]] at r₈
    refine ⟨w₂, ((((((r₁.trans r₂).trans r₃).trans r₄).le le_rfl |>.trans r₅)
      |>.trans ((r₆.trans r₇).le le_rfl)).trans r₈).mono ?_⟩
    set S := u + (m + 1)
    have hS : u + 1 + m = S := by omega
    have hlin : u + (u + 1) + m ≤ 2 * S := by omega
    have h1 : m * (716 * (u + (u + 1) + m) + 622) + 1 ≤
        (m + 1) * (1432 * S + 1340) + 1 := by
      have hm1 : m ≤ m + 1 := Nat.le_succ m
      have hinner : 716 * (u + (u + 1) + m) + 622 ≤ 1432 * S + 1340 := by omega
      exact Nat.add_le_add_right (Nat.mul_le_mul hm1 hinner) 1
    have h2 : m * (m * (1432 * S + 1340) + 3 * S + 10) ≤
        m * ((m + 1) * (1432 * S + 1340) + 3 * S + 10) := by
      apply Nat.mul_le_mul_left
      nlinarith
    have h3 : 1 + (2 * u + 2) + 1 + (2 * m + 2) + (u + 1 + m + 1) + 1 ≤ 3 * S + 9 := by omega
    rw [Nat.succ_mul m ((m + 1) * (1432 * S + 1340) + 3 * S + 10)]
    omega

end Cslib.Complexity.MinBisection.Internal.EmitClique
