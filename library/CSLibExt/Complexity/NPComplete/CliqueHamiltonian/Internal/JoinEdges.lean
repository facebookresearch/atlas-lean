/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.EmitEdge
public import CSLibExt.Complexity.NPComplete.CliqueHamiltonian.Internal.Correct

/-!
# Polynomial-time emitter for the join edges of `G ∨ K_{n+3}`

Reuses `EmitEdge` from
`CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.EmitEdge`;
`bitEncode_list_append` follows
`CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Walk`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian.Internal.JoinEdges

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal
open Cslib.Complexity.SatVerifier (Sym)
open MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian.Internal.Correct (joinEdgesPrefix)

/- Outer vertex counter `v`, remaining outer iterations `rem`, inner counter `u`, scratch, and the
embedded edge emitter. -/
inductive K | v | rem | u | temp | edge (k : EmitEdge.K)
  deriving DecidableEq

instance instFintypeK : Fintype K where
  elems := {K.v, .rem, .u, .temp} ∪ Finset.univ.image K.edge
  complete k := by cases k <;> simp

@[reducible] def Γ : K → Type
  | .edge k => EmitEdge.Γ k
  | _ => Sym

inductive Lab
  | outer | decV | cpU | restU | inner | cpIU | restIU | cpIV | restIV
  | emit (l : EmitEdge.Lab) | done
  deriving DecidableEq

instance instFintypeLab : Fintype Lab where
  elems := {Lab.outer, .decV, .cpU, .restU, .inner, .cpIU, .restIU, .cpIV, .restIV, .done} ∪
    Finset.univ.image Lab.emit
  complete l := by cases l <;> simp

def emb : SEmb EmitEdge.Γ Γ where
  e := K.edge
  inj _ _ h := K.edge.inj h
  ι _ := Equiv.refl _

def redirect : EmitEdge.Lab → Lab
  | .done => .inner
  | l => .emit l

def prog : Lab → TM2.Stmt Γ Lab Bool
  | .outer => decr .rem .done .decV
  | .decV => decr .v .done .cpU
  | .cpU => xfer .v [⟨.u, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .cpU .restU
  | .restU => xfer .temp [⟨.v, EmitSS.U⟩] .restU .inner
  | .inner => decr .u .outer .cpIU
  | .cpIU => xfer .u [⟨.edge (.local .A), EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .cpIU .restIU
  | .restIU => xfer .temp [⟨.u, EmitSS.U⟩] .restIU .cpIV
  | .cpIV => xfer .v [⟨.edge .second, EmitSS.U⟩, ⟨.temp, EmitSS.U⟩] .cpIV .restIV
  | .restIV => xfer .temp [⟨.v, EmitSS.U⟩] .restIV (.emit (.code false (.emit .hv)))
  | .emit l => mapS emb redirect (EmitEdge.prog l)
  | .done => .halt

private theorem embeds : Embeds emb redirect EmitEdge.prog prog := by
  intro l
  cases l with
  | code | frame | write => exact Or.inl rfl
  | done => exact Or.inr rfl

def st (v rem u : ℕ) (out : List Bool) : (k : K) → List (Γ k)
  | .v => cnt EmitSS.U v
  | .rem => cnt EmitSS.U rem
  | .u => cnt EmitSS.U u
  | .temp => []
  | .edge k => match k with | .output => out | _ => []

theorem bitEncode_list_append (xs ys : List (ℕ × ℕ)) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  change (((xs ++ ys).map bitEncode).map delimit).flatten = _
  rw [List.map_append, List.map_append, List.flatten_append]
  rfl

private def inEdge (u v : ℕ) (out : List Bool) : (k : EmitEdge.K) → List (EmitEdge.Γ k)
  | .local .A => cnt EmitSS.U u
  | .second => cnt EmitSS.U v
  | .output => out
  | _ => []

private theorem emit_one (v rem u : ℕ) (out : List Bool) (flag : Bool) :
    ∃ w, RunLe prog (716 * (u + v) + 620)
      ⟨some .cpIU, flag, st v rem u out⟩
      ⟨some .inner, w, st v rem u (delimit (bitEncode (u, v)) ++ out)⟩ := by
  let S := st v rem u out
  let S₁ := update S (K.edge (.local .A)) (cnt EmitSS.U u)
  let S₂ := update S₁ (K.edge .second) (cnt EmitSS.U v)
  have r₁ : Run prog (2 * u + 2) ⟨some .cpIU, flag, S⟩ ⟨some .cpIV, false, S₁⟩ :=
    copy_run (M := prog) (l₁ := .cpIU) (l₂ := .restIU) (next := .cpIV)
      rfl rfl (by decide) (by decide) (by decide) u 0 flag S rfl rfl rfl
  have r₂ : Run prog (2 * v + 2) ⟨some .cpIV, false, S₁⟩
      ⟨some (.emit (.code false (.emit .hv))), false, S₂⟩ :=
    copy_run (M := prog) (l₁ := .cpIV) (l₂ := .restIV)
      (next := .emit (.code false (.emit .hv)))
      rfl rfl (by decide) (by decide) (by decide) v 0 false S₁ rfl rfl rfl
  obtain ⟨w, T, hr, ho, ha, hs, hh, ht, hx, hO, hb, hf⟩ :=
    EmitEdge.run u v out false (inEdge u v out) rfl rfl rfl rfl rfl rfl rfl rfl
  have hA : Agree emb (inEdge u v out) S₂ := by
    intro k
    change S₂ (.edge k) = List.map id (inEdge u v out k)
    rw [List.map_id]
    cases k with
    | second | buffer | output => rfl
    | «local» k => cases k <;> rfl
  obtain ⟨R, r₃, hR, hFrame⟩ := runLe_embed redirect embeds hr hA
  have hfinal : R = st v rem u (delimit (bitEncode (u, v)) ++ out) := by
    funext k
    cases k with
    | v | rem | u | temp => exact hFrame _ (by intro l; decide +revert)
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
  exact ⟨w, hfinal ▸ (((r₁.trans r₂).le le_rfl).trans r₃ |>.mono (by omega))⟩

private theorem inner_run (v rem u : ℕ) (out : List Bool) (flag : Bool) :
    ∃ w, RunLe prog (u * (716 * (u + v) + 621) + 1)
      ⟨some .inner, flag, st v rem u out⟩
      ⟨some .outer, w, st v rem 0 (bitEncode ((List.range u).map (·, v)) ++ out)⟩ := by
  induction u generalizing out flag with
  | zero =>
    refine ⟨Flag.tag false, ?_⟩
    have h0 : bitEncode ((List.range 0).map (·, v)) ++ out = out := rfl
    rw [h0]
    exact (decr_run_zero (M := prog) (self := .inner) rfl flag (S := st v rem 0 out) rfl).le
      (by omega)
  | succ u ih =>
    have hdec : update (st v rem (u + 1) out) K.u (cnt EmitSS.U u) = st v rem u out := by
      funext k
      cases k <;> simp [st]
    have r₁ : Run prog 1 ⟨some .inner, flag, st v rem (u + 1) out⟩
        ⟨some .cpIU, true, st v rem u out⟩ :=
      hdec ▸ decr_run_cnt (M := prog) (self := .inner) rfl flag (S := st v rem (u + 1) out) rfl
    obtain ⟨w₁, r₂⟩ := emit_one v rem u out true
    obtain ⟨w₂, r₃⟩ := ih (delimit (bitEncode (u, v)) ++ out) w₁
    have hcat : bitEncode ((List.range u).map (·, v)) ++ (delimit (bitEncode (u, v)) ++ out) =
        bitEncode ((List.range (u + 1)).map (·, v)) ++ out := by
      rw [List.range_succ, List.map_append, List.map_singleton, bitEncode_list_append,
        List.append_assoc]
      have hsingle : bitEncode ([(u, v)] : List (ℕ × ℕ)) = delimit (bitEncode (u, v)) := by
        change delimit (bitEncode (u, v)) ++ [] = _
        exact List.append_nil _
      rw [hsingle]
    rw [hcat] at r₃
    refine ⟨w₂, (((r₁.le le_rfl).trans r₂).trans r₃).mono ?_⟩
    nlinarith

theorem run (n c : ℕ) (out : List Bool) (flag : Bool) :
    ∃ w, RunLe prog (c * ((n + c) * (716 * (2 * (n + c)) + 623) + 5) + 1)
      ⟨some .outer, flag, st (n + c) c 0 out⟩
      ⟨some .done, w, st n 0 0 (bitEncode (joinEdgesPrefix n c) ++ out)⟩ := by
  induction c generalizing out flag with
  | zero =>
    refine ⟨Flag.tag false, ?_⟩
    have h0 : bitEncode (joinEdgesPrefix n 0) ++ out = out := rfl
    rw [h0]
    exact (decr_run_zero (M := prog) (self := .outer) rfl flag (S := st n 0 0 out) rfl).le
      (by omega)
  | succ c ih =>
    have hrem : update (st (n + (c + 1)) (c + 1) 0 out) K.rem (cnt EmitSS.U c) =
        st (n + c + 1) c 0 out := by
      funext k
      cases k <;> simp [st, Nat.add_assoc]
    have r₁ : Run prog 1 ⟨some .outer, flag, st (n + (c + 1)) (c + 1) 0 out⟩
        ⟨some .decV, true, st (n + c + 1) c 0 out⟩ :=
      hrem ▸ decr_run_cnt (M := prog) (self := .outer) rfl flag
        (S := st (n + (c + 1)) (c + 1) 0 out) rfl
    have hv : update (st (n + c + 1) c 0 out) K.v (cnt EmitSS.U (n + c)) =
        st (n + c) c 0 out := by
      funext k
      cases k <;> simp [st]
    have r₂ : Run prog 1 ⟨some .decV, true, st (n + c + 1) c 0 out⟩
        ⟨some .cpU, true, st (n + c) c 0 out⟩ :=
      hv ▸ decr_run_cnt (M := prog) (self := .decV) rfl true (S := st (n + c + 1) c 0 out) rfl
    have hu : update (st (n + c) c 0 out) K.u (cnt EmitSS.U (n + c)) =
        st (n + c) c (n + c) out := by
      funext k
      cases k <;> simp [st]
    have r₃ : Run prog (2 * (n + c) + 2) ⟨some .cpU, true, st (n + c) c 0 out⟩
        ⟨some .inner, false, st (n + c) c (n + c) out⟩ := by
      have hc := copy_run (M := prog) (l₁ := .cpU) (l₂ := .restU) (next := .inner)
        rfl rfl (by decide) (by decide) (by decide) (n + c) 0 true (st (n + c) c 0 out) rfl rfl rfl
      rw [show n + c + 0 = n + c from rfl, hu] at hc
      exact hc
    obtain ⟨w₁, r₄⟩ := inner_run (n + c) c (n + c) out false
    obtain ⟨w₂, r₅⟩ := ih (bitEncode ((List.range (n + c)).map (·, n + c)) ++ out) w₁
    have hcat : bitEncode (joinEdgesPrefix n c) ++
        (bitEncode ((List.range (n + c)).map (·, n + c)) ++ out) =
        bitEncode (joinEdgesPrefix n (c + 1)) ++ out := by
      rw [← List.append_assoc, ← bitEncode_list_append]
      congr 2
      unfold joinEdgesPrefix
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [hcat] at r₅
    refine ⟨w₂, (((((r₁.trans r₂).trans r₃).le le_rfl).trans r₄).trans r₅).mono ?_⟩
    nlinarith

end MetaMathlibExt.Complexity.NPComplete.CliqueHamiltonian.Internal.JoinEdges
