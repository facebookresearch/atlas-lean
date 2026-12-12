/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PairedMinCut.Encoding

/-!
# Physical emission of the paired-cut vertex rewards

The descending vertex counter emits each unit reward before the current edge stream. This
restores ascending vertex order without changing the anchor, unit weight or prior suffix.
-/

@[expose] public section

namespace CSLibExt.Complexity.NPComplete.PairedMinCut.Rewards

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding Cslib.Complexity.Karp

/-- Vertex counter, preserved anchor and unit weight, and disjoint edge-emitter workspace. -/
inductive K | v | anchor | unit | we (k : EmitWeightedEdge.K)
  deriving DecidableEq

instance : Fintype K where
  elems := {K.v, .anchor, .unit} ∪ Finset.univ.image K.we
  complete k := by cases k <;> simp

/-- The three counters use the unary alphabet; the emitter retains its own alphabets. -/
@[reducible] def Γ : K → Type
  | .we k => EmitWeightedEdge.Γ k
  | _ => Cslib.Complexity.SatVerifier.Sym

/-- Route the emitter's inputs to the three preserved physical counters. -/
def place : EmitWeightedEdge.K → K
  | .cnt .ia => .v
  | .cnt .ib => .anchor
  | .cnt .iw => .unit
  | k => .we k

/-- Stack and alphabet embedding for the reward edge emitter. -/
def emb : SEmb EmitWeightedEdge.Γ Γ where
  e := place
  inj a b h := by
    cases a with
    | cnt a =>
      cases b with
      | cnt b => cases a <;> cases b <;> simp_all [place]
      | code b => cases a <;> simp_all [place]
      | bool b => cases a <;> simp_all [place]
    | code a =>
      cases b with
      | cnt b => cases b <;> simp_all [place]
      | code b => simp_all [place]
      | bool b => simp_all [place]
    | bool a =>
      cases b with
      | cnt b => cases b <;> simp_all [place]
      | code b => simp_all [place]
      | bool b => simp_all [place]
  ι k := by
    cases k with
    | cnt c => cases c <;> exact Equiv.refl _
    | code k => exact Equiv.refl _
    | bool b => exact Equiv.refl _

/-- Outer vertex loop and the finite weighted-edge control. -/
inductive Lab | head | we (l : EmitWeightedEdge.Lab) | done
  deriving DecidableEq

instance : Fintype Lab where
  elems := {Lab.head, .done} ∪ Finset.univ.image Lab.we
  complete l := by
    cases l with
    | we l =>
      apply Finset.mem_union.mpr
      exact Or.inr (Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩)
    | head | done => exact Finset.mem_union.mpr (Or.inl (by simp))

/-- A completed edge emission returns to the vertex decrement. -/
def redirect : EmitWeightedEdge.Lab → Lab
  | .done => .head
  | l => .we l

/-- Decrement the vertex index and emit its true-to-false unit reward. -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .head => decr .v .done (.we .cpA)
  | .we l => mapS emb redirect (EmitWeightedEdge.prog false l)
  | .done => .halt

/-- The exact reward-loop boundary layout. -/
def st (n i : ℕ) (out : List Bool) : ∀ k, List (Γ k)
  | .v => cnt EmitSS.U i
  | .anchor => cnt EmitSS.U n
  | .unit => cnt EmitSS.U 1
  | .we k => match k with | .bool .out => out | _ => []

/-- Rewards in ascending vertex order. -/
def rewards (n i : ℕ) : List WeightedEdge :=
  (List.range i).map fun v => EmitWeightedEdge.edge v n 1 false

private theorem embeds : Embeds emb redirect (EmitWeightedEdge.prog false) prog := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private def pull (S : ∀ k, List (Γ k)) : ∀ k, List (EmitWeightedEdge.Γ k) :=
  fun k => (S (emb.e k)).map (emb.ι k).symm

private theorem agree_pull (S : ∀ k, List (Γ k)) : Agree emb (pull S) S := by
  intro k
  simp [pull, List.map_map, Function.comp_def]

private theorem embedded_update (S R : ∀ k, List (Γ k)) (value : List Bool)
    (hA : Agree emb (update (pull S) (.bool .out) value) R) (hF : Frame emb S R) :
    R = update S (.we (.bool .out)) value := by
  funext k'
  by_cases himage : ∃ k, emb.e k = k'
  · obtain ⟨k, rfl⟩ := himage
    by_cases hk : k = .bool .out
    · subst k
      have h := hA (EmitWeightedEdge.K.bool .out)
      change R (.we (EmitWeightedEdge.K.bool .out)) = List.map id value at h
      rw [List.map_id] at h
      simpa [emb, place, Function.update] using h
    · have hk' : emb.e k ≠ .we (.bool .out) := by
        intro h
        exact hk (emb.inj h)
      rw [Function.update_of_ne hk']
      have h := hA k
      rw [Function.update_of_ne hk] at h
      exact h.trans (agree_pull S k).symm
  · have hko : k' ≠ .we (.bool .out) := by
      intro h
      exact himage ⟨.bool .out, h.symm⟩
    rw [Function.update_of_ne hko]
    apply hF
    intro k hk
    exact himage ⟨k, hk⟩

private theorem update_output (n i : ℕ) (out out' : List Bool) :
    update (st n i out) (.we (.bool .out)) out' = st n i out' := by
  funext k
  cases k with
  | we k =>
    cases k with
    | cnt k => rfl
    | code k => rfl
    | bool b => cases b <;> rfl
  | v | anchor | unit => rfl

private theorem edge_run (n i : ℕ) (out : List Bool) (v : Bool) :
    ∃ flag, RunLe prog (760 * (i + n + 1) + 1100)
      ⟨some (.we .cpA), v, st n i out⟩
      ⟨some .head, flag,
        st n i (delimit (bitEncode (EmitWeightedEdge.edge i n 1 false)) ++ out)⟩ := by
  let S := st n i out
  have ha : pull S (.cnt .ia) = cnt EmitSS.U i := List.map_id _
  have hb : pull S (.cnt .ib) = cnt EmitSS.U n := List.map_id _
  have hw : pull S (.cnt .iw) = cnt EmitSS.U 1 := List.map_id _
  have hc : EmitWeightedEdge.Clean (pull S) := by
    refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
    intro b hb
    cases b <;> first | contradiction | rfl
  obtain ⟨flag, hr⟩ := EmitWeightedEdge.run false i n 1 v (pull S) ha hb hw hc
  obtain ⟨R, hR, hA, hF⟩ := runLe_embed redirect embeds hr (agree_pull S)
  have he := embedded_update S R
    (delimit (bitEncode (EmitWeightedEdge.edge i n 1 false)) ++ pull S (.bool .out)) hA hF
  have ho : pull S (.bool .out) = out := List.map_id _
  rw [ho] at he
  rw [he] at hR
  refine ⟨flag, ?_⟩
  simpa only [S, update_output, redirect] using hR

private theorem head_step (n i : ℕ) (out : List Bool) (v : Bool) :
    Run prog 1 ⟨some .head, v, st n (i + 1) out⟩
      ⟨some (.we .cpA), true, st n i out⟩ := by
  have he : update (st n (i + 1) out) K.v (cnt EmitSS.U i) = st n i out := by
    funext k
    cases k <;> simp [st]
  exact he ▸ decr_run_cnt (M := prog) (self := .head) rfl v (S := st n (i + 1) out) rfl

private theorem bitEncode_nil : bitEncode ([] : List WeightedEdge) = [] := rfl

private theorem bitEncode_append (xs ys : List WeightedEdge) :
    bitEncode (xs ++ ys) = bitEncode xs ++ bitEncode ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change delimit (bitEncode x) ++ bitEncode (xs ++ ys) =
      (delimit (bitEncode x) ++ bitEncode xs) ++ bitEncode ys
    rw [ih, List.append_assoc]

private theorem rewards_succ (n i : ℕ) :
    bitEncode (rewards n (i + 1)) = bitEncode (rewards n i) ++
      delimit (bitEncode (EmitWeightedEdge.edge i n 1 false)) := by
  rw [rewards, List.range_succ, List.map_append, bitEncode_append]
  simp only [List.map_singleton]
  change bitEncode (rewards n i) ++ (delimit (bitEncode _) ++ []) = _
  rw [List.append_nil]

/-- Emit all unit rewards with a polynomial physical bound and arbitrary prior edge suffix. -/
theorem run (n i : ℕ) (out : List Bool) (v : Bool) :
    ∃ flag, RunLe prog (i * (760 * (n + i + 1) + 1101) + 1)
      ⟨some .head, v, st n i out⟩
      ⟨some .done, flag, st n 0 (bitEncode (rewards n i) ++ out)⟩ := by
  induction i generalizing out v with
  | zero =>
    refine ⟨Flag.tag false, ?_⟩
    simpa only [Nat.zero_mul, Nat.zero_add, rewards, List.range_zero, List.map_nil,
      bitEncode_nil, List.nil_append]
      using (decr_run_zero (M := prog) (self := .head) rfl v (S := st n 0 out) rfl).le le_rfl
  | succ i ih =>
    have first := head_step n i out v
    obtain ⟨f, edge⟩ := edge_run n i out true
    obtain ⟨flag, last⟩ := ih
      (delimit (bitEncode (EmitWeightedEdge.edge i n 1 false)) ++ out) f
    let B := 760 * (n + (i + 1) + 1) + 1101
    have hb : 760 * (n + i + 1) + 1101 ≤ B := by dsimp [B]; omega
    have last' := last.mono (Nat.add_le_add_right (Nat.mul_le_mul_left i hb) 1)
    have hr := ((first.le le_rfl).trans edge).trans last'
    refine ⟨flag, ?_⟩
    have hbound : 1 + (760 * (i + n + 1) + 1100) + (i * B + 1) ≤ (i + 1) * B + 1 := by
      clear_value B
      rw [Nat.succ_mul i B]
      set_option maxRecDepth 4096 in omega
    simpa only [rewards_succ, List.append_assoc] using hr.mono hbound

end CSLibExt.Complexity.NPComplete.PairedMinCut.Rewards
