/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphs.Correct
import Mathlib.Tactic.DeriveFintype

/-!
# Writing the split graph

Use the triangular traversal from DENSEST k-SUBGRAPH, replacing its row body. The same
edge emitter serves all three pairs of counters. Only a true input bit consumes a fresh
vertex number, so even the largest counter is linear in the size of a valid input.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs.Reduction.Walk

open Cslib.Complexity.Karp Cslib.Complexity.DensestKSubgraph.Internal
open Turing MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding

/-- One extra counter beyond the triangular walk. -/
inductive K | w (k : CliqueWalk.K) | fresh
  deriving DecidableEq, Fintype

/-- The extra stack counts in unary. -/
@[reducible] def Γ : K → Type
  | .w k => CliqueWalk.Γ k
  | .fresh => Cslib.Complexity.SatVerifier.Sym

/-- Edge emission sites: clique, first incidence, second incidence. -/
inductive Site | pair | fst | snd
  deriving DecidableEq

instance instFintypeSite : Fintype Site :=
  Fintype.ofList [.pair, .fst, .snd] (by intro p; cases p <;> decide)

/-- The row control and the shared subprograms. -/
inductive Lab
  | outer (l : CliqueWalk.Lab) | emit (p : Site) (l : CliqueRow.Lab)
  | test | read | alloc | next
  deriving DecidableEq, Fintype

/-- The outer control does not touch the fresh counter. -/
def outerEmb : SEmb CliqueWalk.Γ Γ where
  e := K.w
  inj _ _ h := K.w.inj h
  ι _ := Equiv.refl _

/-- Yield to the new row body. -/
def outerLabel : CliqueWalk.Lab → Lab
  | .row _ => .test
  | l => .outer l

/-- The two endpoints read by each call. -/
def slot (p : Site) : CliqueRow.K → K
  | .i => if p = .snd then .w (.r .j) else .w (.r .i)
  | .j => if p = .pair then .w (.r .j) else .fresh
  | k => .w (.r k)

/-- Share the scratch space and the output, varying just the endpoint slots. -/
def edgeEmb (p : Site) : SEmb CliqueRow.Γ Γ where
  e := slot p
  inj x y h := by cases p <;> cases x <;> cases y <;> cases h <;> rfl
  ι k := by cases p <;> cases k <;> exact Equiv.refl _

/-- After writing the clique edge, read the bit. A true bit triggers two more writes. -/
def edgeLabel (p : Site) : CliqueRow.Lab → Lab
  | .next => match p with
    | .pair => .read
    | .fst => .emit .snd .copyI
    | .snd => .alloc
  | l => .emit p l

/-- Finite control for the split graph walk. -/
def prog : Lab → TM2.Stmt Γ Lab Bool
  | .outer l => mapS outerEmb outerLabel (CliqueWalk.skeleton true l)
  | .emit p l => mapS (edgeEmb p) (edgeLabel p) (CliqueRow.emitProg true l)
  | .test => decr (.w (.r .left)) (.outer .reset) (.emit .pair .copyI)
  | .read => .pop (.w (.r .bits)) (fun _ o => o.getD false) <| .branch id
      (.goto fun _ => .emit .fst .copyI) (.goto fun _ => .next)
  | .alloc => incr .fresh EmitSS.U .next
  | .next => incr (.w (.r .j)) EmitSS.U .test

private theorem outer_ok : Embeds outerEmb outerLabel (CliqueWalk.skeleton true) prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem edge_ok (p : Site) :
    Embeds (edgeEmb p) (edgeLabel p) (CliqueRow.emitProg true) prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Stack invariant during the walk: the output is already in canonical list format. -/
def st (bs : List Bool) (i j l d : ℕ) (a : Acc) : (k : K) → List (Γ k)
  | .w k => CliqueWalk.st bs i j l d (bitEncode a.2) k
  | .fresh => cnt EmitSS.U a.1

private theorem outer {x y : List Bool} {i j l d i' j' l' d' t : ℕ} {v v' : Bool}
    {s s' : CliqueWalk.Lab} (a : Acc)
    (hr : Run (CliqueWalk.skeleton true) t
      ⟨some s, v, CliqueWalk.st x i j l d (bitEncode a.2)⟩
      ⟨some s', v', CliqueWalk.st y i' j' l' d' (bitEncode a.2)⟩) :
    RunLe prog t ⟨some (outerLabel s), v, st x i j l d a⟩
      ⟨some (outerLabel s'), v', st y i' j' l' d' a⟩ := by
  obtain ⟨T, h, ha, hf⟩ := runLe_embed outerLabel outer_ok (hr.le le_rfl)
    (S' := st x i j l d a) (fun _ => (List.map_id _).symm)
  have he : T = st y i' j' l' d' a := by
    funext k
    cases k with
    | w k => exact (ha k).trans (List.map_id _)
    | fresh => exact hf _ (by intro k; simp [outerEmb])
  exact he ▸ h

/-- Endpoints for one site of the row body. -/
def ends (i j c : ℕ) : Site → ℕ × ℕ
  | .pair => (i, j)
  | .fst => (i, c)
  | .snd => (j, c)

private theorem emit (p : Site) (bs : List Bool) (i j l d : ℕ) (a : Acc) (v : Bool) :
    ∃ w, RunLe prog (716 * ((ends i j a.1 p).1 + (ends i j a.1 p).2) + 620)
      ⟨some (.emit p .copyI), v, st bs i j l d a⟩
      ⟨some (edgeLabel p .next), w, st bs i j l d (a.1, ends i j a.1 p :: a.2)⟩ := by
  let e := ends i j a.1 p
  obtain ⟨w, hr⟩ := CliqueRow.row_true true e.1 e.2 l bs (bitEncode a.2) v
  have agree : Agree (edgeEmb p) (CliqueRow.st bs e.1 e.2 l (bitEncode a.2)) (st bs i j l d a) := by
    intro k
    cases p <;> cases k <;> exact (List.map_id _).symm
  obtain ⟨T, h, ha, hf⟩ := runLe_embed (edgeLabel p) (edge_ok p) hr agree
  have he : T = st bs i j l d (a.1, e :: a.2) := by
    funext k
    cases k with
    | fresh =>
      cases p with
      | pair => exact hf _ (by intro r; cases r <;> decide +revert)
      | fst | snd => exact (ha .j).trans (List.map_id _)
    | w k =>
      cases k with
      | temp | d => exact hf _ (by intro r; cases p <;> cases r <;> decide +revert)
      | r k =>
        cases k with
        | i =>
          cases p with
          | snd => exact hf _ (by intro r; cases r <;> decide +revert)
          | pair | fst => exact (ha .i).trans (List.map_id _)
        | j =>
          cases p with
          | pair => exact (ha .j).trans (List.map_id _)
          | fst => exact hf _ (by intro r; cases r <;> decide +revert)
          | snd => exact (ha .i).trans (List.map_id _)
        | bits => cases p <;> exact (ha .bits).trans (List.map_id _)
        | left => cases p <;> exact (ha .left).trans (List.map_id _)
        | temp => cases p <;> exact (ha .temp).trans (List.map_id _)
        | edge k =>
          cases p <;> cases k <;> exact (ha (.edge _)).trans (List.map_id _)
  exact ⟨w, he ▸ h⟩

private theorem step (b : Bool) (bs : List Bool) (i j l d : ℕ) (a : Acc) (v : Bool)
    (B : ℕ) (hi : i ≤ B) (hj : j ≤ B) (hc : a.1 ≤ B) :
    ∃ w, RunLe prog (4300 * B + 1900) ⟨some .test, v, st (b :: bs) i j (l + 1) d a⟩
      ⟨some .test, w, st bs i (j + 1) l d (add a ((i, j), b))⟩ := by
  have test : Run prog 1 ⟨some .test, v, st (b :: bs) i j (l + 1) d a⟩
      ⟨some (.emit .pair .copyI), true, st (b :: bs) i j l d a⟩ := by
    have hu : Function.update (st (b :: bs) i j (l + 1) d a) (.w (.r .left)) (cnt EmitSS.U l) =
        st (b :: bs) i j l d a := by
      funext k; rcases k with (k | _ | _) | _ <;> first | rfl | cases k <;> rfl
    rw [← hu]
    exact decr_run_cnt (M := prog) (self := .test) rfl v rfl
  let a₁ : Acc := (a.1, (i, j) :: a.2)
  obtain ⟨w, pair⟩ := emit .pair (b :: bs) i j l d a true
  have read : Run prog 1 ⟨some .read, w, st (b :: bs) i j l d a₁⟩
      ⟨some (if b then .emit .fst .copyI else .next), b, st bs i j l d a₁⟩ := by
    have hu : Function.update (st (b :: bs) i j l d a₁) (.w (.r .bits)) bs =
        st bs i j l d a₁ := by
      funext k; rcases k with (k | _ | _) | _ <;> first | rfl | cases k <;> rfl
    apply Run.single
    cases b <;> simp [prog, TM2.stepAux, st, CliqueWalk.st, CliqueRow.st, hu]
  obtain ⟨z, mid⟩ : ∃ z, RunLe prog (2864 * B + 1241)
      ⟨some (if b then .emit .fst .copyI else .next), b, st bs i j l d a₁⟩
      ⟨some .next, z, st bs i j l d (add a ((i, j), b))⟩ := by
    cases b with
    | false => exact ⟨false, RunLe.refl _ _⟩
    | true =>
      let a₂ : Acc := (a.1, (i, a.1) :: a₁.2)
      let a₃ : Acc := (a.1, (j, a.1) :: a₂.2)
      obtain ⟨v₁, r₁⟩ := emit .fst bs i j l d a₁ true
      obtain ⟨v₂, r₂⟩ := emit .snd bs i j l d a₂ v₁
      have hu : Function.update (st bs i j l d a₃) .fresh (cnt EmitSS.U (a.1 + 1)) =
          st bs i j l d (add a ((i, j), true)) := by funext k; cases k <;> rfl
      have r₃ := incr_run_cnt (M := prog) (self := .alloc) rfl v₂ (S := st bs i j l d a₃)
        (n := a.1) rfl
      rw [hu] at r₃
      refine ⟨v₂, ((r₁.trans r₂).trans (r₃.le le_rfl)).mono ?_⟩
      simp only [ends, a₁, a₂]; omega
  let a' := add a ((i, j), b)
  have hu : Function.update (st bs i j l d a') (.w (.r .j)) (cnt EmitSS.U (j + 1)) =
      st bs i (j + 1) l d a' := by
    funext k; rcases k with (k | _ | _) | _ <;> first | rfl | cases k <;> rfl
  have inc := incr_run_cnt (M := prog) (self := .next) rfl z (S := st bs i j l d a') (n := j) rfl
  rw [hu] at inc
  refine ⟨z, ((((test.le le_rfl |>.trans pair).trans (read.le le_rfl)).trans mid).trans
    (inc.le le_rfl)).mono ?_⟩
  simp only [ends]; omega

private theorem growth (a : Acc) (ps : List Entry) :
    (ps.foldl add a).1 ≤ a.1 + ps.length := by
  induction ps generalizing a with
  | nil => exact le_rfl
  | cons p ps ih =>
    rw [List.foldl_cons, List.length_cons]
    refine (ih _).trans ?_
    unfold add; split <;> simp only <;> omega

private def entries (i j : ℕ) (bs : List Bool) : List Entry :=
  ((List.range' j bs.length).map (i, ·)).zip bs

private theorem row (i j d B : ℕ) (bs rest : List Bool) (a : Acc) (v : Bool)
    (hi : i ≤ B) (hj : j + bs.length ≤ B) (hc : a.1 + bs.length ≤ B) :
    RunLe prog (bs.length * (4300 * B + 1900) + 1)
      ⟨some .test, v, st (bs ++ rest) i j bs.length d a⟩
      ⟨some (.outer .reset), false,
        st rest i (j + bs.length) 0 d ((entries i j bs).foldl add a)⟩ := by
  induction bs generalizing j a v with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero, List.nil_append,
      entries, List.range'_zero, List.map_nil, List.zip_nil_left, List.foldl_nil]
    exact (decr_run_zero (M := prog) (self := .test) rfl v (S := st rest i j 0 d a) rfl).le le_rfl
  | cons b bs ih =>
    rw [List.length_cons] at hj hc ⊢
    obtain ⟨w, hr⟩ := step b (bs ++ rest) i j bs.length d a v B hi (by omega) (by omega)
    have hg := growth a [((i, j), b)]
    simp only [List.foldl_cons, List.foldl_nil, List.length_singleton] at hg
    have ht := ih (j + 1) (add a ((i, j), b)) w (by omega) (by omega)
    rw [show j + 1 + bs.length = j + (bs.length + 1) by omega] at ht
    rw [show entries i j (b :: bs) = ((i, j), b) :: entries i (j + 1) bs by
      simp [entries, List.range'_succ], List.foldl_cons]
    exact (hr.trans ht).mono (by rw [Nat.succ_mul bs.length]; omega)

private theorem rows (n i B : ℕ) (bs : List Bool) (a : Acc) (v : Bool) (hi : i ≤ n)
    (hn : n ≤ B) (hc : a.1 + bs.length ≤ B)
    (hl : bs.length = (CliqueWalk.revPairsPrefix n i).length) :
    RunLe prog (bs.length * (4300 * B + 1900) + i * (3 * n + 10) + 1)
      ⟨some (.outer .head), v, st bs i 0 0 (n - i) a⟩
      ⟨some (.outer .done), false,
        st [] 0 0 0 n (((CliqueWalk.revPairsPrefix n i).zip bs).foldl add a)⟩ := by
  induction i generalizing bs a v with
  | zero =>
    obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero hl
    simp only [List.length_nil, Nat.zero_mul, Nat.zero_add, Nat.sub_zero,
      CliqueWalk.revPairsPrefix, List.zip_nil_left, List.foldl_nil]
    exact outer a (decr_run_zero (M := CliqueWalk.skeleton true) (self := .head) rfl v rfl)
  | succ i ih =>
    let d := n - (i + 1)
    let xs := bs.take d
    let ys := bs.drop d
    have hlen : bs.length = d + (CliqueWalk.revPairsPrefix n i).length := by
      simpa [CliqueWalk.revPairsPrefix, d] using hl
    have hx : xs.length = d := by simp [xs, min_eq_left (show d ≤ bs.length by omega)]
    have hy : ys.length = (CliqueWalk.revPairsPrefix n i).length := by simp [ys, hlen]
    have hd : i + 1 + d = n := Nat.add_sub_of_le hi
    have start := outer a (CliqueWalk.setup true i d bs (bitEncode a.2) v)
    have body := row i (i + 1) d B xs ys a false (by omega) (by omega) (by omega)
    let a' := (entries i (i + 1) xs).foldl add a
    have finish := outer a' (CliqueWalk.advance true i d ys (bitEncode a'.2) false)
    have hxy : xs ++ ys = bs := List.take_append_drop _ _
    rw [hxy, hx] at body
    have hg : a'.1 ≤ a.1 + d := by
      simpa [a', entries, hx] using growth a (entries i (i + 1) xs)
    have last := ih ys a' false (by omega) (by omega) hy
    rw [show n - i = d + 1 by omega] at last
    have hz : (CliqueWalk.revPairsPrefix n (i + 1)).zip bs =
        entries i (i + 1) xs ++ (CliqueWalk.revPairsPrefix n i).zip ys := by
      rw [CliqueWalk.revPairsPrefix, ← hxy, List.zip_append (by simp [hx, d])]
      simp only [entries, hx, d]
    rw [hz, List.foldl_append]
    refine (((start.trans body).trans finish).trans last).mono ?_
    rw [hlen, hy, Nat.add_mul, Nat.succ_mul i]; omega

private theorem zip_rev (ps : List (ℕ × ℕ)) (bs : List Bool) (h : bs.length = ps.length) :
    ps.reverse.zip bs.reverse = (ps.zip bs).reverse := by
  induction ps generalizing bs with
  | nil => simp
  | cons p ps ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      have ht := Nat.succ.inj h
      rw [List.reverse_cons, List.reverse_cons, List.zip_append (by simpa using ht.symm), ih bs ht]
      simp

/-- On a complete reversed tape the walker leaves the final vertex count and encoded edges. -/
theorem run (n B : ℕ) (bs : List Bool) (v : Bool) (hb : bs.length = (pairs n).length)
    (hB : n + bs.length ≤ B) :
    RunLe prog (bs.length * (4300 * B + 1900) + n * (3 * n + 10) + 1)
      ⟨some (.outer .head), v, st bs.reverse n 0 0 0 (n, [])⟩
      ⟨some (.outer .done), false, st [] 0 0 0 n (build n bs)⟩ := by
  have hr := rows n n B bs.reverse (n, []) v le_rfl (by omega) (by simpa using hB)
    (by simpa [CliqueWalk.revPairs_eq] using hb)
  rw [CliqueWalk.revPairs_eq, zip_rev _ _ hb, List.foldl_reverse, Nat.sub_self,
    List.length_reverse] at hr
  exact hr

end MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs.Reduction.Walk
