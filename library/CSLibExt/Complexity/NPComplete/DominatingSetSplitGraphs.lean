/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.DominatingSetSplitGraphs.Walk
import Mathlib.Tactic.DeriveFintype
import MathlibExt.Computability.TuringMachine.Composition

/-!
# SAT reduces to DOMINATING SET on split graphs

Compose the SAT to CLIQUE and INDEPENDENT-SET reductions with `isToVc` and the split graph
converter. On the non-fallback branch `isToVc` produces a budget at most the vertex count;
`Reduction.correct` also handles the fallback with budget one on the empty graph.

The converter shares the parser, triangular walk control, edge emitter and tuple serialization
with the reduction to DENSEST k-SUBGRAPH. After validation, a zero budget needs only a scan
for a true adjacency bit. For positive budgets the new walk emits the clique and incidence
edges, counting fresh vertices as it goes. The budget and final vertex count are encoded
from unary counters, not by iterating up to a binary input value.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs

open Cslib.Complexity Cslib.Complexity.Karp

namespace Reduction

open Cslib.Complexity.DensestKSubgraph.Internal Cslib.Complexity.PolynomialEncoding
open CliqueReduction (K Γ Phase prepEmb codeEmb scratch localCode)
open Turing Function MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

private inductive Lab
  | parse (l : CliquePrepare.Lab) | walk (l : Walk.Lab) | code (p : Phase) (l : UnaryNat.Lab)
  | check | scan | accept | copy | back | edges | rev | done
  deriving DecidableEq, Fintype

-- Reuse the vertex-count serialization site for the fresh counter. The row length moves
-- to the otherwise unused source slot of the number encoder.
private def place : Walk.K → K
  | .fresh => .walk .d
  | .w .d => .code .A
  | .w w => CliqueReduction.walkSlot w

private def emb : SEmb Walk.Γ Γ where
  e := place
  inj x y h := by
    rcases x with ((x | _ | _) | _) <;> rcases y with ((y | _ | _) | _) <;>
      (try cases x) <;> (try cases y) <;> cases h <;> rfl
  ι k := by
    rcases k with ((k | _ | _) | _) <;> first | exact Equiv.refl _ | cases k <;> exact Equiv.refl _

private def parseLabel : CliquePrepare.Lab → Lab
  | .good => .check
  | .bad => .done
  | l => .parse l

private def walkLabel : Walk.Lab → Lab
  | .outer .done => .code .k (.emit .hv)
  | l => .walk l

private def route (p : Phase) : UnaryNat.Lab → Lab
  | .done => if p = .k then .edges else .done
  | l => .code p l

private def prog : Lab → TM2.Stmt Γ Lab Bool
  | .parse l => mapS prepEmb parseLabel (CliquePrepare.prog l)
  | .check => .peek (.prep .sizeK) (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .copy) (.goto fun _ => .scan)
  | .scan => .peek (.prep .matrix) (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .accept) <| .pop (.prep .matrix) (fun _ o => o.getD false) <|
        .branch id (.goto fun _ => .done) (.goto fun _ => .scan)
  | .accept => emitR (.code .O) yes .done
  | .copy => xfer (.prep .n) [⟨.walk .d, EmitSS.U⟩, ⟨.walk .temp, EmitSS.U⟩] .copy .back
  | .back => xfer (.walk .temp) [⟨.prep .n, EmitSS.U⟩] .back (.walk (.outer .head))
  | .walk l => mapS emb walkLabel (Walk.prog l)
  | .code p l => mapS (codeEmb p) (route p) (UnaryNat.prog (decide (p = .n)) l)
  | .edges => emitFrame (.walk (.r (.edge .output))) .buffer some id .edges .rev
  | .rev => moveB .buffer (.code .O) some id .rev (.code .n (.emit .hv))
  | .done => .halt

private theorem parse_ok : Embeds prepEmb parseLabel CliquePrepare.prog prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem walk_ok : Embeds emb walkLabel Walk.prog prog := by
  intro l
  cases l with
  | outer r => cases r <;> first | exact Or.inl rfl | exact Or.inr rfl
  | _ => exact Or.inl rfl

private theorem num_ok (p : Phase) :
    Embeds (codeEmb p) (route p) (UnaryNat.prog (decide (p = .n))) prog := by
  intro l; cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private abbrev Tape := (k : K) → List (Γ k)

private theorem scan_run (bs : List Bool) (S : Tape) (hm : S (.prep .matrix) = bs)
    (ho : S (.code .O) = []) :
    ∃ v T, RunLe prog (bs.length + 2) ⟨some .scan, false, S⟩ ⟨some .done, v, T⟩ ∧
      T (.code .O) = if true ∈ bs then [] else yes := by
  induction bs generalizing S with
  | nil =>
    have h : Run prog 1 ⟨some .scan, false, S⟩ ⟨some .accept, true, S⟩ := by
      apply Run.single; simp [prog, TM2.stepAux, hm]
    have ha := emitR_run (M := prog) (self := .accept) rfl true S
    exact ⟨true, _, (h.trans ha).le le_rfl, by simp [ho]⟩
  | cons b bs ih =>
    let U := update S (K.prep .matrix) bs
    have h : Run prog 1 ⟨some .scan, false, S⟩
        ⟨some (if b then .done else .scan), b, U⟩ := by
      apply Run.single; cases b <;> simp [prog, TM2.stepAux, hm, U]
    have hu : U (.code .O) = [] := ho
    cases b with
    | true => exact ⟨true, U, h.le (by omega), by simpa using hu⟩
    | false =>
      obtain ⟨v, T, hr, ht⟩ := ih U rfl hu
      exact ⟨v, T, (h.le le_rfl |>.trans hr).mono (by simp; omega), by simpa using ht⟩

private theorem serialize (k c : ℕ) (es : List (ℕ × ℕ)) (S : Tape)
    (hk : S (.prep .sizeK) = cnt EmitSS.U k) (hc : S (.walk .d) = cnt EmitSS.U c)
    (he : S (.walk (.r (.edge .output))) = bitEncode es) (hb : S .buffer = [])
    (hs : scratch S) (ho : S (.code .O) = []) :
    ∃ v T, RunLe prog (710 * k + 710 * c + 3 * (bitEncode es).length + 615)
      ⟨some (.code .k (.emit .hv)), false, S⟩ ⟨some .done, v, T⟩ ∧
      T (.code .O) = bitEncode (c, es, k) := by
  have h₁ : localCode .k S .A = cnt EmitSS.U k := (List.map_id _).trans hk
  obtain ⟨w, U, r₁, o₁, s₁, f₁⟩ :=
    CliqueReduction.emitNumber .k _ _ (num_ok .k) k [] false S h₁ hs ho
  have frame (j : K) (hj : ∀ t, CliqueReduction.codeSlot .k t ≠ j) : U j = S j := f₁ _ hj
  have he' := (frame _ (by intro t; cases t <;> decide) :
    U (.walk (.r (.edge .output))) = _).trans he
  have hb' := (frame _ (by intro t; cases t <;> decide) : U .buffer = _).trans hb
  obtain ⟨w', V, r₂, o₂, f₂⟩ := CliqueReduction.assembleEdges (M := prog)
    (start := .edges) (rev := .rev) (next := .code .n (.emit .hv)) rfl rfl _ _ w U he' o₁ hb'
  have h₂ : localCode .n V .A = cnt EmitSS.U c := by
    have h : U (.walk .d) = S (.walk .d) := frame _ (by intro t; cases t <;> decide)
    exact (List.map_id _).trans ((f₂ (.walk .d) (by decide) (by decide) (by decide)).trans
      (h.trans hc))
  have s₂ : scratch V := by
    unfold CliqueReduction.scratch
    rw [f₂ _ (by decide) (by decide) (by decide), f₂ (.code .H) (by decide) (by decide) (by decide),
      f₂ (.code .T) (by decide) (by decide) (by decide)]
    exact s₁
  obtain ⟨v, T, r₃, o₃, -, -⟩ := CliqueReduction.emitNumber .n _ _ (num_ok .n) c _ w' V h₂ s₂ o₂
  refine ⟨v, T, ((r₁.trans r₂).trans r₃).mono (by omega), ?_⟩
  rw [List.append_nil] at o₃
  exact o₃

private def Clean (S : Tape) : Prop := ∀ j, (∀ p, K.prep p ≠ j) → S j = []

private theorem writeGraph (k n B : ℕ) (bs : List Bool) (S : Tape)
    (hk : S (.prep .sizeK) = cnt EmitSS.U k) (hn : S (.prep .n) = cnt EmitSS.U n)
    (hm : S (.prep .matrix) = bs.reverse) (hs : Clean S)
    (hb : bs.length = (pairs n).length) (hB : k + n + bs.length ≤ B) :
    ∃ v T, RunLe prog (5000 * (B + 1) ^ 2) ⟨some .copy, true, S⟩ ⟨some .done, v, T⟩ ∧
      T (.code .O) = bitEncode ((build n bs).1, (build n bs).2, k) := by
  let U := update S (K.walk .d) (cnt EmitSS.U n)
  have copy : Run prog (2 * n + 2) ⟨some .copy, true, S⟩
      ⟨some (.walk (.outer .head)), false, U⟩ :=
    copy_run (M := prog) (l₁ := .copy) (l₂ := .back) rfl rfl (by decide) (by decide)
      (by decide) n 0 true S hn (hs _ (by simp)) (hs _ (by simp))
  have agree : Agree emb (Walk.st bs.reverse n 0 0 0 (n, [])) U := by
    intro j
    rcases j with ((r | _ | _) | _)
    · cases r with
      | i => exact hn.trans (List.map_id _).symm
      | bits => exact hm.trans (List.map_id _).symm
      | j | left | temp => exact hs _ (by intro p; decide +revert)
      | edge e =>
        have h := hs (.walk (.r (.edge e))) (by simp)
        cases e with
        | «local» e => cases e <;> exact h
        | _ => exact h
    · exact hs _ (by intro p; decide +revert)
    · exact hs _ (by intro p; decide +revert)
    · exact (List.map_id _).symm
  obtain ⟨V, walk, ha, hf⟩ := runLe_embed walkLabel walk_ok
    (Walk.run n B bs false hb (by omega)) agree
  have keep (j : K) (h : ∀ r, place r ≠ j) : V j = U j := hf _ h
  have vk : V (.prep .sizeK) = cnt EmitSS.U k := by
    rw [keep _ (by rintro ((r | _ | _) | _) <;> first | decide | cases r <;> decide +revert)]
    exact hk
  have blank (j : K) (h : ∀ r, place r ≠ j) (hp : ∀ p, K.prep p ≠ j) : V j = [] := by
    rw [keep _ h, show U j = S j from update_of_ne (h .fresh).symm _ _]
    exact hs j hp
  have clean (j : EmitSS.K) (hj : j ≠ .A) : V (.code j) = [] := by
    apply blank _ _ (by simp)
    rintro ((r | _ | _) | _)
    · cases r <;> simp [place, CliqueReduction.walkSlot]
    · simp [place, Ne.symm hj]
    · simp [place, CliqueReduction.walkSlot]
    · simp [place]
  have buf : V .buffer = [] := by
    apply blank _ _ (by simp)
    rintro ((r | _ | _) | _) <;> first | decide | cases r <;> decide +revert
  let a := build n bs
  have vc : V (.walk .d) = cnt EmitSS.U a.1 := (ha .fresh).trans (List.map_id _)
  have ve : V (.walk (.r (.edge .output))) = bitEncode a.2 :=
    (ha (.w (.r (.edge .output)))).trans (List.map_id _)
  obtain ⟨v, T, ser, ht⟩ := serialize k a.1 a.2 V vk vc ve buf
    ⟨clean _ (by decide), clean _ (by decide), clean _ (by decide)⟩ (clean _ (by decide))
  refine ⟨v, T, ((copy.le le_rfl |>.trans walk).trans ser).mono ?_, ht⟩
  have g := good_build hb
  have hc : a.1 ≤ B := g.hi.trans (by rw [List.length_zip]; omega)
  have hsize : a.2.length ≤ 3 * B := g.size.trans (by rw [List.length_zip]; omega)
  have he : (bitEncode a.2).length ≤ 3 * B * (6 * B + 3) := by
    refine (CliqueReduction.encodeList_bound B a.2 ?_).trans (Nat.mul_le_mul_right _ hsize)
    intro e he
    obtain ⟨h₁, -, h₂⟩ := g.ends e he
    exact ⟨h₁.le.trans (by omega), h₂.le.trans hc⟩
  have hwalk : bs.length * (4300 * B + 1900) ≤ B * (4300 * B + 1900) :=
    Nat.mul_le_mul_right _ (by omega)
  have hrows : n * (3 * n + 10) ≤ B * (3 * B + 10) := by gcongr <;> omega
  nlinarith

private theorem total (x : List Bool) :
    ∃ v T, RunLe prog (5100 * (x.length + 1) ^ 2)
      ⟨some (.parse .rk), false, CliqueReduction.init x⟩ ⟨some .done, v, T⟩ ∧
      T (.code .O) = convert x := by
  obtain ⟨u, P, parse, result⟩ := CliquePrepare.run x false
  obtain ⟨S, start, ha, hf⟩ := runLe_embed parseLabel parse_ok parse (S' := CliqueReduction.init x)
    (fun _ => (List.map_id _).symm)
  have hs : Clean S := by
    intro j hj
    rw [hf _ hj]
    cases j with
    | prep p => exact False.elim (hj p rfl)
    | _ => rfl
  have ho := hs (.code .O) (by simp)
  cases hp : CliquePrepare.parse x with
  | none =>
    simp only [hp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, parseLabel] at start
    exact ⟨u, S, start.mono (by gcongr; norm_num), by simpa [convert, hp] using ho⟩
  | some q =>
    obtain ⟨k, n, bs⟩ := q
    obtain ⟨hd, hb⟩ := CliqueReduction.mem_parse hp
    have hB : k + n + bs.length ≤ x.length := by
      rw [decodeKG_eq_some_iff.mp hd]; simp [encodeKG]; omega
    simp only [hp, Option.isSome_some, ↓reduceIte, parseLabel] at start
    have get (p : CliquePrepare.K) : S (.prep p) = P p := (ha p).trans (List.map_id _)
    obtain ⟨hk, hn, -, hm⟩ := result k n bs hp
    have check : Run prog 1 ⟨some .check, u, S⟩
        ⟨some (if k = 0 then .scan else .copy), decide (k ≠ 0), S⟩ := by
      apply Run.single
      cases k <;> simp [prog, TM2.stepAux, get, hk, cnt_succ, cnt]
    have pre := start.trans (check.le le_rfl)
    cases k with
    | zero =>
      obtain ⟨v, T, run, out⟩ := scan_run bs.reverse S ((get _).trans hm) ho
      exact ⟨v, T, (pre.trans run).mono (by rw [List.length_reverse]; nlinarith),
        by simpa [convert, hp, output] using out⟩
    | succ k =>
      obtain ⟨v, T, run, out⟩ := writeGraph _ _ _ _ S ((get _).trans hk) ((get _).trans hn)
        ((get _).trans hm) hs hb hB
      exact ⟨v, T, (pre.trans run).mono (by nlinarith), by simpa [convert, hp, output] using out⟩

/-- The split graph converter runs in polynomial time on all raw inputs. -/
public theorem poly_convert : IsPolyTime convert := by
  let machine : Host.Comp := {
    K := K, Γ := Γ, L := Lab, prog := prog
    finΓ := fun j => by
      rcases j with p | (r | _ | _) | e | _
      · cases p <;> infer_instance
      · cases r with
        | edge t => cases t with
          | «local» l => cases l <;> infer_instance
          | _ => infer_instance
        | _ => infer_instance
      · infer_instance
      · infer_instance
      · cases e <;> infer_instance
      · infer_instance
    ks := Finset.univ.toList, ks_nodup := Finset.nodup_toList _, mem_ks := by simp }
  apply Host.isPolyTime_reduction (c := machine) (cX := .prep .input) (cO := .code .O)
    (gX := id) (start := .parse .rk) (done := .done) (Equiv.refl Bool) convert
    (Polynomial.C 5100 * (Polynomial.X + 1) ^ 2) rfl
  intro x
  obtain ⟨v, T, hr, ht⟩ := total x
  refine ⟨v, T, ?_, by simpa [machine] using ht⟩
  have init : update (fun j : K => ([] : List (Γ j))) (.prep .input) (x.map id) =
      CliqueReduction.init x := by
    funext j
    cases j with
    | prep p => cases p <;> simp [CliqueReduction.init, CliquePrepare.init]
    | _ => rfl
  change RunLe prog _ ⟨_, _, update _ (.prep .input) (x.map id)⟩ _
  rw [init]
  simpa using hr

end Reduction

/-- **SAT reduces to DOMINATING SET for split graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Bertossi (1984); Garey and Johnson (1979), [GT2]. -/
public theorem satDec_polyManyOneRed_dominatingSetSplitGraphs :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dominatingSetSplitGraphsDec :=
  (satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_indSetDec).trans
    ⟨Reduction.convert ∘ isToVc, isPolyTime_isToVc.comp Reduction.poly_convert, Reduction.correct⟩

end MetaMathlibExt.Complexity.NPComplete.DominatingSetSplitGraphs
