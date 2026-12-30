/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PancakeFlipping.Build
public import CSLibExt.Complexity.NPComplete.PancakeFlipping.BuildLists

/-!
# Polynomial time for the layout

The compiler traverses clause and label lists using indexed maps. Each variable
arm traverses the clause list and tests all three occurrences for that label
and polarity. Neither the declared variable bound nor the numerical size of a
label controls the number of iterations.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

local notation "Raw" => Cslib.Complexity.PolynomialEncoding.PolyRaw

namespace Translate

variable {α : Type} [BitstringEncoding α]

private theorem valid_time [d : ∀ i, Decidable (MonotoneThreeSat.WellFormed i)] :
    Raw (fun i => decide (MonotoneThreeSat.WellFormed i)) := by
  let test (t : MonotoneThreeSat.MonotoneThreeSatInstance × Cslib.Logic.LegacyPL.CNFClause) :=
    decide (t.2.length = 3) && t.2.all (fun l => decide (l.1 < t.1.1)) &&
      (t.2.all (fun l => l.2) || t.2.all (fun l => !l.2))
  have ht : Raw test := by
    unfold test
    refine .boolOp (· && ·) (.boolOp (· && ·) ?_ ?_) (.boolOp (· || ·) ?_ ?_)
    · exact .comp (.pair (.comp .snd .length) (.const 3)) .natEq
    · exact SerializabilityOfDatabaseHistories.rawAll
        (p := fun t : (MonotoneThreeSat.MonotoneThreeSatInstance ×
          Cslib.Logic.LegacyPL.CNFClause) × ℕ × Bool => decide (t.2.1 < t.1.1.1)) .snd
        (.comp (.pair (.comp .snd .fst) (.comp (.comp .fst .fst) .fst)) .natLt)
    · exact SerializabilityOfDatabaseHistories.rawAll
        (p := fun t : _ × ℕ × Bool => t.2.2) .snd (.comp .snd .snd)
    · exact SerializabilityOfDatabaseHistories.rawAll
        (p := fun t : _ × ℕ × Bool => !t.2.2) .snd
        (.boolOp (fun b _ => !b) (.comp .snd .snd) (.const true))
  apply (SerializabilityOfDatabaseHistories.rawAll .snd ht).congr
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff]
  simp [test, MonotoneThreeSat.WellFormed, List.all_eq_true, and_assoc]

private theorem names_time : Raw names := by
  have h : Raw (fun φ : Cslib.Logic.LegacyPL.CNF => φ.flatten.map Prod.fst) :=
    .listMap (f := fun _ => Prod.fst) .flatten (.comp .snd .fst)
  exact h.comp RawLists.unique

private theorem raw_latch {b : α → ℕ} (hb : Raw b) : Raw (fun x => latch (b x)) :=
  .listMap (f := fun x i => b x + i) (.const Spans.closed) (.natAdd (.comp .fst hb) .snd)

private theorem raw_delay {b : α → ℕ} (hb : Raw b) : Raw (fun x => delay (b x)) :=
  .cons (hb.natAdd (.const 43)) <| .cons (hb.natAdd (.const 55)) <|
    .cons (hb.natAdd (.const 40)) <| .cons (hb.natAdd (.const 6)) <|
      .singleton (hb.natAdd (.const 52))

private theorem raw_wrap {b : α → ℕ} {cmd : α → List ℕ} (hb : Raw b) (hc : Raw cmd) :
    Raw (fun x => wrap (b x) (cmd x)) :=
  .cons (hb.natAdd (.const 10)) (hc.append (.singleton (hb.natAdd (.const 7))))

private theorem raw_fresh {g : α → Switch} (hb : Raw (fun x => (g x).b))
    (ha : Raw (fun x => (g x).A)) (hd : Raw (fun x => (g x).B)) :
    Raw (fun x => (g x).fresh) := by
  have hl := raw_wrap (hb.natAdd (.const 9)) ha
  have hr := raw_wrap (hb.natAdd (.const 21)) hd
  have h₁ := raw_latch (hb.natAdd (.const 9))
  have h₂ := raw_latch (hb.natAdd (.const 21))
  have hp := raw_latch (hb.natAdd (.const 33))
  have hq := raw_latch (hb.natAdd (.const 45))
  have h₃ : Raw (fun x => [(g x).b + 5, (g x).b + 2, (g x).b + 7, (g x).b + 4,
      (g x).b + 9]) :=
    .cons (hb.natAdd (.const 5)) <| .cons (hb.natAdd (.const 2)) <|
      .cons (hb.natAdd (.const 7)) <| .cons (hb.natAdd (.const 4)) <|
        .singleton (hb.natAdd (.const 9))
  exact ((((((((hb.natAdd (.const 1)).singleton).append hl).append
    (hb.natAdd (.const 3)).singleton).append hr).append h₃).append h₁).append h₂).append
      (hp.append hq)

private theorem raw_ready {g : α → Row} (hb : Raw (fun x => (g x).base)) :
    Raw (fun x => (g x).ready (fun _ => false)) := by
  have hl := raw_fresh (g := fun x => (g x).triple.outer) hb
    (hb.natAdd (.const 121)).singleton ((hb.natAdd (.const 57)).natAdd (.const 8)).singleton
  have hr := raw_fresh (g := fun x => (g x).triple.inner) (hb.natAdd (.const 57))
    (hb.natAdd (.const 133)).singleton (hb.natAdd (.const 145)).singleton
  have h₁ := raw_latch (hb.natAdd (.const 114))
  have h₂ := raw_latch (hb.natAdd (.const 126))
  have h₃ := raw_latch (hb.natAdd (.const 138))
  exact (hl.append hr).append ((h₁.append h₂).append h₃)

private theorem raw_send {b v : α → ℕ} {l : α → ℕ × Bool} (hb : Raw b)
    (hv : Raw v) (hl : Raw l) (bit : Bool) :
    Raw (fun x => Routes.send (b x) (l x) ((Column.mk (v x) 0).request bit)) :=
  .ite (.boolOp (· && ·) (SerializabilityOfDatabaseHistories.rawEq (.comp hl .fst) hv)
    (.boolOp (· == ·) (.comp hl .snd) (.const bit)))
    (.singleton (hb.natAdd (.const 10))) .nil

private theorem raw_keys {k v : α → ℕ} {φ : α → Cslib.Logic.LegacyPL.CNF}
    (hk : Raw k) (hv : Raw v) (hf : Raw φ) (bit : Bool) :
    Raw (fun x => Rows.keys (rows (k x) (φ x)) ((Column.mk (v x) 0).request bit)) := by
  simp only [Rows.keys, rows, List.flatMap_map]
  apply Cslib.Complexity.PolynomialEncoding.PolyRaw.listFlatMapIdx (f := fun x c =>
    (row (57 * k x + 150 * c.2) c.1).keys ((Column.mk (v x) 0).request bit)) hf
  have hb : Raw (fun p : α × Cslib.Logic.LegacyPL.CNFClause × ℕ => 57 * k p.1 + 150 * p.2.2) :=
    .natAdd (.natMul (.const 57) (.comp .fst hk)) (.natMul (.const 150) .snd_snd)
  have hl (j : ℕ) : Raw (fun p : α × Cslib.Logic.LegacyPL.CNFClause × ℕ =>
      p.2.1.getD j (0, false)) :=
    .comp (.pair .snd_fst (.const j)) (SerializabilityOfDatabaseHistories.rawGetD _)
  have hs (i j : ℕ) := raw_send (hb.natAdd (.const i)) (.comp .fst hv) (hl j) bit
  exact ((hs 114 0).append (hs 126 1)).append (hs 138 2)


private abbrev Input := List ℕ × Cslib.Logic.LegacyPL.CNF

private def emit (p : Input) := program (columns p.1) (rows p.1.length p.2)

private abbrev RowInput := Input × Cslib.Logic.LegacyPL.CNFClause × ℕ

private def makeRow (p : RowInput) := row (57 * p.1.1.length + 150 * p.2.2) p.2.1

private theorem time_rows (f : Row → List ℕ) (h : Raw (fun p : RowInput => f (makeRow p))) :
    Raw (fun p : Input => (rows p.1.length p.2).flatMap f) := by
  simp only [rows, List.flatMap_map]
  exact .listFlatMapIdx (f := fun p c => f (makeRow (p, c))) .snd h

private theorem time_columns (f : Input → Column → List ℕ)
    (h : Raw (fun p : Input × ℕ × ℕ => f p.1 ⟨p.2.1, 57 * p.2.2⟩)) :
    Raw (fun p : Input => (columns p.1).flatMap (f p)) := by
  simp only [columns, List.flatMap_map]
  exact .listFlatMapIdx (f := fun p c => f p ⟨c.1, 57 * c.2⟩) .fst h

private theorem emit_time : Raw emit := by
  have hr : Raw (fun p : RowInput => (makeRow p).base) :=
    .natAdd (.natMul (.const 57) (.comp (.comp .fst .fst) .length)) (.natMul (.const 150) .snd_snd)
  have hc : Raw (fun p : Input × ℕ × ℕ => 57 * p.2.2) := .natMul (.const 57) .snd_snd
  have h₁ : Raw (fun p : Input => Columns.starts (columns p.1)) := by
    have ht := time_columns (fun _ c => [c.base + 8]) (hc.natAdd (.const 8)).singleton
    exact ht.congr fun p => List.flatMap_pure_eq_map _ _
  have h₂ := time_rows (fun r => r.triple.device.start) (hr.natAdd (.const 8)).singleton
  have h₃ := time_columns (fun _ c => delay c.base) (raw_delay hc)
  have h₄ := time_rows (fun r => r.triple.device.stop)
    ((raw_delay hr).append (raw_delay (hr.natAdd (.const 57))))
  have hk (b : Bool) : Raw (fun p : Input × ℕ × ℕ =>
      Rows.keys (rows p.1.1.length p.1.2) ((Column.mk p.2.1 0).request b)) :=
    raw_keys (.comp (.comp .fst .fst) .length) .snd_fst (.comp .fst .snd) b
  have h₅ := time_columns (fun p c => (c.gate (rows p.1.length p.2)).fresh)
    (raw_fresh (g := fun p : Input × ℕ × ℕ =>
      (Column.mk p.2.1 (57 * p.2.2)).gate (rows p.1.1.length p.1.2)) hc (hk false) (hk true))
  have h₆ := time_rows (fun r => r.ready (fun _ => false)) (raw_ready (g := makeRow) hr)
  exact ((((h₁.append h₂).append h₃).append h₄).append h₅).append h₆

/-- The initial word is raw polynomial-time as a function of the clauses. -/
theorem word_time : Raw word := (names_time.pair .id).comp emit_time


private def mark (q : ℕ × ℕ) : List ℕ := if near q.1 q.2 then [] else [0]

private theorem gaps_marks (p : List ℕ) :
    ((p.zip p.tail).flatMap mark).length = gaps p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p =>
      change (mark (a, b) ++ ((b :: p).zip p).flatMap mark).length =
        bad a b + gaps (b :: p)
      rw [List.length_append]
      have hm : (mark (a, b)).length = bad a b := by
        rw [bad_eq]
        unfold mark
        split <;> rfl
      rw [hm, ← ih]
      rfl

private theorem gaps_time : Raw gaps := by
  have ht : Raw (fun p : List ℕ => p.tail) := by
    refine ⟨_, Cslib.Complexity.PolynomialEncoding.FrameLoop.polyAfterFrame, fun x => ?_⟩
    cases x with
    | nil => rfl
    | cons a x =>
      rw [Cslib.Complexity.PolynomialEncoding.PolyRaw.encode_cons]
      exact Cslib.Complexity.PolynomialEncoding.FrameLoop.afterFrame_delimit _ _
  have hm : Raw mark :=
    .ite (.boolOp (· || ·) (SerializabilityOfDatabaseHistories.rawEq (.comp .fst .succ) .snd)
      (SerializabilityOfDatabaseHistories.rawEq (.comp .snd .succ) .fst)) .nil (.const [0])
  have h : Raw (fun p : List ℕ => ((p.zip p.tail).flatMap mark).length) :=
    .comp (.listFlatMap (f := fun _ => mark) (.comp (.pair .id ht) .zip) (.comp .snd hm))
      .length
  exact h.congr gaps_marks

/-- Building the instance, including the syntactic check, sentinel and breakpoint
budget, is raw polynomial-time. -/
theorem build_time : Raw build := by
  have h : Raw (fun i : MonotoneThreeSat.MonotoneThreeSatInstance => word i.2) :=
    .comp .snd word_time
  have hb : Raw budget := by
    unfold budget
    exact
      .comp (.append .id (.singleton (.comp .length .succ))) gaps_time
  let d (i) : Decidable (MonotoneThreeSat.WellFormed i) := by
    unfold MonotoneThreeSat.WellFormed
    infer_instance
  apply (Cslib.Complexity.PolynomialEncoding.PolyRaw.ite valid_time
    (h.pair (h.comp hb)) (.const ([2, 1], 0))).congr
  intro i
  simp [build]

end Translate

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
