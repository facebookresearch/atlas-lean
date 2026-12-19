/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import CSLibExt.Computability.Machines.GameOfLife.RLE

/-! # Exact composition of finite RLE token decoding certificates -/
@[expose] public section
namespace Cslib.Computability.GameOfLife.RLEChunks
open RLE

/-- A checked token prefix retains the cursor and every live run, without a terminator. -/
inductive Prefix (width height : ℕ) : List Token → ℕ → ℕ →
    ℕ → ℕ → List (Run width height) → Prop where
  | nil (x y : ℕ) : Prefix width height [] x y x y []
  | dead {n : ℕ} {ts : List Token} {x y outX outY : ℕ} {runs : List (Run width height)}
      (bounds : 0 < n ∧ x + n ≤ width ∧ y < height)
      (rest : Prefix width height ts (x + n) y outX outY runs) :
      Prefix width height (.dead n :: ts) x y outX outY runs
  | live {n : ℕ} {ts : List Token} {x y outX outY : ℕ} {runs : List (Run width height)}
      (bounds : 0 < n ∧ x + n ≤ width ∧ y < height)
      (rest : Prefix width height ts (x + n) y outX outY runs) :
      Prefix width height (.live n :: ts) x y outX outY
        (⟨⟨x, by omega⟩, ⟨y, bounds.2.2⟩, n, bounds.1, bounds.2.1⟩ :: runs)
  | rows {n : ℕ} {ts : List Token} {x y outX outY : ℕ} {runs : List (Run width height)}
      (bounds : 0 < n ∧ y + n ≤ height)
      (rest : Prefix width height ts 0 (y + n) outX outY runs) :
      Prefix width height (.rows n :: ts) x y outX outY runs

/-- Every certified prefix composes with the original decoder at the exact ending cursor. -/
theorem Prefix.decodeAt_append {width height : ℕ} {tokens : List Token}
    {x y outX outY : ℕ} {runs : List (Run width height)}
    (h : Prefix width height tokens x y outX outY runs) (suffix : List Token) :
    decodeAt width height (tokens ++ suffix) x y =
      (decodeAt width height suffix outX outY).map (runs ++ ·) := by
  induction h with
  | nil => simp
  | dead bounds rest ih => simpa only [List.cons_append, decodeAt, ite_eq_left bounds] using ih
  | live bounds rest ih =>
    simp only [List.cons_append, decodeAt, dite_eq_left bounds, ih, Option.map_map]
    rfl
  | rows bounds rest ih => simpa only [List.cons_append, decodeAt, ite_eq_left bounds] using ih

/-- Two prefix certificates retain precisely the concatenated token and live-run lists. -/
theorem Prefix.append {width height : ℕ} {left right : List Token}
    {x y midX midY outX outY : ℕ} {leftRuns rightRuns : List (Run width height)}
    (hl : Prefix width height left x y midX midY leftRuns)
    (hr : Prefix width height right midX midY outX outY rightRuns) :
    Prefix width height (left ++ right) x y outX outY (leftRuns ++ rightRuns) := by
  induction hl with
  | nil => simpa using hr
  | dead bounds rest ih => exact .dead bounds (ih hr)
  | live bounds rest ih => exact .live bounds (ih hr)
  | rows bounds rest ih => exact .rows bounds (ih hr)

/-- The complete original decoder accepts exactly the retained runs of a terminated prefix. -/
theorem Prefix.decodeAt_stop {width height : ℕ} {tokens : List Token}
    {x y outX outY : ℕ} {runs : List (Run width height)}
    (h : Prefix width height tokens x y outX outY runs) :
    decodeAt width height (tokens ++ [.stop]) x y = some runs := by
  rw [h.decodeAt_append]
  simp [decodeAt]

/-- Token chunking preserves the same whole-plane live-cell set as the original decoder. -/
theorem Prefix.state_of_decode {width height : ℕ} {tokens : List Token}
    {outX outY : ℕ} {runs : List (Run width height)}
    (h : Prefix width height tokens 0 0 outX outY runs) (origin : (Fin 2 → ℤ)) :
    (decodeAt width height (tokens ++ [.stop]) 0 0).map (state origin) =
      some (state origin runs) := by
  rw [h.decodeAt_stop]
  rfl

end Cslib.Computability.GameOfLife.RLEChunks
