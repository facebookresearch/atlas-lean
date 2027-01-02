/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Option
import CSLibExt.Computability.Machines.Turing.MultiTape.Basic
import Mathlib.Data.List.GetD

/-!
# Multi-tape machines as cellular automata

The rows `row M x H U` of a cellular automaton on `U` cyclic columns follow the run of the
deterministic multi-tape machine `M` on the word `x`. The next tile of a column is a function
(`next`) of the tiles of this column, of its two neighbours and of column `H`, which holds the cells
under the heads. If `0 < t < H` and `2 * H ≤ U`, then every tile of row `t` holds the last symbol of
the output of `M` after `t` steps (`out_row`).
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete.Internal

open Turing

variable {k : ℕ} {S : Type}

/-! ### Tiles -/

/-- The cells of all tapes at the same distance from the heads, with the state and the last symbol
of the output, which do not depend on this distance. -/
@[ext] structure Tile (k : ℕ) (S : Type) where
  /-- The state. -/
  st : Option S
  /-- The last symbol of the output. -/
  out : Option Bool
  /-- The symbol of the input, and whether the cell is the left or the right end of the input. -/
  inp : Option Bool × Bool × Bool
  /-- The symbols of the work tapes. -/
  wk : Fin k → Option Bool
  /-- Whether the heads are here. -/
  hd : Bool

/-- There are finitely many tiles if the machine has finitely many states. -/
instance instFiniteTile [Finite S] : Finite (Tile k S) :=
  Finite.of_injective (fun r : Tile k S => (r.st, r.out, r.inp, r.wk, r.hd))
    fun ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h => by simpa using h

variable (M : MultiTapeTM k Bool S)

/-- The action of the machine when its heads are at the tile `r`: a halted machine changes
nothing. -/
private noncomputable def act (r : Tile k S) : Action k Bool S :=
  r.st.elim ⟨0, fun _ => (none, 0), none, none⟩ fun q => M.tr q r.inp.1 r.wk

/-- The move of the input head from the cell `c`: it does not leave the ends of the input. -/
private def clamp (c : Option Bool × Bool × Bool) : SignType → SignType
  | .neg => if c.2.1 then 0 else .neg
  | .zero => 0
  | .pos => if c.2.2 then 0 else .pos

/-- The neighbour in the direction `d`. -/
private def pick {α : Type*} (d : SignType) (l c r : α) : α :=
  if d = -1 then l else if d = 1 then r else c

/-- The tile after the action `a`, from the tile `g` at the heads, the tile `c` and its neighbours
`l` and `r`. -/
private def update (a : Action k Bool S) (g l c r : Tile k S) : Tile k S where
  st := a.state
  out := a.output.or g.out
  inp := (pick (clamp g.inp a.inputTape) l c r).inp
  wk i := if (pick (a.workTapes i).2 l c r).hd then
      (a.workTapes i).1.getD ((pick (a.workTapes i).2 l c r).wk i)
    else (pick (a.workTapes i).2 l c r).wk i
  hd := c.hd

/-- The next tile, from the tile `g` at the heads, the tile `c` and its neighbours `l` and `r`. -/
noncomputable def next (g l c r : Tile k S) : Tile k S := update (act M g) g l c r

private theorem out_next (g l c r l' c' r' : Tile k S) :
    (next M g l c r).out = (next M g l' c' r').out := by
  simp only [next, update]

/-! ### Configurations -/

variable {x : List Bool}

/-- The cell of the input tape at the position `p` of the input head. -/
private def inCell (x : List Bool) (p : ℤ) : Option Bool × Bool × Bool :=
  (if 0 < p then x[(p - 1).toNat]? else none, decide (p = 0), decide (p = x.length + 1))

/-- The cells of the configuration `c` at the distance `z` from the heads. -/
private def view (c : Cfg k Bool S x) (z : ℤ) : Tile k S where
  st := c.state
  out := c.output.getLast?
  inp := inCell x (c.inputPos.val + z)
  wk i := c.workTapes i (c.workTapePos i + z)
  hd := decide (z = 0)

private theorem inCell_inputPos (c : Cfg k Bool S x) :
    (inCell x c.inputPos.val).1 = c.inputSymbol := by
  have := c.inputPos.isLt
  by_cases h : c.inputPos.val = 0 ∨ c.inputPos.val = x.length + 1
  · rw [inputSymbol_eq_none_of_boundary h]
    rcases h with h | h <;> simp [inCell, h]
  · rw [inputSymbolInner (c.inputPos.val - 1) (by omega) (by omega), inCell,
      ite_eq_left (by omega), show ((c.inputPos.val : ℤ) - 1).toNat = c.inputPos.val - 1 by omega,
      List.getElem?_eq_getElem (by omega)]

private theorem step_eq (c : Cfg k Bool S x) : M.step c = (act M (view c 0)).apply c := by
  have hi : (view c 0).inp.1 = c.inputSymbol := by
    rw [← inCell_inputPos]
    simp [view]
  have hw : (view c 0).wk = c.workTapeSymbols := by
    funext i
    simp [view, Cfg.workTapeSymbols]
  cases h : c.state with
  | none =>
    rw [MultiTapeTM.step_of_halt h, act, show (view c 0).st = none from h]
    exact Cfg.ext h (moveInputPos_zero _).symm rfl (funext fun i => by simp [Action.apply])
      (List.append_nil _).symm
  | some q => rw [MultiTapeTM.step_of_state h, act, show (view c 0).st = some q from h,
      Option.elim_some, hi, hw]

private theorem inputPos_apply (c : Cfg k Bool S x) (a : Action k Bool S) :
    ((a.apply c).inputPos.val : ℤ) =
      c.inputPos.val + (clamp (inCell x c.inputPos.val) a.inputTape).cast := by
  have hp := c.inputPos.isLt
  rw [Action.apply_inputPos, val_moveInputPos_eq]
  generalize c.inputPos.val = p at hp ⊢
  rcases a.inputTape with _ | _ | _ <;> simp only [clamp, inCell, decide_eq_true_eq] <;>
    try split_ifs with h
  all_goals simp only [SignType.cast]; omega

private theorem view_step (c : Cfg k Bool S x) (z : ℤ) :
    view (M.step c) z = next M (view c 0) (view c (z - 1)) (view c z) (view c (z + 1)) := by
  rw [step_eq, next]
  generalize act M (view c 0) = a
  have hp (e : SignType) : pick e (view c (z - 1)) (view c z) (view c (z + 1)) =
      view c (z + e.cast) := by
    rcases e with _ | _ | _ <;> simp [pick, SignType.cast, sub_eq_add_neg]
  refine Tile.ext rfl ?_ ?_ (funext fun i => ?_) rfl
  · simp only [view, update, Action.apply_output]
    cases a.output <;> simp
  · simp only [update, hp]
    simp only [view, inputPos_apply, add_zero]
    congr 1
    omega
  · simp only [update, hp]
    simp only [view, decide_eq_true_eq, Action.apply]
    rw [add_assoc, add_comm _ z]
    cases (a.workTapes i).1 with
    | none => simp
    | some s =>
      split_ifs with h
      · simp [h]
      · exact Function.update_of_ne (by omega) _ _

/-! ### Rows -/

/-- A tile of the first row. The cell of the input tape holds `b` if it is `inside` the input. The
other arguments say whether it is the left or the right end and whether the heads are `here`. -/
def startTile (inside b left right here : Bool) : Tile k S where
  st := some M.q₀
  out := none
  inp := (if inside then some b else none, left, right)
  wk _ := none
  hd := here

/-- The left neighbour of column `u` among `U` cyclic columns. -/
@[expose] def left (U u : ℕ) : ℕ := if u = 0 then U - 1 else u - 1

/-- The right neighbour of column `u` among `U` cyclic columns. -/
@[expose] def right (U u : ℕ) : ℕ := if u + 1 = U then 0 else u + 1

/-- The rows of the automaton that follows `M` on the word `x`, on the columns `0, …, U - 1` with
the heads in column `H`. -/
@[expose] noncomputable def row (x : List Bool) (H U : ℕ) : ℕ → ℕ → Tile k S
  | 0, u => startTile M (decide (H ≤ u ∧ u < H + x.length)) (x.getD (u - H) false)
      (decide (u + 1 = H)) (decide (u = H + x.length)) (decide (u = H))
  | t + 1, u => next M (row x H U t H) (row x H U t (left U u)) (row x H U t u)
      (row x H U t (right U u))

private theorem startTile_eq (H u : ℕ) :
    startTile M (decide (H ≤ u ∧ u < H + x.length)) (x.getD (u - H) false)
      (decide (u + 1 = H)) (decide (u = H + x.length)) (decide (u = H)) =
        view (M.initCfg x) (u - H) := by
  have h₁ : (((1 : Fin (x.length + 2)).val : ℕ) : ℤ) = 1 := by simp
  refine Tile.ext rfl rfl ?_ rfl ?_
  · simp only [startTile, view, inCell, MultiTapeNTM.initCfg, Cfg.init, h₁]
    refine Prod.ext ?_ (Prod.ext (decide_eq_decide.mpr (by omega))
      (decide_eq_decide.mpr (by omega)))
    simp only [decide_eq_true_eq]
    by_cases h : H ≤ u
    · rw [ite_eq_left (c := 0 < _) (by omega),
        show (1 + ((u : ℤ) - H) - 1).toNat = u - H by omega]
      by_cases h' : u < H + x.length
      · rw [ite_eq_left ⟨h, h'⟩, List.getD_eq_getElem _ _ (by omega),
          List.getElem?_eq_getElem (by omega)]
      · rw [ite_eq_right (by omega), List.getElem?_eq_none (by omega)]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · exact decide_eq_decide.mpr (by omega)

private theorem row_eq_view {H U : ℕ} (hU : H + H ≤ U) : ∀ t u : ℕ, t < u → u + t < H + H →
    row M x H U t u = view (M.runFrom (M.initCfg x) t) (u - H)
  | 0, u, _, _ => startTile_eq M H u
  | t + 1, u, h₁, h₂ => by
    have hl : ((left U u : ℕ) : ℤ) = u - 1 := by
      unfold left
      split_ifs <;> omega
    have hr : ((right U u : ℕ) : ℤ) = u + 1 := by
      unfold right
      split_ifs <;> omega
    rw [row, row_eq_view hU t H (by omega) (by omega), row_eq_view hU t u (by omega) (by omega),
      row_eq_view hU t (left U u) (by omega) (by omega),
      row_eq_view hU t (right U u) (by omega) (by omega), MultiTapeTM.runFrom_succ, view_step,
      hl, hr, sub_self, show (u : ℤ) - 1 - H = u - H - 1 by omega,
      show (u : ℤ) + 1 - H = u - H + 1 by omega]

/-- If `0 < t < H` and `2 * H ≤ U`, then every tile of row `t` holds the last symbol of the output
of `M` after `t` steps on the word `x`. -/
theorem out_row {H U t : ℕ} (hU : H + H ≤ U) (h₀ : 0 < t) (ht : t < H) (u : ℕ) :
    (row M x H U t u).out = (M.runFrom (M.initCfg x) t).output.getLast? := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h₀
  have h := row_eq_view M (x := x) hU (0 + t + 1) H ht (by omega)
  have h' := congrArg Tile.out h
  rw [row] at h' ⊢
  exact (out_next ..).trans h'

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete.Internal
