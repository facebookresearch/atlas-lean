/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Machines.Turing.MultiTape.Nondeterministic
public import CSLibExt.Complexity.KeyTheorems.SuccinctThreeSAT.Internal.Tiles
import Mathlib.Data.Set.Finite.List

/-!
# Computations of nondeterministic multi-tape machines as tilings

`exists_localSat_iff_accepts`: for a nondeterministic multi-tape machine with finitely many states
there is a local clause system that is satisfiable for the word `x` exactly when the machine has
an accepting computation on `x`.

Row `t` of the tiling is the configuration after `t` steps, and the columns are the tape cells
modulo the number of columns (`col`). A tile (`Tile`) holds one cell of every tape and tells which
heads stand there; it also holds the data that is common to the row: the state, the beginning of
the output, the scanned symbols and the action taken.
-/

public section

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.Internal

open Turing

variable {k : ℕ} {S : Type}

/-! ### Actions -/

/-- The action of a halted machine: it changes nothing. -/
private def idle : Action k Bool S := ⟨0, fun _ => (none, 0), none, none⟩

/-- The actions allowed in a state on given scanned symbols. -/
private def Allowed (M : MultiTapeNTM k Bool S) : Option S → Option Bool → (Fin k → Option Bool) →
    Action k Bool S → Prop
  | none, _, _, a => a = idle
  | some q, s, w, a => M.Tr q s w a

private theorem step_iff {M : MultiTapeNTM k Bool S} {x : List Bool} {c c' : Cfg k Bool S x} :
    M.Step c c' ↔ ∃ a, Allowed M c.state c.inputSymbol c.workTapeSymbols a ∧ c' = a.apply c := by
  cases h : c.state with
  | none =>
    rw [MultiTapeNTM.step_of_halt h]
    have hi : idle.apply c = c := by
      refine Cfg.ext h.symm (moveInputPos_zero _) rfl (funext fun i => ?_) (List.append_nil _)
      simp [Action.apply, idle]
    exact ⟨fun hc => ⟨idle, rfl, hc.trans hi.symm⟩, fun ⟨a, ha, hc⟩ => hc.trans (ha ▸ hi)⟩
  | some q => simp only [MultiTapeNTM.Step, h, Allowed]

/-! ### Cells of the input -/

/-- A cell of the input tape: its left end (`inl false`), its right end (`inl true`), or a cell with
an optional symbol. -/
private abbrev InCell := Bool ⊕ Option Bool

/-- The symbol in a cell of the input tape. -/
private def symOf : InCell → Option Bool := Sum.elim (fun _ => none) id

/-- The move of the input head that scans the given cell: it does not leave the ends. -/
private def clamp : InCell → SignType → SignType
  | .inl false, .neg => 0
  | .inl true, .pos => 0
  | _, d => d

/-! ### Tiles -/

/-- A tile. The first five components are the same in the whole row. -/
@[ext] private structure Tile (k : ℕ) (S : Type) where
  /-- The state. -/
  st : Option S
  /-- The first two symbols of the output. -/
  out : {l : List Bool // l.length ≤ 2}
  /-- The action taken. -/
  act : Action k Bool S
  /-- The scanned cell of the input tape. -/
  rin : InCell
  /-- The scanned symbols of the work tapes. -/
  rwk : Fin k → Option Bool
  /-- The cell of the input tape in this column. -/
  cin : InCell
  /-- Whether the input head is in this column. -/
  hin : Bool
  /-- The symbols of the work tapes in this column. -/
  cwk : Fin k → Option Bool
  /-- Which work heads are in this column. -/
  hwk : Fin k → Bool

private instance instFiniteTile [Finite S] : Finite (Tile k S) := by
  have h₁ : Finite {l : List Bool // l.length ≤ 2} := (List.finite_length_le Bool 2).to_subtype
  have h₂ : Finite (Action k Bool S) :=
    Finite.of_injective (fun a : Action k Bool S => (a.inputTape, a.workTapes, a.output, a.state))
      fun ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h => by simpa using h
  exact Finite.of_injective
    (fun r : Tile k S => (r.st, r.out, r.act, r.rin, r.rwk, r.cin, r.hin, r.cwk, r.hwk))
    fun ⟨_, _, _, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _, _, _⟩ h => by simpa using h

namespace Tile

/-- The tiles agree on the data of the row. -/
private def SameRow (r r' : Tile k S) : Prop :=
  r'.st = r.st ∧ r'.out = r.out ∧ r'.act = r.act ∧ r'.rin = r.rin ∧ r'.rwk = r.rwk

/-- A head in this column scans the symbol that the row records. -/
private def Scans (r : Tile k S) : Prop :=
  (r.hin = true → r.rin = r.cin) ∧ ∀ i, r.hwk i = true → r.rwk i = r.cwk i

/-- The effect of the action on a column, except for the heads that move. -/
private def Down (r r' : Tile k S) : Prop :=
  r'.st = r.act.state ∧ r'.out.1 = (r.out.1 ++ r.act.output.toList).take 2 ∧ r'.cin = r.cin ∧
    (∀ i, r'.cwk i = if r.hwk i then (r.act.workTapes i).1.getD (r.cwk i) else r.cwk i) ∧
    (clamp r.rin r.act.inputTape = 0 → r'.hin = r.hin) ∧
    ∀ i, (r.act.workTapes i).2 = 0 → r'.hwk i = r.hwk i

/-- The heads that move in direction `d`, from a column to its neighbour in that direction. -/
private def Move (d : SignType) (r r' : Tile k S) : Prop :=
  (clamp r.rin r.act.inputTape = d → r'.hin = r.hin) ∧
    ∀ i, (r.act.workTapes i).2 = d → r'.hwk i = r.hwk i

/-- The cell of the input tape in a column with the given tests. -/
private def inputCell (φ : Fin 7 → Bool) : InCell :=
  if φ 5 then .inr (some (φ 6)) else if φ 4 then .inl true else if φ 3 then .inl false
    else .inr none

/-- The tiles of the first row. -/
private def First (M : MultiTapeNTM k Bool S) (φ : Fin 7 → Bool) (r : Tile k S) : Prop :=
  r.st = some M.q₀ ∧ r.out.1 = [] ∧ r.cin = inputCell φ ∧ r.hin = φ 2 ∧
    (r.cwk = fun _ => none) ∧ r.hwk = fun _ => φ 2

/-- The constraints of the tiling. -/
private def Constraint (M : MultiTapeNTM k Bool S) (φ : Fin 7 → Bool) : ℕ → Tile k S → Tile k S →
    Prop
  | 0, r, r' => SameRow r r' ∧ Scans r ∧ Allowed M r.st (symOf r.rin) r.rwk r.act ∧
      (φ 0 = true → First M φ r) ∧ (φ 1 = true → r.st = none ∧ r.out.1 = [true])
  | 1, r, r' => φ 1 = false → Down r r'
  | 2, r, r' => φ 1 = false → Move 1 r r'
  | _, r, r' => φ 1 = false → Move (-1) r r'

end Tile

/-! ### Columns -/

section Columns

variable (N : ℕ)

/-- The column of a cell. -/
private def col (z : ℤ) : ℕ := (z % (N : ℤ)).toNat

/-- The cell nearest to the origin in a column. -/
private def rep (u : ℕ) : ℤ := if 2 * u < N then u else u - N

variable {N}

private theorem col_lt (hN : 0 < N) (z : ℤ) : col N z < N := by
  have h₁ := Int.emod_nonneg z (b := N) (by omega)
  have h₂ := Int.emod_lt_of_pos z (b := N) (by omega)
  unfold col
  omega

private theorem col_add_one (hN : 0 < N) (z : ℤ) : col N (z + 1) = (col N z + 1) % N := by
  have h₁ := Int.emod_nonneg z (b := N) (by omega)
  have h₂ := Int.emod_nonneg (z + 1) (b := N) (by omega)
  unfold col
  zify
  rw [Int.toNat_of_nonneg h₁, Int.toNat_of_nonneg h₂, Int.emod_add_emod]

private theorem succ_mod_inj {u v : ℕ} (hu : u < N) (hv : v < N) :
    (u + 1) % N = (v + 1) % N ↔ u = v := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  by_cases h₁ : u + 1 = N
  · by_cases h₂ : v + 1 = N
    · omega
    · rw [h₁, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h
      omega
  · by_cases h₂ : v + 1 = N
    · rw [h₂, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at h
      omega
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega

private theorem exists_succ_mod {u : ℕ} (hu : u < N) : ∃ v < N, (v + 1) % N = u := by
  cases u with
  | zero => exact ⟨N - 1, by omega, by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]⟩
  | succ u => exact ⟨u, by omega, Nat.mod_eq_of_lt hu⟩

private theorem rep_eq_iff {u : ℕ} (hu : u < N) {z : ℤ} (h₁ : -(N : ℤ) ≤ 2 * z) (h₂ : 2 * z < N) :
    rep N u = z ↔ col N z = u := by
  unfold rep col
  by_cases hz : 0 ≤ z
  · rw [Int.emod_eq_of_lt hz (by omega)]
    split <;> omega
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> omega

private theorem col_natCast {u : ℕ} (hu : u < N) : col N (u : ℤ) = u := by
  unfold col
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

private theorem col_neg_one (hN : 0 < N) : col N (-1) = N - 1 := by
  have h := col_add_one hN (-1)
  rw [show (-1 : ℤ) + 1 = ((0 : ℕ) : ℤ) by norm_num, col_natCast hN] at h
  by_contra hne
  rw [Nat.mod_eq_of_lt (by have := col_lt hN (-1); omega)] at h
  omega

end Columns

/-! ### The row of a configuration -/

section View

variable {x : List Bool} {N : ℕ}

/-- The input tape: symbol `i` of the input is in column `i`, the right end in the next column and
the left end in the last column. -/
private def inputAt (x : List Bool) (N u : ℕ) : InCell :=
  if u < x.length then .inr (some (x.getD u false)) else if u = x.length then .inl true
    else if u + 1 = N then .inl false else .inr none

/-- The tile in column `u` of the row of a configuration `c` whose next action is `a`. -/
private def view (N : ℕ) (c : Cfg k Bool S x) (a : Action k Bool S) (u : ℕ) : Tile k S where
  st := c.state
  out := ⟨c.output.take 2, by simp⟩
  act := a
  rin := inputAt x N (col N (c.inputPos.val - 1))
  rwk := c.workTapeSymbols
  cin := inputAt x N u
  hin := decide (col N (c.inputPos.val - 1) = u)
  cwk i := c.workTapes i (rep N u)
  hwk i := decide (col N (c.workTapePos i) = u)

/-- The work heads are close enough to the origin for `N` columns. -/
private def Close (N : ℕ) (c : Cfg k Bool S x) : Prop :=
  ∀ i, -(N : ℤ) ≤ 2 * c.workTapePos i ∧ 2 * c.workTapePos i < N

-- The scanned input cell, by the position of the head.
private theorem inputAt_col (hN : x.length + 2 ≤ N) (p : Fin (x.length + 2)) :
    (p.val = 0 ∧ inputAt x N (col N (p.val - 1)) = .inl false) ∨
      (p.val = x.length + 1 ∧ inputAt x N (col N (p.val - 1)) = .inl true) ∨
        ∃ (j : ℕ) (h : j < x.length), p.val = 1 + j ∧
          inputAt x N (col N (p.val - 1)) = .inr (some x[j]) := by
  have hp := p.isLt
  by_cases h₀ : p.val = 0
  · left
    refine ⟨h₀, ?_⟩
    rw [h₀, show ((0 : ℕ) : ℤ) - 1 = -1 by norm_num, col_neg_one (by omega), inputAt,
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  · right
    have hc : col N ((p.val : ℤ) - 1) = p.val - 1 := by
      rw [show (p.val : ℤ) - 1 = ((p.val - 1 : ℕ) : ℤ) by omega, col_natCast (by omega)]
    rw [hc]
    by_cases h₁ : p.val = x.length + 1
    · left
      refine ⟨h₁, ?_⟩
      rw [inputAt, ite_eq_right (by omega), ite_eq_left (by omega)]
    · right
      refine ⟨p.val - 1, by omega, by omega, ?_⟩
      rw [inputAt, ite_eq_left (by omega), List.getD_eq_getElem _ _ (by omega)]

private theorem symOf_view (hN : x.length + 2 ≤ N) (c : Cfg k Bool S x) :
    symOf (inputAt x N (col N (c.inputPos.val - 1))) = c.inputSymbol := by
  rcases inputAt_col hN c.inputPos with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨j, hj, h, h'⟩ <;> rw [h']
  · exact (inputSymbol_eq_none_of_boundary (.inl h)).symm
  · exact (inputSymbol_eq_none_of_boundary (.inr h)).symm
  · exact (inputSymbolInner j h hj).symm

private theorem val_move (hN : x.length + 2 ≤ N) (p : Fin (x.length + 2)) (d : SignType) :
    ((moveInputPos p d).val : ℤ) =
      p.val + (clamp (inputAt x N (col N (p.val - 1))) d).cast := by
  have hp := p.isLt
  rw [val_moveInputPos_eq]
  rcases inputAt_col hN p with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨j, hj, h, h'⟩ <;> rw [h', h] <;>
    cases d <;> simp only [clamp, SignType.cast] <;> omega

private theorem take_two_append (l m : List Bool) : (l ++ m).take 2 = (l.take 2 ++ m).take 2 := by
  rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp

/-! ### One step -/

variable (hN : x.length + 2 ≤ N) {c : Cfg k Bool S x} (a b : Action k Bool S)

include hN

omit hN in
private theorem workTapePos_apply {i : Fin k} {d : SignType} (h : (a.workTapes i).2 = d) :
    (a.apply c).workTapePos i = c.workTapePos i + d.cast := by
  rw [← h]
  rfl

private theorem inputPos_apply {d : SignType}
    (h : clamp (inputAt x N (col N (c.inputPos.val - 1))) a.inputTape = d) :
    (((a.apply c).inputPos.val : ℕ) : ℤ) = c.inputPos.val + d.cast := by
  rw [← h]
  exact val_move hN c.inputPos a.inputTape

private theorem view_down (hc : Close N c) {u : ℕ} (hu : u < N) :
    (view N c a u).Down (view N (a.apply c) b u) := by
  refine ⟨rfl, take_two_append _ _, rfl, fun i => ?_, fun h => ?_, fun i h => ?_⟩
  · have hr := rep_eq_iff hu (hc i).1 (hc i).2
    have hb : (view N c a u).hwk i = decide (col N (c.workTapePos i) = u) := rfl
    have ht : (a.apply c).workTapes i = (a.workTapes i).1.elim (c.workTapes i)
        (Function.update (c.workTapes i) (c.workTapePos i)) := by
      simp only [Action.apply]
      cases (a.workTapes i).1 <;> rfl
    change (a.apply c).workTapes i (rep N u) = if (view N c a u).hwk i then
      (a.workTapes i).1.getD (c.workTapes i (rep N u)) else c.workTapes i (rep N u)
    rw [ht]
    by_cases h : col N (c.workTapePos i) = u
    · rw [hb, decide_eq_true h, ite_eq_left rfl]
      cases (a.workTapes i).1 with
      | none => rfl
      | some s => simp [hr.mpr h]
    · rw [hb, decide_eq_false h, ite_eq_right Bool.false_ne_true]
      cases (a.workTapes i).1 with
      | none => rfl
      | some s => exact Function.update_of_ne (fun h' => h (hr.mp h')) _ _
  · exact decide_eq_decide.mpr (by rw [inputPos_apply hN a h]; simp [SignType.cast])
  · exact decide_eq_decide.mpr (by rw [workTapePos_apply a h]; simp [SignType.cast])

private theorem view_right {u : ℕ} (hu : u < N) :
    (view N c a u).Move 1 (view N (a.apply c) b ((u + 1) % N)) := by
  refine ⟨fun h => decide_eq_decide.mpr ?_, fun i h => decide_eq_decide.mpr ?_⟩
  · rw [inputPos_apply hN a h, show (c.inputPos.val : ℤ) + (1 : SignType).cast - 1 =
      c.inputPos.val - 1 + 1 by simp [SignType.cast], col_add_one (by omega),
      succ_mod_inj (col_lt (by omega) _) hu]
  · rw [workTapePos_apply a h, show c.workTapePos i + (1 : SignType).cast =
      c.workTapePos i + 1 by simp [SignType.cast], col_add_one (by omega),
      succ_mod_inj (col_lt (by omega) _) hu]

private theorem view_left {u : ℕ} (hu : u < N) :
    (view N c a ((u + 1) % N)).Move (-1) (view N (a.apply c) b u) := by
  refine ⟨fun h => decide_eq_decide.mpr ?_, fun i h => decide_eq_decide.mpr ?_⟩
  · rw [show (c.inputPos.val : ℤ) - 1 = (((a.apply c).inputPos.val : ℕ) : ℤ) - 1 + 1 by
        rw [inputPos_apply hN a h]; simp [SignType.cast]; ring, col_add_one (by omega),
      succ_mod_inj (col_lt (by omega) _) hu]
  · rw [show c.workTapePos i = (a.apply c).workTapePos i + 1 by
        rw [workTapePos_apply a h]; simp [SignType.cast], col_add_one (by omega),
      succ_mod_inj (col_lt (by omega) _) hu]

omit hN in
private theorem scans_view (hc : Close N c) {u : ℕ} (hu : u < N) : (view N c a u).Scans := by
  refine ⟨fun h => ?_, fun i h => ?_⟩
  · have h : col N (c.inputPos.val - 1) = u := of_decide_eq_true h
    change inputAt x N (col N (c.inputPos.val - 1)) = inputAt x N u
    rw [h]
  · have h := (rep_eq_iff hu (hc i).1 (hc i).2).mpr (of_decide_eq_true h)
    change c.workTapes i (c.workTapePos i) = c.workTapes i (rep N u)
    rw [h]

-- A row of tiles whose columns agree with a configuration is the row of that configuration.
omit hN a b in
private theorem eq_view (hc : Close N c) {r : ℕ → Tile k S}
    (hrow : ∀ u < N, (r u).SameRow (r ((u + 1) % N))) (hscan : ∀ u < N, (r u).Scans)
    (hloc : ∀ u < N, (r u).st = c.state ∧ (r u).out.1 = c.output.take 2 ∧
      (r u).cin = inputAt x N u ∧ (r u).hin = decide (col N (c.inputPos.val - 1) = u) ∧
        (∀ i, (r u).cwk i = c.workTapes i (rep N u)) ∧
          ∀ i, (r u).hwk i = decide (col N (c.workTapePos i) = u)) :
    ∀ u < N, r u = view N c (r 0).act u := by
  have hglob : ∀ u < N, (r u).act = (r 0).act ∧ (r u).rin = (r 0).rin ∧ (r u).rwk = (r 0).rwk := by
    intro u
    induction u with
    | zero => exact fun _ => ⟨rfl, rfl, rfl⟩
    | succ u ih =>
      intro hu
      obtain ⟨h₁, h₂, h₃⟩ := ih (by omega)
      obtain ⟨-, -, g₁, g₂, g₃⟩ := hrow u (by omega)
      rw [Nat.mod_eq_of_lt hu] at g₁ g₂ g₃
      exact ⟨g₁.trans h₁, g₂.trans h₂, g₃.trans h₃⟩
  intro u hu
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hloc u hu
  obtain ⟨g₁, g₂, g₃⟩ := hglob u hu
  have hN' : 0 < N := by omega
  refine Tile.ext h₁ (Subtype.ext h₂) g₁ ?_ (funext fun i => ?_) h₃ h₄ (funext h₅) (funext h₆)
  · have hv := col_lt hN' (c.inputPos.val - 1)
    obtain ⟨-, -, e₃, e₄, -⟩ := hloc _ hv
    rw [g₂, ← (hglob _ hv).2.1, (hscan _ hv).1 (e₄.trans (decide_eq_true rfl)), e₃]
    rfl
  · have hv := col_lt hN' (c.workTapePos i)
    obtain ⟨-, -, -, -, e₅, e₆⟩ := hloc _ hv
    rw [g₃, ← (hglob _ hv).2.2, (hscan _ hv).2 i ((e₆ i).trans (decide_eq_true rfl)), e₅,
      (rep_eq_iff hv (hc i).1 (hc i).2).mpr rfl]
    rfl

-- The constraints between two rows determine the second row from the first.
omit b in
private theorem next_row (hc : Close N c) (hc' : Close N (a.apply c)) {r : ℕ → Tile k S}
    (hrow : ∀ u < N, (r u).SameRow (r ((u + 1) % N))) (hscan : ∀ u < N, (r u).Scans)
    (hdown : ∀ u < N, (view N c a u).Down (r u))
    (hright : ∀ u < N, (view N c a u).Move 1 (r ((u + 1) % N)))
    (hleft : ∀ u < N, (view N c a ((u + 1) % N)).Move (-1) (r u)) :
    ∀ u < N, r u = view N (a.apply c) (r 0).act u := by
  refine eq_view hc' hrow hscan fun u hu => ?_
  obtain ⟨v, hv, hvu⟩ := exists_succ_mod hu
  have d₁ := hdown u hu
  have d₂ := view_down hN a a hc hu
  have r₁ := hright v hv
  have r₂ := view_right hN (c := c) a a hv
  rw [hvu] at r₁ r₂
  have l₁ := hleft u hu
  have l₂ := view_left hN (c := c) a a hu
  refine ⟨d₁.1, d₁.2.1.trans d₂.2.1.symm, d₁.2.2.1, ?_, fun i => ?_, fun i => ?_⟩
  · change _ = (view N (a.apply c) a u).hin
    rcases h : clamp (inputAt x N (col N (c.inputPos.val - 1))) a.inputTape with _ | _ | _
    · exact (d₁.2.2.2.2.1 h).trans (d₂.2.2.2.2.1 h).symm
    · exact (l₁.1 h).trans (l₂.1 h).symm
    · exact (r₁.1 h).trans (r₂.1 h).symm
  · exact (d₁.2.2.2.1 i).trans (d₂.2.2.2.1 i).symm
  · change _ = (view N (a.apply c) a u).hwk i
    rcases h : (a.workTapes i).2 with _ | _ | _
    · exact (d₁.2.2.2.2.2 i h).trans (d₂.2.2.2.2.2 i h).symm
    · exact (l₁.2 i h).trans (l₂.2 i h).symm
    · exact (r₁.2 i h).trans (r₂.2 i h).symm

end View

/-! ### Tableaux -/

/-- The constraints of the tiling, without the cyclic offsets: each row is a row of one action with
its scanned symbols, the first and the last rows are as they should be, and consecutive rows obey
the constraints of a step. -/
private def IsTableau (M : MultiTapeNTM k Bool S) (x : List Bool) (T N : ℕ)
    (τ : ℕ → ℕ → Tile k S) : Prop :=
  (∀ t < T, ∀ u < N, (τ t u).SameRow (τ t ((u + 1) % N)) ∧ (τ t u).Scans ∧
    Allowed M (τ t u).st (symOf (τ t u).rin) (τ t u).rwk (τ t u).act ∧
    (t = 0 → (τ t u).st = some M.q₀ ∧ (τ t u).out.1 = [] ∧ (τ t u).cin = inputAt x N u ∧
      (τ t u).hin = decide (u = 0) ∧ ((τ t u).cwk = fun _ => none) ∧
        (τ t u).hwk = fun _ => decide (u = 0)) ∧
    (t + 1 = T → (τ t u).st = none ∧ (τ t u).out.1 = [true])) ∧
  ∀ t, t + 1 < T → ∀ u < N, (τ t u).Down (τ (t + 1) u) ∧
    (τ t u).Move 1 (τ (t + 1) ((u + 1) % N)) ∧ (τ t ((u + 1) % N)).Move (-1) (τ (t + 1) u)

private theorem constraints_iff (M : MultiTapeNTM k Bool S) (x : List Bool) (m n : ℕ)
    (τ : ℕ → ℕ → Tile k S) :
    (∀ t < 2 ^ m, ∀ u < 2 ^ n, ∀ o < 4,
      Tile.Constraint M (fun i => flag x m n t u i) o (shifted τ m n t u (pairs o).1)
        (shifted τ m n t u (pairs o).2)) ↔ IsTableau M x (2 ^ m) (2 ^ n) τ := by
  have hfirst (t u : ℕ) (r : Tile k S) : r.First M (fun i => flag x m n t u i) ↔
      r.st = some M.q₀ ∧ r.out.1 = [] ∧ r.cin = inputAt x (2 ^ n) u ∧ r.hin = decide (u = 0) ∧
        (r.cwk = fun _ => none) ∧ r.hwk = fun _ => decide (u = 0) := by
    have hin : Tile.inputCell (fun i => flag x m n t u i) = inputAt x (2 ^ n) u := by
      simp [Tile.inputCell, inputAt, flag]
    rw [Tile.First, hin]
    rfl
  have h₀₀ {t u : ℕ} (ht : t < 2 ^ m) (hu : u < 2 ^ n) :
      shifted τ m n t u (false, false) = τ t u := by
    simp [shifted, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hu]
  have h₀₁ {t u : ℕ} (ht : t < 2 ^ m) :
      shifted τ m n t u (false, true) = τ t ((u + 1) % 2 ^ n) := by
    simp [shifted, Nat.mod_eq_of_lt ht]
  have h₁₀ {t u : ℕ} (ht : t + 1 < 2 ^ m) (hu : u < 2 ^ n) :
      shifted τ m n t u (true, false) = τ (t + 1) u := by
    simp [shifted, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hu]
  have h₁₁ {t u : ℕ} (ht : t + 1 < 2 ^ m) :
      shifted τ m n t u (true, true) = τ (t + 1) ((u + 1) % 2 ^ n) := by
    simp [shifted, Nat.mod_eq_of_lt ht]
  constructor
  · refine fun h => ⟨fun t ht u hu => ?_, fun t ht u hu => ?_⟩
    · obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := h t ht u hu 0 (by norm_num)
      rw [pairs, h₀₀ ht hu] at g₁ g₂ g₃ g₄ g₅
      rw [h₀₁ ht] at g₁
      exact ⟨g₁, g₂, g₃, fun e => (hfirst t u _).mp (g₄ (decide_eq_true e)),
        fun e => g₅ (decide_eq_true e)⟩
    · have hf : flag x m n t u 1 = false := decide_eq_false (by omega)
      have g₁ : (shifted τ m n t u (false, false)).Down (shifted τ m n t u (true, false)) :=
        h t (by omega) u hu 1 (by norm_num) hf
      have g₂ : (shifted τ m n t u (false, false)).Move 1 (shifted τ m n t u (true, true)) :=
        h t (by omega) u hu 2 (by norm_num) hf
      have g₃ : (shifted τ m n t u (false, true)).Move (-1) (shifted τ m n t u (true, false)) :=
        h t (by omega) u hu 3 (by norm_num) hf
      rw [h₀₀ (by omega) hu] at g₁ g₂
      rw [h₁₀ ht hu] at g₁ g₃
      rw [h₁₁ ht] at g₂
      rw [h₀₁ (by omega)] at g₃
      exact ⟨g₁, g₂, g₃⟩
  · rintro ⟨h, h'⟩ t ht u hu o ho
    have hs (hf : flag x m n t u 1 = false) : t + 1 < 2 ^ m := by
      have := of_decide_eq_false hf
      omega
    match o, ho with
    | 0, _ =>
      obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := h t ht u hu
      rw [← h₀₀ ht hu, ← h₀₁ ht] at g₁
      rw [← h₀₀ ht hu] at g₂ g₃ g₄ g₅
      exact ⟨g₁, g₂, g₃, fun e => (hfirst t u _).mpr (g₄ (of_decide_eq_true e)),
        fun e => g₅ (of_decide_eq_true e)⟩
    | 1, _ =>
      intro hf
      change (shifted τ m n t u (false, false)).Down (shifted τ m n t u (true, false))
      rw [h₀₀ ht hu, h₁₀ (hs hf) hu]
      exact (h' t (hs hf) u hu).1
    | 2, _ =>
      intro hf
      change (shifted τ m n t u (false, false)).Move 1 (shifted τ m n t u (true, true))
      rw [h₀₀ ht hu, h₁₁ (hs hf)]
      exact (h' t (hs hf) u hu).2.1
    | 3, _ =>
      intro hf
      change (shifted τ m n t u (false, true)).Move (-1) (shifted τ m n t u (true, false))
      rw [h₀₁ ht, h₁₀ (hs hf) hu]
      exact (h' t (hs hf) u hu).2.2

/-! ### Accepting computations -/

section Accepts

variable {M : MultiTapeNTM k Bool S} {x : List Bool} {N : ℕ}

-- After `t` steps the work heads are at most `t` cells away from the origin.
private theorem close_of_steps {c : ℕ → Cfg k Bool S x} {a : ℕ → Action k Bool S} {T : ℕ}
    (h₀ : c 0 = M.initCfg x) (hs : ∀ t < T, c (t + 1) = (a t).apply (c t)) (hT : 2 * T < N) :
    ∀ t ≤ T, Close N (c t) := by
  have h : ∀ t ≤ T, ∀ i, |(c t).workTapePos i| ≤ t := by
    intro t
    induction t with
    | zero => intro _ i; simp [h₀]
    | succ t ih =>
      intro ht i
      have h₁ := workTapePos_apply_le (a t) (c t) i
      rw [← hs t (by omega)] at h₁
      have h₂ := ih (by omega) i
      have h₃ := abs_add_le ((c (t + 1)).workTapePos i - (c t).workTapePos i)
        ((c t).workTapePos i)
      rw [sub_add_cancel] at h₃
      push_cast
      omega
  intro t ht i
  have := abs_le.mp (h t ht i)
  omega

private theorem view_init (hN : 0 < N) (a : Action k Bool S) (u : ℕ) :
    (view N (M.initCfg x) a u).hin = decide (u = 0) ∧
      (view N (M.initCfg x) a u).hwk = fun _ => decide (u = 0) := by
  have hz : col N 0 = 0 := col_natCast (u := 0) hN
  have hone : (((1 : Fin (x.length + 2)).val : ℕ) : ℤ) - 1 = 0 := by simp
  refine ⟨?_, funext fun i => ?_⟩
  · change decide (col N ((((1 : Fin (x.length + 2)).val : ℕ) : ℤ) - 1) = u) = _
    rw [hone, hz]
    exact decide_eq_decide.mpr eq_comm
  · change decide (col N 0 = u) = _
    rw [hz]
    exact decide_eq_decide.mpr eq_comm

private theorem isTableau_of_steps {c : ℕ → Cfg k Bool S x} {a : ℕ → Action k Bool S} {T : ℕ}
    (hN : x.length + 2 ≤ N) (hT : 2 * T < N) (h₀ : c 0 = M.initCfg x)
    (hs : ∀ t, c (t + 1) = (a t).apply (c t))
    (ha : ∀ t, Allowed M (c t).state (c t).inputSymbol (c t).workTapeSymbols (a t))
    (hh : (c T).Halted) (ho : (c T).output = [true]) :
    IsTableau M x (T + 1) N fun t u => view N (c t) (a t) u := by
  have hc := close_of_steps h₀ (fun t _ => hs t) hT
  refine ⟨fun t ht u hu => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, scans_view _ (hc t (by omega)) hu, ?_,
    fun h => ?_, fun h => ?_⟩, fun t ht u hu => ?_⟩
  · change Allowed M (c t).state (symOf (inputAt x N (col N ((c t).inputPos.val - 1))))
      (c t).workTapeSymbols (a t)
    rw [symOf_view hN]
    exact ha t
  · subst h
    simp only [h₀]
    obtain ⟨h₁, h₂⟩ := view_init (M := M) (x := x) (by omega : 0 < N) (a 0) u
    exact ⟨rfl, rfl, rfl, h₁, rfl, h₂⟩
  · obtain rfl : t = T := by omega
    refine ⟨hh, ?_⟩
    change (c t).output.take 2 = [true]
    rw [ho]
    rfl
  · simp only [hs t]
    exact ⟨view_down hN _ _ (hc t (by omega)) hu, view_right hN _ _ hu, view_left hN _ _ hu⟩

private theorem exists_path_of_isTableau {T : ℕ} {τ : ℕ → ℕ → Tile k S}
    (hN : x.length + 2 ≤ N) (hT : 2 * T < N) (h : IsTableau M x (T + 1) N τ) :
    ∃ p : M.ComputationPath x, p.last.Halted ∧ p.last.output = [true] := by
  obtain ⟨h, h'⟩ := h
  have hN₀ : 0 < N := by omega
  let a (t : ℕ) : Action k Bool S := (τ t 0).act
  let c (t : ℕ) : Cfg k Bool S x := Nat.rec (M.initCfg x) (fun t c => (a t).apply c) t
  have hs : ∀ t, c (t + 1) = (a t).apply (c t) := fun _ => rfl
  have hc := close_of_steps (M := M) (c := c) (a := a) rfl (fun t _ => hs t) hT
  -- Row `t` is the row of the configuration `c t`.
  have hrow : ∀ t ≤ T, ∀ u < N, τ t u = view N (c t) (a t) u := by
    intro t
    induction t with
    | zero =>
      intro _
      refine eq_view (hc 0 (Nat.zero_le _)) (fun u hu => (h 0 (by omega) u hu).1)
        (fun u hu => (h 0 (by omega) u hu).2.1) fun u hu => ?_
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := (h 0 (by omega) u hu).2.2.2.1 rfl
      obtain ⟨g₁, g₂⟩ := view_init (M := M) (x := x) hN₀ (a 0) u
      exact ⟨h₁, h₂, h₃, h₄.trans g₁.symm, congrFun h₅, congrFun (h₆.trans g₂.symm)⟩
    | succ t ih =>
      intro ht
      have ih := ih (by omega)
      refine next_row hN (a t) (hc t (by omega)) (hc (t + 1) ht)
        (fun u hu => (h (t + 1) (by omega) u hu).1)
        (fun u hu => (h (t + 1) (by omega) u hu).2.1) (fun u hu => ?_) (fun u hu => ?_)
        fun u hu => ?_
      · rw [← ih u hu]
        exact (h' t (by omega) u hu).1
      · rw [← ih u hu]
        exact (h' t (by omega) u hu).2.1
      · rw [← ih _ (Nat.mod_lt _ hN₀)]
        exact (h' t (by omega) u hu).2.2
  have hstep : ∀ t ≤ T, M.Step (c t) (c (t + 1)) := by
    intro t ht
    refine step_iff.mpr ⟨a t, ?_, hs t⟩
    have h₁ := (h t (by omega) 0 hN₀).2.2.1
    rw [hrow t ht 0 hN₀] at h₁
    change Allowed M (c t).state (symOf (inputAt x N (col N ((c t).inputPos.val - 1))))
      (c t).workTapeSymbols (a t) at h₁
    rwa [symOf_view hN] at h₁
  let p : M.ComputationPath x :=
    ⟨⟨T, fun i => c i, fun i => hstep i (by omega)⟩, rfl⟩
  have hl : p.last = c T := rfl
  obtain ⟨h₁, h₂⟩ := (h T (by omega) 0 hN₀).2.2.2.2 rfl
  rw [hrow T le_rfl 0 hN₀] at h₁ h₂
  refine ⟨p, h₁, ?_⟩
  rw [hl]
  change (c T).output.take 2 = [true] at h₂
  rcases ho : (c T).output with _ | ⟨b, _ | ⟨b', l⟩⟩ <;> rw [ho] at h₂ <;> simp_all

-- An accepting computation, continued or cut to `T` steps.
private theorem exists_steps {T T' : ℕ} (hr : M.RunsInTime x T') (hT : T' ≤ T)
    (h : ∃ p : M.ComputationPath x, p.last.Halted ∧ p.last.output = [true]) :
    ∃ c : ℕ → Cfg k Bool S x, c 0 = M.initCfg x ∧ (∀ t, M.Step (c t) (c (t + 1))) ∧
      (c T).Halted ∧ (c T).output = [true] := by
  obtain ⟨p, hh, ho⟩ := h
  let c (t : ℕ) : Cfg k Bool S x := p.toRunPath ⟨min t p.length, by omega⟩
  have hlast (t : ℕ) (ht : p.length ≤ t) : c t = p.last := by
    simp only [c, Nat.min_eq_right ht]
    rfl
  have hc : c T = p.last := by
    rcases le_or_gt p.length T with hl | hl
    · exact hlast T hl
    · let q : M.ComputationPath x :=
        ⟨p.toRunPath.take ⟨T, by omega⟩, by rw [RelSeries.head_take]; exact p.head_eq⟩
      have hq : q.last = p.toRunPath ⟨T, by omega⟩ := RelSeries.last_take _ _
      have hqh := hr q hT
      rw [hq] at hqh
      simp only [c, Nat.min_eq_left hl.le]
      exact (MultiTapeNTM.RunPath.last_eq_of_halted p.toRunPath _ hqh).symm
  refine ⟨c, ?_, fun t => ?_, hc ▸ hh, hc ▸ ho⟩
  · simp only [c, Nat.zero_min]
    exact p.head_eq
  · rcases lt_or_ge t p.length with ht | ht
    · have h := p.step ⟨t, ht⟩
      simp only [c, Nat.min_eq_left ht.le, Nat.min_eq_left (Nat.succ_le_of_lt ht)]
      exact h
    · rw [hlast t ht, hlast (t + 1) (by omega)]
      exact (MultiTapeNTM.step_of_halt hh).mpr rfl

end Accepts

-- For a nondeterministic multi-tape machine with finitely many states there is a local clause
-- system that is satisfiable for the word `x` exactly when the machine has an accepting computation
-- on `x`, if the number of rows exceeds the running time on `x`.
theorem exists_localSat_iff_accepts [Finite S] (M : MultiTapeNTM k Bool S) :
    ∃ (c : ℕ) (cl : ℕ → ℕ → (Fin 7 → Bool) → Lit), (∀ κ j φ, (cl κ j φ).1 < 2 ^ c) ∧
      ∀ (x : List Bool) (m T : ℕ), M.RunsInTime x T → T < 2 ^ m →
        (LocalSat cl x c m (m + x.length + 2) ↔
          ∃ p : M.ComputationPath x, p.last.Halted ∧ p.last.output = [true]) := by
  have : Nonempty (Tile k S) := ⟨⟨none, ⟨[], by simp⟩, idle, .inr none, fun _ => none, .inr none,
    false, fun _ => none, fun _ => false⟩⟩
  obtain ⟨c, cl, hcl, h⟩ := exists_localSat_iff_tiling (Tile.Constraint M)
  refine ⟨c, cl, hcl, fun x m T hr hT => ?_⟩
  have hp := Nat.two_pow_pos m
  obtain ⟨T', hT'⟩ : ∃ T', 2 ^ m = T' + 1 := ⟨2 ^ m - 1, by omega⟩
  have hN : x.length + 2 ≤ 2 ^ (m + x.length + 2) :=
    (Nat.lt_two_pow_self (n := x.length + 2)).le.trans
      (Nat.pow_le_pow_right two_pos (by omega))
  have hN' : 2 * T' < 2 ^ (m + x.length + 2) := by
    have h₁ : 2 ^ (m + 2) ≤ 2 ^ (m + x.length + 2) := Nat.pow_le_pow_right two_pos (by omega)
    rw [Nat.pow_add] at h₁
    omega
  rw [h, exists_congr fun τ => constraints_iff M x m (m + x.length + 2) τ, hT']
  constructor
  · rintro ⟨τ, hτ⟩
    exact exists_path_of_isTableau hN hN' hτ
  · intro hacc
    obtain ⟨c, h₀, hs, hh, ho⟩ := exists_steps hr (by omega : T ≤ T') hacc
    choose a ha hs using fun t => step_iff.mp (hs t)
    exact ⟨_, isTableau_of_steps hN hN' h₀ hs ha hh ho⟩

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctThreeSATNEXPComplete.Internal
