/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.NondetTimeHierarchy.Internal.Program
public import Cslib.Computability.Machines.Turing.MultiTape.Nondeterministic
public import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.InputFromTape

/-! # Tile systems of nondeterministic machines -/

namespace Cslib.Complexity.NondetTimeHierarchy.Internal

open _root_.Turing Relation

/-! ### Rows of tiles -/

-- One step of one binary tape: the symbol read, the symbol written, the head move.
public abbrev Tile := Option Bool × Option Bool × SignType

-- The tiles can be executed one after the other, starting from the tape `T`.
@[expose] public def Fits : List Tile → (ℤ → Option Bool) → Prop
  | [], _ => True
  | t :: ts, T => T 0 = t.1 ∧ Fits ts (put (t.2.1, t.2.2) T)

/-! ### Tiles of a nondeterministic machine -/

section Columns

variable {k : ℕ} {State : Type}

-- The tapes of the tile system of a machine: the input, a marker for the left end of the input,
-- one tape for each pair of a state and a flag that says whether `true` was emitted, and the work
-- tapes.
abbrev Row (k : ℕ) (State : Type) := Bool ⊕ (State × Bool) ⊕ Fin k

open scoped Classical in
-- The symbol on the tape of `p` when the state and the flag are `s`; blank for `s = s₀`.
noncomputable def hot (s₀ s p : State × Bool) : Option Bool :=
  if p = s ∧ s ≠ s₀ then some true else none

theorem hot_self (s₀ : State × Bool) : hot s₀ s₀ = fun _ ↦ none := by
  funext p
  simp [hot]

theorem hot_injective (s₀ : State × Bool) : Function.Injective (hot s₀) := by
  intro s t h
  by_contra hne
  by_cases hs : s = s₀
  · have := congrFun h t
    simp [hot, hs, show t ≠ s₀ from fun h' ↦ hne (hs.trans h'.symm)] at this
  · have := congrFun h s
    simp only [hot, ne_eq, hs, not_false_eq_true, and_self, ↓reduceIte] at this
    split_ifs at this with h'
    exact hne h'.1

-- The tiles of one transition.
noncomputable def column (s₀ s : State × Bool) (a l : Option Bool) (w : Fin k → Option Bool)
    (act : Action k Bool State) (s' : Option (State × Bool)) : Row k State → Tile
  | .inl false => (a, a, MultiTapeTM.clampMove a l act.inputTape)
  | .inl true => (l, l, MultiTapeTM.clampMove a l act.inputTape)
  | .inr (.inl p) => (hot s₀ s p, s'.elim none fun s' ↦ hot s₀ s' p, 0)
  | .inr (.inr j) => (w j, (act.workTapes j).1.getD (w j), (act.workTapes j).2)

-- How emitting a symbol changes the flag; an output other than `[]` and `[true]` is excluded.
def Emits (o : Bool) (b : Option Bool) (o' : Bool) : Prop :=
  (b = none ∧ o' = o) ∨ (b = some true ∧ o = false ∧ o' = true)

-- The columns of the transitions of `M`; the last column of an accepting run is `final`.
def IsColumn (M : MultiTapeNTM k Bool State) (final : Bool) (c : Row k State → Tile) : Prop :=
  ∃ q o a l w act o', M.Tr q a w act ∧ Emits o act.output o' ∧
    (bif final then act.state = none ∧ o' = true else act.state ≠ none) ∧
    c = column (M.q₀, false) (q, o) a l w act (act.state.map (·, o'))

variable {x : List Bool}

-- The tapes that stand for a configuration of a machine.
noncomputable def rowTapes (s₀ : State × Bool) (s : Option (State × Bool))
    (c : Cfg k Bool State x) : Row k State → ℤ → Option Bool
  | .inl false => fun z ↦ tapeOfList x (z + ((c.inputPos : ℤ) - 1))
  | .inl true => fun z ↦
    Function.update (fun _ ↦ none) (-1) (some true) (z + ((c.inputPos : ℤ) - 1))
  | .inr (.inl p) => fun z ↦ if z = 0 then s.elim none fun s ↦ hot s₀ s p else none
  | .inr (.inr j) => fun z ↦ c.workTapes j (c.workTapePos j + z)

theorem rowTapes_input (s₀ : State × Bool) (s : Option (State × Bool)) (c : Cfg k Bool State x) :
    rowTapes s₀ s c (.inl false) 0 = c.inputSymbol := by
  have := MultiTapeTM.inCfg_workTapeSymbols_vip (mark := true) (outerInput := []) c
  rw [← this]
  simp [rowTapes, Cfg.workTapeSymbols]

theorem rowTapes_flag (s₀ : State × Bool) (s : Option (State × Bool)) (c : Cfg k Bool State x) :
    rowTapes s₀ s c (.inl true) 0 = if c.inputPos.val = 0 then some true else none := by
  have := MultiTapeTM.inCfg_workTapeSymbols_flag (mark := true) (outerInput := []) c
  rw [← this]
  simp [rowTapes, Cfg.workTapeSymbols]

-- What an action does to a work tape, relative to its head.
public theorem put_workTape (c : Cfg k Bool State x) (act : Action k Bool State) (j : Fin k) :
    put ((act.workTapes j).1.getD (c.workTapeSymbols j), (act.workTapes j).2)
        (fun z ↦ c.workTapes j (c.workTapePos j + z)) =
      fun z ↦ (act.apply c).workTapes j ((act.apply c).workTapePos j + z) := by
  funext z
  simp only [put, Action.apply]
  by_cases hz : z + ((act.workTapes j).2 : ℤ) = 0
  · have h1 : c.workTapePos j + ((act.workTapes j).2 : ℤ) + z = c.workTapePos j := by omega
    rw [hz, h1]
    cases h : (act.workTapes j).1 <;> simp [Cfg.workTapeSymbols]
  · rw [Function.update_of_ne hz]
    have h1 : c.workTapePos j + ((act.workTapes j).2 : ℤ) + z ≠ c.workTapePos j := by omega
    cases h : (act.workTapes j).1
    · simp only
      congr 1
      omega
    · simp only [Function.update_of_ne h1]
      congr 1
      omega

-- What an action does to a tape whose head moves with the input head.
theorem put_input (F : ℤ → Option Bool) (c : Cfg k Bool State x) (act : Action k Bool State) :
    put (F (0 + ((c.inputPos : ℤ) - 1)), MultiTapeTM.clampMove c.inputSymbol
        (if c.inputPos.val = 0 then some true else none) act.inputTape)
        (fun z ↦ F (z + ((c.inputPos : ℤ) - 1))) =
      fun z ↦ F (z + (((act.apply c).inputPos : ℤ) - 1)) := by
  refine (put_self (fun z ↦ F (z + ((c.inputPos : ℤ) - 1))) _).trans ?_
  funext z
  simp only [Action.apply]
  rw [MultiTapeTM.val_moveInputPos_sub_one_eq_clampMove true c act.inputTape]
  congr 1
  omega

theorem put_column (s₀ s : State × Bool) (c : Cfg k Bool State x) (act : Action k Bool State)
    (s' : Option (State × Bool)) (i : Row k State) :
    let t := column s₀ s c.inputSymbol (if c.inputPos.val = 0 then some true else none)
      c.workTapeSymbols act s' i
    rowTapes s₀ (some s) c i 0 = t.1 ∧
      put (t.2.1, t.2.2) (rowTapes s₀ (some s) c i) = rowTapes s₀ s' (act.apply c) i := by
  rcases i with (_ | _) | p | j
  · refine ⟨rowTapes_input _ _ _, ?_⟩
    simp only [column]
    nth_rw 1 [← rowTapes_input s₀ (some s) c]
    exact put_input (tapeOfList x) c act
  · refine ⟨rowTapes_flag _ _ _, ?_⟩
    simp only [column]
    nth_rw 1 [← rowTapes_flag s₀ (some s) c]
    exact put_input (Function.update (fun _ ↦ none) (-1) (some true)) c act
  · refine ⟨by simp [rowTapes, column], ?_⟩
    funext z
    simp only [column, rowTapes, put, SignType.coe_zero, add_zero, Function.update_apply]
    split_ifs <;> rfl
  · exact ⟨by simp [rowTapes, column, Cfg.workTapeSymbols], put_workTape c act j⟩

-- The output that belongs to a value of the flag.
def outOf (o : Bool) : List Bool := bif o then [true] else []

theorem emits_iff {o : Bool} {b : Option Bool} {o' : Bool} :
    Emits o b o' ↔ outOf o ++ b.toList = outOf o' := by
  rcases b with _ | _ | _ <;> cases o <;> cases o' <;> simp [Emits, outOf]

theorem outOf_of_append {l : List Bool} {b : Option Bool} {o' : Bool}
    (h : l ++ b.toList = outOf o') : ∃ o, l = outOf o := by
  cases o'
  · exact ⟨false, (List.append_eq_nil_iff.mp h).1⟩
  · rcases l with _ | ⟨a, l⟩
    · exact ⟨false, rfl⟩
    · refine ⟨true, ?_⟩
      simp only [outOf, Bool.cond_true, List.cons_append, List.cons.injEq] at h ⊢
      exact ⟨h.1, (List.append_eq_nil_iff.mp h.2).1⟩

-- Every accepting run gives columns that fit on every tape.
theorem exists_columns (M : MultiTapeNTM k Bool State) (p : RelSeries (M.runningStepRel x))
    (hh : p.last.Halted) (ho : p.last.output = [true]) :
    (∃ o, p.head.output = outOf o) ∧ ∀ q o, p.head.state = some q → p.head.output = outOf o →
      ∃ cs c, cs.length + 1 = p.length ∧ (∀ d ∈ cs, IsColumn M false d) ∧ IsColumn M true c ∧
        ∀ i, Fits ((cs ++ [c]).map (· i)) (rowTapes (M.q₀, false) (some (q, o)) p.head i) := by
  induction p using RelSeries.inductionOn with
  | singleton c =>
    refine ⟨⟨true, ho⟩, fun q o hq _ ↦ ?_⟩
    exact absurd (hq.symm.trans hh) (by simp)
  | cons p c hc ih =>
    obtain ⟨hr, hs⟩ := hc
    obtain ⟨⟨o', ho'⟩, ih⟩ := ih (by simpa using hh) (by simpa using ho)
    rw [RelSeries.head_cons]
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.mp hr
    simp only [MultiTapeNTM.Step, hq] at hs
    obtain ⟨act, hT, hp⟩ := hs
    have hout : c.output ++ act.output.toList = outOf o' := by rw [← ho', hp]; rfl
    refine ⟨outOf_of_append hout, fun q₁ o hq₁ ho₁ ↦ ?_⟩
    obtain rfl : q = q₁ := Option.some.inj (hq.symm.trans hq₁)
    have he : Emits o act.output o' := emits_iff.mpr (ho₁ ▸ hout)
    have hstate : p.head.state = act.state := by rw [hp]; rfl
    have hput := put_column (M.q₀, false) (q, o) c act (act.state.map (·, o'))
    set col := column (M.q₀, false) (q, o) c.inputSymbol
      (if c.inputPos.val = 0 then some true else none) c.workTapeSymbols act
      (act.state.map (·, o')) with hcol
    cases hq' : act.state with
    | none =>
      have hh' : p.head.Halted := hstate.trans hq'
      have hlen : p.length = 0 := by
        by_contra hne
        exact (p.step ⟨0, Nat.pos_of_ne_zero hne⟩).1 hh'
      have hlast : p.last = p.head := by
        simp only [RelSeries.last, RelSeries.head]
        congr 1
        exact Fin.ext hlen
      have ho2 : o' = true := by
        have h1 : p.last.output = [true] := by simpa using ho
        rw [hlast, ho'] at h1
        cases o'
        · simp [outOf] at h1
        · rfl
      exact ⟨[], col, by simp [hlen], by simp, ⟨q, o, _, _, _, act, o', hT, he, ⟨hq', ho2⟩, hcol⟩,
        fun i ↦ ⟨(hput i).1, trivial⟩⟩
    | some q' =>
      obtain ⟨cs, d, hl, hcs, hd, hf⟩ := ih q' o' (hstate.trans hq') ho'
      refine ⟨col :: cs, d, by simp [← hl], List.forall_mem_cons.mpr
        ⟨⟨q, o, _, _, _, act, o', hT, he, by simp [hq'], hcol⟩, hcs⟩, hd, fun i ↦ ⟨(hput i).1, ?_⟩⟩
      refine (hput i).2.symm ▸ ?_
      rw [hq', ← hp]
      exact hf i

-- Columns that fit on every tape give an accepting run.
theorem exists_run (M : MultiTapeNTM k Bool State) (cs : List (Row k State → Tile))
    (c : Row k State → Tile) (hcs : ∀ d ∈ cs, IsColumn M false d) (hc : IsColumn M true c)
    (q : State) (o : Bool) (cfg : Cfg k Bool State x) (hq : cfg.state = some q)
    (ho : cfg.output = outOf o)
    (hf : ∀ i, Fits ((cs ++ [c]).map (· i)) (rowTapes (M.q₀, false) (some (q, o)) cfg i)) :
    ∃ d, ReflTransGen M.Step cfg d ∧ d.Halted ∧ d.output = [true] := by
  have key : ∀ (d : Row k State → Tile) (final : Bool) (q : State) (o : Bool)
      (cfg : Cfg k Bool State x), IsColumn M final d → cfg.state = some q → cfg.output = outOf o →
      (∀ i, rowTapes (M.q₀, false) (some (q, o)) cfg i 0 = (d i).1) →
      ∃ (act : Action k Bool State) (o' : Bool), M.Step cfg (act.apply cfg) ∧
        (act.apply cfg).output = outOf o' ∧
        (bif final then act.state = none ∧ o' = true else act.state ≠ none) ∧
        ∀ i, put ((d i).2.1, (d i).2.2) (rowTapes (M.q₀, false) (some (q, o)) cfg i) =
          rowTapes (M.q₀, false) (act.state.map (·, o')) (act.apply cfg) i := by
    rintro d final q o cfg ⟨q₁, o₁, a, l, w, act, o', hT, he, hfin, rfl⟩ hq ho hr
    have h1 : cfg.inputSymbol = a := (rowTapes_input _ _ _).symm.trans (hr (.inl false))
    have h2 : (if cfg.inputPos.val = 0 then some true else none) = l :=
      (rowTapes_flag _ _ _).symm.trans (hr (.inl true))
    have h3 : (q, o) = (q₁, o₁) := hot_injective (M.q₀, false) (funext fun p ↦ by
      simpa [rowTapes, column] using hr (.inr (.inl p)))
    have h4 : cfg.workTapeSymbols = w := funext fun j ↦ by
      simpa [rowTapes, column, Cfg.workTapeSymbols] using hr (.inr (.inr j))
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    subst h1 h2 h4
    refine ⟨act, o', ?_, ?_, hfin, fun i ↦ (put_column _ _ cfg act _ i).2⟩
    · simp only [MultiTapeNTM.Step, hq]
      exact ⟨act, hT, rfl⟩
    · simpa [Action.apply, ho] using emits_iff.mp he
  induction cs generalizing q o cfg with
  | nil =>
    obtain ⟨act, o', hs, ho', ⟨hn, rfl⟩, -⟩ := key c true q o cfg hc hq ho fun i ↦ (hf i).1
    exact ⟨_, .single hs, hn, ho'⟩
  | cons d cs ih =>
    obtain ⟨act, o', hs, ho', hn, hp⟩ :=
      key d false q o cfg (hcs d List.mem_cons_self) hq ho fun i ↦ (hf i).1
    obtain ⟨q', hq'⟩ := Option.ne_none_iff_exists'.mp (show act.state ≠ none from hn)
    obtain ⟨e, he, h1, h2⟩ := ih (fun d hd ↦ hcs d (List.mem_cons_of_mem _ hd)) q' o'
      (act.apply cfg) hq' ho' fun i ↦ by
        have := (hf i).2
        rw [hp i, hq'] at this
        exact this
    exact ⟨e, .head hs he, h1, h2⟩

-- The tiles of a column in a fixed order: input, marker, then all other tapes.
noncomputable def columnList [Finite State] (c : Row k State → Tile) : List Tile :=
  c (.inl false) :: c (.inl true) ::
    (@Finset.univ _ (Fintype.ofFinite ((State × Bool) ⊕ Fin k))).toList.map fun i ↦ c (.inr i)

theorem exists_path {M : MultiTapeNTM k Bool State} {d : Cfg k Bool State x}
    (h : ReflTransGen M.Step (M.initCfg x) d) : ∃ p : M.ComputationPath x, p.last = d := by
  suffices H : ∃ p : M.RunPath x, p.head = M.initCfg x ∧ p.last = d by
    obtain ⟨p, hp, hd⟩ := H
    exact ⟨⟨p, hp⟩, hd⟩
  induction h with
  | refl => exact ⟨RelSeries.singleton _ _, rfl, rfl⟩
  | tail _ hs ih =>
    obtain ⟨p, hp, rfl⟩ := ih
    exact ⟨p.snoc _ hs, by simpa using hp, by simp⟩

end Columns

-- Row `j` of a list of columns.
@[expose] public def rowOf (j : ℕ) (cols : List (List Tile)) : List Tile :=
  cols.map fun c ↦ c.getD j (none, none, 0)

-- The tape with the marker for the left end of the input.
@[expose] public def flagTape : ℤ → Option Bool := Function.update (fun _ ↦ none) (-1) (some true)

-- The first row fits on the tape of the word `x`, the second on the marker tape, and each of the
-- next `K` rows on the blank tape.
@[expose] public def FitsAll (K : ℕ) (cols : List (List Tile)) (x : List Bool) : Prop :=
  Fits (rowOf 0 cols) (tapeOfList x) ∧ Fits (rowOf 1 cols) flagTape ∧
    ∀ j < K, Fits (rowOf (j + 2) cols) fun _ ↦ none

-- For every nondeterministic machine with finitely many states there are a number `K` and two
-- finite lists of columns of `K + 2` tiles such that the machine has an accepting run on `x`
-- exactly when some list of columns from the first list, followed by one column from the second
-- list, fits on the tapes. An accepting run of length `T` gives at most `T` columns.
public theorem exists_tiles {k : ℕ} {State : Type} [Finite State] (M : MultiTapeNTM k Bool State) :
    ∃ (K : ℕ) (N F : List (List Tile)), (∀ c ∈ N, c.length = K + 2) ∧ (∀ c ∈ F, c.length = K + 2) ∧
      ∀ x : List Bool,
        (∀ p : M.ComputationPath x, p.last.Halted → p.last.output = [true] →
          ∃ cs c, cs.length + 1 ≤ p.time ∧ (∀ d ∈ cs, d ∈ N) ∧ c ∈ F ∧ FitsAll K (cs ++ [c]) x) ∧
        ∀ cs c, (∀ d ∈ cs, d ∈ N) → c ∈ F → FitsAll K (cs ++ [c]) x →
          ∃ p : M.ComputationPath x, p.last.Halted ∧ p.last.output = [true] := by
  classical
  let L := (@Finset.univ _ (Fintype.ofFinite ((State × Bool) ⊕ Fin k))).toList
  let T (b : Bool) := (Set.toFinite {c | IsColumn M b c}).toFinset.toList
  have hT : ∀ b c, c ∈ T b ↔ IsColumn M b c := by simp [T]
  have hlen : ∀ c : Row k State → Tile, (columnList c).length = L.length + 2 := by
    simp [columnList, L]
  have hfit : ∀ (cs : List (Row k State → Tile)) (x : List Bool),
      FitsAll L.length (cs.map columnList) x ↔ ∀ i, Fits (cs.map (· i))
        (rowTapes (M.q₀, false) (some (M.q₀, false)) (M.initCfg x) i) := by
    intro cs x
    have h0 : rowOf 0 (cs.map columnList) = cs.map (· (.inl false)) := by
      simp [rowOf, columnList]
    have h1 : rowOf 1 (cs.map columnList) = cs.map (· (.inl true)) := by
      simp [rowOf, columnList]
    have h2 : ∀ j (hj : j < L.length),
        rowOf (j + 2) (cs.map columnList) = cs.map (· (.inr L[j])) := by
      intro j hj
      simp [rowOf, columnList, L, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    have t0 : rowTapes (M.q₀, false) (some (M.q₀, false)) (M.initCfg x) (.inl false) =
        tapeOfList x := by
      funext z
      simp [rowTapes]
    have t1 : rowTapes (M.q₀, false) (some (M.q₀, false)) (M.initCfg x) (.inl true) =
        flagTape := by
      funext z
      simp [rowTapes, flagTape]
    have t2 : ∀ i, rowTapes (M.q₀, false) (some (M.q₀, false)) (M.initCfg x) (.inr i) =
        fun _ ↦ none := by
      intro i
      funext z
      rcases i with p | j
      · simp [rowTapes, hot_self]
      · simp [rowTapes]
    simp only [FitsAll, Sum.forall, Bool.forall_bool, h0, h1, t0, t1, and_assoc]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
    constructor
    · intro h
      have h' : ∀ i, Fits (cs.map (· (.inr i))) (rowTapes (M.q₀, false) (some (M.q₀, false))
          (M.initCfg x) (.inr i)) := by
        intro i
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp
          (show i ∈ L by simp [L])
        rw [t2, ← h2 j hj]
        exact h j hj
      exact ⟨fun p ↦ h' (.inl p), fun j ↦ h' (.inr j)⟩
    · rintro ⟨h, h'⟩ j hj
      rw [h2 j hj, ← t2 L[j]]
      rcases L[j] with p | i
      exacts [h p, h' i]
  refine ⟨L.length, (T false).map columnList, (T true).map columnList, ?_, ?_, fun x ↦ ⟨?_, ?_⟩⟩
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun c _ ↦ hlen c
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun c _ ↦ hlen c
  · rintro ⟨p, hp⟩ hh ho
    obtain ⟨q, hq1, hq2, hq3, -⟩ := MultiTapeNTM.RunPath.exists_running p hh
    obtain ⟨cs, c, h1, h2, h3, h4⟩ := (exists_columns M q (hq2 ▸ hh) (hq2 ▸ ho)).2 M.q₀ false
      (by rw [hq1, hp]; rfl) (by rw [hq1, hp]; rfl)
    refine ⟨cs.map columnList, columnList c, ?_, ?_, ?_, ?_⟩
    · rw [List.length_map, h1]
      exact hq3
    · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun d hd ↦ ⟨d, (hT _ _).mpr (h2 d hd), rfl⟩
    · exact List.mem_map.mpr ⟨c, (hT _ _).mpr h3, rfl⟩
    · have := (hfit (cs ++ [c]) x).mpr (by rw [← hp, ← hq1]; exact h4)
      simpa using this
  · intro cs c hcs hc hf
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
    obtain ⟨cs, rfl, hcs'⟩ : ∃ cs' : List (Row k State → Tile), cs'.map columnList = cs ∧
        ∀ d ∈ cs', IsColumn M false d := by
      clear hf
      induction cs with
      | nil => exact ⟨[], rfl, by simp⟩
      | cons d cs ih =>
        obtain ⟨cs', rfl, h⟩ := ih fun d hd ↦ hcs d (List.mem_cons_of_mem _ hd)
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (hcs _ List.mem_cons_self)
        exact ⟨d :: cs', rfl, List.forall_mem_cons.mpr ⟨(hT _ _).mp hd, h⟩⟩
    have hf' := (hfit (cs ++ [c]) x).mp (by simpa using hf)
    obtain ⟨d, hd, h1, h2⟩ := exists_run M cs c hcs' ((hT _ _).mp hc') M.q₀ false (M.initCfg x)
      rfl rfl hf'
    obtain ⟨p, rfl⟩ := exists_path hd
    exact ⟨p, h1, h2⟩

end Cslib.Complexity.NondetTimeHierarchy.Internal
