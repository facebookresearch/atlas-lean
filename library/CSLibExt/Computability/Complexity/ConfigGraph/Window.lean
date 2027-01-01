/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.NLToFOTC
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod

/-!
# Windowed configurations of a space-bounded nondeterministic machine

For a nondeterministic multi-tape machine `M` over the Boolean alphabet, an input `x` and a window
radius `S`, a *window configuration* records the control state, the input head, the contents of
the work-tape cells in the window `[-S, S]`, the positions of the work heads inside the window, and
the *class* of the output written so far: empty, exactly `[true]`, or anything else (`none`,
`some true` and `some false`). Outputs only grow, so the class of the output after a step is a
function of the class before the step and of the emitted symbol. These configurations, the initial
one, acceptance and the steps of running configurations are the definitions `WinCfg`, `winInit`,
`winAccepts` and `WinStep` of `Cslib.Complexity.FOTC.Internal`.

This file shows that the window configurations form a finite type and adds the step of a halted
configuration to itself: the one-step relation `WStep` mirrors `Turing.MultiTapeNTM.Step` while the
work heads stay in the window (a step moving a work head out of the window has no counterpart). If
`M` decides `L` in space `s` and `s |x| ≤ S`, every computation path of `M` on `x` keeps every work
head strictly inside the window, so nothing is lost:
`x ∈ L` if and only if an accepting window configuration is reachable from the initial one
(`mem_iff_reach`). This is the configuration graph used in the proofs of Savitch's theorem and of
the Immerman–Szelepcsényi theorem ([Sipser2013], Section 8.1 and Theorem 8.27;
[AroraBarak09], Section 4.3).

## Main definitions and results

- `Cslib.Complexity.ConfigGraph.instFintypeWinCfg`: finitely many window configurations.
- `Cslib.Complexity.ConfigGraph.WStep`: the one-step relation on window configurations, `WinStep`
  together with the steps of halted configurations to themselves.
- `Cslib.Complexity.ConfigGraph.reflTransGen_wstep_iff`: both relations reach the same
  configurations.
- `Cslib.Complexity.ConfigGraph.mem_iff_reach`: membership is reachability of acceptance.
- `Cslib.Complexity.ConfigGraph.reach_head_lt`: reachable heads lie strictly inside the window.
- `Cslib.Complexity.ConfigGraph.card_wcfg_le`: the number of window configurations.

## References

* [M. Sipser, *Introduction to the Theory of Computation*][Sipser2013]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

namespace Cslib.Complexity.ConfigGraph

open _root_.Turing Cslib.Complexity.Classes

export Cslib.Complexity.FOTC.Internal
  (WinCfg winInit winAccepts WinStep outClass emitOut inputTapeAt)

variable {k : ℕ} {State : Type}

/-- **Equality of window configurations.** Window configurations with equal fields are equal. -/
theorem winCfg_ext {n S : ℕ} {u v : WinCfg k State n S} (hs : u.state = v.state)
    (ho : u.out = v.out) (hp : u.inputPos = v.inputPos) (hw : u.workPos = v.workPos)
    (ht : u.workTape = v.workTape) : u = v := by
  cases u
  cases v
  simp_all

/-- **Window configurations as a product.** `WinCfg k State n S` is equivalent to the product of the
types of its fields. -/
def winCfgEquivProd {n S : ℕ} : WinCfg k State n S ≃ Option State × Fin (n + 2) ×
    (Fin k → Fin (2 * S + 1) → Option Bool) × (Fin k → Fin (2 * S + 1)) × Option Bool where
  toFun c := (c.state, c.inputPos, c.workTape, c.workPos, c.out)
  invFun p := ⟨p.1, p.2.2.2.2, p.2.1, p.2.2.2.1, p.2.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Decidable equality of window configurations**, classically: no decidable equality on
`State` is assumed. -/
noncomputable instance instDecidableEqWinCfg {n S : ℕ} : DecidableEq (WinCfg k State n S) :=
  Classical.decEq _

/-- **Finitely many window configurations** for a finite state type. -/
instance instFintypeWinCfg {n S : ℕ} [Fintype State] : Fintype (WinCfg k State n S) :=
  Fintype.ofEquiv _ winCfgEquivProd.symm

/-- **Writing a window cell.** `wwrite w t j` is $t$ for `w = none` and $t$ with cell $j$ replaced
by $b$ for `w = some b`. -/
def wwrite {m : ℕ} (w : Option (Option Bool)) (t : Fin m → Option Bool) (j : Fin m) :
    Fin m → Option Bool :=
  match w with
  | none => t
  | some b => Function.update t j b

/-- **Written cells, one by one.** $t'$ is `wwrite w t j` if and only if every cell $i \ne j$ of
$t'$ is that of $t$ and cell $j$ is $b$ for `w = some b` and that of $t$ for `w = none`. -/
theorem eq_wwrite_iff {m : ℕ} {w : Option (Option Bool)} {t t' : Fin m → Option Bool} {j : Fin m} :
    t' = wwrite w t j ↔ ∀ i, t' i = if i = j then w.getD (t i) else t i := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  cases w with
  | none => simp [wwrite]
  | some b => simp [wwrite, Function.update_apply]

/-- **One step of window configurations.** A halted window configuration $u$ steps only to itself.
A running one steps as in `WinStep`: in state $q$ it steps to $v$ when some action $a$ with
`M.Tr q (inputTapeAt x u.inputPos) (symbols under the work heads) a` takes $u$ to $v$, that is,
the state of $v$ is that of $a$, the input head moves as in `Turing.moveInputPos`, each work tape is
written as $a$ says at its head, each work head moves by the movement of $a$ and stays in the
window, and the output class is updated by the symbol $a$ emits. -/
def WStep {S : ℕ} (M : MultiTapeNTM k Bool State) (x : List Bool)
    (u v : WinCfg k State x.length S) : Prop :=
  WinStep M x S u v ∨ u.state = none ∧ v = u

/-- **Deciding a step**, classically: the transition relation `M.Tr` is an arbitrary relation.
The routines state their results as `decide (WStep M x c c')` with this instance, so importers
that compare with them use it too. -/
noncomputable instance instDecidableRelWStep {S : ℕ} (M : MultiTapeNTM k Bool State)
    (x : List Bool) : DecidableRel (WStep (S := S) M x) :=
  Classical.decRel _

/-- **Deciding acceptance**, classically: no decidable equality on `State` is assumed. The
acceptance routine states its result as `decide (winAccepts c)` with this instance. -/
noncomputable instance instDecidablePredWinAccepts {n S : ℕ} :
    DecidablePred (winAccepts (k := k) (State := State) (xLen := n) (S := S)) :=
  Classical.decPred _

/-! ### Simulation of the machine by window configurations -/

section Simulation

variable {M : MultiTapeNTM k Bool State} {x : List Bool} {S : ℕ}

/-- **Window cell of a tape position.** `toCell S z` is the cell $z + S$, clamped to the window. -/
def toCell (S : ℕ) (z : ℤ) : Fin (2 * S + 1) := ⟨min (z + S).toNat (2 * S), by omega⟩

private theorem toCell_val {z : ℤ} (h : z.natAbs ≤ S) : (((toCell S z : ℕ)) : ℤ) = z + S := by
  unfold toCell
  simp only
  omega

/-- **The window configuration of a configuration.** It keeps the state, the input head and the
output class, the work-tape cells at positions $-S, \dots, S$ (cells outside the window are
dropped), and the work-head positions shifted by $S$ and clamped to the window (`toCell`). -/
def absCfg (S : ℕ) (c : Cfg k Bool State x) : WinCfg k State x.length S :=
  ⟨c.state, outClass c.output, c.inputPos, fun i => toCell S (c.workTapePos i),
    fun i j => c.workTapes i (((j : ℕ) : ℤ) - S)⟩

/-- **Heads in the window.** Every work head of $c$ is at a position $z$ with $|z| \le S$. -/
def InWin (S : ℕ) (c : Cfg k Bool State x) : Prop := ∀ i, (c.workTapePos i).natAbs ≤ S

private theorem abs_syms {c : Cfg k Bool State x} (hc : InWin S c) :
    (fun i => (absCfg S c).workTape i ((absCfg S c).workPos i)) = c.workTapeSymbols := by
  funext i
  change c.workTapes i (((toCell S (c.workTapePos i) : ℕ) : ℤ) - S) =
    c.workTapes i (c.workTapePos i)
  rw [toCell_val (hc i)]
  simp

private theorem abs_apply_tape {c : Cfg k Bool State x} (hc : InWin S c) (a : Action k Bool State)
    (i : Fin k) :
    (absCfg S (a.apply c)).workTape i =
      wwrite (a.workTapes i).1 ((absCfg S c).workTape i) ((absCfg S c).workPos i) := by
  funext j
  rcases hw : (a.workTapes i).1 with _ | b
  · simp [absCfg, Action.apply, wwrite, hw]
  · simp only [absCfg, Action.apply, wwrite, hw, Function.update_apply]
    have hv := toCell_val (hc i)
    have hiff : (((j : ℕ) : ℤ) - S = c.workTapePos i) ↔ (j = toCell S (c.workTapePos i)) :=
      ⟨fun h => Fin.ext (by omega), fun h => by rw [h]; omega⟩
    simp only [hiff]

/-- **Steps of a halted window configuration.** A halted $u$ steps only to itself. -/
theorem wstep_none {u v : WinCfg k State x.length S} (h : u.state = none) :
    WStep M x u v ↔ v = u := by
  constructor
  · rintro (⟨q, hq, -⟩ | ⟨-, rfl⟩)
    · simp [h] at hq
    · rfl
  · rintro rfl
    exact Or.inr ⟨h, rfl⟩

/-- **Steps of a running window configuration.** `WStep` unfolded for a configuration in state
$q$, with the written tapes as `wwrite`. -/
theorem wstep_some {u v : WinCfg k State x.length S} {q : State} (h : u.state = some q) :
    WStep M x u v ↔ ∃ a : Action k Bool State,
      M.Tr q (inputTapeAt x u.inputPos) (fun i => u.workTape i (u.workPos i)) a ∧
      v.state = a.state ∧ v.inputPos = moveInputPos u.inputPos a.inputTape ∧
      (∀ i, v.workTape i = wwrite (a.workTapes i).1 (u.workTape i) (u.workPos i)) ∧
      (∀ i, ((v.workPos i : ℕ) : ℤ) = ((u.workPos i : ℕ) : ℤ) + ((a.workTapes i).2 : ℤ)) ∧
      v.out = emitOut u.out a.output := by
  simp only [WStep, WinStep, h, Option.some.injEq, reduceCtorEq, false_and, or_false,
    exists_eq_left']
  refine exists_congr fun a => ?_
  simp only [eq_wwrite_iff]
  tauto

/-- **Halted steps reach nothing new.** `WStep` and `WinStep` reach the same window
configurations. -/
theorem reflTransGen_wstep_iff {u v : WinCfg k State x.length S} :
    Relation.ReflTransGen (WStep M x) u v ↔ Relation.ReflTransGen (WinStep M x S) u v := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hst ih =>
      rcases hst with hst | ⟨-, rfl⟩
      · exact ih.tail hst
      · exact ih
  · exact fun h => Relation.ReflTransGen.mono (fun _ _ => Or.inl) _ _ h

private theorem wstep_of_step {c c' : Cfg k Bool State x} (hc : InWin S c) (hc' : InWin S c')
    (h : M.Step c c') : WStep M x (absCfg S c) (absCfg S c') := by
  rcases hq : c.state with _ | q
  · have e := (MultiTapeNTM.step_of_halt (show c.Halted from hq)).mp h
    rw [e]
    exact (wstep_none (show (absCfg S c).state = none from hq)).mpr rfl
  · simp only [MultiTapeNTM.Step, hq] at h
    obtain ⟨a, hTr, rfl⟩ := h
    refine (wstep_some (show (absCfg S c).state = some q from hq)).mpr
      ⟨a, ?_, rfl, rfl, fun i => abs_apply_tape hc a i, fun i => ?_, ?_⟩
    · have e1 : inputTapeAt x (absCfg S c).inputPos = c.inputSymbol :=
        Cslib.Complexity.FOTC.Internal.inputTapeAt_eq_inputSymbol c
      rw [e1, abs_syms hc]
      exact hTr
    · have h1 := toCell_val (hc' i)
      have h2 := toCell_val (hc i)
      have h3 : (a.apply c).workTapePos i = c.workTapePos i + ((a.workTapes i).2 : ℤ) := rfl
      change (((toCell S ((a.apply c).workTapePos i) : ℕ)) : ℤ) =
        (((toCell S (c.workTapePos i) : ℕ)) : ℤ) + ((a.workTapes i).2 : ℤ)
      omega
    · change outClass (c.output ++ a.output.toList) = emitOut (outClass c.output) a.output
      exact (Cslib.Complexity.FOTC.Internal.emitOut_eq _ _).symm

private theorem exists_step_of_wstep {c : Cfg k Bool State x} (hc : InWin S c)
    {v : WinCfg k State x.length S} (h : WStep M x (absCfg S c) v) :
    ∃ c', M.Step c c' ∧ (InWin S c' → absCfg S c' = v) := by
  rcases hq : c.state with _ | q
  · rw [wstep_none (show (absCfg S c).state = none from hq)] at h
    subst h
    exact ⟨c, (MultiTapeNTM.step_of_halt (show c.Halted from hq)).mpr rfl, fun _ => rfl⟩
  · rw [wstep_some (show (absCfg S c).state = some q from hq)] at h
    obtain ⟨a, hTr, hs, hp, ht, hh, hcl⟩ := h
    refine ⟨a.apply c, ?_, fun hc' => ?_⟩
    · simp only [MultiTapeNTM.Step, hq]
      refine ⟨a, ?_, rfl⟩
      have e1 : inputTapeAt x (absCfg S c).inputPos = c.inputSymbol :=
        Cslib.Complexity.FOTC.Internal.inputTapeAt_eq_inputSymbol c
      rw [e1, abs_syms hc] at hTr
      exact hTr
    · refine winCfg_ext hs.symm ?_ hp.symm ?_ ?_
      · change outClass (c.output ++ a.output.toList) = v.out
        rw [← Cslib.Complexity.FOTC.Internal.emitOut_eq, hcl]
        rfl
      · funext i
        apply Fin.ext
        have h1 := toCell_val (hc' i)
        have h2 := toCell_val (hc i)
        have h3 : (a.apply c).workTapePos i = c.workTapePos i + ((a.workTapes i).2 : ℤ) := rfl
        have h4 : ((v.workPos i : ℕ) : ℤ) =
            (((toCell S (c.workTapePos i) : ℕ)) : ℤ) + ((a.workTapes i).2 : ℤ) := hh i
        change ((toCell S ((a.apply c).workTapePos i) : ℕ)) = (v.workPos i : ℕ)
        omega
      · funext i
        rw [abs_apply_tape hc, ht i]

private theorem step_pos_le {c c' : Cfg k Bool State x} (h : M.Step c c') (i : Fin k) :
    |c'.workTapePos i - c.workTapePos i| ≤ 1 := by
  unfold MultiTapeNTM.Step at h
  split at h
  · subst h
    simp
  · obtain ⟨a, -, rfl⟩ := h
    exact workTapePos_apply_le a c i

private theorem visited_Icc (p : M.RunPath x) (i : Fin k) :
    ∀ c ∈ p, Finset.Icc (min (p.head.workTapePos i) (c.workTapePos i))
      (max (p.head.workTapePos i) (c.workTapePos i)) ⊆ p.visitedByTapeHead i := by
  induction p using RelSeries.inductionOn' with
  | singleton c₀ =>
    rintro c ⟨j, rfl⟩ z hz
    rw [MultiTapeNTM.RunPath.mem_visitedByTapeHead]
    refine ⟨c₀, ⟨0, rfl⟩, ?_⟩
    have : (RelSeries.singleton _ c₀ : M.RunPath x).head = c₀ := rfl
    simp only [Finset.mem_Icc] at hz
    change c₀.workTapePos i = z
    have e : (RelSeries.singleton (M.stepRel x) c₀) j = c₀ := rfl
    rw [this, e] at hz
    omega
  | snoc p c' hc' ih =>
    intro c hc
    rw [RelSeries.head_snoc, MultiTapeNTM.RunPath.visitedByTapeHead_snoc _ _ hc']
    rcases RelSeries.mem_snoc.mp hc with hc | rfl
    · exact (ih c hc).trans (Finset.subset_insert _ _)
    · have h1 := ih p.last (RelSeries.last_mem p)
      have hd := abs_le.mp (step_pos_le hc' i)
      intro z hz
      rw [Finset.mem_insert]
      by_cases hz' : z = c.workTapePos i
      · exact Or.inl hz'
      · right
        apply h1
        simp only [Finset.mem_Icc] at hz ⊢
        omega

private theorem natAbs_lt_space (p : M.ComputationPath x) {c : Cfg k Bool State x}
    (hc : c ∈ p.toRunPath) (i : Fin k) : (c.workTapePos i).natAbs < p.space := by
  have h1 := visited_Icc p.toRunPath i c hc
  have hhead : p.toRunPath.head.workTapePos i = 0 := by
    rw [p.head_eq]
    rfl
  rw [hhead] at h1
  have h2 := Finset.card_le_card h1
  rw [Int.card_Icc] at h2
  have h4 : MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath i ≤
      MultiTapeNTM.RunPath.space p.toRunPath :=
    Finset.single_le_sum (f := fun j => MultiTapeNTM.RunPath.spaceUsedByTape p.toRunPath j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h5 : p.space = MultiTapeNTM.RunPath.space p.toRunPath := rfl
  unfold MultiTapeNTM.RunPath.spaceUsedByTape at h4
  omega

private theorem inWin_of_path {s : ℕ → ℕ} {L : Set (List Bool)} (hM : NTMDecidesInSpace M s L)
    (hS : s x.length ≤ S) (p : M.ComputationPath x) {c : Cfg k Bool State x}
    (hc : c ∈ p.toRunPath) (i : Fin k) : (c.workTapePos i).natAbs < S :=
  lt_of_lt_of_le (natAbs_lt_space p hc i) ((hM.1 x p).trans hS)

private theorem reach_of_path (p : M.RunPath x) (hp : ∀ c ∈ p, InWin S c) :
    Relation.ReflTransGen (WStep M x) (absCfg S p.head) (absCfg S p.last) := by
  induction p using RelSeries.inductionOn' with
  | singleton c₀ => exact .refl
  | snoc p c' hc' ih =>
    rw [RelSeries.head_snoc, RelSeries.last_snoc]
    exact (ih fun c hc => hp c (RelSeries.mem_snoc.mpr (Or.inl hc))).tail
      (wstep_of_step (hp _ (RelSeries.mem_snoc.mpr (Or.inl (RelSeries.last_mem p))))
        (hp c' (RelSeries.mem_snoc.mpr (Or.inr rfl))) hc')

private theorem abs_init : absCfg S (M.initCfg x) = winInit M x.length S := by
  refine winCfg_ext rfl rfl rfl (funext fun i => Fin.ext ?_) rfl
  change min ((0 : ℤ) + S).toNat (2 * S) = S
  omega

private theorem exists_path_of_reach {s : ℕ → ℕ} {L : Set (List Bool)}
    (hM : NTMDecidesInSpace M s L)
    (hS : s x.length ≤ S) {v : WinCfg k State x.length S}
    (hv : Relation.ReflTransGen (WStep M x) (winInit M x.length S) v) :
    ∃ p : M.ComputationPath x, absCfg S p.last = v := by
  induction hv with
  | refl => exact ⟨⟨RelSeries.singleton _ (M.initCfg x), rfl⟩, abs_init⟩
  | tail _ hst ih =>
    obtain ⟨p, rfl⟩ := ih
    obtain ⟨c', hstep, habs⟩ := exists_step_of_wstep
      (fun i => (inWin_of_path hM hS p (RelSeries.last_mem _) i).le) hst
    let p' : M.ComputationPath x :=
      ⟨p.toRunPath.snoc c' hstep, by rw [RelSeries.head_snoc]; exact p.head_eq⟩
    have hl : p'.toRunPath.last = c' := RelSeries.last_snoc p.toRunPath c' hstep
    refine ⟨p', ?_⟩
    rw [hl]
    exact habs fun i => (inWin_of_path hM hS p' (hl ▸ RelSeries.last_mem _) i).le

end Simulation

/-- **Membership is reachability of acceptance.** If $M$ decides $L$ in space $s$ and
$s(|x|) \le S$, then $x \in L$ if and only if an accepting window configuration of radius $S$ is
reachable from the initial one by `WStep`. -/
theorem mem_iff_reach {M : MultiTapeNTM k Bool State} {s : ℕ → ℕ} {L : Set (List Bool)}
    (hM : NTMDecidesInSpace M s L) {x : List Bool} {S : ℕ} (hS : s x.length ≤ S) :
    x ∈ L ↔ ∃ v, Relation.ReflTransGen (WStep M x) (winInit M x.length S) v ∧ winAccepts v := by
  rw [hM.2 x, Cslib.Complexity.FOTC.Internal.accepts_iff_winReach M x S
    fun p => (hM.1 x p).trans hS]
  simp only [reflTransGen_wstep_iff]

/-- **Reachable heads lie strictly inside the window.** If $M$ decides $L$ in space $s$ and
$s(|x|) \le S$, then in every window configuration $v$ reachable from the initial one every work
head sits strictly inside the window: $|j - S| < S$ for its cell $j$. -/
theorem reach_head_lt {M : MultiTapeNTM k Bool State} {s : ℕ → ℕ} {L : Set (List Bool)}
    (hM : NTMDecidesInSpace M s L) {x : List Bool} {S : ℕ} (hS : s x.length ≤ S)
    {v : WinCfg k State x.length S}
    (hv : Relation.ReflTransGen (WStep M x) (winInit M x.length S) v) (i : Fin k) :
    ((((v.workPos i : ℕ) : ℤ) - S).natAbs) < S := by
  obtain ⟨p, rfl⟩ := exists_path_of_reach hM hS hv
  have h1 := inWin_of_path hM hS p (RelSeries.last_mem _) i
  have h2 := toCell_val (S := S) h1.le
  change ((((toCell S (p.last.workTapePos i) : ℕ) : ℤ) - S).natAbs) < S
  omega

/-- **The base of the configuration count.** `cardC k State = 3 ^ (3k + 1) * (|State| + 1)`. -/
def cardC (k : ℕ) (State : Type) [Fintype State] : ℕ := 3 ^ (3 * k + 1) * (Fintype.card State + 1)

/-- **Number of window configurations.** There are at most $(n + 2) \cdot C^{S + 1}$ window
configurations of radius $S$ for an input of length $n$, where $C$ = `cardC k State` depends only
on the machine. -/
theorem card_wcfg_le [Fintype State] (n S : ℕ) :
    Fintype.card (WinCfg k State n S) ≤ (n + 2) * cardC k State ^ (S + 1) := by
  have hc : Fintype.card (WinCfg k State n S) = (Fintype.card State + 1) * ((n + 2) *
      ((3 ^ (2 * S + 1)) ^ k * ((2 * S + 1) ^ k * 3))) := by
    rw [Fintype.card_congr winCfgEquivProd]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
      Fintype.card_bool, Nat.reduceAdd]
  have h3 : ∀ S : ℕ, 2 * S + 1 ≤ 3 ^ S := by
    intro S
    induction S with
    | zero => simp
    | succ S ih => rw [pow_succ]; omega
  have hle : (2 * S + 1) ^ k ≤ (3 ^ S) ^ k := Nat.pow_le_pow_left (h3 S) k
  rw [hc]
  calc (Fintype.card State + 1) * ((n + 2) * ((3 ^ (2 * S + 1)) ^ k * ((2 * S + 1) ^ k * 3)))
      ≤ (Fintype.card State + 1) * ((n + 2) * ((3 ^ (2 * S + 1)) ^ k * ((3 ^ S) ^ k * 3))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ hle)))
    _ = (n + 2) * ((Fintype.card State + 1) * 3 ^ ((2 * S + 1) * k + S * k + 1)) := by
        ring
    _ ≤ (n + 2) * ((Fintype.card State + 1) ^ (S + 1) * 3 ^ ((3 * k + 1) * (S + 1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_self_pow (by omega) _)
          (Nat.pow_le_pow_right (by norm_num) (by nlinarith)))
    _ = (n + 2) * cardC k State ^ (S + 1) := by
        unfold cardC
        rw [mul_pow, ← pow_mul]
        ring

end Cslib.Complexity.ConfigGraph
