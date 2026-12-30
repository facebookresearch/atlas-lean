/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.NA.BuchiEmptiness
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Perm

/-!
# Michel's lower bound for complementing Büchi automata

The witness over `Option (Fin n)` has `n + 2` states. It accepts exactly when the graph of
infinitely recurring adjacent pairs of numbered letters has a nonempty directed cycle.
The complement accepts the periodic words given by permutations with a delimiter. Accepting
runs on two different permutation words cannot share an infinitely recurring state.

## Reference

W. Thomas, *Languages, automata, and logic*, Bericht 9607 (1996), Theorem 5.8, pp. 36–37,
crediting M. Michel (1988). We use the transitions of the figure, but allow initial states
at the numbered vertices as well as at the accepting vertex. This permits arbitrary prefixes
before the first edge of the recurring cycle, as required by the pair characterization.
-/

@[expose] public section

namespace Cslib.Automata.NA.Buchi.Michel

open Filter ωSequence ωAcceptor _root_.Relation

/-- The witness states: the accepting hub, a rejecting sink, and one state per numbered letter. -/
inductive State (n : ℕ)
  | hub
  | sink
  | hold (a : Fin n)
  deriving DecidableEq

private def stateEquiv (n : ℕ) : State n ≃ Option (Option (Fin n)) where
  toFun
    | .hub => none
    | .sink => some none
    | .hold a => some (some a)
  invFun
    | none => .hub
    | some none => .sink
    | some (some a) => .hold a
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with _ | (_ | a) <;> rfl

@[no_expose] instance (n : ℕ) : Fintype (State n) := Fintype.ofEquiv _ (stateEquiv n).symm

/-- The Michel witness has exactly `n + 2` states. -/
theorem card_state (n : ℕ) : Fintype.card (State n) = n + 2 := by
  rw [Fintype.card_congr (stateEquiv n)]
  simp

/-- The witness for Michel's bound. From a numbered state, a run can wait on any letter or
read its own letter to enter the accepting hub. Reading the next letter from the hub stores
that letter's number, or enters the sink if it is the delimiter `none`. Any nonsink state
may be initial. -/
def automaton (n : ℕ) : Buchi (State n) (Option (Fin n)) where
  Tr s x t := match s, t with
    | .hub, .hold b => x = some b
    | .hub, .sink => x = none
    | .hold a, .hub => x = some a
    | .hold a, .hold b => a = b
    | .sink, .sink => True
    | _, _ => False
  start := {s | s ≠ .sink}
  accept := {.hub}

variable {n : ℕ}

/-- A directed edge between numbered letters is recurring if their ordered pair occurs
as an adjacent factor at arbitrarily late positions of the infinite word. -/
def RecurringPair (w : ωSequence (Option (Fin n))) (a b : Fin n) : Prop :=
  ∃ᶠ i in atTop, w i = some a ∧ w (i + 1) = some b

private theorem eventually_recurring (w : ωSequence (Option (Fin n))) :
    ∀ᶠ i in atTop, ∀ a b, w i = some a → w (i + 1) = some b → RecurringPair w a b := by
  classical
  rw [eventually_all]
  intro a
  rw [eventually_all]
  intro b
  by_cases h : RecurringPair w a b
  · exact Eventually.of_forall fun _ _ _ => h
  · exact (not_frequently.mp h).mono fun _ hn ha hb => (hn ⟨ha, hb⟩).elim

private theorem to_hub {s : State n} {x : Option (Fin n)}
    (h : (automaton n).Tr s x .hub) : ∃ a, s = .hold a ∧ x = some a := by
  cases s <;> simp_all [automaton]

private theorem of_hub {s : State n} {x : Option (Fin n)} (hs : s ≠ .sink)
    (h : (automaton n).Tr .hub x s) : ∃ b, s = .hold b ∧ x = some b := by
  cases s <;> simp_all [automaton]

private theorem cycle_of_mem {w : ωSequence (Option (Fin n))}
    (hw : w ∈ language (automaton n)) : ∃ a, TransGen (RecurringPair w) a a := by
  obtain ⟨ss, hrun, hfreq⟩ := mem_language_iff.mp hw
  have hh : ∃ᶠ i in atTop, ss i = State.hub := by simpa [automaton] using hfreq
  have hsink (i : ℕ) : ss i ≠ .sink := by
    intro hi
    have hstay : ∀ d, ss (i + d) = .sink := by
      intro d
      induction d with
      | zero => simpa using hi
      | succ d ih =>
        have ht := hrun.trans (i + d)
        rw [ih] at ht
        cases he : ss (i + d + 1) <;> simp_all [automaton, Nat.add_assoc]
    obtain ⟨j, hj, hhub⟩ := frequently_atTop.mp hh i
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [hstay d] at hhub
    cases hhub
  obtain ⟨i, _, hi⟩ := frequently_atTop.mp hh 0
  obtain ⟨fallback, -, -⟩ := of_hub (hsink (i + 1)) (hi ▸ hrun.trans i)
  let label : State n → Fin n
    | .hold a => a
    | _ => fallback
  -- At a hub position, already track the letter that will be stored on departure.
  let track (j : ℕ) := if ss j = .hub then label (ss (j + 1)) else label (ss j)
  obtain ⟨cut, hcut⟩ := eventually_atTop.mp (eventually_recurring w)
  have henter {j : ℕ} (hj : cut ≤ j) (hhub : ss (j + 1) = .hub) :
      RecurringPair w (track j) (track (j + 1)) := by
    obtain ⟨a, ha, hwa⟩ := to_hub (hhub ▸ hrun.trans j)
    obtain ⟨b, hb, hwb⟩ := of_hub (hsink (j + 1 + 1)) (hhub ▸ hrun.trans (j + 1))
    simpa [track, ha, hhub, hb, label] using hcut j hj a b hwa hwb
  have hstep {j : ℕ} (hj : cut ≤ j) : ReflTransGen (RecurringPair w) (track j) (track (j + 1)) := by
    by_cases hhub : ss (j + 1) = .hub
    · exact (TransGen.single (henter hj hhub)).to_reflTransGen
    suffices track j = track (j + 1) by rw [this]
    by_cases hnow : ss j = .hub
    · simp [track, hnow, hhub]
    have ht := hrun.trans j
    cases h₁ : ss j <;> cases h₂ : ss (j + 1) <;>
      simp_all [automaton, track, label]
  have hreach {i j : ℕ} (hi : cut ≤ i) (hij : i ≤ j) :
      ReflTransGen (RecurringPair w) (track i) (track j) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    clear hij
    induction d with
    | zero => exact .refl
    | succ d ih => exact ih.trans (hstep (j := i + d) (by omega))
  obtain ⟨⟨s, a⟩, hs, ha⟩ := (frequently_in_finite_type
    (s := {p : State n × Fin n | p.1 = .hub}) (xs := fun j => (ss j, track j))).mp hh
  obtain ⟨i, hi, hia⟩ := frequently_atTop.mp ha cut
  obtain ⟨j, hj, hja⟩ := frequently_atTop.mp ha (i + 1)
  have hhub : ss (j - 1 + 1) = .hub := by
    rw [show j - 1 + 1 = j by omega]
    exact (congrArg Prod.fst hja).trans hs
  have hc := TransGen.tail' (hreach hi (j := j - 1) (by omega)) (henter (by omega) hhub)
  change (ss i, track i) = (s, a) at hia
  change (ss j, track j) = (s, a) at hja
  have hi' : track i = a := congrArg Prod.snd hia
  have hj' : track j = a := congrArg Prod.snd hja
  rw [show j - 1 + 1 = j by omega, hi', hj'] at hc
  exact ⟨a, hc⟩

/-- A finite run segment with a visit to the hub strictly between its endpoints. -/
private def Crosses (w : ωSequence (Option (Fin n))) (a b : Fin n) (i j : ℕ) : Prop :=
  ∃ m, i < m ∧ m < j ∧
    (automaton n).MTr (.hold a) (w.extract i m) .hub ∧
    (automaton n).MTr .hub (w.extract m j) (.hold b)

private theorem hold_mTr (a : Fin n) (u : List (Option (Fin n))) :
    (automaton n).MTr (.hold a) u (.hold a) := by
  induction u with
  | nil => exact LTS.MTr.refl
  | cons _ _ ih =>
    refine LTS.MTr.stepL ?_ ih
    rfl

private theorem crosses_of_edge {w : ωSequence (Option (Fin n))} {a b : Fin n}
    (h : RecurringPair w a b) (i : ℕ) : ∃ j, Crosses w a b i j := by
  obtain ⟨k, hik, ha, hb⟩ := frequently_atTop.mp h i
  refine ⟨k + 2, k + 1, by omega, by omega, ?_, ?_⟩
  · rw [extract_succ_right hik]
    have h : (automaton n).MTr (.hold a) [w k] .hub := by
      refine LTS.MTr.stepL ?_ .refl
      exact ha
    exact (hold_mTr a _).comp _ h
  · rw [show k + 2 = k + 1 + 1 by rfl, extract_succ_right (le_refl (k + 1)), extract_eq_nil]
    refine LTS.MTr.stepL ?_ .refl
    exact hb

private theorem Crosses.comp {w : ωSequence (Option (Fin n))} {a b c : Fin n} {i j k : ℕ}
    (h₁ : Crosses w a b i j) (h₂ : Crosses w b c j k) : Crosses w a c i k := by
  obtain ⟨m, him, hmj, h₁a, h₁b⟩ := h₁
  obtain ⟨m', hjm', hm'k, h₂a, h₂b⟩ := h₂
  refine ⟨m, him, by omega, h₁a, ?_⟩
  rw [← append_extract_extract (le_of_lt hmj) (show j ≤ k by omega),
    ← append_extract_extract (le_of_lt hjm') (le_of_lt hm'k)]
  exact h₁b.comp _ (h₂a.comp _ h₂b)

private theorem crosses_of_path {w : ωSequence (Option (Fin n))} {a b : Fin n}
    (h : TransGen (RecurringPair w) a b) (i : ℕ) : ∃ j, Crosses w a b i j := by
  induction h with
  | single h => exact crosses_of_edge h i
  | tail _ h ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨k, hk⟩ := crosses_of_edge h j
    exact ⟨k, hj.comp hk⟩

private theorem Crosses.exists_execution {w : ωSequence (Option (Fin n))} {a b : Fin n} {i j : ℕ}
    (h : Crosses w a b i j) :
    ∃ sl, (automaton n).Execution (.hold a) (w.extract i j) (.hold b) sl ∧
      ∃ k < j - i, sl[k]? = some .hub := by
  obtain ⟨m, him, hmj, ha, hb⟩ := h
  obtain ⟨sl, hsl⟩ := LTS.Execution.of_mTr ha
  obtain ⟨tl, htl⟩ := LTS.Execution.of_mTr hb
  have hlen : sl.length = m - i + 1 := by rw [hsl.length, length_extract]
  refine ⟨sl ++ tl.tail, ?_, m - i, by omega, ?_⟩
  · rw [← append_extract_extract him.le hmj.le]
    exact hsl.comp htl
  · rw [List.getElem?_append_left (by omega), getElem?_pos _ _ (by omega)]
    congr 1
    simpa only [length_extract] using hsl.last'

private theorem mem_of_cycle {w : ωSequence (Option (Fin n))} {a : Fin n}
    (h : TransGen (RecurringPair w) a a) : w ∈ language (automaton n) := by
  classical
  choose next hn using crosses_of_path h
  let cut : ℕ → ℕ := Nat.rec 0 (fun _ i => next i)
  have hc (j : ℕ) : Crosses w a a (cut j) (cut (j + 1)) := hn (cut j)
  have hm : StrictMono cut := strictMono_nat_of_lt_succ fun j => by
    obtain ⟨m, h₁, h₂, -⟩ := hc j
    exact h₁.trans h₂
  let pieces := w.toSegs cut
  have hpos (j : ℕ) : 0 < (pieces j).length := by
    simpa [pieces, toSegs, Nat.sub_pos_iff_lt] using hm (Nat.lt_succ_self j)
  have hex j := (hc j).exists_execution
  choose sl hs hvisit using hex
  obtain ⟨ss, hrun, hseg⟩ := LTS.OmegaExecution.flatten_execution
    (ts := const (State.hold a)) (μls := pieces) hs hpos
  have hflat : pieces.flatten = w := strictMono_flatten hm rfl w
  have getSeg (j k : ℕ) (hk : k < (pieces j).length) :
      some (ss (pieces.cumLen j + k)) = (sl j)[k]? := by
    have he := congrArg (fun l : List (State n) => l[k]?) (hseg j)
    change (ss.extract (pieces.cumLen j) (pieces.cumLen (j + 1)))[k]? =
      ((sl j).take (pieces j).length)[k]? at he
    have hk' : k < pieces.cumLen (j + 1) - pieces.cumLen j := by
      simpa only [cumLen_succ, Nat.add_sub_cancel_left] using hk
    rw [getElem?_pos _ _ (by simpa only [length_extract] using hk'), get_extract hk',
      List.getElem?_take_of_lt hk] at he
    exact he
  have hhead : ss 0 = .hold a := by
    apply Option.some.inj
    have he := getSeg 0 0 (hpos 0)
    rw [getElem?_pos (sl 0) 0 (hs 0).length_ss_pos, (hs 0).start] at he
    simpa using he
  refine mem_language_iff.mpr ⟨ss, ⟨by simp [automaton, hhead], hflat ▸ hrun⟩, ?_⟩
  apply frequently_atTop.mpr
  intro j
  obtain ⟨k, hk, hv⟩ := hvisit j
  have hk' : k < (pieces j).length := by simpa [pieces, toSegs] using hk
  have he : ss (pieces.cumLen j + k) = .hub := Option.some.inj ((getSeg j k hk').trans hv)
  refine ⟨pieces.cumLen j + k, ?_, by simp [automaton, he]⟩
  exact (cumLen_strictMono hpos).le_apply.trans (Nat.le_add_right _ _)

/-- Michel's automaton accepts an infinite word exactly when its graph of recurring adjacent
numbered-letter pairs has a directed cycle of positive length (a loop counts as a cycle). -/
theorem mem_language_iff_recurringCycle {w : ωSequence (Option (Fin n))} :
    w ∈ language (automaton n) ↔ ∃ a, TransGen (RecurringPair w) a a :=
  ⟨cycle_of_mem, fun ⟨_, h⟩ => mem_of_cycle h⟩

/-- A permutation of the numbered letters followed by the delimiter. -/
def permutationBlock (σ : Equiv.Perm (Fin n)) : List (Option (Fin n)) :=
  List.ofFn (fun i => some (σ i)) ++ [none]

/-- The infinite word repeating a permutation block. -/
noncomputable def permutationWord (σ : Equiv.Perm (Fin n)) : ωSequence (Option (Fin n)) :=
  (const (permutationBlock σ)).flatten

@[simp] private theorem block_length (σ : Equiv.Perm (Fin n)) :
    (permutationBlock σ).length = n + 1 := by simp [permutationBlock]

private theorem block_letter (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (permutationBlock σ)[i.val]'(by simp) = some (σ i) := by
  unfold permutationBlock
  rw [List.getElem_append_left (by simp), List.getElem_ofFn]

private theorem block_delimiter (σ : Equiv.Perm (Fin n)) :
    (permutationBlock σ)[n]'(by simp) = none := by
  unfold permutationBlock
  rw [List.getElem_append_right (by simp)]
  simp

private theorem repeat_get {α : Type*} [Inhabited α] (v : List α) (k : ℕ) {i : ℕ}
    (hi : i < v.length) : (const v).flatten (k * v.length + i) = v[i] := by
  have hlen (m : ℕ) : (const v).cumLen m = m * v.length := by
    induction m with
    | zero => simp
    | succ m ih => rw [cumLen_succ, ih, get_const, Nat.succ_mul]
  rw [← hlen]
  exact flatten_get_add (const v) hi fun _ => Nat.zero_lt_of_lt hi

private theorem index_of_numbered_letter (σ : Equiv.Perm (Fin n)) {i : ℕ} {a : Fin n}
    (hi : i < (permutationBlock σ).length) (h : (permutationBlock σ)[i] = some a) :
    ∃ hin : i < n, σ ⟨i, hin⟩ = a := by
  by_cases hin : i < n
  · exact ⟨hin, Option.some.inj ((block_letter σ ⟨i, hin⟩).symm.trans h)⟩
  · have he : i = n := by simp at hi; omega
    subst i
    rw [block_delimiter] at h
    cases h

private theorem permutation_pair_increases (σ : Equiv.Perm (Fin n)) {a b : Fin n}
    (h : RecurringPair (permutationWord σ) a b) : σ.symm a < σ.symm b := by
  obtain ⟨k, _, ha, hb⟩ := frequently_atTop.mp h 0
  let i := k % (n + 1)
  let m := k / (n + 1)
  have hi : i < n + 1 := Nat.mod_lt _ (by omega)
  have hk : m * (n + 1) + i = k := Nat.div_add_mod' k (n + 1)
  have he (j : ℕ) (hj : j < n + 1) :
      permutationWord σ (m * (n + 1) + j) = (permutationBlock σ)[j]'(by simpa using hj) := by
    simpa [permutationWord] using repeat_get (permutationBlock σ) m (by simpa using hj)
  rw [← hk, he i hi] at ha
  obtain ⟨hin, hea⟩ := index_of_numbered_letter σ (by simpa using hi) ha
  have hj : i + 1 < n + 1 := by omega
  rw [← hk, Nat.add_assoc, he (i + 1) hj] at hb
  obtain ⟨hjn, heb⟩ := index_of_numbered_letter σ (by simpa using hj) hb
  rw [← hea, ← heb, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact Fin.lt_def.mpr (Nat.lt_succ_self i)

/-- Delimited permutation words are rejected by the Michel witness: every recurring pair
increases strictly in the order of the permutation. -/
theorem permutationWord_not_mem (σ : Equiv.Perm (Fin n)) :
    permutationWord σ ∉ language (automaton n) := by
  intro h
  obtain ⟨a, ha⟩ := mem_language_iff_recurringCycle.mp h
  have path : ∀ {x y}, TransGen (RecurringPair (permutationWord σ)) x y → σ.symm x < σ.symm y := by
    intro x y hxy
    induction hxy with
    | single h => exact permutation_pair_increases σ h
    | tail _ h ih => exact ih.trans (permutation_pair_increases σ h)
  exact (lt_irrefl _) (path ha)

private theorem block_in_extract (σ : Equiv.Perm (Fin n)) {i j m : ℕ}
    (hi : i ≤ m * (n + 1)) (hj : m * (n + 1) + (n + 1) ≤ j) :
    (permutationBlock σ).IsInfix ((permutationWord σ).extract i j) := by
  refine List.infix_iff_getElem?.mpr ⟨m * (n + 1) - i, by simp; omega, fun k hk => ?_⟩
  have hk' : k + (m * (n + 1) - i) < j - i := by simp at hk; omega
  rw [List.getElem?_eq_getElem (by simpa only [length_extract] using hk'), get_extract hk',
    show i + (k + (m * (n + 1) - i)) = m * (n + 1) + k by omega]
  simpa [permutationWord] using repeat_get (permutationBlock σ) m hk

private theorem recurring_of_block {v : List (Option (Fin n))} (u : List (Option (Fin n)))
    {σ : Equiv.Perm (Fin n)} (h : (permutationBlock σ).IsInfix v)
    (i j : Fin n) (hij : j.val = i.val + 1) :
    RecurringPair (u ++ω (const v).flatten) (σ i) (σ j) := by
  obtain ⟨o, ho, hget⟩ := List.infix_iff_getElem?.mp h
  have hi : i.val < (permutationBlock σ).length := by simp
  have hj : j.val < (permutationBlock σ).length := by simp
  have hvi : i.val + o < v.length := by omega
  have hvj : j.val + o < v.length := by omega
  have gi : v[i.val + o] = some (σ i) := by
    have e := hget i.val hi
    rw [List.getElem?_eq_getElem hvi, block_letter σ i] at e
    exact Option.some.inj e
  have gj : v[j.val + o] = some (σ j) := by
    have e := hget j.val hj
    rw [List.getElem?_eq_getElem hvj, block_letter σ j] at e
    exact Option.some.inj e
  apply frequently_atTop.mpr
  intro m
  refine ⟨u.length + (m * v.length + (i.val + o)), ?_, ?_, ?_⟩
  · have hmul := Nat.le_mul_of_pos_right m (Nat.zero_lt_of_lt hvi)
    omega
  · rw [get_append_right, repeat_get v m hvi, gi]
  · rw [show u.length + (m * v.length + (i.val + o)) + 1 =
        u.length + (m * v.length + (j.val + o)) by omega,
      get_append_right, repeat_get v m hvj, gj]

private theorem forward_path {R : Fin n → Fin n → Prop} (σ : Equiv.Perm (Fin n))
    (edge : ∀ i j : Fin n, j.val = i.val + 1 → R (σ i) (σ j)) {i j : Fin n}
    (hij : i < j) : TransGen R (σ i) (σ j) := by
  have aux (d : ℕ) (hd : i.val + d + 1 < n) :
      TransGen R (σ i) (σ ⟨i.val + d + 1, hd⟩) := by
    induction d with
    | zero => exact .single (edge i _ rfl)
    | succ d ih => exact (ih (by omega)).tail (edge _ _ rfl)
  have h := aux (j.val - i.val - 1) (by omega)
  have he : (⟨i.val + (j.val - i.val - 1) + 1, by omega⟩ : Fin n) = j := by
    apply Fin.ext
    change i.val + (j.val - i.val - 1) + 1 = j.val
    omega
  rwa [he] at h

private theorem first_difference {σ τ : Equiv.Perm (Fin n)} (hne : σ ≠ τ) :
    ∃ i : Fin n, σ i ≠ τ i ∧ ∀ j < i, σ j = τ j := by
  classical
  have hex : ∃ k : ℕ, ∃ hk : k < n, σ ⟨k, hk⟩ ≠ τ ⟨k, hk⟩ := by
    by_contra! h
    exact hne (Equiv.ext fun i => h i.val i.isLt)
  obtain ⟨hk, hne'⟩ := Nat.find_spec hex
  refine ⟨⟨Nat.find hex, hk⟩, hne', fun j hj => ?_⟩
  by_contra h
  exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨j.isLt, h⟩)) hj

private theorem first_difference_lt {σ τ : Equiv.Perm (Fin n)} {i : Fin n}
    (hi : σ i ≠ τ i) (hfirst : ∀ j < i, σ j = τ j) : i < σ.symm (τ i) := by
  let j := σ.symm (τ i)
  have hj : σ j = τ i := σ.apply_symm_apply _
  by_contra! h
  rcases lt_or_eq_of_le h with hlt | he
  · have hji : j = i := τ.injective ((hfirst j hlt).symm.trans hj)
    exact (ne_of_lt hlt) hji
  · exact hi (he ▸ hj)

private theorem cycle_of_two_blocks {v : List (Option (Fin n))}
    (u : List (Option (Fin n))) {σ τ : Equiv.Perm (Fin n)} (hne : σ ≠ τ)
    (hσ : (permutationBlock σ).IsInfix v) (hτ : (permutationBlock τ).IsInfix v) :
    u ++ω (const v).flatten ∈ language (automaton n) := by
  obtain ⟨i, hi, hfirst⟩ := first_difference hne
  have hσpath := forward_path σ (recurring_of_block u hσ) (first_difference_lt hi hfirst)
  have hτpath := forward_path τ (recurring_of_block u hτ)
    (first_difference_lt hi.symm fun j hj => (hfirst j hj).symm)
  rw [Equiv.apply_symm_apply] at hσpath hτpath
  exact mem_of_cycle (hσpath.trans hτpath)

-- Base the glued lasso at the actual accepting visit, not at the shared state.
private theorem no_shared_recurring_state {Q : Type*} {B : Buchi Q (Option (Fin n))}
    (hB : language B = (language (automaton n))ᶜ)
    {σ τ : Equiv.Perm (Fin n)} (hne : σ ≠ τ) {rs ts : ωSequence Q}
    (hr : B.Run (permutationWord σ) rs) (ht : B.Run (permutationWord τ) ts)
    (ha : ∃ᶠ k in atTop, rs k ∈ B.accept) {q : Q}
    (hrq : ∃ᶠ k in atTop, rs k = q) (htq : ∃ᶠ k in atTop, ts k = q) : False := by
  obtain ⟨i, _, hi⟩ := frequently_atTop.mp hrq 0
  have hi' := Nat.le_mul_of_pos_right i (show 0 < n + 1 by omega)
  obtain ⟨j, hj, hjacc⟩ := frequently_atTop.mp ha (i * (n + 1) + (n + 1))
  obtain ⟨k, hk, hkq⟩ := frequently_atTop.mp hrq (j + 1)
  obtain ⟨l, _, hl⟩ := frequently_atTop.mp htq 0
  have hl' := Nat.le_mul_of_pos_right l (show 0 < n + 1 by omega)
  obtain ⟨m, hm, hmq⟩ := frequently_atTop.mp htq (l * (n + 1) + (n + 1))
  let u := (permutationWord σ).extract 0 j
  let r := (permutationWord σ).extract j k
  let s := (permutationWord τ).extract l m
  let t := (permutationWord σ).extract i j
  have hu : B.MTr (rs 0) u (rs j) := hr.trans.extract_mTr (Nat.zero_le j)
  have hr' : B.MTr (rs j) r q := hkq ▸ hr.trans.extract_mTr (show j ≤ k by omega)
  have hs : B.MTr q s q := by
    simpa only [hl, hmq] using ht.trans.extract_mTr (show l ≤ m by omega)
  have ht' : B.MTr q t (rs j) := hi ▸ hr.trans.extract_mTr (show i ≤ j by omega)
  have hv : B.MTr (rs j) ((r ++ s) ++ t) (rs j) := (hr'.comp _ hs).comp _ ht'
  have hvne : (r ++ s) ++ t ≠ [] := by
    have hlen : 0 < r.length := by simp [r, length_extract]; omega
    intro hz
    have := congrArg List.length hz
    simp only [List.length_append, List.length_nil] at this
    omega
  have hmem := lasso_mem_language hr.start hjacc hu hvne hv
  rw [hB] at hmem
  exact hmem (cycle_of_two_blocks u hne
    ((block_in_extract σ hi' hj).trans (List.suffix_append (r ++ s) t).isInfix)
    (((block_in_extract τ hl' hm).trans (List.suffix_append r s).isInfix).trans
      (List.prefix_append (r ++ s) t).isInfix))

/-- Every finite nondeterministic Büchi automaton recognizing the complement of the Michel
witness over `Option (Fin n)` has at least `n!` states. -/
theorem factorial_le_card_of_complement {Q : Type*} [Fintype Q]
    (B : Buchi Q (Option (Fin n))) (hB : language B = (language (automaton n))ᶜ) :
    n.factorial ≤ Fintype.card Q := by
  classical
  have hrun (σ : Equiv.Perm (Fin n)) :
      ∃ ss, B.Run (permutationWord σ) ss ∧ ∃ᶠ k in atTop, ss k ∈ B.accept := by
    apply mem_language_iff.mp
    rw [hB]
    exact permutationWord_not_mem σ
  choose ss hs ha using hrun
  have hrec (σ : Equiv.Perm (Fin n)) : ∃ q : Q, ∃ᶠ k in atTop, ss σ k = q := by
    obtain ⟨q, _, hq⟩ := frequently_in_finite_type.mp (ha σ)
    exact ⟨q, hq⟩
  choose q hq using hrec
  have hinj : Function.Injective q := by
    intro σ τ he
    by_contra hne
    exact no_shared_recurring_state hB hne (hs σ) (hs τ) (ha σ) (hq σ) (he ▸ hq τ)
  simpa only [Fintype.card_perm, Fintype.card_fin] using Fintype.card_le_of_injective q hinj

/-- **Michel's factorial lower bound.** For every `n : ℕ`, there is a nondeterministic Büchi
language over the `n` numbered letters and one delimiter, recognized with exactly `n + 2`
states, whose complement requires at least `n!` states in every finite nondeterministic Büchi
automaton. Thomas, *Languages, automata, and logic*, Theorem 5.8, states the bound for `n ≥ 1`;
the statement for every `n : ℕ` (including `n = 0`) is proved here. -/
theorem michel_lower_bound (n : ℕ) :
    ∃ A : Buchi (State n) (Option (Fin n)), Fintype.card (State n) = n + 2 ∧
      ∀ (Q : Type*) [Fintype Q] (B : Buchi Q (Option (Fin n))),
        language B = (language A)ᶜ → n.factorial ≤ Fintype.card Q :=
  ⟨automaton n, card_state n, fun _ _ B hB => factorial_le_card_of_complement B hB⟩

end Cslib.Automata.NA.Buchi.Michel
