/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Epistemic.ParameterizedAnnouncements
public import CSLibExt.Computability.Decidability.CounterMachines
public import CSLibExt.TheoryOfComputation.CounterMachineEquivalence
import Mathlib.Tactic

/-!
# Iterated public announcements simulate counter machines

For a counter-machine program whose registers are below `K` and an input `x`, a closed PPAL*
formula holds at some state of the complete structure on the propositions `p, c⁽⁰⁾, …, c⁽ᴷ⁻¹⁾`
exactly when the program halts on `x`. This is the reduction in the proof of Stan and Lin's
Theorem 4.5(2).

A word of length `L` encodes the configuration whose program counter is the one position where
`p` holds and whose counter `r` is the one position where `c⁽ʳ⁾` holds. The formula asserts that
the state encodes the initial configuration on `x` in a word longer than every program counter
that a run can reach, and then announces `φₘ`, that every proposition holds at exactly one
position, followed by `{φₜ!}^* ⊥`. The formula `φₜ` says that the current instruction exists and
that agent `0` considers its successor configuration possible, except that an increment at the
last position holds vacuously. Announcing `φₜ` again and again removes, one step at a time, the
encodings whose run halts; an encoding is removed after finitely many announcements exactly when
its run halts before a counter reaches the end of the word, and `{φₜ!}^* ⊥` says that the state is
removed.

## Main definitions

* `CounterEncoding.machineFormula`: the formula of a program and an input.

## Main results

* `CounterEncoding.satSet_machineFormula_nonempty_iff`: the formula holds at some state of the
  complete structure exactly when the program halts on the input.

## Implementation notes

The source encodes a two-counter machine with a final state, and its formula is
`p_{q₀} ∧ c⁽⁰⁾₀ ∧ c⁽¹⁾₀ ∧ {φₘ!}{φₜ!}^* ⊥`. Here the machines are the programs of
`Cslib.Decidability.CounterInstr`, with any number `K` of counters and halting when the program
counter leaves the program, and the formula also asserts `φₘ` and a position beyond every program
counter. Since announcements are vacuously true at states that do not satisfy the announced
formula, a word with two positions for `p` satisfies the source's formula for every machine; and a
word too short for the next program counter loses its successor and is removed although the run
goes on.

Public helpers: the variables `vz`, `vq`, `vy`, `vl`, `vw`, the formulas `exactlyOne`,
`wellFormed`, `keep`, `pNext`, `pJump`, `stepClause`, `stepFormula`, `initFormula`, the bounds
`jumpTarget` and `pcBound`, and `isClosed_machineFormula`. The register an instruction names is
`Cslib.CounterMachineEquivalenceWanted.instrReg`.

## References

* D. Stan and A. W. Lin, *Regular model checking approach to knowledge reasoning over
  parameterized systems*, Proceedings of the 20th International Conference on Autonomous Agents
  and Multiagent Systems (AAMAS 2021), IFAAMAS, 2021, 1254–1262; arXiv:2102.04361v3, proof of
  Theorem 4.5.
-/

@[expose] public section

namespace Cslib.Epistemic.Parameterized.CounterEncoding

open Cslib.Decidability ParamKripke
open Cslib.CounterMachineEquivalenceWanted (instrReg)

variable {K : ℕ}

/-! ### Programs -/

-- The jump target of an instruction, `0` for an increment or a decrement.
def jumpTarget : CounterInstr → ℕ
  | .jz _ q => q
  | _ => 0

-- A bound for every program counter a run reaches: the length plus the jump targets.
def pcBound (prog : List CounterInstr) : ℕ := prog.length + (prog.map jumpTarget).sum

/-! ### Formulas -/

-- The index variables: `vz` holds `0`, `vq` the program counter, `vy` and `vl` are auxiliary,
-- and `vw r` holds counter `r`.
abbrev vz : ℕ := 0

-- The program-counter variable.
abbrev vq : ℕ := 1

-- The auxiliary variable for the next program counter.
abbrev vy : ℕ := 2

-- The auxiliary variable for the next counter value.
abbrev vl : ℕ := 3

-- The variable of counter `r`.
abbrev vw (r : Fin K) : ℕ := 4 + r

-- The proposition `a` holds for exactly one agent: `∃ i, a_i ∧ ∀ j, a_j → j = i`.
def exactlyOne (a : Option (Fin K)) : Formula (Option (Fin K)) :=
  .ex 0 (.and (.atom a 0) (.all 1 (.imp (.atom a 1) (.eqAdd 1 0 0))))

-- `φₘ`: every proposition holds for exactly one agent.
def wellFormed : Formula (Option (Fin K)) :=
  .bigAnd ((none :: (List.finRange K).map some).map exactlyOne)

-- The counters other than `r` (all of them for `none`) are at their variables.
def keep (r : Option (Fin K)) : Formula (Option (Fin K)) :=
  .bigAnd ((List.finRange K).map fun r' => if some r' = r then .top else .atom (some r') (vw r'))

-- `p` holds at the position after the program counter.
def pNext : Formula (Option (Fin K)) := .ex vy (.and (.eqAdd vy vq 1) (.atom none vy))

-- `p` holds at position `q'`.
def pJump (q' : ℕ) : Formula (Option (Fin K)) := .ex vy (.and (.eqAdd vy vz q') (.atom none vy))

-- The successor clause of an instruction: agent `0` considers the successor configuration
-- possible; for an increment, only when the counter is not at the last position.
def stepClause : CounterInstr → Formula (Option (Fin K))
  | .inc r =>
    if h : r < K then
      .all vl (.imp (.eqAdd vl (vw ⟨r, h⟩) 1)
        (.poss vz (.and pNext (.and (.atom (some ⟨r, h⟩) vl) (keep (some ⟨r, h⟩))))))
    else .bot
  | .dec r =>
    if h : r < K then
      .or (.and (.eqZero (vw ⟨r, h⟩)) (.poss vz (.and pNext (keep none))))
        (.ex vl (.and (.eqAdd (vw ⟨r, h⟩) vl 1)
          (.poss vz (.and pNext (.and (.atom (some ⟨r, h⟩) vl) (keep (some ⟨r, h⟩)))))))
    else .bot
  | .jz r q' =>
    if h : r < K then
      .or (.and (.eqZero (vw ⟨r, h⟩)) (.poss vz (.and (pJump q') (keep none))))
        (.and (.not (.eqZero (vw ⟨r, h⟩))) (.poss vz (.and pNext (keep none))))
    else .bot

-- `φₜ`: the program counter is an instruction of `prog`, whose successor clause holds.
def stepFormula (prog : List CounterInstr) : Formula (Option (Fin K)) :=
  .ex vz (.and (.eqZero vz) (.ex vq (.exList ((List.finRange K).map vw)
    (.and (.atom none vq) (.and (.bigAnd ((List.finRange K).map fun r => .atom (some r) (vw r)))
      (.bigOr ((List.finRange prog.length).map fun k : Fin prog.length =>
        .and (.eqAdd vq vz k.val) (stepClause (prog.get k)))))))))

-- The initial configuration on input `x`, in a word with a position `pcBound prog`.
def initFormula [NeZero K] (prog : List CounterInstr) (x : ℕ) : Formula (Option (Fin K)) :=
  .ex vz (.and (.eqZero vz) (.and (.atom none vz)
    (.and (.ex vy (.and (.eqAdd vy vz x) (.atom (some 0) vy)))
      (.and (.bigAnd ((List.finRange K).map fun r => if r = 0 then .top else .atom (some r) vz))
        (.ex vy (.eqAdd vy vz (pcBound prog)))))))

/-- **The PPAL* formula of a counter machine.** Let $K \geq 1$, let $P$ be a counter-machine
program and $x \in \mathbb{N}$ an input. Over the propositions $p$ and $c^{(0)}, \dots,
c^{(K-1)}$, the formula of $P$ on $x$ is $\varphi_0 \wedge \varphi_m \wedge \{\varphi_m!\}
\{\varphi_t!\}^* \bot$, where: $\varphi_0$ says that $p$ and the $c^{(r)}$ with $r \geq 1$ hold
at position $0$, that $c^{(0)}$ holds at position $x$, and that position $b$ exists, $b$ being the
length of $P$ plus the sum of its jump targets; $\varphi_m$ says that every proposition holds at
exactly one position; and $\varphi_t$ says that, with $j$ the position of $p$ and $i_r$ that of
$c^{(r)}$, instruction $j$ of $P$ exists and agent $0$ considers possible the state where $p$ is
at the next program counter and each $c^{(r)}$ at the next value of counter $r$, as instruction
$j$ prescribes (an increment of counter $r$ moves $c^{(r)}$ to $i_r + 1$; a decrement to
$i_r - 1$, or leaves it at $0$; a jump to $q$ if counter $r$ is zero moves $p$ to $q$ when
$i_r = 0$ and to $j + 1$ otherwise), the condition holding by default for an increment with
$i_r + 1$ outside the word, and $\varphi_t$ failing at an instruction that names a register
$r \geq K$.

Source: introduced here, for the formula of D. Stan and A. W. Lin, *Regular model checking
approach to knowledge reasoning over parameterized systems*, AAMAS 2021, 1254–1262, proof of
Theorem 4.5 (numbering of arXiv:2102.04361v3, the version read), which is written there for
two-counter machines with a final state as $p_{q_0} \wedge c^{(0)}_0 \wedge c^{(1)}_0 \wedge
\{\varphi_m!\}\{\varphi_t!\}^* \bot$. -/
def machineFormula [NeZero K] (prog : List CounterInstr) (x : ℕ) : Formula (Option (Fin K)) :=
  .and (initFormula prog x) (.and wellFormed (.announce wellFormed (.star (stepFormula prog) .bot)))

-- The formula of a machine is closed.
theorem isClosed_machineFormula [NeZero K] (prog : List CounterInstr) (x : ℕ) :
    (machineFormula (K := K) prog x).IsClosed := by
  rw [Formula.IsClosed, ← Finset.subset_empty]
  have hkeep : ∀ (r : Option (Fin K)) {S : Finset ℕ}, (∀ r' : Fin K, vw r' ∈ S) →
      (keep r).freeVars ⊆ S := by
    intro r S hS
    simp only [keep, Formula.freeVars_subset_bigAnd, List.mem_map, List.mem_finRange, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
    intro r'
    split_ifs
    · exact Formula.freeVars_subset_top
    · exact Formula.freeVars_subset_atom.2 (hS r')
  have hclause : ∀ (ins : CounterInstr) {S : Finset ℕ}, vz ∈ S → vq ∈ S →
      (∀ r : Fin K, vw r ∈ S) → (stepClause (K := K) ins).freeVars ⊆ S := by
    intro ins S hz hq hw
    cases ins with
    | inc r =>
      simp only [stepClause]
      split_ifs
      · simp [pNext, hz, hq, hw, hkeep]
      · exact Formula.freeVars_subset_bot
    | dec r =>
      simp only [stepClause]
      split_ifs
      · simp [pNext, hz, hq, hw, hkeep]
      · exact Formula.freeVars_subset_bot
    | jz r q =>
      simp only [stepClause]
      split_ifs
      · simp [pNext, pJump, hz, hq, hw, hkeep]
      · exact Formula.freeVars_subset_bot
  have hite : ∀ (a : Fin K) {S : Finset ℕ}, vz ∈ S →
      (if a = 0 then .top else .atom (some a) vz : Formula (Option (Fin K))).freeVars ⊆ S := by
    intro a S h
    split_ifs <;> simp [h]
  have hwf : (wellFormed (K := K)).freeVars ⊆ ∅ := by
    refine Formula.freeVars_subset_bigAnd.2 fun φ hφ => ?_
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hφ
    simp only [exactlyOne, Formula.freeVars_subset_ex, Formula.freeVars_subset_and,
      Formula.freeVars_subset_atom, Formula.freeVars_subset_all, Formula.freeVars_subset_imp,
      Formula.freeVars_subset_eqAdd, Finset.mem_insert, true_or, or_true, and_self]
  simp only [machineFormula, initFormula, stepFormula, hwf,
    Formula.freeVars_subset_and, Formula.freeVars_subset_ex, Formula.freeVars_subset_announce,
    Formula.freeVars_subset_star, Formula.freeVars_subset_bot, Formula.freeVars_subset_exList,
    Formula.freeVars_subset_bigAnd, Formula.freeVars_subset_bigOr, Formula.freeVars_subset_eqZero,
    Formula.freeVars_subset_atom, Formula.freeVars_subset_eqAdd, Finset.mem_insert,
    Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, and_true,
    true_or, or_true, forall_exists_index, forall_apply_eq_imp_iff, hite, hclause, implies_true,
    exists_apply_eq_apply]

/-! ### Encoding configurations -/

-- The letter at position `k` of the word of a configuration with program counter `pc` and
-- counters `w`: `p` if `k = pc`, and `c⁽ʳ⁾` for each counter `r` at `k`.
private def letter (pc : ℕ) (w : Fin K → ℕ) (k : ℕ) : Finset (Option (Fin K)) :=
  (if k = pc then {none} else ∅) ∪
    (Finset.univ.filter fun r => w r = k).map ⟨some, Option.some_injective _⟩

-- The word of length `L` of a configuration.
private def enc (L pc : ℕ) (w : Fin K → ℕ) : List (Finset (Option (Fin K))) :=
  (List.range L).map (letter pc w)

-- The word of length `L` of a counter-machine state, its first `K` counters.
private def encC (L : ℕ) (c : CounterState) : List (Finset (Option (Fin K))) :=
  enc L c.pc fun r => c.regs r

@[simp] private theorem none_mem_letter {pc k : ℕ} {w : Fin K → ℕ} :
    none ∈ letter pc w k ↔ k = pc := by
  by_cases h : k = pc <;> simp [letter, h]

@[simp] private theorem some_mem_letter {pc k : ℕ} {w : Fin K → ℕ} {r : Fin K} :
    some r ∈ letter pc w k ↔ w r = k := by
  by_cases h : k = pc <;> simp [letter, h]

@[simp] private theorem length_enc (L pc : ℕ) (w : Fin K → ℕ) : (enc L pc w).length = L := by
  simp [enc]

private theorem getElem?_enc (L pc k : ℕ) (w : Fin K → ℕ) :
    (enc L pc w)[k]? = if k < L then some (letter pc w k) else none := by
  by_cases h : k < L <;> simp [enc, h]

-- The proposition `p` holds for agent `i` at the word of a configuration exactly at its program
-- counter, inside the word.
private theorem valuation_enc_none {L pc i : ℕ} {w : Fin K → ℕ} :
    (complete (Option (Fin K))).valuation (enc L pc w) (none, i) ↔ i < L ∧ i = pc := by
  change (∃ a, (enc L pc w)[i]? = some a ∧ none ∈ a) ↔ _
  rw [getElem?_enc]
  by_cases h : i < L <;> simp [h]

-- The proposition `c⁽ʳ⁾` holds for agent `i` exactly at counter `r`, inside the word.
private theorem valuation_enc_some {L pc i : ℕ} {w : Fin K → ℕ} {r : Fin K} :
    (complete (Option (Fin K))).valuation (enc L pc w) (some r, i) ↔ i < L ∧ w r = i := by
  change (∃ a, (enc L pc w)[i]? = some a ∧ some r ∈ a) ↔ _
  rw [getElem?_enc]
  by_cases h : i < L <;> simp [h]

/-! ### The complete structure on the propositions of a machine -/

section Complete

variable {P : List (Finset (Option (Fin K))) → Prop} {s t : List (Finset (Option (Fin K)))}
  {μ : ℕ → ℕ}

@[simp] private theorem size_complete : (complete (Option (Fin K))).size s = s.length := rfl

-- The variables are distinct.
@[simp] private theorem vw_ne_vz (r : Fin K) : vw r ≠ vz := by unfold vw vz; omega
@[simp] private theorem vw_ne_vq (r : Fin K) : vw r ≠ vq := by unfold vw vq; omega
@[simp] private theorem vw_ne_vy (r : Fin K) : vw r ≠ vy := by unfold vw vy; omega
@[simp] private theorem vw_ne_vl (r : Fin K) : vw r ≠ vl := by unfold vw vl; omega
private theorem satIn_exactlyOne (a : Option (Fin K)) :
    (complete (Option (Fin K))).SatIn P (exactlyOne a) s μ ↔
      ∃ n < s.length, (complete (Option (Fin K))).valuation s (a, n) ∧
        ∀ m < s.length, (complete (Option (Fin K))).valuation s (a, m) → m = n := by
  simp [exactlyOne]

-- The states where every proposition holds for exactly one agent are the words of
-- configurations.
private theorem satIn_wellFormed_iff :
    (complete (Option (Fin K))).SatIn P wellFormed s μ ↔
      ∃ pc w, pc < s.length ∧ (∀ r, w r < s.length) ∧ s = enc s.length pc w := by
  have hwf : (complete (Option (Fin K))).SatIn P wellFormed s μ ↔
      (complete (Option (Fin K))).SatIn P (exactlyOne none) s μ ∧
        ∀ r : Fin K, (complete (Option (Fin K))).SatIn P (exactlyOne (some r)) s μ := by
    simp [wellFormed]
  rw [hwf]
  simp only [satIn_exactlyOne]
  constructor
  · rintro ⟨⟨pc, hpc, hp, hpu⟩, hw⟩
    choose w hw1 hw2 hw3 using hw
    refine ⟨pc, w, hpc, hw1, List.ext_getElem? fun k => ?_⟩
    rw [getElem?_enc]
    by_cases hk : k < s.length
    · simp only [hk, ↓reduceIte, List.getElem?_eq_getElem hk, Option.some.injEq]
      ext a
      cases a with
      | none =>
        rw [none_mem_letter]
        constructor
        · intro ha
          exact hpu k hk ⟨s[k], List.getElem?_eq_getElem hk, ha⟩
        · rintro rfl
          obtain ⟨b, hb, hnb⟩ := hp
          rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hb
          exact hb ▸ hnb
      | some r =>
        rw [some_mem_letter]
        constructor
        · intro ha
          exact (hw3 r k hk ⟨s[k], List.getElem?_eq_getElem hk, ha⟩).symm
        · rintro rfl
          obtain ⟨b, hb, hnb⟩ := hw2 r
          rw [List.getElem?_eq_getElem hk, Option.some.injEq] at hb
          exact hb ▸ hnb
    · simp only [hk, ↓reduceIte, List.getElem?_eq_none (Nat.le_of_not_lt hk)]
  · rintro ⟨pc, w, hpc, hw, hs⟩
    rw [hs]
    simp only [length_enc, valuation_enc_none, valuation_enc_some]
    refine ⟨⟨pc, hpc, ⟨hpc, rfl⟩, fun m _ hm => hm.2⟩, fun r => ⟨w r, hw r, ⟨hw r, rfl⟩,
      fun m _ hm => hm.2.symm⟩⟩

-- `pNext` holds at the word of a configuration with program counter `pc'` exactly when `pc'`
-- is the position after the program-counter variable.
private theorem satIn_pNext_enc {L pc' : ℕ} {w' : Fin K → ℕ} (hq : μ vq + 1 < L) :
    (complete (Option (Fin K))).SatIn P pNext (enc L pc' w') μ ↔ pc' = μ vq + 1 := by
  have h : ∀ n, Function.update μ vy n vq = μ vq := fun n => Function.update_of_ne (by decide) _ _
  simp only [pNext, satIn_ex, satIn_and, satIn_eqAdd, satIn_atom, size_complete, length_enc,
    Function.update_self, valuation_enc_none, h]
  constructor
  · rintro ⟨n, -, rfl, -, h⟩
    exact h.symm
  · rintro rfl
    exact ⟨_, hq, rfl, hq, rfl⟩

-- `pJump q'` holds at the word of a configuration with program counter `pc'` exactly when
-- `pc' = q'`, for `q'` inside the word.
private theorem satIn_pJump_enc {L pc' q' : ℕ} {w' : Fin K → ℕ} (hz : μ vz = 0) (hq : q' < L) :
    (complete (Option (Fin K))).SatIn P (pJump q') (enc L pc' w') μ ↔ pc' = q' := by
  have h : ∀ n, Function.update μ vy n vz = μ vz := fun n => Function.update_of_ne (by decide) _ _
  simp only [pJump, satIn_ex, satIn_and, satIn_eqAdd, satIn_atom, size_complete, length_enc,
    Function.update_self, valuation_enc_none, h, hz, zero_add]
  constructor
  · rintro ⟨n, -, rfl, -, h⟩
    exact h.symm
  · rintro rfl
    exact ⟨_, hq, rfl, hq, rfl⟩

-- `keep r` holds at the word of a configuration with counters `w'` exactly when every counter
-- other than `r` is at its variable.
private theorem satIn_keep_enc {L pc' : ℕ} {w' : Fin K → ℕ} (r : Option (Fin K))
    (hw : ∀ r' : Fin K, μ (vw r') < L) :
    (complete (Option (Fin K))).SatIn P (keep r) (enc L pc' w') μ ↔
      ∀ r', some r' ≠ r → w' r' = μ (vw r') := by
  simp only [keep, satIn_bigAnd, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine forall_congr' fun r' => ?_
  by_cases h : some r' = r
  · simp [h]
  · simp only [h, ↓reduceIte, satIn_atom, valuation_enc_some, ne_eq, not_false_eq_true,
      true_implies]
    exact ⟨fun h' => h'.2, fun h' => ⟨hw r', h'⟩⟩

-- Agent `0` considers possible a well-formed state that satisfies `target` exactly when the
-- word of the one configuration satisfying it is a state of the substructure.
private theorem satIn_poss_enc
    (hP : ∀ t, P t → ∃ pc w, pc < t.length ∧ (∀ r, w r < t.length) ∧ t = enc t.length pc w)
    {L pc : ℕ} {w : Fin K → ℕ} (hz : μ vz = 0)
    (target : Formula (Option (Fin K))) (pc' : ℕ) (w' : Fin K → ℕ) (hpc' : pc' < L)
    (hw' : ∀ r, w' r < L)
    (htarget : ∀ pc'' w'', pc'' < L → (∀ r, w'' r < L) →
      ((complete (Option (Fin K))).SatIn P target (enc L pc'' w'') μ ↔ pc'' = pc' ∧ w'' = w')) :
    (complete (Option (Fin K))).SatIn P (.poss vz target) (enc L pc w) μ ↔
      P (enc L pc' w') := by
  rw [satIn_poss, hz]
  constructor
  · rintro ⟨t, hPt, ⟨-, hlen⟩, ht⟩
    rw [length_enc] at hlen
    obtain ⟨pc'', w'', h1, h2, ht'⟩ := hP t hPt
    rw [hlen] at h1 h2 ht'
    rw [ht'] at ht hPt
    obtain ⟨rfl, rfl⟩ := (htarget pc'' w'' h1 h2).1 ht
    exact hPt
  · intro h
    refine ⟨enc L pc' w', h, ⟨by rw [length_enc]; omega, by simp⟩, ?_⟩
    exact (htarget pc' w' hpc' hw').2 ⟨rfl, rfl⟩

-- The successor with the program counter advanced and every counter kept.
private theorem satIn_next_keep_enc {L pc'' : ℕ} {w'' : Fin K → ℕ} (hq : μ vq + 1 < L)
    (hw : ∀ r : Fin K, μ (vw r) < L) :
    (complete (Option (Fin K))).SatIn P (.and pNext (keep none)) (enc L pc'' w'') μ ↔
      pc'' = μ vq + 1 ∧ w'' = fun r => μ (vw r) := by
  rw [satIn_and, satIn_pNext_enc hq, satIn_keep_enc none hw]
  simp [funext_iff]

-- The successor with the program counter at a jump target and every counter kept.
private theorem satIn_jump_keep_enc {L pc'' q' : ℕ} {w'' : Fin K → ℕ} (hz : μ vz = 0) (hq : q' < L)
    (hw : ∀ r : Fin K, μ (vw r) < L) :
    (complete (Option (Fin K))).SatIn P (.and (pJump q') (keep none)) (enc L pc'' w'') μ ↔
      pc'' = q' ∧ w'' = fun r => μ (vw r) := by
  rw [satIn_and, satIn_pJump_enc hz hq, satIn_keep_enc none hw]
  simp [funext_iff]

-- The successor with the program counter advanced and counter `r` at the variable `vl`.
private theorem satIn_next_set_enc {L pc'' : ℕ} {w'' : Fin K → ℕ} (r : Fin K) (hq : μ vq + 1 < L)
    (hl : μ vl < L) (hw : ∀ r : Fin K, μ (vw r) < L) :
    (complete (Option (Fin K))).SatIn P (.and pNext (.and (.atom (some r) vl) (keep (some r))))
        (enc L pc'' w'') μ ↔
      pc'' = μ vq + 1 ∧ w'' = Function.update (fun r' => μ (vw r')) r (μ vl) := by
  rw [satIn_and, satIn_and, satIn_pNext_enc hq, satIn_keep_enc (some r) hw, satIn_atom,
    valuation_enc_some]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨-, h1⟩, h2⟩
    funext r'
    by_cases h : r' = r
    · subst h
      simp [h1]
    · simp [h, h2 r' (by simpa using h)]
  · rintro rfl
    refine ⟨⟨hl, by simp⟩, fun r' h => ?_⟩
    simp [show r' ≠ r by simpa using h]

end Complete

/-! ### One step of a machine -/

-- The current instruction increments a counter at the last position of a word of length `L`.
private def Overflow (prog : List CounterInstr) (L : ℕ) (c : CounterState) : Prop :=
  ∃ r, prog[c.pc]? = some (.inc r) ∧ c.regs r + 1 = L

-- A state fits in words of length `L`: its program counter and first `K` counters are below `L`.
private def Fits (K L : ℕ) (c : CounterState) : Prop := c.pc < L ∧ ∀ r : Fin K, c.regs r < L

private theorem length_encC (L : ℕ) (c : CounterState) : (encC (K := K) L c).length = L :=
  length_enc _ _ _

-- The word of a state with one counter changed.
private theorem encC_update (L pc : ℕ) (regs : ℕ → ℕ) {r : ℕ} (hr : r < K) (v : ℕ) :
    encC L { pc := pc, regs := Function.update regs r v } =
      enc L pc (Function.update (fun r' : Fin K => regs r') ⟨r, hr⟩ v) := by
  simp only [encC]
  congr 1
  funext r'
  by_cases h : r' = ⟨r, hr⟩
  · subst h
    simp
  · rw [Function.update_of_ne h, Function.update_of_ne (fun e => h (Fin.ext e))]

-- The successor clause of the current instruction holds at the word of a state exactly when
-- the instruction overflows or the word of the next state is a state of the substructure.
private theorem satIn_stepClause_encC {P : List (Finset (Option (Fin K))) → Prop}
    (hP : ∀ t, P t → ∃ pc w, pc < t.length ∧ (∀ r, w r < t.length) ∧ t = enc t.length pc w)
    {prog : List CounterInstr} {c : CounterState} {ins : CounterInstr}
    (hk : prog[c.pc]? = some ins) (hreg : instrReg ins < K) {L : ℕ} (hfit : Fits K L c)
    (hnext : c.pc + 1 < L) (hjump : jumpTarget ins < L) {ν : ℕ → ℕ} (hz : ν vz = 0)
    (hq : ν vq = c.pc) (hw : ∀ r : Fin K, ν (vw r) = c.regs r) :
    (complete (Option (Fin K))).SatIn P (stepClause ins) (encC L c) ν ↔
      Overflow prog L c ∨ P (encC L (counterStep prog c)) := by
  obtain ⟨-, hregL⟩ := hfit
  have hu1 : ∀ n (r : Fin K), Function.update ν vl n (vw r) = c.regs r := fun n r => by
    rw [Function.update_of_ne (vw_ne_vl r), hw]
  have hu2 : ∀ n, Function.update ν vl n vq = c.pc := fun n => by
    rw [Function.update_of_ne (by decide), hq]
  have hu3 : ∀ n, Function.update ν vl n vz = 0 := fun n => by
    rw [Function.update_of_ne (by decide), hz]
  have hu4 : ∀ n, Function.update ν vl n vl = n := fun n => Function.update_self _ _ _
  -- Agent `0` considers possible the successor with counter `r` at `n`.
  have hset : ∀ (r : Fin K) (n : ℕ), n < L →
      ((complete (Option (Fin K))).SatIn P
          (.poss vz (.and pNext (.and (.atom (some r) vl) (keep (some r)))))
          (encC L c) (Function.update ν vl n) ↔
        P (enc L (c.pc + 1) (Function.update (fun r' : Fin K => c.regs r') r n))) := by
    intro r n hn
    rw [encC]
    refine satIn_poss_enc hP (hu3 n) _ _ _ hnext (fun r' => ?_) (fun pc'' w'' _ _ => ?_)
    · by_cases h : r' = r
      · subst h
        simpa using hn
      · simpa [h] using hregL r'
    · rw [satIn_next_set_enc r (by rw [hu2]; exact hnext) (by rw [hu4]; exact hn)
        (fun r' => by rw [hu1]; exact hregL r')]
      simp only [hu1, hu2, hu4]
  -- Agent `0` considers possible the successor with every counter kept.
  have hkeep : ∀ pc' : ℕ, pc' < L →
      ((complete (Option (Fin K))).SatIn P
          (if pc' = c.pc + 1 then .poss vz (.and pNext (keep none))
            else .poss vz (.and (pJump pc') (keep none))) (encC L c) ν ↔
        P (enc L pc' (fun r' : Fin K => c.regs r'))) := by
    intro pc' hpc'
    have hwL : ∀ r : Fin K, ν (vw r) < L := fun r => by rw [hw]; exact hregL r
    rw [encC]
    split_ifs with h
    · subst h
      refine satIn_poss_enc hP hz _ _ _ hnext hregL (fun pc'' w'' _ _ => ?_)
      rw [satIn_next_keep_enc (by rw [hq]; exact hnext) hwL, hq]
      simp only [hw]
    · refine satIn_poss_enc hP hz _ _ _ hpc' hregL (fun pc'' w'' _ _ => ?_)
      rw [satIn_jump_keep_enc hz hpc' hwL]
      simp only [hw]
  have hnextP : (complete (Option (Fin K))).SatIn P (.poss vz (.and pNext (keep none)))
      (encC L c) ν ↔ P (enc L (c.pc + 1) (fun r' : Fin K => c.regs r')) := by
    simpa using hkeep (c.pc + 1) hnext
  cases ins with
  | inc r =>
    have hr : r < K := hreg
    have hov : Overflow prog L c ↔ c.regs r + 1 = L := by
      simp [Overflow, hk]
    have hstep : counterStep prog c =
        { pc := c.pc + 1, regs := Function.update c.regs r (c.regs r + 1) } := by
      simp [counterStep, hk]
    have hcr : c.regs r < L := hregL ⟨r, hr⟩
    simp only [stepClause, hr, ↓reduceDIte, satIn_all, satIn_imp, satIn_eqAdd, size_complete,
      length_encC, hov, hu1, hu4, hstep, encC_update L _ _ hr]
    by_cases hL : c.regs r + 1 = L
    · simp only [hL, true_or, iff_true]
      intro n hn h
      omega
    · simp only [hL, false_or]
      have hlt : c.regs r + 1 < L := by omega
      constructor
      · intro h
        exact (hset ⟨r, hr⟩ _ hlt).1 (h _ hlt rfl)
      · rintro h n - rfl
        exact (hset ⟨r, hr⟩ _ hlt).2 h
  | dec r =>
    have hr : r < K := hreg
    have hov : ¬ Overflow prog L c := by
      simp [Overflow, hk]
    have hstep : counterStep prog c =
        { pc := c.pc + 1, regs := Function.update c.regs r (c.regs r - 1) } := by
      simp [counterStep, hk]
    simp only [stepClause, hr, ↓reduceDIte, satIn_or, satIn_and, satIn_eqZero, satIn_ex,
      satIn_eqAdd, size_complete, length_encC, hov, false_or, hw, hu1, hu4, hstep,
      encC_update L _ _ hr, hnextP]
    rcases Nat.eq_zero_or_eq_succ_pred (c.regs r) with h0 | hpos
    · have : Function.update (fun r' : Fin K => c.regs r') ⟨r, hr⟩ (c.regs r - 1) =
          fun r' : Fin K => c.regs r' := Function.update_eq_self_iff.2 (by simp [h0])
      rw [this]
      simp only [h0, true_and]
      constructor
      · rintro (h | ⟨n, -, hn, -⟩)
        · exact h
        · omega
      · exact Or.inl
    · have hne : c.regs r ≠ 0 := by omega
      simp only [hne, false_and, false_or]
      constructor
      · rintro ⟨n, hn, hn', h⟩
        have : n = c.regs r - 1 := by omega
        subst this
        exact (hset ⟨r, hr⟩ _ hn).1 h
      · intro h
        have hn : c.regs r - 1 < L := by have := hregL ⟨r, hr⟩; simp at this; omega
        exact ⟨c.regs r - 1, hn, by omega, (hset ⟨r, hr⟩ _ hn).2 h⟩
  | jz r q' =>
    have hr : r < K := hreg
    have hq' : q' < L := hjump
    have hov : ¬ Overflow prog L c := by
      simp [Overflow, hk]
    have hstep : counterStep prog c =
        { pc := if c.regs r = 0 then q' else c.pc + 1, regs := c.regs } := by
      simp [counterStep, hk]
    simp only [stepClause, hr, ↓reduceDIte, satIn_or, satIn_and, satIn_eqZero, satIn_not,
      hov, false_or, hw, hstep, hnextP]
    by_cases h0 : c.regs r = 0
    · simp only [h0, true_and, ↓reduceIte, not_true_eq_false, false_and, or_false]
      have := hkeep q' hq'
      by_cases hq1 : q' = c.pc + 1
      · subst hq1
        simp only [↓reduceIte] at this
        rw [encC]
        constructor
        · intro h
          refine (satIn_poss_enc hP hz _ _ _ hq' hregL (fun pc'' w'' _ _ => ?_)).1 h
          rw [satIn_jump_keep_enc hz hq' (fun r => by rw [hw]; exact hregL r)]
          simp only [hw]
        · intro h
          refine (satIn_poss_enc hP hz _ _ _ hq' hregL (fun pc'' w'' _ _ => ?_)).2 h
          rw [satIn_jump_keep_enc hz hq' (fun r => by rw [hw]; exact hregL r)]
          simp only [hw]
      · simp only [hq1, ↓reduceIte] at this
        rw [encC] at this ⊢
        exact this
    · simp only [h0, false_and, false_or, not_false_eq_true, true_and, ↓reduceIte]
      rw [encC]

-- Every jump target and every program counter after an instruction is below `pcBound`.
private theorem jumpTarget_le_pcBound {prog : List CounterInstr} {ins : CounterInstr}
    (h : ins ∈ prog) :
    jumpTarget ins ≤ pcBound prog :=
  (List.le_sum_of_mem (List.mem_map_of_mem h)).trans (Nat.le_add_left _ _)

private theorem length_le_pcBound (prog : List CounterInstr) : prog.length ≤ pcBound prog :=
  Nat.le_add_right _ _

-- `φₜ` holds at the word of a state exactly when the program counter is an instruction that
-- overflows or whose next state's word is a state of the substructure.
private theorem satIn_stepFormula_encC {P : List (Finset (Option (Fin K))) → Prop}
    (hP : ∀ t, P t → ∃ pc w, pc < t.length ∧ (∀ r, w r < t.length) ∧ t = enc t.length pc w)
    {prog : List CounterInstr} (hprog : ∀ ins ∈ prog, instrReg ins < K) {L : ℕ}
    (hL : pcBound prog < L) {c : CounterState} (hfit : Fits K L c) (μ : ℕ → ℕ) :
    (complete (Option (Fin K))).SatIn P (stepFormula prog) (encC L c) μ ↔
      c.pc < prog.length ∧ (Overflow prog L c ∨ P (encC L (counterStep prog c))) := by
  obtain ⟨hpcL, hregL⟩ := hfit
  have hmem : ∀ v, v ∈ (List.finRange K).map vw ↔ ∃ r : Fin K, vw r = v := by simp
  simp only [stepFormula, satIn_ex, satIn_and, satIn_eqZero, Function.update_self,
    size_complete, length_encC]
  constructor
  · rintro ⟨nz, -, rfl, nq, -, hex⟩
    obtain ⟨ν, hν1, -, hpq, hcs, hds⟩ := (satIn_exList _ _ _ _ _ _).1 hex
    have hz : ν vz = 0 := by
      rw [hν1 vz (by simp [hmem]), Function.update_of_ne (by decide), Function.update_self]
    have hq : ν vq = c.pc := by
      rw [satIn_atom, encC, valuation_enc_none] at hpq
      exact hpq.2
    have hw : ∀ r : Fin K, ν (vw r) = c.regs r := by
      intro r
      have := (satIn_bigAnd _ _ _ _ _).1 hcs _ (List.mem_map_of_mem (List.mem_finRange r))
      rw [satIn_atom, encC, valuation_enc_some] at this
      exact this.2.symm
    obtain ⟨φ, hφ, hsat⟩ := (satIn_bigOr _ _ _ _ _).1 hds
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hφ
    rw [satIn_and, satIn_eqAdd, hz, hq, zero_add] at hsat
    obtain ⟨hk, hcl⟩ := hsat
    have hpc : c.pc < prog.length := hk ▸ k.isLt
    have hget : prog[c.pc]? = some (prog.get k) := by
      rw [List.getElem?_eq_getElem hpc]
      simp [hk]
    have hins : prog.get k ∈ prog := List.get_mem _ _
    refine ⟨hpc, (satIn_stepClause_encC hP hget (hprog _ hins) ⟨hpcL, hregL⟩ ?_ ?_ hz hq hw).1
      hcl⟩
    · have := length_le_pcBound prog
      omega
    · exact lt_of_le_of_lt (jumpTarget_le_pcBound hins) hL
  · rintro ⟨hpc, h⟩
    let μ₁ := Function.update (Function.update μ vz 0) vq c.pc
    let ν : ℕ → ℕ := fun v => if h : 4 ≤ v ∧ v - 4 < K then c.regs (v - 4) else μ₁ v
    have hw : ∀ r : Fin K, ν (vw r) = c.regs r := by
      intro r
      have hc : 4 ≤ 4 + (r : ℕ) ∧ 4 + (r : ℕ) - 4 < K := ⟨by omega, by omega⟩
      simp only [ν, vw, hc, and_self, ↓reduceDIte]
      congr 1
      omega
    have hq : ν vq = c.pc := by
      have hc : ¬ (4 ≤ 1 ∧ 1 - 4 < K) := by omega
      simp only [ν, vq, μ₁, hc, ↓reduceDIte]
      exact Function.update_self _ _ _
    have hz : ν vz = 0 := by
      have hc : ¬ (4 ≤ 0 ∧ 0 - 4 < K) := by omega
      simp only [ν, vz, μ₁, hc, ↓reduceDIte]
      rw [Function.update_of_ne (by decide), Function.update_self]
    have hget : prog[c.pc]? = some (prog.get ⟨c.pc, hpc⟩) := by
      rw [List.getElem?_eq_getElem hpc]
      rfl
    have hins : prog.get ⟨c.pc, hpc⟩ ∈ prog := List.get_mem _ _
    refine ⟨0, by omega, rfl, c.pc, hpcL, (satIn_exList _ _ _ _ _ _).2 ⟨ν, fun v hv => ?_,
      fun v hv => ?_, ?_, ?_, ?_⟩⟩
    · have hc : ¬ (4 ≤ v ∧ v - 4 < K) := fun ⟨h4, hK⟩ =>
        hv ((hmem v).2 ⟨⟨v - 4, hK⟩, by simp only [vw]; omega⟩)
      simp only [ν, hc, ↓reduceDIte]
      rfl
    · obtain ⟨r, rfl⟩ := (hmem v).1 hv
      rw [hw, size_complete, length_encC]
      exact hregL r
    · rw [satIn_atom, hq, encC, valuation_enc_none]
      exact ⟨hpcL, rfl⟩
    · refine (satIn_bigAnd _ _ _ _ _).2 fun φ hφ => ?_
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hφ
      rw [satIn_atom, hw, encC, valuation_enc_some]
      exact ⟨hregL r, rfl⟩
    · refine (satIn_bigOr _ _ _ _ _).2 ⟨_, List.mem_map_of_mem (List.mem_finRange ⟨c.pc, hpc⟩),
        ?_⟩
      rw [satIn_and, satIn_eqAdd, hz, hq, zero_add]
      refine ⟨rfl, (satIn_stepClause_encC hP hget (hprog _ hins) ⟨hpcL, hregL⟩ ?_ ?_ hz hq
        hw).2 h⟩
      · have := length_le_pcBound prog
        omega
      · exact lt_of_le_of_lt (jumpTarget_le_pcBound hins) hL

/-! ### Runs -/

-- The state `c` lasts `n` more announcements of `φₜ` in words of length `L`: for `n + 1`, its
-- instruction exists, and it overflows or its next state lasts `n`.
private def Alive (prog : List CounterInstr) (L : ℕ) : ℕ → CounterState → Prop
  | 0, _ => True
  | n + 1, c => c.pc < prog.length ∧ (Overflow prog L c ∨ Alive prog L n (counterStep prog c))

private theorem Alive.of_succ {prog : List CounterInstr} {L : ℕ} :
    ∀ {n : ℕ} {c : CounterState}, Alive prog L (n + 1) c → Alive prog L n c
  | 0, _, _ => trivial
  | _ + 1, _, ⟨hpc, h⟩ => ⟨hpc, h.imp_right Alive.of_succ⟩

-- A step from a state that fits and does not overflow leads to a state that fits.
private theorem fits_counterStep {prog : List CounterInstr} (hprog : ∀ ins ∈ prog, instrReg ins < K)
    {L : ℕ} (hL : pcBound prog < L) {c : CounterState} (hfit : Fits K L c)
    (hpc : c.pc < prog.length) (hov : ¬ Overflow prog L c) : Fits K L (counterStep prog c) := by
  obtain ⟨-, hregL⟩ := hfit
  have hlen := length_le_pcBound prog
  have hget : prog[c.pc]? = some prog[c.pc] := List.getElem?_eq_getElem hpc
  have hins : prog[c.pc] ∈ prog := List.getElem_mem hpc
  have hjump := jumpTarget_le_pcBound hins
  have hreg := hprog _ hins
  generalize prog[c.pc] = ins at hget hins hjump hreg
  cases ins with
  | inc r =>
    have hcr : c.regs r + 1 ≠ L := fun h => hov ⟨r, hget, h⟩
    have hrL : c.regs r < L := hregL ⟨r, hreg⟩
    refine ⟨by simp [counterStep, hget]; omega, fun r' => ?_⟩
    simp only [counterStep, hget, Function.update_apply]
    split_ifs with h
    · omega
    · exact hregL r'
  | dec r =>
    refine ⟨by simp [counterStep, hget]; omega, fun r' => ?_⟩
    simp only [counterStep, hget, Function.update_apply]
    split_ifs with h
    · have := hregL r'; rw [h] at this; omega
    · exact hregL r'
  | jz r q =>
    refine ⟨?_, fun r' => by simpa [counterStep, hget] using hregL r'⟩
    simp only [counterStep, hget]
    simp only [jumpTarget] at hjump
    split_ifs <;> omega

-- The `k`-fold announcement of a formula before `⊥` holds at `s` exactly when `s` is gone
-- after `k` announcements.
private theorem iterAnnounce_false_iff {S : Type*} (satφ : (S → Prop) → S → Prop) (s : S) :
    ∀ (k : ℕ) (P : S → Prop), P s →
      (iterAnnounce satφ (fun _ => False) s k P ↔ ¬ (fun Q t => Q t ∧ satφ Q t)^[k] P s) := by
  have hdec : ∀ (k : ℕ) (Q : S → Prop) (t : S), (fun Q t => Q t ∧ satφ Q t)^[k] Q t → Q t := by
    intro k
    induction k with
    | zero => exact fun _ _ h => h
    | succ k ih =>
      intro Q t h
      rw [Function.iterate_succ_apply] at h
      exact (ih _ t h).1
  intro k
  induction k with
  | zero => intro P hP; simp [iterAnnounce, hP]
  | succ k ih =>
    intro P hP
    rw [Function.iterate_succ_apply]
    by_cases hs : satφ P s
    · change (satφ P s → _) ↔ _
      rw [ih _ ⟨hP, hs⟩]
      exact ⟨fun h => h hs, fun h _ => h⟩
    · change (satφ P s → _) ↔ _
      exact ⟨fun _ h => hs (hdec k _ s h).2, fun h hs' => absurd hs' hs⟩

-- A counter grows by at most one per step.
private theorem regs_counterStep_le (prog : List CounterInstr) (c : CounterState) (r : ℕ) :
    (counterStep prog c).regs r ≤ c.regs r + 1 := by
  unfold counterStep
  split
  · omega
  · simp only [Function.update_apply]
    split_ifs with h
    · subst h; omega
    · omega
  · simp only [Function.update_apply]
    split_ifs with h
    · subst h; omega
    · omega
  · dsimp only
    omega

private theorem regs_counterExecN_le (prog : List CounterInstr) (c : CounterState) (r : ℕ) :
    ∀ i, (counterExecN prog i c).regs r ≤ c.regs r + i
  | 0 => le_rfl
  | i + 1 => by
    rw [counterExecN, Function.iterate_succ_apply']
    have := regs_counterStep_le prog ((counterStep prog)^[i] c) r
    have := regs_counterExecN_le prog c r i
    rw [counterExecN] at this
    omega

-- A state that does not last `n` announcements has a halting run.
private theorem halts_of_not_alive {prog : List CounterInstr} {L : ℕ} :
    ∀ (n : ℕ) (c : CounterState), ¬ Alive prog L n c →
      ∃ t, prog.length ≤ (counterExecN prog t c).pc
  | 0, _, h => absurd trivial h
  | n + 1, c, h => by
    by_cases hpc : c.pc < prog.length
    · have h' : ¬ Alive prog L n (counterStep prog c) := fun h' => h ⟨hpc, Or.inr h'⟩
      obtain ⟨t, ht⟩ := halts_of_not_alive n _ h'
      exact ⟨t + 1, by rwa [counterExecN, Function.iterate_succ_apply]⟩
    · exact ⟨0, by simpa [counterExecN] using hpc⟩

-- A run that halts after `j` steps without overflowing before does not last `j + 1`
-- announcements.
private theorem not_alive_of_halts {prog : List CounterInstr} {L : ℕ} :
    ∀ (j : ℕ) (c : CounterState), prog.length ≤ (counterExecN prog j c).pc →
      (∀ i < j, ¬ Overflow prog L (counterExecN prog i c)) → ¬ Alive prog L (j + 1) c
  | 0, c, h, _, ⟨hpc, _⟩ => by simp [counterExecN] at h; omega
  | j + 1, c, h, hov, ⟨_, hor⟩ => by
    rcases hor with ho | ha
    · exact hov 0 (Nat.succ_pos _) ho
    · refine not_alive_of_halts j _ ?_ (fun i hi => ?_) ha
      · rwa [counterExecN, Function.iterate_succ_apply] at h
      · have := hov (i + 1) (by omega)
        rwa [counterExecN, Function.iterate_succ_apply] at this

-- After `n` announcements of `φₜ` from a substructure of words of configurations that holds
-- every word of length `L` of a state that fits, the word of a state that fits remains exactly
-- when the state lasts `n` announcements.
private theorem iterate_encC_iff {prog : List CounterInstr} (hprog : ∀ ins ∈ prog, instrReg ins < K)
    {L : ℕ} (hL : pcBound prog < L) (μ : ℕ → ℕ) {P₀ : List (Finset (Option (Fin K))) → Prop}
    (hP₀ : ∀ t, P₀ t → ∃ pc w, pc < t.length ∧ (∀ r, w r < t.length) ∧ t = enc t.length pc w)
    (hP₀' : ∀ c : CounterState, Fits K L c → P₀ (encC L c)) :
    ∀ (n : ℕ) (c : CounterState), Fits K L c →
      ((fun Q t => Q t ∧ (complete (Option (Fin K))).SatIn Q (stepFormula prog) t μ)^[n] P₀
        (encC L c) ↔ Alive prog L n c) := by
  set F : (List (Finset (Option (Fin K))) → Prop) → List (Finset (Option (Fin K))) → Prop :=
    fun Q t => Q t ∧ (complete (Option (Fin K))).SatIn Q (stepFormula prog) t μ
  have hdec : ∀ (n : ℕ) t, (F^[n] P₀) t → P₀ t := by
    intro n
    induction n with
    | zero => exact fun _ h => h
    | succ n ih =>
      intro t h
      rw [Function.iterate_succ_apply'] at h
      exact ih t h.1
  intro n
  induction n with
  | zero => intro c hc; exact ⟨fun _ => trivial, fun _ => hP₀' c hc⟩
  | succ n ih =>
    intro c hc
    rw [Function.iterate_succ_apply']
    change (F^[n] P₀) (encC L c) ∧
      (complete (Option (Fin K))).SatIn (F^[n] P₀) (stepFormula prog) (encC L c) μ ↔ _
    rw [ih c hc, satIn_stepFormula_encC (fun t ht => hP₀ t (hdec n t ht)) hprog hL hc μ]
    constructor
    · rintro ⟨-, hpc, hor⟩
      refine ⟨hpc, ?_⟩
      by_cases ho : Overflow prog L c
      · exact Or.inl ho
      · exact Or.inr ((ih _ (fits_counterStep hprog hL hc hpc ho)).1 (hor.resolve_left ho))
    · intro h
      refine ⟨Alive.of_succ h, h.1, ?_⟩
      by_cases ho : Overflow prog L c
      · exact Or.inl ho
      · exact Or.inr ((ih _ (fits_counterStep hprog hL hc h.1 ho)).2 (h.2.resolve_left ho))

/-! ### The formula of a machine -/

-- The initial clause holds at the word of a configuration exactly when it is the initial
-- configuration on `x`, in a word longer than `x` and `pcBound prog`.
private theorem satIn_initFormula_enc [NeZero K] {P : List (Finset (Option (Fin K))) → Prop}
    {prog : List CounterInstr} {x L pc : ℕ} {w : Fin K → ℕ} (μ : ℕ → ℕ) :
    (complete (Option (Fin K))).SatIn P (initFormula prog x) (enc L pc w) μ ↔
      pc = 0 ∧ x < L ∧ pcBound prog < L ∧ w = fun r : Fin K => (counterInit [x]).regs r := by
  have hzy : ∀ n m, Function.update (Function.update μ vz n) vy m vz = n := fun n m => by
    rw [Function.update_of_ne (by decide), Function.update_self]
  have hlist : ∀ ν : ℕ → ℕ, (complete (Option (Fin K))).SatIn P
      (.bigAnd ((List.finRange K).map fun r => if r = 0 then .top else .atom (some r) vz))
      (enc L pc w) ν ↔ ∀ r : Fin K, r ≠ 0 → ν vz < L ∧ w r = ν vz := by
    intro ν
    simp only [satIn_bigAnd, List.mem_map, List.mem_finRange, true_and, forall_exists_index,
      forall_apply_eq_imp_iff]
    refine forall_congr' fun r => ?_
    by_cases h : r = 0 <;> simp [h, valuation_enc_some]
  have hreg : ∀ r : Fin K, (counterInit [x]).regs r = if r = 0 then x else 0 := by
    intro r
    by_cases h : r = 0
    · subst h; simp [counterInit]
    · have : (r : ℕ) ≠ 0 := fun e => h (Fin.ext (by simpa using e))
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero this
      simp [counterInit, h, hk]
  simp only [initFormula, satIn_ex, satIn_and, satIn_eqZero, satIn_atom, satIn_eqAdd,
    size_complete, length_enc, Function.update_self, valuation_enc_none, valuation_enc_some, hzy,
    hlist]
  constructor
  · rintro ⟨n, hn, rfl, ⟨-, rfl⟩, ⟨m, hm, rfl, -, hw0⟩, hr, b, hb, rfl⟩
    refine ⟨rfl, by omega, by omega, funext fun r => ?_⟩
    rw [hreg]
    by_cases h : r = 0
    · subst h; simpa using hw0
    · simpa [h] using (hr r h).2
  · rintro ⟨rfl, hx, hb, rfl⟩
    refine ⟨0, by omega, rfl, ⟨by omega, rfl⟩, ⟨x, hx, by simp, hx, by simp [counterInit]⟩,
      fun r h => ⟨by omega, by simp [hreg, h]⟩, pcBound prog, hb, by simp⟩

/-- **Iterated public announcements simulate counter machines.** Let $K \geq 1$, let $P$ be a
counter-machine program whose instructions name only registers below $K$, and let
$x \in \mathbb{N}$. The PPAL* formula of $P$ on $x$ holds at some state of the complete structure
on the propositions $p, c^{(0)}, \dots, c^{(K-1)}$ if and only if $P$ halts on $x$: for some
number of steps from the initial state, whose program counter is $0$, whose register $0$ holds $x$
and whose other registers hold $0$, the program counter is at least the length of $P$.

Source: D. Stan and A. W. Lin, *Regular model checking approach to knowledge reasoning over
parameterized systems*, AAMAS 2021, 1254–1262, proof of Theorem 4.5 (numbering of
arXiv:2102.04361v3, the version read).

Source's version: two-counter machines with a final state, from the configuration with both
counters $0$, and the formula $p_{q_0} \wedge c^{(0)}_0 \wedge c^{(1)}_0 \wedge
\{\varphi_m!\}\{\varphi_t!\}^* \bot$, for which the equivalence fails. -/
theorem satSet_machineFormula_nonempty_iff [NeZero K] {prog : List CounterInstr}
    (hprog : ∀ ins ∈ prog, instrReg ins < K) (x : ℕ) :
    ((complete (Option (Fin K))).satSet (machineFormula prog x)).Nonempty ↔
      ∃ t, prog.length ≤ (counterExecN prog t (counterInit [x])).pc := by
  have hbot : ∀ (s : List (Finset (Option (Fin K)))) (μ : ℕ → ℕ),
      (fun Q => (complete (Option (Fin K))).SatIn Q .bot s μ) = fun _ => False :=
    fun s μ => funext fun Q => propext ⟨fun h => satIn_bot _ _ _ _ h, False.elim⟩
  have hfit₀ : ∀ L, x < L → Fits K L (counterInit [x]) := by
    intro L hx
    refine ⟨by simp [counterInit]; omega, fun r => ?_⟩
    have : (counterInit [x]).regs r ≤ x := by
      simp only [counterInit]
      rcases (r : ℕ) with _ | k <;> simp
    omega
  constructor
  · rintro ⟨s, hinit, hwf, hann⟩
    obtain ⟨pc, w, hpc, hw, hs⟩ := satIn_wellFormed_iff.1 hwf
    have hinit' := hinit
    rw [hs] at hinit'
    obtain ⟨rfl, hxL, hBL, rfl⟩ := (satIn_initFormula_enc _).1 hinit'
    have hsC : s = encC s.length (counterInit [x]) := hs
    have hfit := hfit₀ s.length hxL
    obtain ⟨k, hk⟩ := (satIn_star _ _ _ _ _ _).1 (hann hwf)
    rw [hbot] at hk
    have hP : ∀ t, (True ∧ (complete (Option (Fin K))).SatIn (fun _ => True) wellFormed t
        (fun _ => 0)) → ∃ pc w, pc < t.length ∧ (∀ r, w r < t.length) ∧
          t = enc t.length pc w := fun t ht => satIn_wellFormed_iff.1 ht.2
    have hP' : ∀ c : CounterState, Fits K s.length c →
        True ∧ (complete (Option (Fin K))).SatIn (fun _ => True) wellFormed
          (encC s.length c) (fun _ => 0) := fun c hc =>
      ⟨trivial, satIn_wellFormed_iff.2 ⟨c.pc, fun r => c.regs r, by rw [length_encC]; exact hc.1,
        by rw [length_encC]; exact hc.2, by rw [length_encC]; rfl⟩⟩
    rw [iterAnnounce_false_iff _ _ k _ ⟨trivial, hwf⟩, hsC,
      iterate_encC_iff hprog hBL _ hP hP' k _ hfit] at hk
    exact halts_of_not_alive k _ hk
  · rintro ⟨T, hT⟩
    set L := pcBound prog + x + T + 2 with hLdef
    have hfit := hfit₀ L (by omega)
    have hP : ∀ t, (True ∧ (complete (Option (Fin K))).SatIn (fun _ => True) wellFormed t
        (fun _ => 0)) → ∃ pc w, pc < t.length ∧ (∀ r, w r < t.length) ∧
          t = enc t.length pc w := fun t ht => satIn_wellFormed_iff.1 ht.2
    have hP' : ∀ c : CounterState, Fits K L c →
        True ∧ (complete (Option (Fin K))).SatIn (fun _ => True) wellFormed
          (encC L c) (fun _ => 0) := fun c hc =>
      ⟨trivial, satIn_wellFormed_iff.2 ⟨c.pc, fun r => c.regs r, by rw [length_encC]; exact hc.1,
        by rw [length_encC]; exact hc.2, by rw [length_encC]; rfl⟩⟩
    refine ⟨encC L (counterInit [x]), (satIn_initFormula_enc _).2 ⟨rfl, by omega, by omega, rfl⟩,
      (hP' _ hfit).2, fun hwf => (satIn_star _ _ _ _ _ _).2 ⟨T + 1, ?_⟩⟩
    rw [hbot, iterAnnounce_false_iff _ _ _ _ ⟨trivial, hwf⟩,
      iterate_encC_iff hprog (by omega) _ hP hP' _ _ hfit]
    refine not_alive_of_halts T _ hT fun i hi ⟨r, _, hr⟩ => ?_
    have h1 := regs_counterExecN_le prog (counterInit [x]) r i
    have h2 : (counterInit [x]).regs r ≤ x := by
      simp only [counterInit]
      rcases r with _ | k <;> simp
    omega

end Cslib.Epistemic.Parameterized.CounterEncoding
