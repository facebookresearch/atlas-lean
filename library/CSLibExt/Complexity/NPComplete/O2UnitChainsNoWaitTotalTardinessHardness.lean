/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# NO-WAIT OPEN SHOP `O2|p_ij=1;chains;no-wait|ΣT_i` is NP-complete

Source:
V. G. Timkovsky, "Identical parallel machines vs. unit-time shops and preemptions vs. chains in
scheduling complexity", European Journal of Operational Research 149(2) (2003), 355-376,
doi:10.1016/S0377-2217(02)00767-1; recorded as strongly NP-hard (a minimal NP-hard problem) in P.
Brucker and S. Knust, *Complexity results for scheduling problems*, class "Open-shop problems with
nowait" (University of Osnabrück, http://www2.informatik.uni-osnabrueck.de/knust/class/), problem
`O2|p_ij=1;chains;no-wait|ΣT_i`, credited to Timkovsky (2003).
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardinessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.TwoProcessorUnitChainsTotalTardinessHardness
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Nodup
import Mathlib.Order.Interval.Finset.Basic

/-!
# NO-WAIT OPEN SHOP `O2|p_ij=1;chains;no-wait|ΣT_i` is NP-complete

There are two machines `M₁, M₂` in an open shop and `n` jobs. Each job `i` consists of two
operations `O_i1, O_i2` with unit processing times (`p_ij = 1`); `O_ij` is processed on `M_j`, and
the two operations of a job may be processed in either order, but not at the same time. Each machine
processes at most one operation at a time. The jobs are subject to precedence constraints forming
chains (every job has at most one immediate predecessor and at most one immediate successor): if `i`
precedes `j`, then no operation of `j` starts before every operation of `i` is completed. No wait:
the second operation of each job starts exactly when its first operation is completed. Each job has
a due date `d_i`, and `C_i` is the completion time of its last operation; the tardiness of job `i`
is `T_i = max(0, C_i - d_i)`. Given an integer `K`, the question is whether some feasible schedule
has total tardiness at most `K` (`ΣT_i ≤ K`).

The instance (due dates, chain arcs, bound) and its well-formedness (the arcs form chains) are those
of the flow shop `F3|p_ij=1;chains|ΣU_i` (`F3UnitChainsLateJobsDefs`); only the machine
environment differs. The schedule predicate is the unit-time open-shop schedule
`IsUnitOpenShopSchedule` of `UnitOpenShopOutTreeMaxLatenessDefs` with two machines: `σ k j` is the
start time of the operation of job `j` on machine `k` (`0, 1` for `M₁, M₂`); the operations on a
machine, and the two operations of a job, start at different times; and if the arc `(i, j)` is
given, every operation of `j` starts after every operation of `i` is completed. The no-wait
condition is `σ 0 j + 1 = σ 1 j ∨ σ 1 j + 1 = σ 0 j` for every job `j`. Time is discrete: with unit
operations and integer data, rounding the start times of any schedule down keeps every constraint
and increases no completion time. Binary encoding of all numbers.

Brucker and Knust classify the problem as strongly NP-hard, crediting Timkovsky (2003), whose full
text was not available. Membership in NP is the certificate argument: moving every operation that
starts after an idle time slot (one in which no operation runs) one unit earlier keeps every
constraint and increases no completion time, so some optimal schedule has all `2n` start times below
`2n`, and they are checked in polynomial time.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardinessMemNP`. This module states the
remaining polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed` from SAT
(`Cslib.CookLevin.satDec`).
-/

namespace MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardiness

open Finset
open F3UnitChainsLateJobs (F3UnitChainsLateJobsInstance ChainsWellFormed)
open PrecedenceUnitTaskTardiness (PrecedenceUnitTaskTardinessInstance Prec)
open SequencingToMinimizeWeightedTardiness (Task taskLength weight deadline)
open ChainsUnitTaskTardiness (IsChainLike ImmediatePredecessor)
open TwoProcessorUnitChainsTotalTardiness (TwoProcessorUnitChainsTotalTardinessFeasible
  twoProcessorUnitChainsTotalTardinessDec)

/-! ### Two slots of the shop for one slot of the parallel machines -/

-- With due dates `2 * d` and bound `2 * K`, the shop has a schedule exactly when two parallel
-- machines have one for the due dates `d` and the bound `K`. The jobs of slot `u` run in the slots
-- `2 * u` and `2 * u + 1` of the shop, in opposite machine orders. Conversely, a job that starts in
-- one of these two slots occupies the second one, so there are at most two such jobs.
private theorem feasible_double {n : ℕ} {D : List ℕ} (hD : D.length = n) {d : Fin n → ℕ}
    (hd : ∀ j : Fin n, D.get (j.cast hD.symm) = 2 * d j) (A : List (ℕ × ℕ)) (K : ℕ) :
    O2UnitChainsNoWaitTotalTardinessFeasible (D, A, 2 * K) ↔
      ∃ τ : Fin n → ℕ, (∀ u, #{j | τ j = u} ≤ 2) ∧
        (∀ i j : Fin n, ((i : ℕ), (j : ℕ)) ∈ A → τ i < τ j) ∧ ∑ j, (τ j + 1 - d j) ≤ K := by
  subst hD
  replace hd : ∀ j, D.get j = 2 * d j := hd
  constructor
  · intro h
    obtain ⟨σ, ⟨hσ, -, hA⟩, hw, hK⟩ : ∃ σ : Fin 2 → Fin D.length → ℕ, _ := h
    -- If job `j` starts at time `s`, then `σ 0 j + σ 1 j = 2 * s + 1`. It gets the slot `s / 2`.
    refine ⟨fun j => (σ 0 j + σ 1 j) / 4, fun u => ?_, fun i j h => ?_, ?_⟩
    · let S (k : Fin 2) : Finset (Fin D.length) := {j | σ k j = 2 * u + 1}
      have hS (k : Fin 2) : #(S k) ≤ 1 := card_le_one.mpr fun i hi j hj =>
        hσ k ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
      have hsub : ({j | (σ 0 j + σ 1 j) / 4 = u} : Finset (Fin D.length)) ⊆ S 0 ∪ S 1 :=
        fun j hj => by
          simp only [S, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
          have := hw j
          omega
      exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (hS 0) (hS 1)))
    · have := hA i j h
      simp only [Fin.forall_fin_two] at this
      have := hw i
      have := hw j
      dsimp only
      omega
    · refine Nat.le_of_mul_le_mul_left ?_ two_pos
      rw [mul_sum]
      refine (sum_le_sum fun j _ => ?_).trans hK
      have := hw j
      have := hd j
      dsimp only
      omega
  · rintro ⟨τ, hτ, hA, hK⟩
    -- Job `j` starts on machine `m j`, and two jobs of one slot start on different machines.
    have hf (u : ℕ) : Nonempty ({j // τ j = u} ↪ Fin 2) :=
      Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_subtype] using hτ u)
    let m (j : Fin D.length) : Fin 2 := (hf (τ j)).some ⟨j, rfl⟩
    have hm {i j : Fin D.length} (h : τ i = τ j) (h' : m i = m j) : i = j := by
      have hi : ∀ u (hu : τ i = u), (hf u).some ⟨i, hu⟩ = m i := by
        rintro _ rfl
        rfl
      exact congrArg Subtype.val ((hf (τ j)).some.injective ((hi _ h).trans h'))
    refine ⟨fun k j => 2 * τ j + if m j = k then 0 else 1, ⟨fun k i j h => ?_, fun j k k' h => ?_,
      fun i j h k k' => ?_⟩, fun j => ?_, ?_⟩
    · dsimp only at h
      exact hm (by split_ifs at h <;> omega) (by split_ifs at h <;> omega)
    · dsimp only at h
      split_ifs at h <;> omega
    · have := hA i j h
      dsimp only
      split_ifs <;> omega
    · dsimp only
      split_ifs <;> omega
    · refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left 2 hK)
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have := hd j
      dsimp only at this ⊢
      split_ifs <;> omega

/-! ### The instance -/

-- The pairs `(a, c)` for which some `(a, b)` and `(b, c)` are listed.
private def steps (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  E.flatMap fun p => E.flatMap fun q => if p.2 == q.1 then [(p.1, q.2)] else []

-- The listed pairs of `n` jobs with no job between them, each once.
private def direct (n : ℕ) (E : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range n ×ˢ List.range n).filter fun p => decide (p ∈ E) && !decide (p ∈ steps E)

-- One arc from job `0` to itself for each job whose length or weight is not `1`, for each listed
-- pair that does not name two different jobs, and for each pair of `steps` that is not listed.
private def loops (i : PrecedenceUnitTaskTardinessInstance) : List (ℕ × ℕ) :=
  (i.1.1.flatMap fun x => if x.1 == 1 && x.2.1 == 1 then [] else [(0, 0)]) ++
    ((i.2.flatMap fun p =>
      if decide (p.1 < i.1.1.length) && decide (p.2 < i.1.1.length) && !(p.1 == p.2) then []
      else [(0, 0)]) ++
    (steps i.2).flatMap fun p => if decide (p ∈ i.2) then [] else [(0, 0)])

-- The shop has all due dates and the bound doubled, and the direct pairs as arcs. The loops make it
-- malformed unless the jobs are unit jobs of weight `1` and the pairs form a strict order on them.
private def shop (i : PrecedenceUnitTaskTardinessInstance) : F3UnitChainsLateJobsInstance :=
  (i.1.1.map fun x => 2 * x.2.2, direct i.1.1.length i.2 ++ loops i, 2 * i.1.2)

private theorem mem_steps {E : List (ℕ × ℕ)} {a c : ℕ} :
    (a, c) ∈ steps E ↔ ∃ b, (a, b) ∈ E ∧ (b, c) ∈ E := by simp [steps]

-- There is no loop exactly when the instance is well formed, up to the order being chain-like.
private theorem loops_eq_nil_iff {i : PrecedenceUnitTaskTardinessInstance} : loops i = [] ↔
    (∀ x ∈ i.1.1, x.1 = 1 ∧ x.2.1 = 1) ∧ (∀ p ∈ i.2, p.1 < i.1.1.length ∧ p.2 < i.1.1.length) ∧
      IsStrictOrder (Task i.1) (Prec i) := by
  simp only [loops, List.append_eq_nil_iff, List.flatMap_eq_nil_iff, ite_eq_left_iff,
    List.cons_ne_nil, imp_false, not_not, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
    beq_eq_false_iff_ne, decide_eq_true_eq]
  refine and_congr_right fun _ => ⟨fun ⟨h₁, h₂⟩ => ⟨fun p hp => (h₁ p hp).1,
    { irrefl := fun t ht => (h₁ _ ht).2 rfl
      trans := fun a b c hab hbc => h₂ _ (mem_steps.mpr ⟨b, hab, hbc⟩) }⟩, fun ⟨hr, ho⟩ =>
    ⟨fun p hp => ⟨hr p hp, fun h => ho.irrefl ⟨p.2, (hr p hp).2⟩ ?_⟩, fun p hp => ?_⟩⟩
  · rwa [Prec, ← congrArg (·, p.2) h]
  · obtain ⟨b, h₁, h₂⟩ := mem_steps.mp hp
    exact ho.trans ⟨_, (hr _ h₁).1⟩ ⟨b, (hr _ h₁).2⟩ ⟨_, (hr _ h₂).2⟩ h₁ h₂

private theorem mem_direct {i : PrecedenceUnitTaskTardinessInstance}
    (hr : ∀ p ∈ i.2, p.1 < i.1.1.length ∧ p.2 < i.1.1.length) (t t' : Task i.1) :
    ((t : ℕ), (t' : ℕ)) ∈ direct i.1.1.length i.2 ↔ ImmediatePredecessor i t t' := by
  simp only [direct, List.mem_filter, List.mem_product, List.mem_range, t.2, t'.2, and_self,
    true_and, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not,
    mem_steps, not_exists]
  exact and_congr_right fun _ => ⟨fun h c => h c, fun h b hb => h ⟨b, (hr _ hb.1).2⟩ hb⟩

-- The direct pairs form chains exactly when the order is chain-like.
private theorem chainsWellFormed_iff {i : PrecedenceUnitTaskTardinessInstance}
    (hr : ∀ p ∈ i.2, p.1 < i.1.1.length ∧ p.2 < i.1.1.length)
    (ho : IsStrictOrder (Task i.1) (Prec i)) :
    ChainsWellFormed i.1.1.length (direct i.1.1.length i.2) ↔ IsChainLike i := by
  have hm := mem_direct hr
  have hlt : ∀ p ∈ direct i.1.1.length i.2, p.1 < i.1.1.length ∧ p.2 < i.1.1.length :=
    fun p hp => by simpa using List.mem_product.mp (List.mem_filter.mp hp).1
  constructor
  · rintro ⟨-, -, h₁, h₂, -⟩
    exact ⟨fun t a b ha hb => Fin.ext (congrArg Prod.fst
        (h₂ _ ((hm a t).mpr ha) _ ((hm b t).mpr hb) rfl)),
      fun t a b ha hb => Fin.ext (congrArg Prod.snd
        (h₁ _ ((hm t a).mpr ha) _ ((hm t b).mpr hb) rfl))⟩
  · rintro ⟨h₁, h₂⟩
    have hi {a b : ℕ} (h : (a, b) ∈ direct i.1.1.length i.2) :
        ImmediatePredecessor i ⟨a, (hlt _ h).1⟩ ⟨b, (hlt _ h).2⟩ := (hm _ _).mp h
    refine ⟨(List.nodup_range.product List.nodup_range).filter _, hlt, ?_, ?_, fun j hj => ?_⟩
    · rintro ⟨a, b⟩ hp ⟨_, c⟩ hq rfl
      exact congrArg (a, ·) (congrArg Fin.val (h₂ _ _ _ (hi hp) (hi hq)))
    · rintro ⟨a, b⟩ hp ⟨c, _⟩ hq rfl
      exact congrArg (·, b) (congrArg Fin.val (h₁ _ _ _ (hi hp) (hi hq)))
    · -- A cycle of arcs would give a job that comes before itself.
      have hE {a b : ℕ} (h : Relation.TransGen (fun a b => (a, b) ∈ direct i.1.1.length i.2) a b) :
          (a, b) ∈ i.2 := by
        induction h with
        | single h => exact (hi h).1
        | tail _ h ih =>
          exact ho.trans ⟨_, (hr _ ih).1⟩ ⟨_, (hr _ ih).2⟩ ⟨_, (hlt _ h).2⟩ ih (hi h).1
      exact ho.irrefl ⟨j, (hr _ (hE hj)).1⟩ (hE hj)

-- With lengths and weights `1`, at most two jobs start at a time, and the tardiness of job `t` is
-- `τ t + 1 - d t`.
private theorem feasible_unit {i : PrecedenceUnitTaskTardinessInstance}
    (hu : ∀ x ∈ i.1.1, x.1 = 1 ∧ x.2.1 = 1) : TwoProcessorUnitChainsTotalTardinessFeasible i ↔
      ∃ τ : Task i.1 → ℕ, (∀ u, #{t | τ t = u} ≤ 2) ∧ (∀ t t', Prec i t t' → τ t < τ t') ∧
        ∑ t, (τ t + 1 - deadline i.1 t) ≤ i.1.2 := by
  have hl (t : Task i.1) : taskLength i.1 t = 1 := (hu _ (List.get_mem _ t)).1
  have hw (t : Task i.1) : weight i.1 t = 1 := (hu _ (List.get_mem _ t)).2
  simp only [TwoProcessorUnitChainsTotalTardinessFeasible, hl, hw, mul_one, Nat.lt_succ_iff,
    ← le_antisymm_iff, Nat.succ_le_iff]
  refine exists_congr fun τ => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [sum_filter_of_ne fun t _ h => by omega]

-- An arc from a job to itself is a cycle.
private theorem not_wellFormed {D : List ℕ} {A : List (ℕ × ℕ)} {K : ℕ} (h : (0, 0) ∈ A) :
    ¬ F3UnitChainsLateJobs.WellFormed (D, A, K) := fun hw => hw.2.2.2.2 0 (.single h)

-- The shop is a well-formed yes-instance exactly when the given instance is one.
private theorem shop_iff (i : PrecedenceUnitTaskTardinessInstance) :
    F3UnitChainsLateJobs.WellFormed (shop i) ∧ O2UnitChainsNoWaitTotalTardinessFeasible (shop i) ↔
      TwoProcessorUnitChainsTotalTardiness.WellFormed i ∧
        TwoProcessorUnitChainsTotalTardinessFeasible i := by
  by_cases hl : loops i = []
  · obtain ⟨hu, hr, ho⟩ := loops_eq_nil_iff.mp hl
    have hm := mem_direct hr
    rw [shop, hl, List.append_nil, feasible_double (List.length_map _) (d := deadline i.1)
      (fun j => by simp [deadline]), feasible_unit hu, F3UnitChainsLateJobs.WellFormed,
      List.length_map, chainsWellFormed_iff hr ho]
    refine and_congr ⟨fun h => ⟨hu, hr, ho, h⟩, fun h => h.2.2.2⟩ (exists_congr fun τ =>
      and_congr_right fun _ => and_congr_left fun _ =>
        ⟨fun h a b hab => ?_, fun h a b hab => h a b ((hm a b).mp hab).1⟩)
    -- Start times that increase along the direct pairs increase along the whole order.
    classical
    let P := partialOrderOfSO (Prec i)
    exact (@strictMono_iff_forall_covBy _ ℕ P.toPreorder
      (@Fintype.toLocallyFiniteOrder _ P.toPreorder _ _ _) _ τ).mpr (fun a b hc => h a b
        ((hm a b).mpr ⟨hc.1, fun c hc' => hc.2 hc'.1 hc'.2⟩)) hab
  · refine iff_of_false (fun h => not_wellFormed ?_ h.1) fun h =>
      hl (loops_eq_nil_iff.mpr ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩)
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hl
    have h0 : p = (0, 0) := by
      simp only [loops, List.mem_append, List.mem_flatMap, List.mem_ite_nil_left,
        List.mem_singleton] at hp
      rcases hp with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> exact h
    exact List.mem_append_right _ (h0 ▸ hp)

/-! ### Polynomial time -/

open Cslib.Complexity.PolynomialEncoding in
private theorem rawShop : PolyRaw shop := by
  have h : PolyRaw steps := by
    unfold steps
    simp only [beq_eq_decide]
    fun_prop
  unfold shop direct loops
  simp only [beq_eq_decide, SProd.sprod, List.product]
  fun_prop

open Cslib.Complexity.PolynomialEncoding FrameLoop MetaMathlibExt.BitstringEncoding in
/-- **SAT reduces to NO-WAIT OPEN SHOP `O2|p_ij=1;chains;no-wait|ΣT_i`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Timkovsky (2003), as recorded in the Brucker-Knust
classification of scheduling problems. -/
public theorem satDec_polyManyOneRed_o2UnitChainsNoWaitTotalTardiness :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec o2UnitChainsNoWaitTotalTardinessDec := by
  have hc : PolyCanonical PrecedenceUnitTaskTardinessInstance :=
    polyCanonical_prod (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))) polyCanonical_nat)
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  have hd : PolyDecodable PrecedenceUnitTaskTardinessInstance :=
    polyDecodable_prod (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))) polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  -- A bit string that does not decode to an instance goes to a shop with a cycle.
  refine .trans
    TwoProcessorUnitChainsTotalTardiness.satDec_polyManyOneRed_twoProcessorUnitChainsTotalTardiness
    ⟨_, (PolyRaw.decodeElim hc hd rawShop ([], [(0, 0)], 0)).comp KeyTheorems.PHCollapse.polyEncode,
      fun x => ?_⟩
  rw [Bool.eq_iff_iff]
  cases hx : bitDecode (α := PrecedenceUnitTaskTardinessInstance) x with
  | none => simp [twoProcessorUnitChainsTotalTardinessDec, o2UnitChainsNoWaitTotalTardinessDec, hx,
      not_wellFormed]
  | some i => simp [twoProcessorUnitChainsTotalTardinessDec, o2UnitChainsNoWaitTotalTardinessDec,
      hx, shop_iff]

end MetaMathlibExt.Complexity.NPComplete.O2UnitChainsNoWaitTotalTardiness
