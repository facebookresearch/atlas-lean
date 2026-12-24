/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# RESOURCE CONSTRAINED SCHEDULING with two processors, chains and a unit resource is NP-complete

Source:
J. Błażewicz, J. K. Lenstra and A. H. G. Rinnooy Kan, "Scheduling subject to resource constraints:
classification and complexity", Discrete Applied Mathematics 5 (1983), 11-24,
doi:10.1016/0166-218X(83)90012-4, Theorem 7 ("P2|res111, chain, p_j = 1|C_max is NP-hard in the
strong sense", by a transformation from 3-PARTITION; read in the Mathematisch Centrum preprint
BW 127/80 of the same title);
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS10] RESOURCE CONSTRAINED SCHEDULING.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResourceDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ThreeProcessorUnitJobShopSatDecPolyManyOneRedThreeProcessorUnitJobShop
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort

/-!
# RESOURCE CONSTRAINED SCHEDULING with two processors, chains and a unit resource is NP-complete

The problem `P2 | res111, chain, p_j = 1 | C_max` of Błażewicz, Lenstra and Rinnooy Kan, as a
decision problem with a deadline. INSTANCE: a set `T` of tasks, each having length `l(t) = 1`,
`m = 2` processors, one resource of size `B_1 = 1`, a requirement `R_1(t) ∈ {0, 1}` for each task
`t`, chain-like precedence constraints, and a deadline `D ∈ ℤ⁺`. QUESTION: is there a
`2`-processor schedule `σ` that meets the deadline `D`, obeys the precedence constraints (`t`
before `t'` implies `σ(t') ≥ σ(t) + 1`) and obeys the resource constraint (at every time the
running tasks require at most `B_1 = 1` in total)?

In the source the precedence constraints are a directed acyclic graph `H`, a job preceding every
job it reaches by a directed path, and they are chain-like when `H` has both outdegree and
indegree at most one at every vertex; `res111` means one resource, of size `1`, with every
requirement at most `1`. The instance, the well-formedness of RESOURCE CONSTRAINED SCHEDULING with
a partial order (the listed pairs are the whole strict order, i.e. the pairs connected by a path
of `H`) and the question are `PrecedenceResourceSchedulingInstance`, `PrecedenceWellFormed` and
`PrecedenceFeasible` of `ResourceConstrainedSchedulingPrecedenceZeroOrBoundDefs`; the
requirement bound `R_1(t) ≤ B_1` there makes every requirement `0` or `1`. A graph with indegree
and outdegree at most one has no arc implied by two others, so `H` is the immediate-predecessor
relation of the order (`ImmediatePredecessor` of
`ResourceConstrainedSchedulingForestPrecedenceDefs`, whose forests have only one of the two
degree bounds), and the order is a set of chains when every task has at most one immediate
successor and at most one immediate predecessor. Numbers use the binary encoding (the problem is
NP-complete in the strong sense).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

This module gives a polynomial-time many-one reduction `Cslib.Complexity.PolyManyOneRed`
from SAT (`Cslib.CookLevin.satDec`). Membership in `Cslib.Complexity.NP` is proved in
`CSLibExt.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResourceMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResource

open Finset
open ResourceConstrainedScheduling (Task req bound running)
open ResourceConstrainedSchedulingPrecedenceZeroOrBound
  (PrecedenceResourceSchedulingInstance Prec PrecedenceFeasible)
open JobShopScheduling (JobShopSchedulingInstance JobShopSchedulingFeasible taskLength
  taskProcessor)

/-! ### Instances given by a list of tasks -/

-- An entry of a task list: the chain of the task, its position in the chain, and whether it needs
-- the resource.
private abbrev Entry := (ℕ × ℕ) × Bool

-- One task precedes another when they are in the same chain, at increasing positions.
private abbrev Before (a b : Entry) : Prop := a.1.1 = b.1.1 ∧ a.1.2 < b.1.2

-- The arcs from the task `a.1` with index `a.2`.
private def arcsFrom (ts : List Entry) (a : Entry × ℕ) : List (ℕ × ℕ) :=
  ts.zipIdx.flatMap fun b => if Before a.1 b.1 then [(a.2, b.2)] else []

private def arcs (ts : List Entry) : List (ℕ × ℕ) := ts.zipIdx.flatMap (arcsFrom ts)

private def inst (ts : List Entry) (D : ℕ) : PrecedenceResourceSchedulingInstance :=
  ((2, 1, [1], ts.map fun a => [if a.2 then 1 else 0], D), arcs ts)

private def entryOf {ts : List Entry} {D : ℕ} (t : Task (inst ts D).1) : Entry :=
  ts[t.val]'(by simpa [inst] using t.isLt)

variable {ts : List Entry} {D : ℕ}

private theorem entryOf_mem (t : Task (inst ts D).1) : entryOf t ∈ ts := List.getElem_mem _

private theorem exists_entryOf {a : Entry} (h : a ∈ ts) :
    ∃ t : Task (inst ts D).1, entryOf t = a := by
  obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨n, by simpa [inst] using hn⟩, rfl⟩

private theorem mem_arcs {m n : ℕ} :
    (m, n) ∈ arcs ts ↔ ∃ a b, ts[m]? = some a ∧ ts[n]? = some b ∧ Before a b := by
  simp only [arcs, arcsFrom, List.mem_flatMap, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨a, m'⟩, ha, ⟨b, n'⟩, hb, h⟩
    split_ifs at h with hab
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact ⟨a, b, ha, hb, hab⟩
    · simp at h
  · rintro ⟨a, b, ha, hb, hab⟩
    exact ⟨(a, m), ha, (b, n), hb, by simpa using hab⟩

private theorem prec_iff (t t' : Task (inst ts D).1) :
    Prec (inst ts D) t t' ↔ Before (entryOf t) (entryOf t') := by
  have ht : ts[t.val]? = some (entryOf t) := List.getElem?_eq_getElem _
  have ht' : ts[t'.val]? = some (entryOf t') := List.getElem?_eq_getElem _
  refine mem_arcs.trans ⟨?_, fun h => ⟨_, _, ht, ht', h⟩⟩
  rintro ⟨a, b, ha, hb, h⟩
  obtain rfl := Option.some.inj (ht.symm.trans ha)
  obtain rfl := Option.some.inj (ht'.symm.trans hb)
  exact h

private theorem req_entryOf (t : Task (inst ts D).1) :
    req (inst ts D).1 t 0 = if (entryOf t).2 then 1 else 0 := by
  have h : t.val < (ts.map fun a => [if a.2 then 1 else 0]).length := t.isLt
  change ((ts.map fun a => [if a.2 then 1 else 0]).getD t.val []).getD 0 0 = _
  rw [List.getD_eq_getElem _ _ h, List.getElem_map]
  rfl

-- Start times by chain and position: they meet the deadline and follow the chains, no three tasks
-- start together, and no two tasks that need the resource start together.
private structure Runs (ts : List Entry) (D : ℕ) (τ : ℕ × ℕ → ℕ) : Prop where
  deadline : ∀ a ∈ ts, τ a.1 < D
  chain : ∀ a ∈ ts, ∀ b ∈ ts, Before a b → τ a.1 < τ b.1
  two : ∀ a ∈ ts, ∀ b ∈ ts, ∀ c ∈ ts, τ a.1 = τ b.1 → τ a.1 = τ c.1 →
    a.1 = b.1 ∨ a.1 = c.1 ∨ b.1 = c.1
  one : ∀ a ∈ ts, ∀ b ∈ ts, a.2 = true → b.2 = true → τ a.1 = τ b.1 → a.1 = b.1

section

variable (hts : ts.Pairwise fun a b => a.1 ≠ b.1)

include hts

private theorem entryOf_inj {t t' : Task (inst ts D).1} (h : (entryOf t).1 = (entryOf t').1) :
    t = t' := by
  rw [List.pairwise_iff_getElem] at hts
  rcases lt_trichotomy t.val t'.val with hlt | heq | hlt
  · exact absurd h (hts _ _ _ _ hlt)
  · exact Fin.ext heq
  · exact absurd h.symm (hts _ _ _ _ hlt)

private theorem inst_wellFormed (hD : 0 < D) : WellFormed (inst ts D) := by
  -- Two tasks of one chain, neither before the other, are equal.
  have key : ∀ a b : Task (inst ts D).1, (entryOf a).1.1 = (entryOf b).1.1 →
      ¬ Prec (inst ts D) a b → ¬ Prec (inst ts D) b a → a = b := fun a b h h₁ h₂ => by
    rw [prec_iff] at h₁ h₂
    exact entryOf_inj hts (Prod.ext h (le_antisymm (not_lt.mp fun hlt => h₂ ⟨h.symm, hlt⟩)
      (not_lt.mp fun hlt => h₁ ⟨h, hlt⟩)))
  refine ⟨⟨⟨two_pos, one_pos, rfl, by simp [inst], ?_, hD⟩, ?_, ?_⟩, rfl, rfl, rfl, ?_, ?_⟩
  · intro row hrow
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hrow
    refine ⟨rfl, fun k hk => ?_⟩
    obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
    change (if a.2 = true then 1 else 0) ≤ 1
    split_ifs <;> omega
  · rintro ⟨m, n⟩ h
    obtain ⟨a, b, ha, hb, -⟩ := mem_arcs.mp h
    simp only [inst, List.length_map]
    exact ⟨(List.getElem?_eq_some_iff.mp ha).1, (List.getElem?_eq_some_iff.mp hb).1⟩
  · exact {
      irrefl := fun t h => lt_irrefl _ ((prec_iff t t).mp h).2
      trans := fun a b c hab hbc => by
        rw [prec_iff] at hab hbc ⊢
        exact ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩ }
  · intro t a b ha hb
    have h : (entryOf a).1.1 = (entryOf b).1.1 :=
      ((prec_iff t a).mp ha.1).1.symm.trans ((prec_iff t b).mp hb.1).1
    exact key a b h (fun h => hb.2 a ⟨ha.1, h⟩) fun h => ha.2 b ⟨hb.1, h⟩
  · intro t a b ha hb
    have h : (entryOf a).1.1 = (entryOf b).1.1 :=
      ((prec_iff a t).mp ha.1).1.trans ((prec_iff b t).mp hb.1).1.symm
    exact key a b h (fun h => ha.2 b ⟨h, hb.1⟩) fun h => hb.2 a ⟨h, ha.1⟩

private theorem feasible_iff : PrecedenceFeasible (inst ts D) ↔ ∃ τ, Runs ts D τ := by
  have hrun : ∀ (σ : Task (inst ts D).1 → ℕ) u t, t ∈ running (inst ts D).1 σ u ↔ σ t = u :=
    fun σ u t => by simp only [running, mem_filter, mem_univ, true_and]; omega
  have hsum : ∀ (σ : Task (inst ts D).1 → ℕ) u,
      ∑ t ∈ running (inst ts D).1 σ u, req (inst ts D).1 t 0 =
        ((running (inst ts D).1 σ u).filter fun t => (entryOf t).2 = true).card := fun σ u => by
    rw [card_filter]
    exact sum_congr rfl fun t _ => req_entryOf t
  constructor
  · rintro ⟨σ, hD, h2, hp, h1⟩
    classical
    let τ : ℕ × ℕ → ℕ := fun k =>
      if h : ∃ t : Task (inst ts D).1, (entryOf t).1 = k then σ h.choose else 0
    have hτ : ∀ t : Task (inst ts D).1, τ (entryOf t).1 = σ t := fun t => by
      have h : ∃ t' : Task (inst ts D).1, (entryOf t').1 = (entryOf t).1 := ⟨t, rfl⟩
      simp only [τ, dite_eq_left h]
      rw [entryOf_inj hts h.choose_spec]
    refine ⟨τ, fun a ha => ?_, fun a ha b hb hab => ?_, fun a ha b hb c hc hab hac => ?_,
      fun a ha b hb hra hrb hab => ?_⟩ <;> obtain ⟨a, rfl⟩ := exists_entryOf (D := D) ha
    · rw [hτ]
      exact hD a
    · obtain ⟨b, rfl⟩ := exists_entryOf (D := D) hb
      rw [hτ, hτ]
      exact hp a b ((prec_iff a b).mpr hab)
    · obtain ⟨b, rfl⟩ := exists_entryOf (D := D) hb
      obtain ⟨c, rfl⟩ := exists_entryOf (D := D) hc
      rw [hτ, hτ] at hab hac
      by_contra! hne
      exact absurd (h2 (σ a)) (not_le.mpr (two_lt_card.mpr ⟨a, (hrun _ _ a).mpr rfl,
        b, (hrun _ _ b).mpr hab.symm, c, (hrun _ _ c).mpr hac.symm, fun h => hne.1 (by rw [h]),
        fun h => hne.2.1 (by rw [h]), fun h => hne.2.2 (by rw [h])⟩))
    · obtain ⟨b, rfl⟩ := exists_entryOf (D := D) hb
      rw [hτ, hτ] at hab
      have h := h1 (σ a) 0 one_pos
      rw [hsum] at h
      rw [card_le_one.mp h a (mem_filter.mpr ⟨(hrun _ _ _).mpr rfl, hra⟩) b
        (mem_filter.mpr ⟨(hrun _ _ _).mpr hab.symm, hrb⟩)]
  · rintro ⟨τ, h⟩
    refine ⟨fun t => τ (entryOf t).1, fun t => h.deadline _ (entryOf_mem t), fun u => ?_,
      fun t t' htt => h.chain _ (entryOf_mem t) _ (entryOf_mem t') ((prec_iff t t').mp htt),
      fun u k hk => ?_⟩
    · by_contra hlt
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp (not_le.mp hlt)
      rw [hrun] at ha hb hc
      rcases h.two _ (entryOf_mem a) _ (entryOf_mem b) _ (entryOf_mem c) (ha.trans hb.symm)
        (ha.trans hc.symm) with e | e | e
      · exact hab (entryOf_inj hts e)
      · exact hac (entryOf_inj hts e)
      · exact hbc (entryOf_inj hts e)
    · obtain rfl : k = 0 := Nat.lt_one_iff.mp hk
      rw [hsum]
      refine card_le_one.mpr fun a ha b hb => ?_
      rw [mem_filter, hrun] at ha hb
      exact entryOf_inj hts
        (h.one _ (entryOf_mem a) _ (entryOf_mem b) ha.2 hb.2 (ha.1.trans hb.1.symm))

end

/-! ### Pieces of two halves fill whole units -/

-- The slots `34 t + c + i` with `t < D` and `i < 17`: the first half of every unit for `c = 0`,
-- the second half for `c = 17`.
private def slots (c D : ℕ) : Finset ℕ :=
  (range D ×ˢ range 17).image fun p => 34 * p.1 + c + p.2

private theorem mem_slots {c u : ℕ} (hu : u < 34 * D) (h₁ : c ≤ u % 34) (h₂ : u % 34 < c + 17) :
    u ∈ slots c D :=
  mem_image.mpr ⟨(u / 34, u % 34 - c), by simp only [mem_product, mem_range]; omega, by
    dsimp only; omega⟩

private theorem slots_injOn (c D : ℕ) :
    Set.InjOn (fun p : ℕ × ℕ => 34 * p.1 + c + p.2) (range D ×ˢ range 17 : Finset (ℕ × ℕ)) := by
  rintro ⟨t, i⟩ h ⟨t', i'⟩ h' e
  simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at h h' e
  ext <;> dsimp only <;> omega

private theorem card_slots (c D : ℕ) : (slots c D).card = 17 * D := by
  rw [slots, card_image_of_injOn (slots_injOn c D), card_product, card_range, card_range,
    Nat.mul_comm]

private theorem sum_slots {c : ℕ} (hc : c ≤ 17) (D : ℕ) :
    ∑ u ∈ slots c D, u / 34 = ∑ p ∈ range D ×ˢ range 17, p.1 := by
  rw [slots, sum_image (slots_injOn c D)]
  refine sum_congr rfl fun p hp => ?_
  simp only [mem_product, mem_range] at hp
  omega

-- Piece `x` consists of `2 * a x` tasks with the start times `T x 0 < T x 1 < ⋯`. All start times
-- are distinct, the second half of a piece uses only second halves of units, and the pieces have
-- enough tasks for all slots. Then every piece runs inside one unit, its first half in the first
-- half of the unit, and the pieces of each unit have total size `17`.
private theorem pieces_fill_units {ι : Type*} {X : Finset ι} {a : ι → ℕ} {T : ι → ℕ → ℕ}
    (hsum : 17 * D ≤ ∑ x ∈ X, a x) (hT : ∀ x ∈ X, ∀ r < 2 * a x, T x r < 34 * D)
    (hlate : ∀ x ∈ X, ∀ r < 2 * a x, a x ≤ r → 17 ≤ T x r % 34)
    (hinj : ∀ x ∈ X, ∀ r < 2 * a x, ∀ y ∈ X, ∀ r' < 2 * a y, T x r = T y r' → x = y ∧ r = r')
    (hmono : ∀ x ∈ X, ∀ r' < 2 * a x, ∀ r < r', T x r < T x r') :
    (∀ x ∈ X, ∀ r < 2 * a x, T x r / 34 = T x 0 / 34 ∧ (r < a x → T x r % 34 < 17)) ∧
      ∀ t < D, ∑ x ∈ X with T x 0 / 34 = t, a x = 17 := by
  classical
  let P := X.sigma fun x => range (a x)
  -- Task `i` of the first and of the second half of a piece.
  let N : (_ : ι) × ℕ → ℕ := fun p => T p.1 p.2
  let R : (_ : ι) × ℕ → ℕ := fun p => T p.1 (a p.1 + p.2)
  have mem : ∀ {x i}, ⟨x, i⟩ ∈ P ↔ x ∈ X ∧ i < a x := by simp [P]
  have cardP : P.card = ∑ x ∈ X, a x := by simp only [P, card_sigma, card_range]
  have injN : Set.InjOn N P := by
    rintro ⟨x, i⟩ hp ⟨y, j⟩ hq e
    obtain ⟨hx, hi⟩ := mem.mp hp
    obtain ⟨hy, hj⟩ := mem.mp hq
    obtain ⟨rfl, rfl⟩ := hinj x hx i (by omega) y hy j (by omega) e
    rfl
  have injR : Set.InjOn R P := by
    rintro ⟨x, i⟩ hp ⟨y, j⟩ hq e
    obtain ⟨hx, hi⟩ := mem.mp hp
    obtain ⟨hy, hj⟩ := mem.mp hq
    obtain ⟨rfl, h⟩ := hinj x hx (a x + i) (by omega) y hy (a y + j) (by omega) e
    obtain rfl : i = j := by omega
    rfl
  -- The second halves use up all slots in second halves of units, so the first halves use up the
  -- others.
  have imR : P.image R = slots 17 D := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
    · rintro ⟨x, i⟩ hp
      obtain ⟨hx, hi⟩ := mem.mp hp
      exact mem_slots (hT x hx (a x + i) (by omega))
        (hlate x hx (a x + i) (by omega) (Nat.le_add_right _ _)) (Nat.mod_lt _ (by decide))
    · rwa [card_slots, card_image_of_injOn injR, cardP]
  have early : ∀ x ∈ X, ∀ i < a x, T x i % 34 < 17 := by
    intro x hx i hi
    by_contra h
    have h' := mem_slots (hT x hx i (by omega)) (not_lt.mp h) (Nat.mod_lt _ (by decide))
    rw [← imR, mem_image] at h'
    obtain ⟨⟨y, j⟩, hq, e⟩ := h'
    obtain ⟨hy, hj⟩ := mem.mp hq
    obtain ⟨rfl, h⟩ := hinj y hy (a y + j) (by omega) x hx i (by omega) e
    omega
  have imN : P.image N = slots 0 D := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ?_) ?_
    · rintro ⟨x, i⟩ hp
      obtain ⟨hx, hi⟩ := mem.mp hp
      exact mem_slots (hT x hx i (by omega)) (Nat.zero_le _) (by simpa using early x hx i hi)
    · rw [card_slots, card_image_of_injOn injN, ← card_image_of_injOn injR, imR, card_slots]
  -- So the units of all first halves and of all second halves have the same sum. Task `i` of a
  -- first half is not in a later unit than task `i` of the second half, so both are in one unit.
  have pair : ∀ x ∈ X, ∀ i < a x, T x i / 34 = T x (a x + i) / 34 := by
    intro x hx i hi
    refine (sum_eq_sum_iff_of_le (f := fun p => N p / 34) (g := fun p => R p / 34) ?_).mp ?_ ⟨x, i⟩
      (mem.mpr ⟨hx, hi⟩)
    · rintro ⟨x, i⟩ hp
      obtain ⟨hx, hi⟩ := mem.mp hp
      exact Nat.div_le_div_right (hmono x hx (a x + i) (by omega) i (by omega)).le
    · rw [← sum_image (f := fun u => u / 34) injN, ← sum_image (f := fun u => u / 34) injR, imN,
        imR, sum_slots (Nat.zero_le _), sum_slots le_rfl]
  have unit : ∀ x ∈ X, ∀ i < a x, T x i / 34 = T x 0 / 34 := by
    intro x hx i hi
    refine le_antisymm ?_ (Nat.div_le_div_right ?_)
    · rw [pair x hx 0 (by omega)]
      exact Nat.div_le_div_right (hmono x hx _ (by omega) i (by omega)).le
    · rcases Nat.eq_zero_or_pos i with rfl | h
      · exact le_rfl
      · exact (hmono x hx i (by omega) 0 h).le
  refine ⟨fun x hx r hr => ⟨?_, early x hx r⟩, fun t ht => ?_⟩
  · rcases Nat.lt_or_ge r (a x) with h | h
    · exact unit x hx r h
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [← pair x hx i (by omega), unit x hx i (by omega)]
  · -- The first halves in unit `t` use up its first `17` slots.
    have hP : (X.filter fun x => T x 0 / 34 = t).sigma (fun x => range (a x)) =
        P.filter fun p => N p / 34 = t := by
      ext ⟨x, i⟩
      rw [mem_filter, mem_sigma, mem_filter, mem_range, mem]
      constructor
      · rintro ⟨⟨hx, h⟩, hi⟩
        exact ⟨⟨hx, hi⟩, (unit x hx i hi).trans h⟩
      · rintro ⟨⟨hx, hi⟩, h⟩
        exact ⟨⟨hx, (unit x hx i hi).symm.trans h⟩, hi⟩
    have hS : (slots 0 D).filter (fun u => u / 34 = t) = (range 17).image fun i => 34 * t + i := by
      ext u
      simp only [slots, mem_filter, mem_image, mem_product, mem_range, Prod.exists]
      constructor
      · rintro ⟨⟨t', i, ⟨-, hi⟩, rfl⟩, h⟩
        exact ⟨i, hi, by omega⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨t, i, ⟨ht, hi⟩, by omega⟩, by omega⟩
    calc ∑ x ∈ X with T x 0 / 34 = t, a x
        = (P.filter fun p => N p / 34 = t).card := by
          rw [← hP, card_sigma]
          simp only [card_range]
      _ = ((P.image N).filter fun u => u / 34 = t).card := by
          rw [filter_image, card_image_of_injOn (injN.mono (filter_subset _ _))]
      _ = 17 := by
          rw [imN, hS, card_image_of_injective _ (add_right_injective _), card_range]

/-! ### The task list of a job shop -/

-- A job shop is given by the lists of machines of its jobs. Its operations are the triples
-- `(j, k, m)` where operation `k` of job `j` runs on machine `m`.
private def ops (W : List (List ℕ)) : List (ℕ × ℕ × ℕ) :=
  W.zipIdx.flatMap fun w => w.1.zipIdx.map fun o => (w.2, o.2, o.1)

-- The three machines.
private abbrev IsMachine (m : ℕ) : Prop := m = 1 ∨ m = 2 ∨ m = 3

-- The size of the piece of an operation on machine `m`. Sizes `4`, `6` and `7` add up to `17` only
-- with one piece of each.
private def size (m : ℕ) : ℕ := if m = 1 then 4 else if m = 2 then 6 else 7

-- Chain `0` occupies one processor in every slot. It needs the resource in the first half of each
-- unit of `34` slots.
private def frame (D : ℕ) : List Entry :=
  (List.range (34 * D)).map fun u => ((0, u), decide (u % 34 < 17))

-- The piece of an operation: `size m` tasks without the resource, then `size m` tasks with it. The
-- pieces of job `j` form chain `j + 1`.
private def piece (x : ℕ × ℕ × ℕ) : List Entry :=
  (List.range (2 * size x.2.2)).map fun r =>
    ((x.1 + 1, 16 * x.2.1 + r), decide (size x.2.2 ≤ r))

private def tasks (W : List (List ℕ)) (D : ℕ) : List Entry := frame D ++ (ops W).flatMap piece

-- A plan runs operation `k` of job `j` in unit `s j k`: at most one operation of a machine per
-- unit, and the operations of a job in increasing units.
private structure Plan (W : List (List ℕ)) (D : ℕ) (s : ℕ → ℕ → ℕ) : Prop where
  bound : ∀ {j k m}, (j, k, m) ∈ ops W → s j k < D
  machine : ∀ {j k j' k' m}, (j, k, m) ∈ ops W → (j', k', m) ∈ ops W → s j k = s j' k' →
    j = j' ∧ k = k'
  order : ∀ {j k k' m m'}, (j, k, m) ∈ ops W → (j, k', m') ∈ ops W → k < k' → s j k < s j k'

variable {W J : List (List ℕ)} {s : ℕ → ℕ → ℕ} {τ : ℕ × ℕ → ℕ}

private theorem mem_ops {j k m : ℕ} :
    (j, k, m) ∈ ops W ↔ ∃ w, W[j]? = some w ∧ w[k]? = some m := by
  simp only [ops, List.mem_flatMap, List.mem_map, List.mem_zipIdx_iff_getElem?, Prod.exists,
    Prod.mk.injEq]
  constructor
  · rintro ⟨w, _, hw, m, _, hm, rfl, rfl, rfl⟩
    exact ⟨w, hw, hm⟩
  · rintro ⟨w, hw, hm⟩
    exact ⟨w, j, hw, m, k, hm, rfl, rfl, rfl⟩

private theorem ops_machine {j k m m' : ℕ} (h : (j, k, m) ∈ ops W) (h' : (j, k, m') ∈ ops W) :
    m = m' := by
  obtain ⟨w, hw, hm⟩ := mem_ops.mp h
  obtain ⟨w', hw', hm'⟩ := mem_ops.mp h'
  obtain rfl := Option.some.inj (hw.symm.trans hw')
  exact Option.some.inj (hm.symm.trans hm')

private theorem ops_map (W : List (List ℕ)) : (ops W).map (fun x => x.2.2) = W.flatten := by
  have h : ∀ l : List ℕ, (l.zipIdx.map fun o => o.1) = l := fun l => List.zipIdx_map_fst 0 l
  simp only [ops, List.map_flatMap, List.map_map, Function.comp_def, h]
  rw [← List.flatMap_map (f := Prod.fst) (g := fun l : List ℕ => l), List.zipIdx_map_fst,
    List.flatMap_id']

private theorem ops_pairwise (W : List (List ℕ)) :
    (ops W).Pairwise fun x y => (x.1, x.2.1) ≠ (y.1, y.2.1) := by
  have hidx : ∀ {α : Type} (l : List α), l.zipIdx.Pairwise fun a b => a.2 < b.2 := fun l => by
    rw [← List.pairwise_map (f := Prod.snd) (R := (· < ·)), List.zipIdx_map_snd]
    exact List.pairwise_lt_range'
  refine List.pairwise_flatMap.mpr ⟨fun w _ => ?_, (hidx W).imp ?_⟩
  · exact List.pairwise_map.mpr ((hidx w.1).imp
      fun {a b} h (e : (w.2, a.2) = (w.2, b.2)) => h.ne (Prod.mk.inj e).2)
  · intro w w' h x hx y hy e
    obtain ⟨o, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨o', -, rfl⟩ := List.mem_map.mp hy
    exact h.ne (congrArg Prod.fst e)

private theorem size_le (m : ℕ) : 0 < size m ∧ size m ≤ 7 := by
  unfold size
  split_ifs <;> omega

private theorem mem_tasks {a : Entry} : a ∈ tasks W D ↔
    (∃ u < 34 * D, a = ((0, u), decide (u % 34 < 17))) ∨ ∃ x ∈ ops W, ∃ r < 2 * size x.2.2,
      a = ((x.1 + 1, 16 * x.2.1 + r), decide (size x.2.2 ≤ r)) := by
  simp only [tasks, frame, piece, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    eq_comm]

-- Chain and position identify a task, and for tasks of pieces also the operation.
private theorem piece_key {j k m r j' k' m' r' : ℕ} (hx : (j, k, m) ∈ ops W)
    (hr : r < 2 * size m) (hy : (j', k', m') ∈ ops W) (hr' : r' < 2 * size m')
    (e : (j + 1, 16 * k + r) = (j' + 1, 16 * k' + r')) : (j, k, m) = (j', k', m') ∧ r = r' := by
  have h₁ := (Prod.mk.inj e).1
  have h₂ := (Prod.mk.inj e).2
  have hm := size_le m
  have hm' := size_le m'
  obtain rfl : j = j' := by omega
  obtain rfl : k = k' := by omega
  exact ⟨by rw [ops_machine hx hy], by omega⟩

private theorem tasks_pairwise (W : List (List ℕ)) (D : ℕ) :
    (tasks W D).Pairwise fun a b => a.1 ≠ b.1 := by
  refine List.pairwise_append.mpr ⟨?_, List.pairwise_flatMap.mpr ⟨fun x _ => ?_, ?_⟩, ?_⟩
  · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h e => h.ne (congrArg Prod.snd e))
  · exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h e =>
      h.ne (Nat.add_left_cancel (congrArg Prod.snd e)))
  · refine (ops_pairwise W).imp_of_mem fun {x y} hx hy h a ha b hb e => ?_
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ha
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hb
    have := (piece_key hx (List.mem_range.mp hr) hy (List.mem_range.mp hr') e).1
    exact h (congrArg (fun x : ℕ × ℕ × ℕ => (x.1, x.2.1)) this)
  · intro a ha b hb e
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨x, -, hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hb
    exact absurd (congrArg Prod.fst e) (Nat.succ_ne_zero _).symm

-- The frame has as many tasks as there are slots, so it runs without a break.
private theorem frame_time (h : Runs (tasks W D) (34 * D) τ) {u : ℕ} (hu : u < 34 * D) :
    τ (0, u) = u := by
  have mem : ∀ {v}, v < 34 * D → ((0, v), decide (v % 34 < 17)) ∈ tasks W D := fun hv =>
    mem_tasks.mpr (.inl ⟨_, hv, rfl⟩)
  have grow : ∀ d v, v + d < 34 * D → τ (0, v) + d ≤ τ (0, v + d) := by
    intro d
    induction d with
    | zero => exact fun v _ => le_rfl
    | succ d ih =>
      intro v hv
      exact (Nat.succ_le_succ (ih v (by omega))).trans (h.chain _ (mem (by omega)) _ (mem hv)
        ⟨rfl, Nat.lt_succ_self (v + d)⟩)
  have h₁ := grow u 0 (by omega)
  have h₂ := grow (34 * D - 1 - u) u (by omega)
  have h₃ : τ (0, u + (34 * D - 1 - u)) < 34 * D := h.deadline _ (mem (by omega))
  rw [Nat.zero_add] at h₁
  omega

private theorem size_sum {Y : Finset (ℕ × ℕ × ℕ)} (hY : ∀ x ∈ Y, IsMachine x.2.2) :
    ∑ x ∈ Y, size x.2.2 = 4 * (Y.filter fun x => x.2.2 = 1).card +
      6 * (Y.filter fun x => x.2.2 = 2).card + 7 * (Y.filter fun x => x.2.2 = 3).card := by
  simp only [card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x hx => ?_
  rcases hY x hx with h | h | h <;> simp [h, size]

private theorem plan_of_runs (hW : ∀ x ∈ ops W, IsMachine x.2.2)
    (hsum : 17 * D ≤ ∑ x ∈ (ops W).toFinset, size x.2.2) (h : Runs (tasks W D) (34 * D) τ) :
    Plan W D fun j k => τ (j + 1, 16 * k) / 34 := by
  have hX : ∀ {x}, x ∈ (ops W).toFinset ↔ x ∈ ops W := List.mem_toFinset
  have mem : ∀ {x r}, x ∈ (ops W).toFinset → r < 2 * size x.2.2 →
      ((x.1 + 1, 16 * x.2.1 + r), decide (size x.2.2 ≤ r)) ∈ tasks W D := fun hx hr =>
    mem_tasks.mpr (.inr ⟨_, hX.mp hx, _, hr, rfl⟩)
  have memF : ∀ {u}, u < 34 * D → ((0, u), decide (u % 34 < 17)) ∈ tasks W D := fun hu =>
    mem_tasks.mpr (.inl ⟨_, hu, rfl⟩)
  -- The frame runs a task in every slot, which needs the resource in first halves of units.
  have late : ∀ x ∈ (ops W).toFinset, ∀ r < 2 * size x.2.2, size x.2.2 ≤ r →
      17 ≤ τ (x.1 + 1, 16 * x.2.1 + r) % 34 := by
    intro x hx r hr hlt
    have hu := h.deadline _ (mem hx hr)
    by_contra hearly
    exact absurd (congrArg Prod.fst (h.one _ (memF hu) _ (mem hx hr) (by simpa using hearly)
      (by simpa using hlt) (frame_time h hu))) (Nat.succ_ne_zero _).symm
  obtain ⟨hin, hfill⟩ := pieces_fill_units (T := fun x r => τ (x.1 + 1, 16 * x.2.1 + r)) hsum
    (fun x hx r hr => h.deadline _ (mem hx hr)) late
    (fun x hx r hr y hy r' hr' e => by
      have hu := h.deadline _ (mem hx hr)
      rcases h.two _ (memF hu) _ (mem hx hr) _ (mem hy hr') (frame_time h hu)
        ((frame_time h hu).trans e) with e | e | e
      · exact absurd (congrArg Prod.fst e) (Nat.succ_ne_zero _).symm
      · exact absurd (congrArg Prod.fst e) (Nat.succ_ne_zero _).symm
      · exact piece_key (hX.mp hx) hr (hX.mp hy) hr' e)
    fun x hx r' hr' r hr => h.chain _ (mem hx (hr.trans hr')) _ (mem hx hr')
      ⟨rfl, Nat.add_lt_add_left hr _⟩
  have pos : ∀ m, 0 < 2 * size m := fun m => by have := size_le m; omega
  have bound : ∀ {j k m}, (j, k, m) ∈ ops W → τ (j + 1, 16 * k) / 34 < D := fun hx =>
    Nat.div_lt_of_lt_mul (h.deadline _ (mem (hX.mpr hx) (pos _)))
  refine ⟨bound, fun {j k j' k' m} hx hy e => ?_, fun {j k k' m m'} hx hy hk => ?_⟩
  · -- Two operations of machine `m` in one unit contradict `4 a + 6 b + 7 c = 17`.
    by_contra hne
    have hfull := hfill _ (bound hx)
    rw [size_sum fun x hx => hW x (hX.mp (mem_filter.mp hx).1)] at hfull
    have h2 : 1 < (((ops W).toFinset.filter fun x => τ (x.1 + 1, 16 * x.2.1 + 0) / 34 =
        τ (j + 1, 16 * k) / 34).filter fun x => x.2.2 = m).card :=
      one_lt_card.mpr ⟨(j, k, m), mem_filter.mpr ⟨mem_filter.mpr ⟨hX.mpr hx, rfl⟩, rfl⟩,
        (j', k', m), mem_filter.mpr ⟨mem_filter.mpr ⟨hX.mpr hy, e.symm⟩, rfl⟩,
        fun e' => hne (by simpa using e')⟩
    have hm : IsMachine m := hW _ hx
    rcases hm with rfl | rfl | rfl <;> omega
  · -- The last task of one piece is in a second half, the first task of the next in a first half.
    have hm := size_le m
    have hx' := hX.mpr hx
    have hy' := hX.mpr hy
    have h₁ := (hin _ hx' (2 * size m - 1) (by dsimp only; omega)).1
    have h₂ := late _ hx' (2 * size m - 1) (by dsimp only; omega) (by dsimp only; omega)
    have h₃ := (hin _ hy' 0 (pos _)).2 (size_le m').1
    have h₄ := h.chain _ (mem hx' (show 2 * size m - 1 < 2 * size m by omega)) _
      (mem hy' (pos _)) ⟨rfl, by dsimp only; omega⟩
    dsimp only [Nat.add_zero] at h₁ h₂ h₃ h₄ ⊢
    omega

-- The slot of task `r` of a piece within its unit: the pieces of the machines `1`, `2` and `3`
-- start at `0`, `4` and `10` in both halves.
private def place (m r : ℕ) : ℕ :=
  (if m = 1 then 0 else if m = 2 then 4 else 10) + if r < size m then r else 17 + (r - size m)

private theorem place_lt {m r : ℕ} (hm : IsMachine m) (hr : r < 2 * size m) :
    place m r < 34 ∧ (size m ≤ r → 17 ≤ place m r) := by
  rcases hm with rfl | rfl | rfl <;> simp only [place, size] at hr ⊢ <;> norm_num at hr ⊢ <;>
    split_ifs <;> omega

private theorem place_mono {m r r' : ℕ} (hr : r < r') : place m r < place m r' := by
  have := size_le m
  unfold place
  split_ifs <;> omega

private theorem place_inj {m m' r r' : ℕ} (hm : IsMachine m) (hm' : IsMachine m')
    (hr : r < 2 * size m) (hr' : r' < 2 * size m') (h : place m r = place m' r') :
    m = m' ∧ r = r' := by
  rcases hm with rfl | rfl | rfl <;> rcases hm' with rfl | rfl | rfl <;>
    simp only [place, size] at hr hr' h ⊢ <;> norm_num at hr hr' h ⊢ <;> split_ifs at h <;> omega

-- The start times that a plan gives.
private def startOf (W : List (List ℕ)) (s : ℕ → ℕ → ℕ) : ℕ × ℕ → ℕ
  | (0, u) => u
  | (j + 1, p) => 34 * s j (p / 16) + place ((W.getD j []).getD (p / 16) 0) (p % 16)

private theorem startOf_piece (s : ℕ → ℕ → ℕ) {x : ℕ × ℕ × ℕ} (hx : x ∈ ops W) {r : ℕ}
    (hr : r < 2 * size x.2.2) :
    startOf W s (x.1 + 1, 16 * x.2.1 + r) = 34 * s x.1 x.2.1 + place x.2.2 r := by
  obtain ⟨j, k, m⟩ := x
  have hm := size_le m
  dsimp only at hr ⊢
  obtain ⟨w, hw, hk⟩ := mem_ops.mp hx
  rw [startOf, show (16 * k + r) / 16 = k by omega, show (16 * k + r) % 16 = r by omega]
  simp [List.getD_eq_getElem?_getD, hw, hk]

private theorem runs_of_plan (hW : ∀ x ∈ ops W, IsMachine x.2.2) (h : Plan W D s) :
    Runs (tasks W D) (34 * D) (startOf W s) := by
  -- Two tasks of the frame, or two tasks of pieces, never start together.
  have same : ∀ a ∈ tasks W D, ∀ b ∈ tasks W D, (a.1.1 = 0 ↔ b.1.1 = 0) →
      startOf W s a.1 = startOf W s b.1 → a.1 = b.1 := by
    intro a ha b hb hab e
    rcases mem_tasks.mp ha with ⟨u, -, rfl⟩ | ⟨⟨j, k, m⟩, hx, r, hr, rfl⟩ <;>
      rcases mem_tasks.mp hb with ⟨v, -, rfl⟩ | ⟨⟨j', k', m'⟩, hy, r', hr', rfl⟩
    · exact congrArg (Prod.mk 0) (show u = v from e)
    · exact absurd (hab.mp rfl) (Nat.succ_ne_zero _)
    · exact absurd (hab.mpr rfl) (Nat.succ_ne_zero _)
    · rw [startOf_piece s hx hr, startOf_piece s hy hr'] at e
      have h₁ := (place_lt (hW _ hx) hr).1
      have h₂ := (place_lt (hW _ hy) hr').1
      dsimp only at h₁ h₂ e
      obtain ⟨rfl, rfl⟩ := place_inj (hW _ hx) (hW _ hy) hr hr' (by dsimp only; omega)
      obtain ⟨rfl, rfl⟩ := h.machine hx hy (by omega)
      rfl
  refine ⟨fun a ha => ?_, fun a ha b hb hab => ?_, fun a ha b hb c hc hab hac => ?_,
    fun a ha b hb hra hrb hab => ?_⟩
  · rcases mem_tasks.mp ha with ⟨u, hu, rfl⟩ | ⟨⟨j, k, m⟩, hx, r, hr, rfl⟩
    · exact hu
    · rw [startOf_piece s hx hr]
      have h₁ := (place_lt (hW _ hx) hr).1
      have h₂ := h.bound hx
      dsimp only at h₁ ⊢
      omega
  · obtain ⟨hc, hp⟩ := hab
    rcases mem_tasks.mp ha with ⟨u, -, rfl⟩ | ⟨⟨j, k, m⟩, hx, r, hr, rfl⟩ <;>
      rcases mem_tasks.mp hb with ⟨v, -, rfl⟩ | ⟨⟨j', k', m'⟩, hy, r', hr', rfl⟩
    · exact hp
    · exact absurd hc.symm (Nat.succ_ne_zero _)
    · exact absurd hc (Nat.succ_ne_zero _)
    · rw [startOf_piece s hx hr, startOf_piece s hy hr']
      dsimp only at hc hp hr hr' ⊢
      obtain rfl : j = j' := by omega
      have hm := size_le m
      have hm' := size_le m'
      rcases Nat.lt_or_ge k k' with hk | hk
      · have h₁ : place m r < 34 := (place_lt (hW _ hx) hr).1
        have h₂ := h.order hx hy hk
        omega
      · obtain rfl : k = k' := by omega
        obtain rfl := ops_machine hx hy
        exact Nat.add_lt_add_left (place_mono (by omega)) _
  · have : (a.1.1 = 0 ↔ b.1.1 = 0) ∨ (a.1.1 = 0 ↔ c.1.1 = 0) ∨ (b.1.1 = 0 ↔ c.1.1 = 0) := by
      tauto
    rcases this with e | e | e
    · exact .inl (same a ha b hb e hab)
    · exact .inr (.inl (same a ha c hc e hac))
    · exact .inr (.inr (same b hb c hc e (hab.symm.trans hac)))
  · -- The frame needs the resource in first halves of units, the pieces only in second halves.
    have half : ∀ a ∈ tasks W D, a.2 = true → (a.1.1 = 0 ↔ startOf W s a.1 % 34 < 17) := by
      intro a ha hr
      rcases mem_tasks.mp ha with ⟨u, -, rfl⟩ | ⟨x, hx, r, hr', rfl⟩
      · exact ⟨fun _ => show u % 34 < 17 by simpa using hr, fun _ => rfl⟩
      · have h₁ := place_lt (hW x hx) hr'
        have h₂ := h₁.2 (by simpa using hr)
        rw [startOf_piece s hx hr']
        exact ⟨fun h => absurd h (Nat.succ_ne_zero _), fun h => by omega⟩
    exact same a ha b hb (by rw [half a ha hra, half b hb hrb, hab]) hab

/-! ### Unit job shops on three machines -/

-- Three more jobs, one for each machine `1`, `2` and `3`, bring its load to at least `D`.
private def fill (J : List (List ℕ)) (D : ℕ) : List (List ℕ) :=
  ((List.range 3).map fun j => List.replicate (D - J.flatten.count (j + 1)) (j + 1)) ++ J

private theorem mem_ops_fill {j k m : ℕ} : (j, k, m) ∈ ops (fill J D) ↔
    j < 3 ∧ m = j + 1 ∧ k < D - J.flatten.count m ∨ 3 ≤ j ∧ (j - 3, k, m) ∈ ops J := by
  rw [mem_ops, mem_ops, fill]
  rcases Nat.lt_or_ge j 3 with hj | hj
  · rw [List.getElem?_append_left (by simpa using hj)]
    simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq,
      exists_eq_left', List.getElem?_replicate, hj, true_and, not_le.mpr hj, false_and, or_false]
    constructor
    · intro h
      split_ifs at h with hk
      obtain rfl := Option.some.inj h
      exact ⟨rfl, hk⟩
    · rintro ⟨rfl, hk⟩
      rw [ite_eq_left hk]
  · rw [List.getElem?_append_right (by simpa using hj)]
    simp [hj, not_lt.mpr hj]

private theorem le_size_fill (hJ : ∀ m ∈ J.flatten, IsMachine m) :
    17 * D ≤ ∑ x ∈ (ops (fill J D)).toFinset, size x.2.2 := by
  have hsum : ∀ l : List ℕ, (∀ m ∈ l, IsMachine m) →
      (l.map size).sum = 4 * l.count 1 + 6 * l.count 2 + 7 * l.count 3 := by
    intro l
    induction l with
    | nil => simp
    | cons m l ih =>
      intro h
      have := ih fun m hm => h m (List.mem_cons_of_mem _ hm)
      rcases h m List.mem_cons_self with rfl | rfl | rfl <;>
        simp only [List.map_cons, List.sum_cons, this, List.count_cons] <;> simp [size] <;> ring
  have hnodup : (ops (fill J D)).Nodup := (ops_pairwise _).imp fun h e => h (by rw [e])
  rw [List.sum_toFinset _ hnodup,
    show (fun x : ℕ × ℕ × ℕ => size x.2.2) = size ∘ fun x => x.2.2 from rfl, ← List.map_map,
    ops_map, fill, List.flatten_append, List.map_append, List.sum_append, hsum _ hJ]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons,
    List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.map_append,
    List.map_replicate, List.sum_append, List.sum_replicate, smul_eq_mul]
  simp only [size]
  norm_num
  omega

-- Some elements of a finite set, listed in increasing order.
private theorem exists_enum {S : Finset ℕ} {n : ℕ} (hn : n ≤ S.card) :
    ∃ f : ℕ → ℕ, (∀ k < n, f k ∈ S) ∧ ∀ k' < n, ∀ k < k', f k < f k' := by
  refine ⟨fun k => if h : k < S.card then S.orderEmbOfFin rfl ⟨k, h⟩ else 0, fun k hk => ?_,
    fun k' hk' k hk => ?_⟩
  · simp only [dite_eq_left (hk.trans_le hn)]
    exact S.orderEmbOfFin_mem rfl _
  · simp only [dite_eq_left (hk'.trans_le hn), dite_eq_left ((hk.trans hk').trans_le hn)]
    exact (S.orderEmbOfFin rfl).strictMono hk

-- The units in which a machine is idle suffice for its additional job.
private theorem plan_fill (h : Plan J D s) : ∃ s', Plan (fill J D) D s' := by
  let busy (m : ℕ) : List ℕ := ((ops J).filter fun x => x.2.2 = m).map fun x => s x.1 x.2.1
  have mem_busy : ∀ {j k m}, (j, k, m) ∈ ops J → s j k ∈ busy m := fun {j k m} hx =>
    List.mem_map.mpr ⟨(j, k, m), List.mem_filter.mpr ⟨hx, by simp⟩, rfl⟩
  have card : ∀ m, D - J.flatten.count m ≤ (range D \ (busy m).toFinset).card := fun m => by
    refine le_trans ?_ (le_card_sdiff _ _)
    rw [card_range]
    refine Nat.sub_le_sub_left ((List.toFinset_card_le _).trans_eq ?_) _
    rw [List.length_map, ← List.countP_eq_length_filter, ← ops_map, List.count_eq_countP,
      List.countP_map]
    rfl
  choose f hf hmono using fun m => exists_enum (card m)
  have free : ∀ {m k}, k < D - J.flatten.count m → f m k < D ∧ f m k ∉ busy m := fun hk => by
    simpa using hf _ _ hk
  refine ⟨fun j k => if j < 3 then f (j + 1) k else s (j - 3) k, fun {j k m} hx => ?_,
    fun {j k j' k' m} hx hy e => ?_, fun {j k k' m m'} hx hy hk => ?_⟩
  · rcases mem_ops_fill.mp hx with ⟨hj, rfl, hk⟩ | ⟨hj, hx⟩
    · simpa only [hj, ite_true] using (free hk).1
    · simpa only [not_lt.mpr hj, ite_false] using h.bound hx
  · rcases mem_ops_fill.mp hx with ⟨hj, rfl, hk⟩ | ⟨hj, hx⟩ <;>
      rcases mem_ops_fill.mp hy with ⟨hj', hm, hk'⟩ | ⟨hj', hy⟩
    · obtain rfl : j = j' := by omega
      simp only [hj, ite_true] at e
      refine ⟨rfl, ?_⟩
      rcases lt_trichotomy k k' with hlt | heq | hlt
      · exact absurd e (hmono _ _ hk' _ hlt).ne
      · exact heq
      · exact absurd e (hmono _ _ hk _ hlt).ne'
    · simp only [hj, not_lt.mpr hj', ite_true, ite_false] at e
      exact absurd (e ▸ mem_busy hy) (free hk).2
    · subst hm
      simp only [hj', not_lt.mpr hj, ite_true, ite_false] at e
      exact absurd (e ▸ mem_busy hx) (free hk').2
    · simp only [not_lt.mpr hj, not_lt.mpr hj', ite_false] at e
      have := h.machine hx hy e
      omega
  · rcases mem_ops_fill.mp hx with ⟨hj, rfl, -⟩ | ⟨hj, hx⟩ <;>
      rcases mem_ops_fill.mp hy with ⟨hj', rfl, hk'⟩ | ⟨hj', hy⟩
    · simpa only [hj, ite_true] using hmono _ _ hk' _ hk
    · omega
    · omega
    · simpa only [not_lt.mpr hj, ite_false] using h.order hx hy hk

-- With more units than operations, the operations can run one after another.
private theorem plan_sequential (J : List (List ℕ)) :
    Plan J (J.flatten.length + 1) fun j k => (J.take j).flatten.length + k := by
  have next : ∀ {j k m}, (j, k, m) ∈ ops J → ∀ j', j < j' →
      (J.take j).flatten.length + k < (J.take j').flatten.length := by
    intro j k m hx j' hj
    obtain ⟨w, hw, hm⟩ := mem_ops.mp hx
    have hk := (List.getElem?_eq_some_iff.mp hm).1
    have h₁ : (J.take (j + 1)).flatten.length = (J.take j).flatten.length + w.length := by
      simp [List.take_add_one, hw]
    have h₂ : (J.take (j + 1)).flatten.length ≤ (J.take j').flatten.length :=
      (List.take_sublist_take_left hj).flatten.length_le
    omega
  refine ⟨fun {j k m} hx => ?_, fun {j k j' k' m} hx hy e => ?_, fun _ _ h => ?_⟩
  · have h₁ := next hx (j + 1) (Nat.lt_succ_self j)
    have h₂ : (J.take (j + 1)).flatten.length ≤ J.flatten.length :=
      (List.take_sublist _ _).flatten.length_le
    omega
  · rcases lt_trichotomy j j' with hj | rfl | hj
    · have := next hx j' hj
      omega
    · exact ⟨rfl, by omega⟩
    · have := next hy j hj
      omega
  · exact Nat.add_lt_add_left h _

private def machines (jobs : List (List (ℕ × ℕ))) : List (List ℕ) :=
  jobs.map fun job => job.map Prod.snd

section

variable {i : JobShopSchedulingInstance}

private theorem task_ext {t t' : JobShopScheduling.Task i} (h₁ : t.1.val = t'.1.val)
    (h₂ : t.2.val = t'.2.val) : t = t' := by
  obtain ⟨j, k⟩ := t
  obtain ⟨j', k'⟩ := t'
  obtain rfl : j = j' := Fin.ext h₁
  obtain rfl : k = k' := Fin.ext h₂
  rfl

private theorem mem_ops_machines {j k m : ℕ} : (j, k, m) ∈ ops (machines i.2.1) ↔
    ∃ t : JobShopScheduling.Task i, t.1.val = j ∧ t.2.val = k ∧ taskProcessor i t = m := by
  rw [mem_ops]
  constructor
  · rintro ⟨w, hw, hm⟩
    simp only [machines, List.getElem?_map, Option.map_eq_some_iff] at hw
    obtain ⟨job, hjob, rfl⟩ := hw
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hm
    obtain ⟨o, ho, rfl⟩ := hm
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hjob
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp ho
    exact ⟨⟨⟨j, hj⟩, ⟨k, hk⟩⟩, rfl, rfl, rfl⟩
  · rintro ⟨⟨⟨j, hj⟩, ⟨k, hk⟩⟩, rfl, rfl, rfl⟩
    exact ⟨(i.2.1[j]).map Prod.snd, by simp [machines, hj],
      by simpa [taskProcessor] using ⟨_, List.getElem?_eq_getElem hk⟩⟩

variable (hi : ∀ t, taskLength i t = 1)

include hi

private theorem plan_of_feasible (h : JobShopSchedulingFeasible i) :
    ∃ s, Plan (machines i.2.1) i.2.2 s := by
  classical
  obtain ⟨σ, hinj, -, hstep, hlast⟩ := h
  let s : ℕ → ℕ → ℕ := fun j k =>
    if h : ∃ t : JobShopScheduling.Task i, t.1.val = j ∧ t.2.val = k then σ h.choose else 0
  have hs : ∀ t : JobShopScheduling.Task i, s t.1 t.2 = σ t := fun t => by
    have h : ∃ t' : JobShopScheduling.Task i, t'.1.val = t.1.val ∧ t'.2.val = t.2.val :=
      ⟨t, rfl, rfl⟩
    simp only [s, dite_eq_left h]
    rw [task_ext h.choose_spec.1 h.choose_spec.2]
  have grow : ∀ j (d : ℕ) (k k' : Fin (i.2.1.get j).length), k'.val = k.val + d →
      σ ⟨j, k⟩ + d ≤ σ ⟨j, k'⟩ := by
    intro j d
    induction d with
    | zero =>
      intro k k' hk
      obtain rfl : k' = k := Fin.ext hk
      exact le_rfl
    | succ d ih =>
      intro k k' hk
      have h₁ := ih k ⟨k.val + d, by omega⟩ rfl
      have h₂ := hstep j ⟨k.val + d, by omega⟩ k' hk
      rw [hi] at h₂
      omega
  refine ⟨s, fun {j k m} hx => ?_, fun {j k j' k' m} hx hy e => ?_,
    fun {j k k' m m'} hx hy hk => ?_⟩ <;> obtain ⟨⟨j, k⟩, rfl, rfl, rfl⟩ := mem_ops_machines.mp hx
  · rw [hs ⟨j, k⟩]
    have hk := k.isLt
    have h₁ := grow j ((i.2.1.get j).length - 1 - k.val) k ⟨(i.2.1.get j).length - 1, by omega⟩
      (by dsimp only; omega)
    have h₂ := hlast j ⟨(i.2.1.get j).length - 1, by omega⟩ (by dsimp only; omega)
    rw [hi] at h₂
    omega
  · obtain ⟨t', rfl, rfl, hp⟩ := mem_ops_machines.mp hy
    rw [hs ⟨j, k⟩, hs t'] at e
    obtain rfl := hinj _ t' hp.symm e
    exact ⟨rfl, rfl⟩
  · obtain ⟨⟨j', k'⟩, hj, rfl, rfl⟩ := mem_ops_machines.mp hy
    obtain rfl : j' = j := Fin.ext hj
    replace hk : k.val < k'.val := hk
    rw [hs ⟨j', k⟩, hs ⟨j', k'⟩]
    have := grow j' (k'.val - k.val) k k' (by omega)
    omega

private theorem feasible_of_plan (hD : D ≤ i.2.2) (h : Plan (fill (machines i.2.1) D) D s) :
    JobShopSchedulingFeasible i := by
  have mem : ∀ t : JobShopScheduling.Task i,
      (t.1.val + 3, t.2.val, taskProcessor i t) ∈ ops (fill (machines i.2.1) D) := fun t =>
    mem_ops_fill.mpr (.inr ⟨Nat.le_add_left _ _, mem_ops_machines.mpr ⟨t, rfl, rfl, rfl⟩⟩)
  refine ⟨fun t => s (t.1 + 3) t.2, fun t t' hp e => ?_, fun t t' _ hlt => ?_, fun j k k' hk => ?_,
    fun j k _ => ?_⟩
  · have := h.machine (mem t) (hp ▸ mem t') e
    exact task_ext (by omega) this.2
  · rw [hi]
    exact hlt
  · rw [hi]
    exact h.order (mem ⟨j, k⟩) (mem ⟨j, k'⟩) (by dsimp only; omega)
  · rw [hi]
    exact (h.bound (mem ⟨j, k⟩)).trans_le hD

end

-- The jobs of a shop, as lists of machines, with its deadline.
private abbrev Shop := List (List ℕ) × ℕ

-- The deadline is written in binary, but it can be capped just above the number of operations,
-- where the job shop always has a schedule.
private def cap (c : Shop) : ℕ := min c.2 (c.1.flatten.length + 1)

private def toChains (c : Shop) : PrecedenceResourceSchedulingInstance :=
  inst (tasks (fill c.1 (cap c)) (cap c)) (34 * cap c)

private theorem toChains_iff {i : JobShopSchedulingInstance}
    (h : ThreeProcessorUnitJobShop.RestrictedWellFormed i) :
    WellFormed (toChains (machines i.2.1, i.2.2)) ∧
      PrecedenceFeasible (toChains (machines i.2.1, i.2.2)) ↔ JobShopSchedulingFeasible i := by
  obtain ⟨⟨⟨-, -, hproc, -, hD⟩, h3, -⟩, hlen⟩ := h
  have hi : ∀ t, taskLength i t = 1 := fun t => hlen _ (List.get_mem _ _) _ (List.get_mem _ _)
  have hJ : ∀ m ∈ (machines i.2.1).flatten, IsMachine m := by
    intro m hm
    simp only [machines, List.mem_flatten, List.mem_map] at hm
    obtain ⟨_, ⟨job, hjob, rfl⟩, hm⟩ := hm
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hm
    have := hproc job hjob o ho
    unfold IsMachine
    omega
  have hW : ∀ D, ∀ x ∈ ops (fill (machines i.2.1) D), IsMachine x.2.2 := by
    rintro D ⟨j, k, m⟩ hx
    rcases mem_ops_fill.mp hx with ⟨hj, rfl, -⟩ | ⟨-, hx⟩
    · unfold IsMachine
      dsimp only
      omega
    · refine hJ m ?_
      rw [← ops_map]
      exact List.mem_map.mpr ⟨_, hx, rfl⟩
  have hts := tasks_pairwise (fill (machines i.2.1) (cap (machines i.2.1, i.2.2)))
    (cap (machines i.2.1, i.2.2))
  have hwf : WellFormed (toChains (machines i.2.1, i.2.2)) :=
    inst_wellFormed hts (Nat.mul_pos (by decide) (lt_min hD (Nat.succ_pos _)))
  rw [and_iff_right hwf, toChains, feasible_iff hts]
  constructor
  · rintro ⟨τ, hτ⟩
    exact feasible_of_plan hi (min_le_left _ _) (plan_of_runs (hW _) (le_size_fill hJ) hτ)
  · intro hf
    have : ∃ s, Plan (machines i.2.1) (cap (machines i.2.1, i.2.2)) s := by
      rcases le_total i.2.2 ((machines i.2.1).flatten.length + 1) with hle | hle
      · rw [cap, min_eq_left hle]
        exact plan_of_feasible hi hf
      · rw [cap, min_eq_right hle]
        exact ⟨_, plan_sequential _⟩
    obtain ⟨s, hs⟩ := this
    obtain ⟨s', hs'⟩ := plan_fill hs
    exact ⟨_, runs_of_plan (hW _) hs'⟩

/-! ### Polynomial time -/

open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open StreamScan FrameLoop

-- The well-formedness of a unit job shop on three machines, as a test: first for one job, whose
-- consecutive operations must run on different machines.
private def goodJob (job : List (ℕ × ℕ)) : Bool :=
  decide (0 < job.length) && (job.all (fun o =>
    decide (o.1 = 1) && (decide (0 < o.2) && decide (o.2 < 4))) &&
  job.zipIdx.all fun a => job.zipIdx.all fun b =>
    !(decide (a.2 + 1 = b.2) && decide (a.1.2 = b.1.2)))

private def good (i : JobShopSchedulingInstance) : Bool :=
  decide (i.1 = 3) && (decide (0 < i.2.2) && i.2.1.all goodJob)

private theorem goodJob_iff (job : List (ℕ × ℕ)) : goodJob job = true ↔ job ≠ [] ∧
    (∀ o ∈ job, o.1 = 1 ∧ 0 < o.2 ∧ o.2 < 4) ∧ job.IsChain fun t t' => t.2 ≠ t'.2 := by
  have hchain : (∀ a ∈ job.zipIdx, ∀ b ∈ job.zipIdx, a.2 + 1 = b.2 → ¬ a.1.2 = b.1.2) ↔
      job.IsChain fun t t' => t.2 ≠ t'.2 := by
    rw [List.isChain_iff_getElem]
    constructor
    · intro h n hn
      exact h (job[n], n) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem _))
        (job[n + 1], n + 1) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hn)) rfl
    · rintro h ⟨a, n⟩ ha ⟨b, n'⟩ hb (rfl : n + 1 = n')
      obtain ⟨h₁, e₁⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp ha)
      obtain ⟨h₂, e₂⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hb)
      dsimp only at e₁ e₂ ⊢
      rw [← e₁, ← e₂]
      exact h n h₂
  simp only [goodJob, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, not_and, hchain, List.length_pos_iff]

private theorem good_iff (i : JobShopSchedulingInstance) :
    good i = true ↔ ThreeProcessorUnitJobShop.RestrictedWellFormed i := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, goodJob_iff]
  constructor
  · rintro ⟨h3, hD, h⟩
    refine ⟨⟨⟨by omega, fun job hj => (h job hj).1, fun job hj o ho => ?_,
      fun job hj => (h job hj).2.2, hD⟩, h3, 1, fun job hj o ho => ((h job hj).2.1 o ho).1⟩,
      fun job hj o ho => ((h job hj).2.1 o ho).1⟩
    have := (h job hj).2.1 o ho
    omega
  · rintro ⟨⟨⟨-, hne, hproc, hdiff, hD⟩, h3, -⟩, hlen⟩
    refine ⟨h3, hD, fun job hj => ⟨hne job hj, fun o ho => ⟨hlen job hj o ho, ?_⟩, hdiff job hj⟩⟩
    have := hproc job hj o ho
    omega

section

variable {α β : Type} [BitstringEncoding α] [BitstringEncoding β]

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp .natEq

private theorem polyLt {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a < g a) := (hf.pair hg).comp .natLt

-- A list passes a test when the list of its failures has length `0`.
private theorem polyAll {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun q : α × β => p q.1 q.2) : PolyRaw fun a => (l a).all (p a) := by
  have hfail : PolyRaw fun a => (l a).flatMap fun b => if p a b then [] else [0] :=
    hl.listFlatMap (hp.ite .nil (.const [0]))
  refine (polyEq (hfail.comp .length) (.const 0)).congr fun a => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.length_eq_zero_iff, List.flatMap_eq_nil_iff,
    List.all_eq_true]
  exact forall₂_congr fun b _ => by cases p a b <;> simp

end

private theorem polyGood : PolyRaw good := by
  have hop : PolyRaw fun q : List (ℕ × ℕ) × (ℕ × ℕ) =>
      decide (q.2.1 = 1) && (decide (0 < q.2.2) && decide (q.2.2 < 4)) :=
    .boolOp and (polyEq .snd_fst (.const 1))
      (.boolOp and (polyLt (.const 0) .snd_snd) (polyLt .snd_snd (.const 4)))
  have hnext : PolyRaw fun q : (List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) =>
      !(decide (q.1.2.2 + 1 = q.2.2) && decide (q.1.2.1.2 = q.2.1.2)) := by
    have h : PolyRaw fun q : (List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) => q.1.2 :=
      PolyRaw.fst.comp .snd
    exact .boolOp (fun a b => !(a && b)) (polyEq ((h.comp .snd).comp .succ) .snd_snd)
      (polyEq ((h.comp .fst).comp .snd) (PolyRaw.snd_fst.comp .snd))
  have hjob : PolyRaw goodJob :=
    .boolOp and (polyLt (.const 0) .length) (.boolOp and (polyAll .id hop)
      (polyAll .zipIdx (polyAll (l := fun q : List (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) => q.1.zipIdx)
        (PolyRaw.fst.comp .zipIdx) hnext)))
  exact .boolOp and (polyEq .fst (.const 3)) (.boolOp and (polyLt (.const 0) .snd_snd)
    (polyAll (p := fun _ job => goodJob job) .snd_fst (PolyRaw.snd.comp hjob)))

private theorem cap_le (c : Shop) : cap c ≤ (bitEncode c).length + 1 := by
  have h : ∀ J : List (List ℕ), J.flatten.length ≤ (bitEncode J).length := by
    intro J
    induction J with
    | nil => simp
    | cons w J ih =>
      have := PolyRaw.length_le_encode_list w
      rw [PolyRaw.encode_cons, List.flatten_cons, List.length_append, List.length_append,
        length_delimit]
      omega
  have := h c.1
  rw [PolyRaw.encode_prod, List.length_append, length_delimit, cap]
  omega

private theorem polyCap : PolyRaw cap := by
  have h : PolyRaw fun c : Shop => c.1.flatten.length + 1 :=
    ((PolyRaw.fst.comp .flatten).comp .length).comp .succ
  exact (PolyRaw.natSub .snd (PolyRaw.natSub .snd h)).congr fun c => Nat.sub_sub_eq_min _ _

private theorem polyFill : PolyRaw fun c : Shop => fill c.1 (cap c) := by
  -- The number of operations on machine `j + 1`.
  have hcount : PolyRaw fun q : Shop × ℕ => q.1.1.flatten.count (q.2 + 1) := by
    have h : PolyRaw fun q : Shop × ℕ => q.1.1.flatten.flatMap fun m =>
        if decide (m = q.2 + 1) then [m] else [] :=
      ((PolyRaw.fst.comp .fst).comp .flatten).listFlatMap
        ((polyEq .snd ((PolyRaw.fst.comp .snd).comp .succ)).ite (.singleton .snd) .nil)
    refine (h.comp .length).congr fun q => ?_
    induction q.1.1.flatten with
    | nil => rfl
    | cons m l ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.count_cons]
      by_cases hm : m = q.2 + 1 <;> simp [hm, Nat.add_comm]
  have hjob : PolyRaw fun q : Shop × ℕ =>
      List.replicate (cap q.1 - q.1.1.flatten.count (q.2 + 1)) (q.2 + 1) := by
    have h := (PolyRaw.range (PolyRaw.natSub (PolyRaw.fst.comp polyCap) hcount) (.X + 1)
      fun q : Shop × ℕ => by
        have := cap_le q.1
        rw [PolyRaw.encode_prod, List.length_append, length_delimit]
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        omega).listMap (f := fun q _ => q.2 + 1) ((PolyRaw.fst.comp .snd).comp .succ)
    exact h.congr fun q => by rw [List.map_const', List.length_range]
  exact ((PolyRaw.const (List.range 3)).listMap hjob).append .fst

private theorem polyOps : PolyRaw ops := by
  have h : PolyRaw fun q : List (List ℕ) × (List ℕ × ℕ) =>
      q.2.1.zipIdx.map fun o => (q.2.2, o.2, o.1) :=
    PolyRaw.listMapIdx (f := fun (q : List (List ℕ) × (List ℕ × ℕ)) o => (q.2.2, o.2, o.1))
      .snd_fst ((PolyRaw.fst.comp .snd_snd).pair (.pair .snd_snd .snd_fst))
  exact PolyRaw.listFlatMapIdx (h := fun W : List (List ℕ) => W) .id h

private theorem polyFrame : PolyRaw fun c : Shop => frame (cap c) := by
  have hmod : PolyRaw fun q : Shop × ℕ => q.2 % 34 :=
    (PolyRaw.natSub .snd (.natMul (.const 34) (.natDiv .snd (.const 34)))).congr fun q =>
      (Nat.mod_def _ _).symm
  exact (PolyRaw.range (.natMul (.const 34) polyCap) (34 * .X + 34) fun c => by
      have := cap_le c
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      omega).listMap (f := fun _ u => ((0, u), decide (u % 34 < 17)))
    (.pair (.pair (.const 0) .snd) (polyLt hmod (.const 17)))

private theorem polyPiece : PolyRaw piece := by
  have hsize : PolyRaw fun x : ℕ × ℕ × ℕ => size x.2.2 :=
    ((polyEq .snd_snd (.const 1)).ite (.const 4)
      ((polyEq .snd_snd (.const 2)).ite (.const 6) (.const 7))).congr fun x => by simp [size]
  have hpos : PolyRaw fun q : (ℕ × ℕ × ℕ) × ℕ => 16 * q.1.2.1 + q.2 :=
    .natAdd (.natMul (.const 16) (PolyRaw.fst.comp .snd_fst)) .snd
  exact (PolyRaw.range (.natMul (.const 2) hsize) 14 fun x => by
      have := size_le x.2.2
      simp only [Polynomial.eval_ofNat]
      omega).listMap
    (f := fun x r => ((x.1 + 1, 16 * x.2.1 + r), decide (size x.2.2 ≤ r)))
    (.pair (.pair ((PolyRaw.fst.comp .fst).comp .succ) hpos)
      ((polyLt (PolyRaw.fst.comp hsize) (PolyRaw.snd.comp .succ)).congr fun q => by
        simp only [Nat.lt_succ_iff]))

private theorem polyInst : PolyRaw fun q : List Entry × ℕ => inst q.1 q.2 := by
  have hrow : PolyRaw fun q : (List Entry × ℕ) × Entry => [if q.2.2 then 1 else 0] :=
    .singleton (PolyRaw.snd_snd.ite (.const 1) (.const 0))
  have hbefore : PolyRaw fun q : (List Entry × (Entry × ℕ)) × (Entry × ℕ) =>
      decide (q.1.2.1.1.1 = q.2.1.1.1) && decide (q.1.2.1.1.2 < q.2.1.1.2) := by
    have h₁ : PolyRaw fun q : (List Entry × (Entry × ℕ)) × (Entry × ℕ) => q.1.2.1.1 :=
      (PolyRaw.fst.comp .snd_fst).comp .fst
    have h₂ : PolyRaw fun q : (List Entry × (Entry × ℕ)) × (Entry × ℕ) => q.2.1.1 :=
      PolyRaw.snd_fst.comp .fst
    exact .boolOp and (polyEq (h₁.comp .fst) (h₂.comp .fst)) (polyLt (h₁.comp .snd) (h₂.comp .snd))
  have hfrom : PolyRaw fun q : List Entry × (Entry × ℕ) => arcsFrom q.1 q.2 :=
    (PolyRaw.listFlatMapIdx (h := fun q : List Entry × (Entry × ℕ) => q.1)
      (f := fun q b => if decide (q.2.1.1.1 = b.1.1.1) && decide (q.2.1.1.2 < b.1.1.2) then
        [(q.2.2, b.2)] else []) .fst
      (hbefore.ite (.singleton (.pair (PolyRaw.fst.comp .snd_snd) .snd_snd)) .nil)).congr
      fun q => by simp [arcsFrom]
  have harcs : PolyRaw arcs :=
    PolyRaw.listFlatMapIdx (h := fun ts : List Entry => ts) (f := arcsFrom) .id hfrom
  exact .pair (.pair (.const 2) (.pair (.const 1) (.pair (.const [1])
    (.pair (PolyRaw.fst.listMap hrow) .snd)))) (PolyRaw.fst.comp harcs)

private theorem polyToChains : PolyRaw toChains := by
  have htasks : PolyRaw fun c : Shop => tasks (fill c.1 (cap c)) (cap c) :=
    polyFrame.append ((polyFill.comp polyOps).listFlatMap (PolyRaw.snd.comp polyPiece))
  exact (htasks.pair (.natMul (.const 34) polyCap)).comp polyInst

/-! ### The reduction -/

-- An instance without processors, which is not well formed.
private def junk : PrecedenceResourceSchedulingInstance := ((0, 0, [], [], 0), [])

private theorem jobShop_polyManyOneRed :
    Cslib.Complexity.PolyManyOneRed ThreeProcessorUnitJobShop.threeProcessorUnitJobShopDec
      resourceConstrainedSchedulingChainsUnitResourceDec := by
  let f : JobShopSchedulingInstance → PrecedenceResourceSchedulingInstance := fun i =>
    if good i then toChains (machines i.2.1, i.2.2) else junk
  have hmachines : PolyRaw fun i : JobShopSchedulingInstance => (machines i.2.1, i.2.2) :=
    .pair (PolyRaw.snd_fst.listMap (f := fun _ (job : List (ℕ × ℕ)) => job.map Prod.snd)
      (PolyRaw.snd.listMap (PolyRaw.snd.comp .snd))) .snd_snd
  have hf : PolyRaw f := polyGood.ite (hmachines.comp polyToChains) (.const junk)
  have hcan := polyCanonical_prod polyCanonical_nat (polyCanonical_prod (polyCanonical_list
    (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat)))
    polyCanonical_nat)
  have hdec := polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
    polyDecodable_nat)
  refine ⟨fun x => bitEncode ((bitDecode (α := JobShopSchedulingInstance) x).elim junk f),
    (PolyRaw.decodeElim hcan hdec hf junk).comp
      MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode, fun x => ?_⟩
  have hjunk : ¬ WellFormed junk := fun h => absurd h.2.1 (by decide)
  simp only [ThreeProcessorUnitJobShop.threeProcessorUnitJobShopDec,
    resourceConstrainedSchedulingChainsUnitResourceDec, bitDecode_bitEncode]
  cases bitDecode (α := JobShopSchedulingInstance) x with
  | none => simp [hjunk]
  | some i =>
    refine decide_eq_decide.mpr ?_
    simp only [Option.elim_some, f]
    by_cases hi : good i
    · rw [ite_eq_left hi, toChains_iff ((good_iff i).mp hi), and_iff_right ((good_iff i).mp hi)]
    · rw [ite_eq_right hi]
      exact ⟨fun h => absurd ((good_iff i).mpr h.1) hi, fun h => absurd h.1 hjunk⟩

/-- **SAT reduces to RESOURCE CONSTRAINED SCHEDULING with two processors, chains and a unit
resource.** The reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Błażewicz, Lenstra and Rinnooy Kan (1983), Theorem 7; Garey
and Johnson (1979), [SS10]. -/
public theorem satDec_polyManyOneRed_resourceConstrainedSchedulingChainsUnitResource :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec resourceConstrainedSchedulingChainsUnitResourceDec :=
  Cslib.Complexity.PolyManyOneRed.trans
    ThreeProcessorUnitJobShop.satDec_polyManyOneRed_threeProcessorUnitJobShop
    jobShop_polyManyOneRed

end MetaMathlibExt.Complexity.NPComplete.ResourceConstrainedSchedulingChainsUnitResource
