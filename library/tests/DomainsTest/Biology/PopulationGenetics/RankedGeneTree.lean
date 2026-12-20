/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTreeCost
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases

/-!
# Tests for ordered coalescences in dated trees

The expected probabilities are obtained from the continuous-time integral and uniform root
pairs; none of the deferred theorems are imported.
-/

namespace DomainsTest.Biology.PopulationGenetics.RankedGeneTree

open MathlibExt.Biology.PopulationGenetics.Coalescent
open MathlibExt.Biology.PopulationGenetics.MultispeciesCoalescent
open Domains.Biology.PopulationGenetics.RankedGeneTree Finset

private def pair {n : ℕ} (a b : Fin n) (h : a ≠ b) : LineagePair n := ⟨{a, b}, card_pair h⟩

private def ab : RankedHistory 3
  | ⟨0, _⟩ => pair (n := 3) 0 1 (by decide)
  | ⟨1, _⟩ => pair (n := 2) 0 1 (by decide)

private def ac : RankedHistory 3
  | ⟨0, _⟩ => pair (n := 3) 0 2 (by decide)
  | ⟨1, _⟩ => pair (n := 2) 0 1 (by decide)

private def dated (G : RankedHistory 3) (t : ℝ) (ht : 0 < t) : DatedTree 3 where
  history := G
  age i := if i.val = 0 then 1 else 1 + t
  increasing := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
  nonneg := by intro i; split <;> linarith

private example (t : ℝ) (ht : 0 < t) :
    (dated ab t ht).toSpeciesTree (by decide) = triple t := by
  change SpeciesTree.node (.node (.leaf 0) (.leaf 1) ((1 + t) - 1)) (.leaf 2) 0 = _
  simp [triple]

private def pops := blocksAfter ab 1

example : topology ab ≠ topology ac ∧ topology ab = tripleTree {0, 1} := by decide +kernel

example : minimumLineages (dated ab 1 one_pos) ab 1 = 2 ∧
    minimumLineages (dated ab 1 one_pos) ac 1 = 3 := by decide +kernel

private theorem lone_pair (t : ℝ) : intervalMass pops ab 0 1 t = 1 - Real.exp (-t) := by
  have f : fits pops ab 1 = true := by decide +kernel
  have r₀ : totalRate pops ab 0 = 1 := by decide +kernel
  have r₁ : totalRate pops ab 1 = 0 := by decide +kernel
  simp only [intervalMass, show 0 < 3 - 1 by decide, f, and_self, ite_true, r₀, r₁,
    Nat.cast_one, Nat.cast_zero, neg_zero, zero_mul, Real.exp_zero, mul_one, neg_one_mul]
  rw [intervalIntegral.integral_comp_neg Real.exp, integral_exp]
  simp

private theorem ranked_triple (S G : RankedHistory 3) (t : ℝ) (ht : 0 < t) :
    rankedProbability (dated S t ht) G =
      intervalMass (blocksAfter S 1) G 0 0 t / 3 + intervalMass (blocksAfter S 1) G 0 1 t +
      intervalMass (blocksAfter S 1) G 0 2 t := by
  have e : (List.finRange (3 - 2)).map (epoch (dated S t ht)) = [(blocksAfter S 1, t)] := by
    change [(blocksAfter S 1, (1 + t) - 1)] = _
    simp
  have r₀ : rootSuffix 3 0 = (3 : ℝ)⁻¹ := by norm_num [rootSuffix, show Icc 2 3 = {2, 3} by decide]
  have r₁ : rootSuffix 3 1 = 1 := by norm_num [rootSuffix]
  have r₂ : rootSuffix 3 2 = 1 := by norm_num [rootSuffix]
  rw [rankedProbability, e]
  simp only [pathSum, Nat.sub_zero, sum_range_succ, sum_range_zero, Nat.zero_add, r₀, r₁, r₂]
  ring

private theorem zeros (P : List (Finset (Fin 3))) (G : RankedHistory 3)
    (hf : fits P G 2 = false) (t : ℝ) : intervalMass P G 0 2 t = 0 := by
  simp [intervalMass, hf]

private theorem match_prob {t : ℝ} (ht : 0 < t) :
    rankedProbability (dated ab t ht) ab = 1 - (2 / 3) * Real.exp (-t) := by
  rw [ranked_triple, zeros _ _ (by decide +kernel), ← show pops = blocksAfter ab 1 from rfl,
    lone_pair, intervalMass_noJump, show totalRate pops ab 0 = 1 by decide +kernel]
  push_cast
  rw [neg_one_mul]
  ring

private theorem discord_prob (S G : RankedHistory 3) {t : ℝ} (ht : 0 < t)
    (hf : fits (blocksAfter S 1) G 1 = false) (hr : totalRate (blocksAfter S 1) G 0 = 1) :
    rankedProbability (dated S t ht) G = Real.exp (-t) / 3 := by
  rw [ranked_triple]
  simp [intervalMass, hf, hr]

/-- Positive length `log 2`: exchanging the species cherry, while keeping the *same*
ranked gene tree, changes the probability from `2/3` to `1/6`. An unconditioned survival
factor, equiprobable-topologies rule or missing root divisor fails this check. -/
private theorem positive_triples :
    rankedProbability (dated ab (Real.log 2) (Real.log_pos (by norm_num))) ab = 2 / 3 ∧
    rankedProbability (dated ac (Real.log 2) (Real.log_pos (by norm_num))) ab = 1 / 6 := by
  rw [match_prob, discord_prob ac ab _ (by decide +kernel) (by decide +kernel),
    Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

/-- The same three-leaf example evaluated by the spectral *forward table*, including
its lower bounds and root denominator; compare `positive_triples`, proved by integration. -/
private theorem table_triples :
    let S := dated ab (Real.log 2) (Real.log_pos (by norm_num))
    tableProbability S ab = 2 / 3 ∧ tableProbability S ac = 1 / 6 := by
  dsimp only
  let S := dated ab (Real.log 2) (Real.log_pos (by norm_num))
  change tableProbability S ab = _ ∧ tableProbability S ac = _
  have ep : epoch S (0 : Fin (3 - 2)) = (pops, Real.log 2) := by
    change (_, 1 + Real.log 2 - 1) = _
    simp
    rfl
  have h₀ : minimumLineages S ab 0 = 3 := by decide +kernel
  have h₁ : minimumLineages S ab 1 = 2 := by decide +kernel
  have k₀ : minimumLineages S ac 0 = 3 := by decide +kernel
  have k₁ : minimumLineages S ac 1 = 3 := by decide +kernel
  have rt : (totalRate pops ab 0 = 1 ∧ totalRate pops ab 1 = 0) ∧ totalRate pops ac 0 = 1 := by
    decide +kernel
  have E : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
  simp only [tableProbability, forwardRow, show 3 - 2 = 1 by decide, h₀, h₁, k₀, k₁,
    show List.finRange (3 - 2) = [0] by decide, List.take_succ_cons, List.take_zero,
    List.foldl_cons, List.foldl_nil, Fin.val_zero, Nat.zero_add, ep,
    show Icc 2 3 = {2, 3} by decide, Icc_self, sum_singleton,
    sum_insert (by decide : 2 ∉ ({3} : Finset ℕ))]
  have c₃ : Fintype.card (RankedHistory 3) = 3 := by decide +kernel
  have c₂ : Fintype.card (RankedHistory 2) = 1 := by decide +kernel
  norm_num [c₂, c₃, spectral, h₀, h₁, k₀, k₁, show range 2 = {0, 1} by decide,
    show ({0, 1} : Finset ℕ).erase 1 = {0} by decide, rt.1.1, rt.1.2, rt.2, E]

/-- The independently defined branch-length tree and unranked MSC agree on the matching
triple, which has just one possible ranking. -/
example {t : ℝ} (ht : 0 < t) :
    rankedProbability (dated ab t ht) ab = geneTreeProb (triple t) (· = tripleTree {0, 1}) := by
  rw [match_prob, geneTreeProb_triple_matching]

/-- Two rankings of a balanced four-leaf topology: merge the two cherries in opposite
orders. They are different prescribed histories with the same unranked clades. -/
private def leftFirst : RankedHistory 4
  | ⟨0, _⟩ => pair (n := 4) 0 1 (by decide)
  | ⟨1, _⟩ => pair (n := 3) 1 2 (by decide)
  | ⟨2, _⟩ => pair (n := 2) 0 1 (by decide)

private def rightFirst : RankedHistory 4
  | ⟨0, _⟩ => pair (n := 4) 2 3 (by decide)
  | ⟨1, _⟩ => pair (n := 3) 0 1 (by decide)
  | ⟨2, _⟩ => pair (n := 2) 0 1 (by decide)

example : topology leftFirst = topology rightFirst ∧
    rankings 4 (topology leftFirst) = {leftFirst, rightFirst} ∧ leftFirst ≠ rightFirst := by
  decide +kernel

/-- Both pairs become available, one in each population. The two prescribed mergers have
rates `2,1,0` along their path. At duration `log 2` the spectral weight of *one* order is
`1/8`, not the probability `1/4` that both cherries form in either order. -/
private theorem two_cherries :
    spectral (blocksAfter leftFirst 2) rightFirst 0 2 (Real.log 2) = 1 / 8 := by
  let P := blocksAfter leftFirst 2
  change spectral P rightFirst 0 2 _ = _
  have h₀ : totalRate P rightFirst 0 = 2 := by decide +kernel
  have h₁ : totalRate P rightFirst 1 = 1 := by decide +kernel
  have h₂ : totalRate P rightFirst 2 = 0 := by decide +kernel
  have E : Real.exp (-(2 * Real.log 2)) = (1 / 2 : ℝ) ^ 2 := by
    rw [show -(2 * Real.log 2) = -(Real.log 2 + Real.log 2) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num)]
    norm_num
  have F : Real.exp (-Real.log 2) = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring
  simp only [spectral, Nat.zero_add, show range (2 + 1) = {0, 1, 2} by decide]
  norm_num [show ({0, 1, 2} : Finset ℕ).erase 1 = {0, 2} by decide,
    show ({0, 1, 2} : Finset ℕ).erase 2 = {0, 1} by decide, h₀, h₁, h₂, E, F,
    Finset.prod_insert, Finset.sum_insert]

/-- At zero elapsed time, survival is certain and even the first eligible pair cannot have
merged. At an incompatible positive-length boundary its transition is also zero. -/
example : intervalMass pops ab 0 0 0 = 1 ∧ intervalMass pops ab 0 1 0 = 0 ∧
    intervalMass pops ac 0 1 1 = 0 := by
  have hf : fits pops ac 1 = false := by decide +kernel
  simp [intervalMass, hf]

/-- The raw input stores both ages and the sample size, with no precomputed probabilities. -/
public theorem arithmetic_inputs {t : ℝ} (ht : 0 < t) :
    ∃ (S : DatedTree 3) (G : RankedHistory 3), Cost.input S G 0 = 3 ∧ Cost.input S G 5 = 1 ∧
      Cost.input S G 10 = 1 + t ∧ Cost.input S G 11 = 0 := by
  exact ⟨dated ab t ht, ac, rfl, rfl, rfl, rfl⟩

private noncomputable def quartet : DatedTree 4 where
  history := leftFirst
  age i := 1 + (i.val : ℝ) * Real.log 2
  increasing := by
    intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij)
      (Real.log_pos (by norm_num))) _
  nonneg := by intro i; positivity

private abbrev young := blocksAfter leftFirst 1
private abbrev older := blocksAfter leftFirst 2
private noncomputable abbrev L := Real.log 2

private theorem expL : Real.exp (-L) = 1 / 2 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

private theorem exp2L : Real.exp (-(2 * L)) = 1 / 4 := by
  rw [show -(2 * L) = -L + -L by ring, Real.exp_add, expL]
  norm_num

private theorem young_epoch : epoch quartet (0 : Fin 2) = (young, L) := by
  refine Prod.ext ?_ ?_
  · rfl
  norm_num [epoch, quartet, L]

private theorem old_epoch : epoch quartet (1 : Fin 2) = (older, L) := by
  refine Prod.ext ?_ ?_
  · rfl
  norm_num [epoch, quartet, L]
  ring

private theorem survival_integral (t : ℝ) :
    (∫ u in (0 : ℝ)..t, Real.exp (-u)) = 1 - Real.exp (-t) := by
  rw [intervalIntegral.integral_comp_neg Real.exp, integral_exp]
  simp

private theorem from_one_pair (P : List (Finset (Fin 4))) (G : RankedHistory 4) {q : ℕ}
    (hq : q < 3) (r : totalRate P G q = 1) (s : totalRate P G (q + 1) = 0)
    (f : fits P G (q + 1) = true) (t : ℝ) : intervalMass P G q 1 t = 1 - Real.exp (-t) := by
  simp [intervalMass, hq, r, s, f]

private theorem exp_product (u t : ℝ) :
    Real.exp (-(2*u)) * Real.exp (-(t-u)) = Real.exp (-t) * Real.exp (-u) := by
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

private theorem older_one (G : RankedHistory 4) (r₀ : totalRate older G 0 = 2)
    (r₁ : totalRate older G 1 = 1) (f : fits older G 1 = true) :
    intervalMass older G 0 1 L = 1 / 4 := by
  simp only [intervalMass, show 0 < 4 - 1 by decide, f, and_self, ite_true, r₀, r₁,
    Nat.cast_ofNat, Nat.cast_one, neg_mul, one_mul, exp_product,
    intervalIntegral.integral_const_mul, survival_integral, expL]
  norm_num

private theorem older_two (G : RankedHistory 4) (r₀ : totalRate older G 0 = 2)
    (r₁ : totalRate older G 1 = 1) (r₂ : totalRate older G 2 = 0)
    (f₁ : fits older G 1 = true) (f₂ : fits older G 2 = true) :
    intervalMass older G 0 2 L = 1 / 8 := by
  rw [intervalMass]
  simp only [show 0 < 4 - 1 by decide, f₁, and_self, ite_true, r₀, Nat.cast_ofNat,
    neg_mul, from_one_pair older G (q := 1) (by decide) r₁ r₂ f₂, mul_sub, mul_one, exp_product]
  have hInt : (∫ u in (0 : ℝ)..L, Real.exp (-(2*u))) = 3 / 8 := by
    simp_rw [← neg_mul]
    rw [intervalIntegral.integral_comp_mul_left Real.exp (by norm_num : (-2 : ℝ) ≠ 0), integral_exp]
    norm_num [neg_mul, exp2L]
  rw [intervalIntegral.integral_sub, hInt, intervalIntegral.integral_const_mul,
    survival_integral, expL]
  · norm_num
  all_goals apply Continuous.intervalIntegrable; fun_prop

/-- Pair words, not just times and sample size: the species history first merges 1,2;
the discordant history first merges 0,1. Matching and discordant raw inputs differ. -/
private def bc : RankedHistory 3
  | ⟨0, _⟩ => pair (n := 3) 1 2 (by decide)
  | ⟨1, _⟩ => pair (n := 2) 0 1 (by decide)

/-- Unequal merger pairs distinguish the raw matching and discordant RAM inputs. -/
private theorem raw_pair_words {t : ℝ} (ht : 0 < t) :
    let S := dated bc t ht
    ([1, 2, 3, 4, 6, 7, 8, 9].map (Cost.input S ab)) = ([1, 2, 0, 1, 0, 1, 0, 1] : List ℝ) ∧
    ([1, 2, 3, 4].map (Cost.input S bc)) = ([1, 2, 1, 2] : List ℝ) ∧
    Cost.input S bc ≠ Cost.input S ab := by
  dsimp only
  have zero : ((0 : ℕ) : ℝ) = 0 := Nat.cast_zero
  have one : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
  refine ⟨?_, ?_, fun he => ?_⟩
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    repeat' apply And.intro
    all_goals first | exact zero | exact one | rfl
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    repeat' apply And.intro
    all_goals first | exact one | rfl
  have h := congrFun he 3
  have x : Cost.input (dated bc t ht) bc 3 = (1 : ℝ) := one
  have y : Cost.input (dated bc t ht) ab 3 = (0 : ℝ) := zero
  exact one_ne_zero (x.symm.trans (h.trans y))

private theorem quartet_epochs :
    (List.finRange (4 - 2)).map (epoch quartet) = [(young, L), (older, L)] := by
  change [epoch quartet 0, epoch quartet 1] = _
  rw [young_epoch, old_epoch]

private theorem impossible_two (P : List (Finset (Fin 4))) (G : RankedHistory 4)
    (q m : ℕ) (h : fits P G (q + 1 + 1) = false) (t : ℝ) :
    intervalMass P G q (m + 2) t = 0 := by simp [intervalMass, h]

private theorem impossible_three (P : List (Finset (Fin 4))) (G : RankedHistory 4)
    (h : fits P G 3 = false) (t : ℝ) : intervalMass P G 0 3 t = 0 := by
  simp [intervalMass, h]

/-- In the younger epoch, `y` is the mass of the one permitted first jump (`0` if it
would give the wrong ranking). Both cherries can merge in the older epoch. -/
private theorem quartet_integral (G : RankedHistory 4) (y : ℝ)
    (hy : totalRate young G 0 = 1) (hf : fits young G 2 = false)
    (hy₁ : intervalMass young G 0 1 L = y)
    (r₀ : totalRate older G 0 = 2) (r₁ : totalRate older G 1 = 1)
    (r₂ : totalRate older G 2 = 0) (f₁ : fits older G 1 = true)
    (f₂ : fits older G 2 = true) (f₃ : fits older G 3 = false) :
    rankedProbability quartet G = 1 / 9 + y * (2 / 3) := by
  have z₂ := impossible_two young G 0 0 hf L
  have z₃ := impossible_two young G 0 1 hf L
  have o₂ := impossible_two older G 1 0 f₃ L
  have o₃ := impossible_three older G f₃ L
  have a := older_one G r₀ r₁ f₁
  have b := older_two G r₀ r₁ r₂ f₁ f₂
  have c := from_one_pair older G (q := 1) (by decide) r₁ r₂ f₂ L
  rw [rankedProbability, quartet_epochs]
  norm_num [pathSum, sum_range_succ, rootSuffix, show Icc 2 4 = {2, 3, 4} by decide,
    show Icc 2 3 = {2, 3} by decide, show (4 : ℕ).choose 2 = 6 by decide,
    hy₁, hy, z₂, z₃, o₂, o₃, a, b, c,
    intervalMass_noJump, r₀, r₁, r₂, expL, exp2L]

/-- Full two-epoch jump-time integrals, in opposite orders on the same unranked topology. -/
private theorem full_integrals : rankedProbability quartet leftFirst = 4 / 9 ∧
    rankedProbability quartet rightFirst = 1 / 9 := by
  have left : intervalMass young leftFirst 0 1 L = 1 / 2 := by
    rw [from_one_pair _ _ (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      expL]; norm_num
  have right : intervalMass young rightFirst 0 1 L = 0 := by
    simp [intervalMass, show fits young rightFirst 1 = false by decide +kernel]
  constructor
  · rw [quartet_integral leftFirst (1/2) (by decide +kernel) (by decide +kernel) left
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [quartet_integral rightFirst 0 (by decide +kernel) (by decide +kernel) right
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)]
    ring

private theorem quartet_table (G : RankedHistory 4) (g : ℕ)
    (hg₀ : minimumLineages quartet G 0 = 4) (hg₁ : minimumLineages quartet G 1 = g)
    (hg₂ : minimumLineages quartet G 2 = 2) (hg : g = 3 ∨ g = 4)
    (hy₀ : totalRate young G 0 = 1) (hy₁ : totalRate young G 1 = 0 ∨ g = 4)
    (r₀ : totalRate older G 0 = 2) (r₁ : totalRate older G 1 = 1)
    (r₂ : totalRate older G 2 = 0) :
    tableProbability quartet G = (if g = 3 then 4 / 9 else 1 / 9) := by
  have c₄ : Fintype.card (RankedHistory 4) = 18 := by decide +kernel
  have c₃ : Fintype.card (RankedHistory 3) = 3 := by decide +kernel
  have c₂ : Fintype.card (RankedHistory 2) = 1 := by decide +kernel
  have zs : List.finRange (4 - 2) = [0, 1] := by decide
  have e₁ : ((1 : Fin 2).val) = 1 := rfl
  have i₂ : Icc 2 4 = {2, 3, 4} := by decide
  have i₃ : Icc 3 4 = {3, 4} := by decide
  have roots (k : ℕ) : (∏ i : Fin (k - 1), (((k - i.val).choose 2 : ℕ) : ℝ)) =
      (Fintype.card (RankedHistory k) : ℝ) := by
    rw [← Nat.cast_prod, prod_fin_choose_two, card_rankedHistory]
  rcases hg with rfl | rfl
  · have hy := hy₁.resolve_right (by decide)
    norm_num [tableProbability, forwardRow, zs, young_epoch, old_epoch, e₁, hg₀, hg₁, hg₂,
      i₂, i₃, c₂, c₃, c₄, spectral, show range 2 = {0, 1} by decide,
      show range 3 = {0, 1, 2} by decide, show ({0, 1} : Finset ℕ).erase 1 = {0} by decide,
      show ({0, 1, 2} : Finset ℕ).erase 1 = {0, 2} by decide,
      show ({0, 1, 2} : Finset ℕ).erase 2 = {0, 1} by decide,
      hy₀, hy, r₀, r₁, r₂, expL, exp2L]
    rw [roots 3, roots 4, c₃, c₄]
    norm_num
  · norm_num [tableProbability, forwardRow, zs, young_epoch, old_epoch, e₁, hg₀, hg₁, hg₂,
      i₂, i₃, c₂, c₃, c₄, spectral, show range 2 = {0, 1} by decide,
      show range 3 = {0, 1, 2} by decide, show ({0, 1} : Finset ℕ).erase 1 = {0} by decide,
      show ({0, 1, 2} : Finset ℕ).erase 1 = {0, 2} by decide,
      show ({0, 1, 2} : Finset ℕ).erase 2 = {0, 1} by decide,
      hy₀, r₀, r₁, r₂, expL, exp2L]
    rw [roots 3, roots 4, c₃, c₄]
    norm_num

/-- Both complete forward-table probabilities and the sum over the two rankings of the
balanced tree. In the left-first term the older epoch can start with one jump already made. -/
private theorem full_tables : tableProbability quartet leftFirst = 4 / 9 ∧
    tableProbability quartet rightFirst = 1 / 9 := by
  constructor
  · convert quartet_table leftFirst 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) using 1; rfl
  · convert quartet_table rightFirst 4 (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) using 1; rfl

example : ∑ G ∈ rankings 4 (topology leftFirst), rankedProbability quartet G = 5 / 9 ∧
    ∑ G ∈ rankings 4 (topology leftFirst), tableProbability quartet G = 5 / 9 := by
  rw [show rankings 4 (topology leftFirst) = {leftFirst, rightFirst} by decide +kernel]
  simp only [sum_pair (by decide +kernel : leftFirst ≠ rightFirst), full_integrals.1,
    full_integrals.2, full_tables.1, full_tables.2]
  norm_num

section Counting

open Domains.Biology.PopulationGenetics.Coalescent.MultifurcatingHistories

/-- The clades of the balanced quartet have three internal nodes overall and one in each
cherry. An internal-node weight excludes leaves but includes the clade itself. -/
example : (internalNodes (topology leftFirst)).card = 3 ∧
    subtreeInternalCount (topology leftFirst) {0, 1} = 1 ∧
    subtreeInternalCount (topology leftFirst) {2, 3} = 1 ∧
    subtreeInternalCount (topology leftFirst) univ = 3 := by decide +kernel

/-- The already-proved hierarchy formula counts two linear extensions for the balanced
quartet. Independently enumerating merge-index histories gives those same two rankings. -/
private theorem quartet_counts : (labeledHistories (topology leftFirst)).card = 2 ∧
    (rankings 4 (topology leftFirst)).card = 2 := by
  have h := Cslib.Bioinformatics.Phylogenetics.Splits.IsBinaryHierarchy.isHierarchy
    (topology_isBinaryHierarchy leftFirst (by decide))
  have c := card_labeledHistories_mul_prod h
  rw [show (internalNodes (topology leftFirst)).card = 3 by decide +kernel,
    show ∏ B ∈ internalNodes (topology leftFirst), subtreeInternalCount (topology leftFirst) B = 3
      by decide +kernel] at c
  change (labeledHistories (topology leftFirst)).card * 3 = 6 at c
  exact ⟨by omega, by decide +kernel⟩

/-- Instantiate the count reduction at a nontrivial fiber. This cardinality-based equivalence
is only a test witness, not the general equivalence that identifies merger birth times. -/
example : (rankings 4 (topology leftFirst)).card *
    ∏ B ∈ (topology leftFirst).filter (fun B => 1 < B.card), (B.card - 1) = Nat.factorial 3 := by
  apply card_rankings_mul_of_equiv leftFirst (by decide)
  apply Classical.choice
  apply Fintype.card_eq.mp
  simpa using quartet_counts.2.trans quartet_counts.1.symm

/-- The two merger orders whose topology agrees create opposite cherries at rank zero.
Thus the labels in the bijection must record the history, not merely the common clade set. -/
example : {0, 1} ∈ blocksAfter leftFirst 1 ∧ {0, 1} ∉ blocksAfter rightFirst 1 ∧
    {2, 3} ∉ blocksAfter leftFirst 1 ∧ {2, 3} ∈ blocksAfter rightFirst 1 := by decide +kernel

end Counting

end DomainsTest.Biology.PopulationGenetics.RankedGeneTree
