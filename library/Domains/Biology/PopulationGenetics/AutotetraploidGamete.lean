/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Linkage
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Distributions.Uniform

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Parental-origin chains for autotetraploid gametes

Under the no-crossover-interference model, a diploid gamete of an autotetraploid parent
has a conditional parental-origin Markov law with the specified bivalent or quadrivalent
initial distribution and Kronecker transition matrices.

## Main results

* `WantedExt.Biology.AutotetraploidGameteWanted.parentalOrigin_markov`: the parental-origin
  Markov chain for autotetraploid gametes.

## References

* C. Zheng, R. R. Amadeu, P. R. Muñoz and J. B. Endelman,
  "Haplotype reconstruction in connected tetraploid F1 populations", Genetics 219 (2021),
  iyab106, parental-origin process and Table 1, https://doi.org/10.1093/genetics/iyab106,
  PMCID PMC8633103.
-/


@[expose] public section

namespace WantedExt.Biology.AutotetraploidGameteWanted

open Filter Topology MeasureTheory
open MathlibExt.Biology.PopulationGenetics.Linkage
open scoped Kronecker

/-- The three bivalent pairings and the quadrivalent formation, fixed for one meiosis. -/
inductive Formation
  | bi12_34 | bi13_24 | bi14_23 | quadrivalent
  deriving DecidableEq

instance : Fintype Formation where
  elems := {.bi12_34, .bi13_24, .bi14_23, .quadrivalent}
  complete := by intro v; cases v <;> simp

/-- Each gamete homolog has two possible origins in a bivalent, or four in a quadrivalent. -/
def HomologState : Formation → Type
  | .quadrivalent => Fin 4
  | _ => Fin 2

instance (v : Formation) : Fintype (HomologState v) := by
  cases v <;> dsimp [HomologState] <;> infer_instance

instance (v : Formation) : DecidableEq (HomologState v) := by
  cases v <;> dsimp [HomologState] <;> infer_instance

/-- The ordered origins of the two gamete homologs; repeated quadrivalent origins are allowed. -/
abbrev GameteState (v : Formation) := HomologState v × HomologState v

/-- The parental homologs of the two gamete homologs in state `s` under formation `v`, with
zero-based labels (`0,1,2,3` for homologs `1,2,3,4`): under `[1:2][3:4]` the first comes from
`{1,2}` and the second from `{3,4}`, under `[1:3][2:4]` from `{1,3}` and `{2,4}`, under
`[1:4][2:3]` from `{1,4}` and `{2,3}`; under the quadrivalent the state is the pair of origins
itself. -/
def origins : (v : Formation) → GameteState v → Fin 4 × Fin 4
  | .bi12_34, s => (![0, 1] s.1, ![2, 3] s.2)
  | .bi13_24, s => (![0, 2] s.1, ![1, 3] s.2)
  | .bi14_23, s => (![0, 3] s.1, ![1, 2] s.2)
  | .quadrivalent, s => s

/-- The quadrivalent recombination fraction `r_quad(d) = 3/4 (1 - e^{-4d/3})` at distance `d`
Morgans without interference. -/
noncomputable def quadrivalentRecombination (d : ℝ) : ℝ :=
  3 / 4 * (1 - Real.exp (-4 * d / 3))

/-- The homolog transition matrix, with rows indexed by the current origin: under the quadrivalent,
`1 - r_quad(d)` on the diagonal and `r_quad(d)/3` off it; under a bivalent, `1 - haldane d` on the
diagonal and `haldane d` off it. -/
noncomputable def homologTransition (v : Formation) (d : ℝ) :
    Matrix (HomologState v) (HomologState v) ℝ :=
  fun a b =>
    if v = .quadrivalent then
      if a = b then 1 - quadrivalentRecombination d else quadrivalentRecombination d / 3
    else if a = b then 1 - haldane d else haldane d

/-- Independent transitions of the two ordered gamete homologs. -/
noncomputable def gameteTransition (v : Formation) (d : ℝ) :
    Matrix (GameteState v) (GameteState v) ℝ :=
  homologTransition v d ⊗ₖ homologTransition v d

/-- The initial weight is `1/4` at each bivalent state, or `1/16` at each quadrivalent state. -/
noncomputable def initialWeight (v : Formation) (_ : GameteState v) : ℝ :=
  if v = .quadrivalent then 1 / 16 else 1 / 4

/-- A path at `n+1` map-ordered markers, with one formation throughout the meiosis. -/
abbrev GametePath (n : ℕ) (v : Formation) := Fin (n + 1) → GameteState v

/-- Initial weight times the marker-dependent transitions over the `n` adjacent intervals. -/
noncomputable def pathWeight (n : ℕ) (d : Fin n → ℝ) (v : Formation)
    (x : GametePath n v) : ℝ :=
  initialWeight v (x 0) *
    ∏ t : Fin n, gameteTransition v (d t) (x t.castSucc) (x t.succ)

/-- Real probability of an event on a finite probability mass function. -/
noncomputable def eventProb {α : Type*} [Fintype α] (p : PMF α) (E : α → Prop) : ℝ := by
  classical
  exact ∑ x, if E x then (p x).toReal else 0

/-- A specified history through the current marker `t`, including that marker. -/
def HasHistory (n : ℕ) (v : Formation) (t : Fin n)
    (h : Fin (t.val + 1) → GameteState v) (x : GametePath n v) : Prop :=
  ∀ i, x (Fin.castLE (Nat.succ_le_succ t.isLt.le) i) = h i

/-- The next-origin law depends only on the current origin and this interval's distance.
The event identity also applies to histories of probability zero. -/
def ConditionalMarkov (n : ℕ) (d : Fin n → ℝ) (v : Formation)
    (p : PMF (GametePath n v)) : Prop :=
  ∀ (t : Fin n) (h : Fin (t.val + 1) → GameteState v) (b : GameteState v),
    eventProb p (fun x => HasHistory n v t h x ∧ x t.succ = b) =
      eventProb p (HasHistory n v t h) * gameteTransition v (d t) (h (Fin.last t.val)) b

/-- A meiosis records its formation once, together with its entire ordered-origin path. -/
abbrev Meiosis (n : ℕ) := (v : Formation) × GametePath n v

/-- Ordered homolog origins tagged by their parent; two gametes may have the same parent tag. -/
def parentalPath {Parent : Type*} (n : ℕ) (parent : Parent) (m : Meiosis n) :
    Fin (n + 1) → (Parent × Fin 4) × (Parent × Fin 4) :=
  fun t => ((parent, (origins m.1 (m.2 t)).1), (parent, (origins m.1 (m.2 t)).2))

/-- Two independent gamete draws; taking `p = q` retains independence under selfing. -/
noncomputable def independentGametes {α β : Type*} (p : PMF α) (q : PMF β) : PMF (α × β) :=
  p.bind (fun x => q.map (fun y => (x, y)))

/-- The zygote transition conditional on the two gametes' fixed formations: the Kronecker product
`gameteTransition v d ⊗ₖ gameteTransition w d` of the two gametes' transition matrices. -/
noncomputable def zygoteTransition (v w : Formation) (d : ℝ) :
    Matrix (GameteState v × GameteState w) (GameteState v × GameteState w) ℝ :=
  gameteTransition v d ⊗ₖ gameteTransition w d

/-- The disagreement probability of two independent uniform draws from `k+1` origins. -/
noncomputable def uniformDisagreement (k : ℕ) : ℝ :=
  let u : Measure (Fin (k + 1)) := Measure.uniformOfFinset Finset.univ
  (u.prod u).real {s | s.1 ≠ s.2}

/-- The quadrivalent recombination fraction is nonnegative at nonnegative distances. -/
private theorem quadrivalentRecombination_nonneg {d : ℝ} (hd : 0 ≤ d) :
    0 ≤ quadrivalentRecombination d := by
  have h : Real.exp (-4 * d / 3) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hd' : -4 * d / 3 ≤ 0 := by linarith
    exact hd'
  unfold quadrivalentRecombination
  linarith

/-- The quadrivalent recombination fraction is below `3/4` at every distance. -/
private theorem quadrivalentRecombination_lt_three_quarters (d : ℝ) :
    quadrivalentRecombination d < 3 / 4 := by
  have h : 0 < Real.exp (-4 * d / 3) := Real.exp_pos _
  unfold quadrivalentRecombination
  linarith

/-- A sum that takes one value on the diagonal and another off it. -/
private theorem sum_ite_const {α : Type*} [Fintype α] [DecidableEq α] (a : α) (u w : ℝ) :
    ∑ b, (if a = b then u else w) = u + (Fintype.card α - 1) * w := by
  have h : ∀ b : α, (if a = b then u else w) = w + (if a = b then (u - w) else 0) := by
    intro b
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.sum_ite_eq]
  rw [nsmul_eq_mul]
  ring

/-- Homolog transition entries are nonnegative at nonnegative distances. -/
private theorem homologTransition_nonneg {v : Formation} {d : ℝ} (hd : 0 ≤ d)
    (a b : HomologState v) : 0 ≤ homologTransition v d a b := by
  simp only [homologTransition]
  split_ifs with h1 h2 h3
  · have hq := quadrivalentRecombination_lt_three_quarters d
    linarith
  · have hq := quadrivalentRecombination_nonneg hd
    linarith
  · have hh := haldane_lt_half d
    linarith
  · exact haldane_nonneg hd

/-- Each bivalent homolog has two states. -/
private theorem card_homologState_of_ne {v : Formation} (hv : v ≠ .quadrivalent) :
    Fintype.card (HomologState v) = 2 := by
  revert hv
  cases v
  · intro
    decide
  · intro
    decide
  · intro
    decide
  · intro hv
    exact absurd rfl hv

/-- Homolog transition rows sum to one at every distance. -/
private theorem homologTransition_row_sum (v : Formation) (d : ℝ) :
    ∀ a : HomologState v, ∑ b, homologTransition v d a b = 1 := by
  intro a
  by_cases hv : v = .quadrivalent
  · subst hv
    simp only [homologTransition, ite_true, sum_ite_const]
    have hc : Fintype.card (HomologState .quadrivalent) = 4 := by decide
    rw [hc]
    ring
  · simp only [homologTransition, hv, ite_false, sum_ite_const]
    rw [card_homologState_of_ne hv]
    ring

/-- Gamete transition entries are nonnegative at nonnegative distances. -/
private theorem gameteTransition_nonneg {v : Formation} {d : ℝ} (hd : 0 ≤ d)
    (a b : GameteState v) : 0 ≤ gameteTransition v d a b := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  simp only [gameteTransition, Matrix.kronecker_apply]
  exact mul_nonneg (homologTransition_nonneg hd _ _) (homologTransition_nonneg hd _ _)

/-- Gamete transition rows sum to one at every distance. -/
private theorem gameteTransition_row_sum (v : Formation) (d : ℝ) :
    ∀ a : GameteState v, ∑ b, gameteTransition v d a b = 1 := by
  intro a
  obtain ⟨a₁, a₂⟩ := a
  simp only [gameteTransition, Matrix.kronecker_apply, Fintype.sum_prod_type,
    ← Finset.sum_mul_sum, homologTransition_row_sum, mul_one]

/-- Initial weights are nonnegative. -/
private theorem initialWeight_nonneg (v : Formation) (s : GameteState v) :
    0 ≤ initialWeight v s := by
  simp only [initialWeight]
  split_ifs <;> norm_num

/-- The quadrivalent has sixteen gamete states. -/
private theorem card_gameteState_quadrivalent :
    Fintype.card (GameteState .quadrivalent) = 16 := by
  decide

/-- Each bivalent has four gamete states. -/
private theorem card_gameteState_of_ne {v : Formation} (hv : v ≠ .quadrivalent) :
    Fintype.card (GameteState v) = 4 := by
  revert hv
  cases v
  · intro
    decide
  · intro
    decide
  · intro
    decide
  · intro hv
    exact absurd rfl hv

/-- Initial weights sum to one. -/
private theorem sum_initialWeight (v : Formation) :
    ∑ s : GameteState v, initialWeight v s = 1 := by
  by_cases hv : v = .quadrivalent
  · subst hv
    simp only [initialWeight, ite_true, Finset.sum_const, Finset.card_univ,
      card_gameteState_quadrivalent, nsmul_eq_mul]
    norm_num
  · simp only [initialWeight, hv, ite_false, Finset.sum_const, Finset.card_univ,
      card_gameteState_of_ne hv, nsmul_eq_mul]
    norm_num

/-- A sum over paths splits into the last state and the initial segment. -/
private theorem sum_snoc_split (v : Formation) (n : ℕ) (F : GametePath (n + 1) v → ℝ) :
    ∑ x, F x = ∑ s : GameteState v, ∑ x' : GametePath n v,
      F (Fin.snoc (α := fun _ => GameteState v) x' s) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ => GameteState v)), Fintype.sum_prod_type]
  rfl

/-- Path weights are nonnegative at nonnegative distances. -/
private theorem pathWeight_nonneg (n : ℕ) (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t)
    (v : Formation) (x : GametePath n v) : 0 ≤ pathWeight n d v x := by
  unfold pathWeight
  exact mul_nonneg (initialWeight_nonneg v (x 0))
    (Finset.prod_nonneg fun t _ => gameteTransition_nonneg (hd t) _ _)

/-- A path weight factors over its last step. -/
private theorem pathWeight_snoc (v : Formation) (n : ℕ) (d : Fin (n + 1) → ℝ)
    (x' : GametePath n v) (s : GameteState v) :
    pathWeight (n + 1) d v (Fin.snoc (α := fun _ => GameteState v) x' s) =
      pathWeight n (fun t => d t.castSucc) v x' *
        gameteTransition v (d (Fin.last n)) (x' (Fin.last n)) s := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_apply_zero, Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_castSucc,
    Fin.succ_last]
  ring

/-- Path weights sum to one. -/
private theorem sum_pathWeight (v : Formation) (n : ℕ) (d : Fin n → ℝ) :
    ∑ x : GametePath n v, pathWeight n d v x = 1 := by
  induction n with
  | zero =>
    simp only [pathWeight, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rw [← Equiv.sum_comp ((Equiv.funUnique (Fin 1) (GameteState v)).symm :
      GameteState v ≃ GametePath 0 v)]
    exact sum_initialWeight v
  | succ n ih =>
    rw [sum_snoc_split]
    simp only [pathWeight_snoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, gameteTransition_row_sum, mul_one]
    exact ih _

open scoped Classical in
/-- Tails from a fixed start state sum to one. -/
private theorem sum_tailWeight (v : Formation) (n : ℕ) (d : Fin n → ℝ) (a : GameteState v) :
    ∑ x : GametePath n v,
      (if x 0 = a then ∏ t : Fin n, gameteTransition v (d t) (x t.castSucc) (x t.succ)
        else 0) = 1 := by
  induction n generalizing a with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    rw [← Equiv.sum_comp ((Equiv.funUnique (Fin 1) (GameteState v)).symm :
      GameteState v ≃ GametePath 0 v)]
    change ∑ s, (if s = a then (1 : ℝ) else 0) = 1
    exact Fintype.sum_ite_eq' a _
  | succ n ih =>
    have hsnoc : ∀ (x' : GametePath n v) (s : GameteState v),
        (if (Fin.snoc (α := fun _ => GameteState v) x' s) 0 = a then
          ∏ t : Fin (n + 1), gameteTransition v (d t)
            ((Fin.snoc (α := fun _ => GameteState v) x' s) t.castSucc)
            ((Fin.snoc (α := fun _ => GameteState v) x' s) t.succ) else (0 : ℝ)) =
        (if x' 0 = a then
          (∏ t : Fin n, gameteTransition v (d t.castSucc) (x' t.castSucc) (x' t.succ)) *
            gameteTransition v (d (Fin.last n)) (x' (Fin.last n)) s else 0) := by
      intro x' s
      by_cases h : x' 0 = a
      · have hC1 : (Fin.snoc (α := fun _ => GameteState v) x' s) 0 = a := by
          rw [Fin.snoc_apply_zero]
          exact h
        rw [ite_eq_left hC1, ite_eq_left h, Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_castSucc, Fin.succ_last]
      · have hC1 : ¬ (Fin.snoc (α := fun _ => GameteState v) x' s) 0 = a := by
          rw [Fin.snoc_apply_zero]
          exact h
        rw [ite_eq_right hC1, ite_eq_right h]
    rw [sum_snoc_split]
    simp only [hsnoc]
    rw [Finset.sum_comm]
    have hinner : ∀ x' : GametePath n v,
        (∑ s, (if x' 0 = a then
          (∏ t : Fin n, gameteTransition v (d t.castSucc) (x' t.castSucc) (x' t.succ)) *
            gameteTransition v (d (Fin.last n)) (x' (Fin.last n)) s else (0 : ℝ))) =
        (if x' 0 = a then
          ∏ t : Fin n, gameteTransition v (d t.castSucc) (x' t.castSucc) (x' t.succ)
          else 0) := by
      intro x'
      by_cases h : x' 0 = a
      · simp only [h, ite_true, ← Finset.mul_sum, gameteTransition_row_sum, mul_one]
      · simp only [h, ite_false, Finset.sum_const_zero]
    simp only [hinner]
    exact ih _ _

/-- Histories are decidable by checking every marker. -/
private instance decidableHasHistory (n : ℕ) (v : Formation) (t : Fin n)
    (h : Fin (t.val + 1) → GameteState v) (x : GametePath n v) :
    Decidable (HasHistory n v t h x) :=
  Fintype.decidableForallFintype

open scoped Classical in
/-- The Markov property at the level of path weights. -/
private theorem condMarkov_weights (v : Formation) (n : ℕ) (d : Fin n → ℝ) (t : Fin n)
    (h : Fin (t.val + 1) → GameteState v) (b : GameteState v) :
    (∑ x : GametePath n v,
      if HasHistory n v t h x ∧ x t.succ = b then pathWeight n d v x else 0) =
    (∑ x : GametePath n v,
      if HasHistory n v t h x then pathWeight n d v x else 0) *
      gameteTransition v (d t) (h (Fin.last t.val)) b := by
  induction n with
  | zero => nomatch t
  | succ n ih =>
    revert h
    refine Fin.lastCases ?_ ?_ t
    · intro h
      have hcast : ∀ j : Fin (↑(Fin.last n) + 1),
          Fin.castLE (Nat.succ_le_succ (Fin.last n).isLt.le) j =
            (j : Fin (n + 1)).castSucc := fun j => rfl
      have hhist : ∀ (x' : GametePath n v) (s : GameteState v),
          HasHistory (n + 1) v (Fin.last n) h
              (Fin.snoc (α := fun _ => GameteState v) x' s) ↔ x' = h := by
        intro x' s
        constructor
        · intro hH
          funext i
          have h1 := hH (i : Fin (↑(Fin.last n) + 1))
          rw [hcast, Fin.snoc_castSucc] at h1
          exact h1
        · intro hx j
          rw [hcast, Fin.snoc_castSucc, hx]
      have hlast : ∀ (x' : GametePath n v) (s : GameteState v),
          (Fin.snoc (α := fun _ => GameteState v) x' s) (Fin.last n).succ = b ↔
            s = b := by
        intro x' s
        rw [Fin.succ_last, Fin.snoc_last]
      have htermLHS : ∀ (s : GameteState v) (x' : GametePath n v),
          (if HasHistory (n + 1) v (Fin.last n) h
              (Fin.snoc (α := fun _ => GameteState v) x' s) ∧
            (Fin.snoc (α := fun _ => GameteState v) x' s) (Fin.last n).succ = b then
            pathWeight (n + 1) d v (Fin.snoc (α := fun _ => GameteState v) x' s)
            else (0 : ℝ)) =
          (if x' = h ∧ s = b then
            pathWeight n (fun t => d t.castSucc) v x' *
              gameteTransition v (d (Fin.last n)) (x' (Fin.last n)) s else 0) := by
        intro s x'
        have hW := pathWeight_snoc v n d x' s
        rw [hW]
        have hC := (hhist x' s).and (hlast x' s)
        by_cases hc : (x' = h ∧ s = b)
        · rw [ite_eq_left (hC.mpr hc), ite_eq_left hc]
        · rw [ite_eq_right (mt hC.mp hc), ite_eq_right hc]
      have htermRHS : ∀ (s : GameteState v) (x' : GametePath n v),
          (if HasHistory (n + 1) v (Fin.last n) h
              (Fin.snoc (α := fun _ => GameteState v) x' s) then
            pathWeight (n + 1) d v (Fin.snoc (α := fun _ => GameteState v) x' s)
            else (0 : ℝ)) =
          (if x' = h then
            pathWeight n (fun t => d t.castSucc) v x' *
              gameteTransition v (d (Fin.last n)) (x' (Fin.last n)) s else 0) := by
        intro s x'
        have hW := pathWeight_snoc v n d x' s
        rw [hW]
        have hC := hhist x' s
        by_cases hc : x' = h
        · rw [ite_eq_left (hC.mpr hc), ite_eq_left hc]
        · rw [ite_eq_right (mt hC.mp hc), ite_eq_right hc]
      have hLHSval : (∑ s : GameteState v, ∑ x' : GametePath n v,
          (if x' = h ∧ s = b then
            pathWeight n (fun t => d t.castSucc) v x' *
              gameteTransition v (d (Fin.last n)) (x' (Fin.last n)) s else (0 : ℝ))) =
          pathWeight n (fun t => d t.castSucc) v h *
            gameteTransition v (d (Fin.last n)) (h (Fin.last ↑(Fin.last n))) b := by
        rw [Finset.sum_comm]
        have hper : ∀ x' : GametePath n v,
            (∑ s : GameteState v, (if x' = h ∧ s = b then
              pathWeight n (fun t => d t.castSucc) v x' *
                gameteTransition v (d (Fin.last n)) (x' (Fin.last n)) s else (0 : ℝ))) =
            (if x' = h then
              pathWeight n (fun t => d t.castSucc) v x' *
                gameteTransition v (d (Fin.last n)) (x' (Fin.last n)) b else 0) := by
          intro x'
          by_cases hx : x' = h
          · subst hx
            simp only [true_and, ite_true]
            exact Fintype.sum_ite_eq' b _
          · have hz : ∀ s : GameteState v,
                (if x' = h ∧ s = b then
                  pathWeight n (fun t => d t.castSucc) v x' *
                    gameteTransition v (d (Fin.last n)) (x' (Fin.last n)) s
                  else (0 : ℝ)) = 0 :=
              fun s => ite_eq_right (fun hs => hx hs.1)
            simp only [hz, Finset.sum_const_zero]
            simp only [hx, ite_false]
        simp only [hper]
        exact Fintype.sum_ite_eq' h _
      have hRHSval : (∑ s : GameteState v, ∑ x' : GametePath n v,
          (if x' = h then
            pathWeight n (fun t => d t.castSucc) v x' *
              gameteTransition v (d (Fin.last n)) (x' (Fin.last n)) s else (0 : ℝ))) =
          pathWeight n (fun t => d t.castSucc) v h := by
        have hinner : ∀ s : GameteState v,
            (∑ x' : GametePath n v, (if x' = h then
              pathWeight n (fun t => d t.castSucc) v x' *
                gameteTransition v (d (Fin.last n)) (x' (Fin.last n)) s else (0 : ℝ))) =
            pathWeight n (fun t => d t.castSucc) v h *
              gameteTransition v (d (Fin.last n)) (h (Fin.last n)) s := by
          intro s
          exact Fintype.sum_ite_eq' h _
        simp only [hinner]
        rw [← Finset.mul_sum, gameteTransition_row_sum, mul_one]
      simp only [sum_snoc_split, htermLHS, htermRHS]
      rw [hLHSval, hRHSval]
    · intro j h
      have hsucc : (j.castSucc).succ = j.succ.castSucc := rfl
      have hpos : ∀ (x' : GametePath n v) (s : GameteState v),
          (Fin.snoc (α := fun _ => GameteState v) x' s) (j.castSucc).succ =
            x' j.succ := by
        intro x' s
        rw [hsucc, Fin.snoc_castSucc]
      have hcast2 : ∀ i : Fin ((j.castSucc).val + 1),
          Fin.castLE (Nat.succ_le_succ j.castSucc.isLt.le) i =
            (Fin.castLE (Nat.succ_le_succ j.isLt.le) i).castSucc := fun i => rfl
      have hhist2 : ∀ (x' : GametePath n v) (s : GameteState v),
          HasHistory (n + 1) v j.castSucc h
              (Fin.snoc (α := fun _ => GameteState v) x' s) ↔
            HasHistory n v j h x' := by
        intro x' s
        constructor
        · intro hH i
          have h1 := hH i
          rw [hcast2, Fin.snoc_castSucc] at h1
          exact h1
        · intro hH i
          rw [hcast2, Fin.snoc_castSucc]
          exact hH i
      have htermLHS2 : ∀ (s : GameteState v) (x' : GametePath n v),
          (if HasHistory (n + 1) v j.castSucc h
              (Fin.snoc (α := fun _ => GameteState v) x' s) ∧
            (Fin.snoc (α := fun _ => GameteState v) x' s) (j.castSucc).succ = b then
            pathWeight (n + 1) d v (Fin.snoc (α := fun _ => GameteState v) x' s)
            else (0 : ℝ)) =
          (if HasHistory n v j h x' ∧ x' j.succ = b then
            pathWeight n (fun t => d t.castSucc) v x' *
              gameteTransition v (d (Fin.last n)) (x' (Fin.last n)) s else 0) := by
        intro s x'
        have hW := pathWeight_snoc v n d x' s
        rw [hW]
        have hC2 : ((Fin.snoc (α := fun _ => GameteState v) x' s)
            (j.castSucc).succ = b) ↔ (x' j.succ = b) := by rw [hpos x' s]
        have hC := (hhist2 x' s).and hC2
        by_cases hc : (HasHistory n v j h x' ∧ x' j.succ = b)
        · rw [ite_eq_left (hC.mpr hc), ite_eq_left hc]
        · rw [ite_eq_right (mt hC.mp hc), ite_eq_right hc]
      have htermRHS2 : ∀ (s : GameteState v) (x' : GametePath n v),
          (if HasHistory (n + 1) v j.castSucc h
              (Fin.snoc (α := fun _ => GameteState v) x' s) then
            pathWeight (n + 1) d v (Fin.snoc (α := fun _ => GameteState v) x' s)
            else (0 : ℝ)) =
          (if HasHistory n v j h x' then
            pathWeight n (fun t => d t.castSucc) v x' *
              gameteTransition v (d (Fin.last n)) (x' (Fin.last n)) s else 0) := by
        intro s x'
        have hW := pathWeight_snoc v n d x' s
        rw [hW]
        have hC := hhist2 x' s
        by_cases hc : HasHistory n v j h x'
        · rw [ite_eq_left (hC.mpr hc), ite_eq_left hc]
        · rw [ite_eq_right (mt hC.mp hc), ite_eq_right hc]
      have hLHSval2 : (∑ s : GameteState v, ∑ x' : GametePath n v,
          (if HasHistory n v j h x' ∧ x' j.succ = b then
            pathWeight n (fun t => d t.castSucc) v x' *
              gameteTransition v (d (Fin.last n)) (x' (Fin.last n)) s else (0 : ℝ))) =
          (∑ x' : GametePath n v, (if HasHistory n v j h x' ∧ x' j.succ = b then
            pathWeight n (fun t => d t.castSucc) v x' else 0)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        by_cases hc : (HasHistory n v j h x' ∧ x' j.succ = b)
        · simp only [hc, true_and, ite_true, ← Finset.mul_sum, gameteTransition_row_sum,
            mul_one]
        · simp only [hc, ite_false, Finset.sum_const_zero]
      have hRHSval2 : (∑ s : GameteState v, ∑ x' : GametePath n v,
          (if HasHistory n v j h x' then
            pathWeight n (fun t => d t.castSucc) v x' *
              gameteTransition v (d (Fin.last n)) (x' (Fin.last n)) s else (0 : ℝ))) =
          (∑ x' : GametePath n v, (if HasHistory n v j h x' then
            pathWeight n (fun t => d t.castSucc) v x' else 0)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        by_cases hc : HasHistory n v j h x'
        · simp only [hc, ite_true, ← Finset.mul_sum, gameteTransition_row_sum, mul_one]
        · simp only [hc, ite_false, Finset.sum_const_zero]
      simp only [sum_snoc_split, htermLHS2, htermRHS2]
      rw [hLHSval2, hRHSval2]
      exact ih (fun t => d t.castSucc) j h

/-- The total `ofReal` path mass is one. -/
private theorem pathPMF_sum (n : ℕ) (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t)
    (v : Formation) :
    (∑ x : GametePath n v, ENNReal.ofReal (pathWeight n d v x)) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => pathWeight_nonneg n d hd v x),
    sum_pathWeight, ENNReal.ofReal_one]

/-- The path law as a probability mass function. -/
private noncomputable def pathPMF (n : ℕ) (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t)
    (v : Formation) : PMF (GametePath n v) :=
  PMF.ofFintype (fun x => ENNReal.ofReal (pathWeight n d v x))
    (pathPMF_sum n d hd v)

/-- The mass function recovers the path weights. -/
private theorem pathPMF_toReal (n : ℕ) (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t)
    (v : Formation) (x : GametePath n v) :
    ((pathPMF n d hd v) x).toReal = pathWeight n d v x := by
  unfold pathPMF
  simp only [PMF.ofFintype_apply]
  exact ENNReal.toReal_ofReal (pathWeight_nonneg n d hd v x)

/-- The path law sums to one as an extended-nonnegative sum. -/
private theorem pathPMF_tsum (n : ℕ) (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t)
    (v : Formation) : (∑ x : GametePath n v, pathPMF n d hd v x) = 1 := by
  have h := PMF.tsum_coe (pathPMF n d hd v)
  rw [tsum_fintype] at h
  exact h

open scoped ENNReal in
/-- Independent gametes take product masses. -/
private theorem independentGametes_apply {α β : Type*}
    (p : PMF α) (q : PMF β) (x : α) (y : β) :
    independentGametes p q (x, y) = p x * q y := by
  classical
  have hinner : ∀ a : α,
      (∑' b : β, (@ite ℝ≥0∞ ((x, y) = (a, b)) (Classical.propDecidable _)
        (q b) 0)) = (if x = a then q y else 0) := by
    intro a
    by_cases h : x = a
    · subst h
      have hsingle : ∀ b : β, b ≠ y →
          (@ite ℝ≥0∞ ((x, y) = (x, b)) (Classical.propDecidable _) (q b) 0) =
            0 := by
        intro b hb
        apply ite_eq_right
        intro hcon
        exact hb (congrArg Prod.snd hcon).symm
      rw [tsum_eq_single y hsingle, ite_eq_left rfl, ite_eq_left rfl]
    · have hz : ∀ b : β,
          (@ite ℝ≥0∞ ((x, y) = (a, b)) (Classical.propDecidable _) (q b) 0) =
            0 := by
        intro b
        apply ite_eq_right
        intro hcon
        exact h (congrArg Prod.fst hcon)
      rw [ite_eq_right h, tsum_congr hz, tsum_zero]
  have hmap : ∀ a : α, ((q.map (fun y' : β => (a, y'))) (x, y)) =
      (if x = a then q y else 0) := by
    intro a
    rw [PMF.map_apply]
    exact hinner a
  have hterm : ∀ a : α, p a * ((q.map (fun y' : β => (a, y'))) (x, y)) =
      (if x = a then p a * q y else (0 : ℝ≥0∞)) := by
    intro a
    rw [hmap a]
    by_cases h : x = a
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  have hsingle : ∀ a : α, a ≠ x →
      (if x = a then p a * q y else (0 : ℝ≥0∞)) = 0 :=
    fun a ha => ite_eq_right (Ne.symm ha)
  unfold independentGametes
  simp only [PMF.bind_apply]
  rw [tsum_congr hterm, tsum_eq_single x hsingle, ite_eq_left rfl]

open scoped ENNReal in
/-- The scaled total mass over meioses is one. -/
private theorem meiosisPMF_sum (n : ℕ) (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t) :
    (∑ m : Meiosis n, (1 / 4 : ℝ≥0∞) * pathPMF n d hd m.1 m.2) = 1 := by
  have hsig : (∑ m : Meiosis n, pathPMF n d hd m.1 m.2) =
      (∑ v : Formation, ∑ x : GametePath n v, pathPMF n d hd v x) :=
    Fintype.sum_sigma _
  rw [← Finset.mul_sum, hsig]
  simp only [pathPMF_tsum]
  have hcard : Fintype.card Formation = 4 := by decide
  simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_one, Nat.cast_ofNat]
  rw [one_div]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

open scoped ENNReal in
/-- The meiosis law: uniform formation prior times the path law. -/
private noncomputable def meiosisPMF (n : ℕ) (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t) :
    PMF (Meiosis n) :=
  PMF.ofFintype (fun m => (1 / 4 : ℝ≥0∞) * pathPMF n d hd m.1 m.2)
    (meiosisPMF_sum n d hd)

open scoped ENNReal in
/-- The meiosis mass at each formation and path. -/
private theorem meiosisPMF_apply (n : ℕ) (d : Fin n → ℝ) (hd : ∀ t, 0 ≤ d t)
    (v : Formation) (x : GametePath n v) :
    (meiosisPMF n d hd) ⟨v, x⟩ = (1 / 4 : ℝ≥0∞) * pathPMF n d hd v x := by
  unfold meiosisPMF
  simp only [PMF.ofFintype_apply]

open scoped Classical in
/-- The initial-site sum factors through the initial weight. -/
private theorem pathWeight_init_factor (n : ℕ) (d : Fin n → ℝ) (v : Formation)
    (s : GameteState v) (x : GametePath n v) :
    (if x 0 = s then pathWeight n d v x else (0 : ℝ)) =
      initialWeight v s *
        (if x 0 = s then
          ∏ t : Fin n, gameteTransition v (d t) (x t.castSucc) (x t.succ)
          else 0) := by
  by_cases hx : x 0 = s
  · rw [ite_eq_left hx, ite_eq_left hx]
    unfold pathWeight
    rw [hx]
  · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]

open scoped Classical in
/-- The meiosis marginal at one formation sums the inner path law away. -/
private theorem meiosisPMF_inner (n : ℕ) (d : Fin n → ℝ) (v v' : Formation) :
    (∑ x : GametePath n v', (if v' = v then (1 / 4 : ℝ) * pathWeight n d v' x
      else 0)) = (if v' = v then (1 / 4 : ℝ) else 0) := by
  by_cases hv : v' = v
  · simp only [hv, ite_true, ← Finset.mul_sum, sum_pathWeight, mul_one]
  · simp only [hv, ite_false, Finset.sum_const_zero]

/-- Haldane's map function is strictly increasing on nonnegative distances. -/
private theorem haldane_strictMonoOn : StrictMonoOn haldane (Set.Ici 0) := by
  intro a _ b _ hab
  unfold haldane
  have h : -2 * b < -2 * a := by linarith
  have he := Real.exp_lt_exp.mpr h
  linarith

/-- The quadrivalent recombination fraction is strictly increasing on nonnegative distances. -/
private theorem quadrivalentRecombination_strictMonoOn :
    StrictMonoOn quadrivalentRecombination (Set.Ici 0) := by
  intro a _ b _ hab
  unfold quadrivalentRecombination
  have h : -4 * b / 3 < -4 * a / 3 := by linarith
  have he := Real.exp_lt_exp.mpr h
  linarith

/-- The quadrivalent recombination fraction vanishes at zero distance. -/
private theorem quadrivalentRecombination_zero : quadrivalentRecombination 0 = 0 := by
  have h : (-4 : ℝ) * 0 / 3 = 0 := by ring
  unfold quadrivalentRecombination
  rw [h, Real.exp_zero]
  norm_num

/-- The quadrivalent recombination fraction tends to `3/4` at infinity. -/
private theorem tendsto_quadrivalentRecombination :
    Tendsto quadrivalentRecombination atTop (𝓝 (3 / 4)) := by
  have hlinear : Tendsto (fun d : ℝ => -4 * d / 3) atTop atBot := by
    have h := tendsto_id.const_mul_atTop_of_neg (show (-4 / 3 : ℝ) < 0 by norm_num)
    exact h.congr (fun d => by change (-4 / 3 : ℝ) * d = -4 * d / 3; ring)
  have hexp := Real.tendsto_exp_atBot.comp hlinear
  have hsub := hexp.const_sub 1
  have hmul := (tendsto_const_nhds (x := (3 / 4 : ℝ))).mul hsub
  unfold quadrivalentRecombination
  simpa only [Function.comp_def, sub_zero, mul_one] using hmul

/-- The disagreement probability from the off-diagonal count. -/
private theorem uniformDisagreement_card (k c : ℕ)
    (hcard : (Finset.univ.filter
      (fun s : Fin (k + 1) × Fin (k + 1) => s.1 ≠ s.2)).card = c) :
    uniformDisagreement k =
      c * ((1 / ((k + 1 : ℕ) : ℝ)) * (1 / ((k + 1 : ℕ) : ℝ))) := by
  set F : Finset (Fin (k + 1) × Fin (k + 1)) :=
    Finset.univ.filter (fun s => s.1 ≠ s.2) with hF
  have hSF : ({s : Fin (k + 1) × Fin (k + 1) | s.1 ≠ s.2} : Set _) = ↑F := by
    ext s
    simp [hF]
  have hsum : ∀ G : Finset (Fin (k + 1) × Fin (k + 1)),
      ((Measure.uniformOfFinset (Finset.univ : Finset (Fin (k + 1)))).prod
        (Measure.uniformOfFinset (Finset.univ : Finset (Fin (k + 1))))) ↑G =
        ∑ s ∈ G, ((Measure.uniformOfFinset Finset.univ).prod
          (Measure.uniformOfFinset Finset.univ)) {s} :=
    fun G => (MeasureTheory.sum_measure_singleton (s := G)).symm
  have hsingle : ∀ a : Fin (k + 1),
      ((Measure.uniformOfFinset Finset.univ) {a}).toReal =
        1 / ((k + 1 : ℕ) : ℝ) := by
    intro a
    rw [Measure.uniformOfFinset_apply_singleton, ite_eq_left (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin, inv_eq_one_div, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_natCast]
  have hpair : ∀ s : Fin (k + 1) × Fin (k + 1),
      (((Measure.uniformOfFinset Finset.univ).prod
        (Measure.uniformOfFinset Finset.univ)) {s}).toReal =
        (1 / ((k + 1 : ℕ) : ℝ)) * (1 / ((k + 1 : ℕ) : ℝ)) := by
    intro s
    obtain ⟨a, b⟩ := s
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, ENNReal.toReal_mul]
    simp only [hsingle]
  have hfin : ∀ s ∈ F, (((Measure.uniformOfFinset Finset.univ).prod
      (Measure.uniformOfFinset Finset.univ)) {s}) ≠ ⊤ := by
    intro s _
    obtain ⟨a, b⟩ := s
    simp only [← Set.singleton_prod_singleton, Measure.prod_prod,
      Measure.uniformOfFinset_apply_singleton, Finset.mem_univ, ite_true,
      Finset.card_univ, Fintype.card_fin]
    apply ENNReal.mul_ne_top <;> rw [ENNReal.inv_ne_top] <;> simp
  unfold uniformDisagreement
  change (((Measure.uniformOfFinset Finset.univ).prod
    (Measure.uniformOfFinset Finset.univ)).real {s | s.1 ≠ s.2}) = _
  rw [hSF, MeasureTheory.measureReal_def, hsum, ENNReal.toReal_sum hfin]
  simp only [hpair, Finset.sum_const, hcard, nsmul_eq_mul]

open scoped ENNReal in
/-- Under the no-crossover-interference model, a diploid gamete of an autotetraploid parent
has a conditional parental-origin Markov law with the specified bivalent or quadrivalent
initial distribution and Kronecker transition matrices. `n` intervals give `n+1 ≥ 1` markers;
distances are finite, nonnegative real numbers and may vary by interval. Origin indices are
mapped to the parental homolog labels by `origins`. The formation prior is uniform on the
three bivalents and the quadrivalent. Zygotes combine independent meioses: the same product
law applies to distinct parents and to two independent draws from one parent under selfing.
The recombination fractions strictly increase, vanish at zero, and tend to the disagreement
probabilities of independent uniform draws from two and four origins.

Source: C. Zheng, R. R. Amadeu, P. R. Muñoz and J. B. Endelman,
"Haplotype reconstruction in connected tetraploid F1 populations", Genetics 219 (2021),
iyab106, parental-origin process and Table 1, https://doi.org/10.1093/genetics/iyab106,
PMCID PMC8633103. -/
public theorem parentalOrigin_markov (n : ℕ) (d : Fin n → ℝ)
    (hd : ∀ t, 0 ≤ d t) :
    (∀ (t : Fin n) (v : Formation) (a : HomologState v),
      (∀ b, 0 ≤ homologTransition v (d t) a b) ∧
        ∑ b, homologTransition v (d t) a b = 1) ∧
    (∃ q : (v : Formation) → PMF (GametePath n v),
      (∀ (v : Formation) (x : GametePath n v),
        0 ≤ pathWeight n d v x ∧ (q v x).toReal = pathWeight n d v x) ∧
      (∀ v, ∑ x, pathWeight n d v x = 1) ∧
      (∀ (v : Formation) (s : GameteState v),
        eventProb (q v) (fun x => x 0 = s) = initialWeight v s) ∧
      (∀ v, ConditionalMarkov n d v (q v)) ∧
      (∀ (v w : Formation) (x : GametePath n v) (y : GametePath n w),
        (independentGametes (q v) (q w) (x, y)).toReal =
          initialWeight v (x 0) * initialWeight w (y 0) *
            ∏ t : Fin n, zygoteTransition v w (d t)
              (x t.castSucc, y t.castSucc) (x t.succ, y t.succ)) ∧
      ∃ p : PMF (Meiosis n),
        (∀ (v : Formation) (x : GametePath n v), p ⟨v, x⟩ = (1 / 4) * q v x) ∧
        (∀ v, eventProb p (fun m => m.1 = v) = 1 / 4) ∧
        (∀ (m₁ m₂ : Meiosis n),
          independentGametes p p (m₁, m₂) = p m₁ * p m₂) ∧
        (∀ (Parent : Type*) (parent₁ parent₂ : Parent),
          (independentGametes p p).map
              (fun m => (parentalPath n parent₁ m.1, parentalPath n parent₂ m.2)) =
            independentGametes (p.map (parentalPath n parent₁))
              (p.map (parentalPath n parent₂)))) ∧
    StrictMonoOn haldane (Set.Ici 0) ∧
    StrictMonoOn quadrivalentRecombination (Set.Ici 0) ∧
    haldane 0 = 0 ∧ quadrivalentRecombination 0 = 0 ∧
    Tendsto haldane atTop (𝓝 (1 / 2)) ∧
    Tendsto quadrivalentRecombination atTop (𝓝 (3 / 4)) ∧
    uniformDisagreement 1 = 1 / 2 ∧ uniformDisagreement 3 = 3 / 4 := by
  have hhom : ∀ (t : Fin n) (v : Formation) (a : HomologState v),
      (∀ b, 0 ≤ homologTransition v (d t) a b) ∧
        ∑ b, homologTransition v (d t) a b = 1 := by
    intro t v a
    exact ⟨fun b => homologTransition_nonneg (hd t) a b,
      homologTransition_row_sum v (d t) a⟩
  have hB1 : ∀ (v : Formation) (x : GametePath n v),
      0 ≤ pathWeight n d v x ∧
        ((pathPMF n d hd v) x).toReal = pathWeight n d v x := by
    intro v x
    exact ⟨pathWeight_nonneg n d hd v x, pathPMF_toReal n d hd v x⟩
  have hB3 : ∀ (v : Formation) (s : GameteState v),
      eventProb (pathPMF n d hd v) (fun x => x 0 = s) = initialWeight v s := by
    intro v s
    unfold eventProb
    simp only [pathPMF_toReal, pathWeight_init_factor,
      ← Finset.mul_sum, sum_tailWeight, mul_one]
  have hB4 : ∀ v, ConditionalMarkov n d v (pathPMF n d hd v) := by
    intro v
    unfold ConditionalMarkov eventProb
    intro t h b
    simp only [pathPMF_toReal]
    exact condMarkov_weights v n d t h b
  have hB5 : ∀ (v w : Formation) (x : GametePath n v) (y : GametePath n w),
      ((independentGametes (pathPMF n d hd v) (pathPMF n d hd w)
        (x, y))).toReal =
        initialWeight v (x 0) * initialWeight w (y 0) *
          ∏ t : Fin n, zygoteTransition v w (d t)
            (x t.castSucc, y t.castSucc) (x t.succ, y t.succ) := by
    intro v w x y
    rw [independentGametes_apply, ENNReal.toReal_mul, (hB1 v x).2, (hB1 w y).2]
    unfold pathWeight zygoteTransition
    simp only [Matrix.kronecker_apply, Finset.prod_mul_distrib]
    ring
  have hC2 : ∀ v, eventProb (meiosisPMF n d hd) (fun m => m.1 = v) = 1 / 4 := by
    intro v
    have htoReal : ∀ m : Meiosis n, ((meiosisPMF n d hd) m).toReal =
        (1 / 4 : ℝ) * pathWeight n d m.1 m.2 := by
      intro m
      obtain ⟨v', x⟩ := m
      rw [meiosisPMF_apply, ENNReal.toReal_mul]
      have h14 : ((1 / 4 : ℝ≥0∞)).toReal = (1 / 4 : ℝ) := by simp
      rw [h14, pathPMF_toReal]
    have hsig : (∑ m : Meiosis n, (if m.1 = v then (1 / 4 : ℝ) * pathWeight n d m.1 m.2
        else 0)) =
        (∑ v' : Formation, ∑ x : GametePath n v',
          (if v' = v then (1 / 4 : ℝ) * pathWeight n d v' x else 0)) :=
      Fintype.sum_sigma _
    unfold eventProb
    simp only [htoReal]
    rw [hsig]
    simp only [meiosisPMF_inner]
    exact Fintype.sum_ite_eq' v _
  have hC3 : ∀ (m₁ m₂ : Meiosis n),
      independentGametes (meiosisPMF n d hd) (meiosisPMF n d hd) (m₁, m₂) =
        (meiosisPMF n d hd) m₁ * (meiosisPMF n d hd) m₂ :=
    fun m₁ m₂ => independentGametes_apply _ _ m₁ m₂
  have hC4 : ∀ (Parent : Type _) (parent₁ parent₂ : Parent),
      (independentGametes (meiosisPMF n d hd) (meiosisPMF n d hd)).map
        (fun m => (parentalPath n parent₁ m.1, parentalPath n parent₂ m.2)) =
      independentGametes ((meiosisPMF n d hd).map (parentalPath n parent₁))
        ((meiosisPMF n d hd).map (parentalPath n parent₂)) := by
    intro Parent parent₁ parent₂
    unfold independentGametes
    rw [PMF.map_bind, PMF.bind_map]
    congr 1
    funext a
    simp only [Function.comp_def]
    rw [PMF.map_comp, PMF.map_comp]
    rfl
  have hD1 : StrictMonoOn haldane (Set.Ici 0) := haldane_strictMonoOn
  have hD2 : StrictMonoOn quadrivalentRecombination (Set.Ici 0) :=
    quadrivalentRecombination_strictMonoOn
  have hE1 : haldane 0 = 0 := by simpa using haldane_neg_half_log (r := 0) (by norm_num)
  have hE2 : quadrivalentRecombination 0 = 0 := quadrivalentRecombination_zero
  have hF1 : Tendsto haldane atTop (𝓝 (1 / 2)) := tendsto_haldane_atTop
  have hF2 : Tendsto quadrivalentRecombination atTop (𝓝 (3 / 4)) :=
    tendsto_quadrivalentRecombination
  have hG1 : uniformDisagreement 1 = 1 / 2 := by
    rw [uniformDisagreement_card 1 2 (by decide)]
    norm_num
  have hG2 : uniformDisagreement 3 = 3 / 4 := by
    rw [uniformDisagreement_card 3 12 (by decide)]
    norm_num
  exact ⟨hhom, ⟨pathPMF n d hd, hB1, fun v => sum_pathWeight v n d, hB3, hB4, hB5,
    ⟨meiosisPMF n d hd, fun v x => meiosisPMF_apply n d hd v x, hC2, hC3, hC4⟩⟩,
    hD1, hD2, hE1, hE2, hF1, hF2, hG1, hG2⟩

end WantedExt.Biology.AutotetraploidGameteWanted

namespace WantedExt.Biology.PolyploidEmissionWanted

open WantedExt.Biology.AutotetraploidGameteWanted

/-- Four offspring alleles at marker `t`, from two phased tetraploid parents and two meioses.
The parent slots may contain the same phased genotype under selfing. -/
def tetraploidAlleles (n : ℕ) (t : Fin (n + 1))
    (G : Fin 2 → Fin 4 → Bool) (m : Meiosis n × Meiosis n) : Fin 4 → Bool :=
  let a := origins m.1.1 (m.1.2 t)
  let b := origins m.2.1 (m.2.2 t)
  ![G 0 a.1, G 0 a.2, G 1 b.1, G 1 b.2]

end WantedExt.Biology.PolyploidEmissionWanted
