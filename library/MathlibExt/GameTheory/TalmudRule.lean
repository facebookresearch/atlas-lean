/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Pairwise consistency and the Talmud rule

We include the full-payment endpoint so that restriction to any group of creditors is defined:
a subproblem of a strictly bankrupt estate can pay its creditors in full. At that endpoint
feasibility already forces every claim to be paid exactly.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Bankruptcy

open Finset

/-- **Bankruptcy data.** There are $n$ nonnegative claims and a nonnegative estate not exceeding
their sum. Strict inequality is bankruptcy; equality is included as the full-payment boundary
when a rule is restricted to a subset of creditors.

Source: A. R. Karlin and Y. Peres, [*Game Theory,
Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December
13, 2016, Definition 11.2.1, which requires the total claim to exceed the estate; the boundary
case of equality is this definition's extension. -/
structure Problem (n : ℕ) where
  claim : Fin n → ℝ
  estate : ℝ
  claim_nonneg : ∀ i, 0 ≤ claim i
  estate_nonneg : 0 ≤ estate
  estate_le : estate ≤ ∑ i, claim i

variable {n m : ℕ}

def Feasible (P : Problem n) (a : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ a i ∧ a i ≤ P.claim i) ∧ ∑ i, a i = P.estate

abbrev Rule := ∀ {n : ℕ} (P : Problem n), {a // Feasible P a}

-- The estate available to a subproblem is the sum of the original awards to its members.
def Problem.restrict (P : Problem n) (a : {x // Feasible P x}) (e : Fin m ↪ Fin n) : Problem m where
  claim i := P.claim (e i)
  estate := ∑ i, a.val (e i)
  claim_nonneg i := P.claim_nonneg (e i)
  estate_nonneg := sum_nonneg fun i _ => (a.property.1 (e i)).1
  estate_le := sum_le_sum fun i _ => (a.property.1 (e i)).2

/-- **Pairwise consistency.** For each ordered pair of distinct creditors, reapplying the rule to
their claims and their combined award returns their individual awards unchanged.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§11.2, Definition 11.2.2, p. 200, compares each pair's two awards with the result of
reapplying the rule to their combined award under the strict-bankruptcy convention of
Definition 11.2.1, p. 198. Here injections encode ordered pairs and restrictions also admit
payment of all claims. -/
def PairwiseConsistent (F : Rule) : Prop := ∀ {n} (P : Problem n) (e : Fin 2 ↪ Fin n),
  (F (P.restrict (F P) e)).val = (F P).val ∘ e

def Consistent (F : Rule) : Prop := ∀ {n m} (P : Problem n) (e : Fin m ↪ Fin n),
  (F (P.restrict (F P) e)).val = (F P).val ∘ e

-- First creditor's uncontested share plus half the amount remaining in dispute.
noncomputable def garment (c d E : ℝ) : ℝ := (E + max 0 (E - d) - max 0 (E - c)) / 2

def ExtendsGarment (F : Rule) : Prop := ∀ P : Problem 2,
  (F P).val 0 = garment (P.claim 0) (P.claim 1) P.estate

-- Capped equal awards, or capped equal losses, on the half-claims.
def HasShape (c a : Fin n → ℝ) : Prop :=
  (∃ cut ≥ 0, ∀ i, a i = min cut (c i / 2)) ∨
  (∃ cut ≥ 0, ∀ i, a i = c i - min cut (c i / 2))

private theorem threshold (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) {E : ℝ} (hE : 0 ≤ E)
    (hle : E ≤ ∑ i, c i) : ∃ x ≥ 0, (∑ i, min x (c i)) = E := by
  let f (x : ℝ) := ∑ i, min x (c i)
  let C := ∑ i, c i
  have hC : 0 ≤ C := sum_nonneg fun i _ => hc i
  have hf : Continuous f := by unfold f; fun_prop
  have h0 : f 0 = 0 := by simp [f, min_eq_left (hc _)]
  have h1 : f C = C := by
    apply sum_congr rfl; intro i _
    exact min_eq_right (single_le_sum (fun i _ => hc i) (mem_univ i))
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hC hf.continuousOn (show E ∈ Set.Icc (f 0) (f C)
    by simpa only [h0, h1, Set.mem_Icc] using And.intro hE hle)
  exact ⟨x, hx.1, he⟩

private theorem exists_shaped (P : Problem n) : ∃ a, Feasible P a ∧
    (if P.estate ≤ (∑ i, P.claim i) / 2 then ∃ z ≥ 0, ∀ i, a i = min z (P.claim i / 2)
     else ∃ z ≥ 0, ∀ i, a i = P.claim i - min z (P.claim i / 2)) := by
  have hhalf i : 0 ≤ P.claim i / 2 := by linarith [P.claim_nonneg i]
  split_ifs with low
  · obtain ⟨x, hx, hs⟩ := threshold _ hhalf P.estate_nonneg (by rwa [← sum_div])
    refine ⟨_, ⟨fun i => ⟨le_min hx (hhalf i), (min_le_right _ _).trans ?_⟩, hs⟩,
      x, hx, fun _ => rfl⟩
    linarith [P.claim_nonneg i]
  · obtain ⟨x, hx, hs⟩ := threshold _ hhalf (sub_nonneg.mpr P.estate_le)
      (by rw [← sum_div]; linarith)
    refine ⟨fun i => P.claim i - min x (P.claim i / 2), ⟨fun i => ⟨?_, ?_⟩, ?_⟩,
      x, hx, fun _ => rfl⟩
    · linarith [min_le_right x (P.claim i / 2), P.claim_nonneg i]
    · linarith [le_min hx (hhalf i)]
    · rw [sum_sub_distrib, hs]; ring

-- Two shaped vectors with the same claims are coordinatewise comparable.
private theorem comparable {c a b : Fin n → ℝ} (ha : HasShape c a) (hb : HasShape c b) :
    a ≤ b ∨ b ≤ a := by
  rcases ha with ⟨x, _, hx⟩ | ⟨x, _, hx⟩ <;> rcases hb with ⟨y, _, hy⟩ | ⟨y, _, hy⟩
  · rcases le_total x y with h | h
    · exact Or.inl fun i => by rw [hx, hy]; exact min_le_min_right _ h
    · exact Or.inr fun i => by rw [hx, hy]; exact min_le_min_right _ h
  · exact Or.inl fun i => by
      rw [hx, hy]; linarith [min_le_right x (c i / 2), min_le_right y (c i / 2)]
  · exact Or.inr fun i => by
      rw [hx, hy]; linarith [min_le_right x (c i / 2), min_le_right y (c i / 2)]
  · rcases le_total x y with h | h
    · exact Or.inr fun i => by rw [hx, hy]; linarith [min_le_min_right (c i / 2) h]
    · exact Or.inl fun i => by rw [hx, hy]; linarith [min_le_min_right (c i / 2) h]

private theorem eq_of_le_sum {a b : Fin n → ℝ} (h : a ≤ b) (hs : ∑ i, a i = ∑ i, b i) : a = b :=
  funext fun i => (sum_eq_sum_iff_of_le (fun i _ => h i)).mp hs i (mem_univ _)

private theorem unique_shaped {P : Problem n} {a b : Fin n → ℝ} (fa : Feasible P a)
    (fb : Feasible P b) (ha : HasShape P.claim a) (hb : HasShape P.claim b) : a = b := by
  rcases comparable ha hb with h | h
  · exact eq_of_le_sum h (fa.2.trans fb.2.symm)
  · exact (eq_of_le_sum h (fb.2.trans fa.2.symm)).symm

/-- **The Talmud allocation.** Distribute an estate of at most half the total claim by equal
awards capped at each half-claim. Above half the total, distribute the shortfall by equal losses
capped at each half-claim and subtract the losses from the claims. At exactly half the total
both formulas give every creditor their half-claim.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§11.2, Theorem 11.2.3, pp. 200–201, uses capped equal awards on half-claims when $A\le C/2$
and capped losses on half-claims when $C/2<A<C$, where $C$ is total claims. The extension to
$A=C$, nonnegative feasible awards, and the agreement of the two threshold formulas at $A=C/2$
are treated here. -/
@[no_expose] noncomputable def talmud : Rule := fun P => ⟨_, (exists_shaped P).choose_spec.1⟩

theorem talmud_formula (P : Problem n) :
    if P.estate ≤ (∑ i, P.claim i) / 2 then
      ∃ z ≥ 0, ∀ i, (talmud P).val i = min z (P.claim i / 2)
    else ∃ z ≥ 0, ∀ i, (talmud P).val i = P.claim i - min z (P.claim i / 2) :=
  (exists_shaped P).choose_spec.2

private theorem shaped (P : Problem n) : HasShape P.claim (talmud P).val := by
  have h := talmud_formula P
  split_ifs at h
  · exact Or.inl h
  · exact Or.inr h

private theorem consistent_talmud : Consistent @talmud := by
  intro n m P e
  apply unique_shaped (talmud _).property ⟨fun j => (talmud P).property.1 (e j), rfl⟩ (shaped _)
  rcases shaped P with ⟨x, hx, he⟩ | ⟨x, hx, he⟩
  · exact Or.inl ⟨x, hx, fun i => he (e i)⟩
  · exact Or.inr ⟨x, hx, fun i => he (e i)⟩

private theorem extends_talmud : ExtendsGarment @talmud := by
  intro P
  have hs := (talmud P).property.2
  rw [Fin.sum_univ_two] at hs
  rcases shaped P with ⟨x, hx, he⟩ | ⟨x, hx, he⟩ <;>
    rw [he 0, he 1] at hs <;> rw [he 0, ← hs] <;>
    simp only [garment, min_def, max_def] <;> split_ifs <;>
    linarith [P.claim_nonneg 0, P.claim_nonneg 1]

private theorem garment_mono (c d : ℝ) : Monotone (garment c d) := by
  intro E F h
  simp only [garment, max_def]; split_ifs <;> linarith

private theorem pair_eq {F : Rule} (hc : PairwiseConsistent @F) (hg : ExtendsGarment @F)
    (P : Problem n) (i j : Fin n) (hne : i ≠ j) :
    (F P).val i = garment (P.claim i) (P.claim j) ((F P).val i + (F P).val j) := by
  let e : Fin 2 ↪ Fin n := ⟨![i, j], by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [Ne.symm hne]⟩
  have h := hg (P.restrict (F P) e)
  rw [hc P e] at h
  have e0 : e 0 = i := rfl
  have e1 : e 1 = j := rfl
  simpa only [Problem.restrict, Function.comp_apply, Fin.sum_univ_two, e0, e1] using h

/-- **Characterization of the Talmud rule.** Exactly one feasible allocation rule is pairwise
consistent and agrees for two creditors with equal division of the contested estate after each
receives their uncontested share. It is the Talmud rule, and it is consistent under restriction
to every subset of creditors, not just to pairs. Estates and claims are nonnegative; a restriction
whose estate equals its total claims is paid in full.

Source: A. R. Karlin and Y. Peres, [*Game Theory,
Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December
13, 2016, Definitions 11.2.1–11.2.2 and Theorem 11.2.3, for estates strictly below the total
claim; the boundary case and the nonnegativity of awards in the feasibility condition are this
statement's. -/
theorem talmud_unique : Consistent @talmud ∧ PairwiseConsistent @talmud ∧ ExtendsGarment @talmud ∧
    ∀ F : Rule, PairwiseConsistent @F → ExtendsGarment @F → @F = @talmud := by
  have hpair : PairwiseConsistent @talmud := fun P e => consistent_talmud P e
  refine ⟨consistent_talmud, hpair, extends_talmud, ?_⟩
  intro F hc hg
  funext n P
  apply Subtype.ext
  let a := (F P).val
  let b := (talmud P).val
  have hs : ∑ i, a i = ∑ i, b i := (F P).property.2.trans (talmud P).property.2.symm
  by_contra hne
  obtain ⟨i, hi⟩ : ∃ i, a i < b i := by
    by_contra! h; exact hne (eq_of_le_sum h hs.symm).symm
  obtain ⟨j, hj⟩ : ∃ j, b j < a j := by
    by_contra! h; exact hne (eq_of_le_sum h hs)
  have hij : i ≠ j := fun e => (e ▸ hi).not_ge hj.le
  have ar (i j) := pair_eq hc hg P i j
  have br (i j) := pair_eq hpair extends_talmud P i j
  rcases le_total (a i + a j) (b i + b j) with h | h
  · have hh := garment_mono (P.claim j) (P.claim i) (show a j + a i ≤ b j + b i by linarith)
    rw [← ar j i hij.symm, ← br j i hij.symm] at hh
    exact hj.not_ge hh
  · have hh := garment_mono (P.claim i) (P.claim j) h
    rw [← br i j hij, ← ar i j hij] at hh
    exact hi.not_ge hh

end MathlibExt.GameTheory.Bankruptcy
