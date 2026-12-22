/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.Integration
import MathlibExt.Combinatorics.Enumerative.StirlingAscPochhammer
import MathlibExt.Probability.Distributions.PoissonKernel

/-!
# Discrete-time Yule process with Poisson mutations

A tumour grows from one mutation-free progenitor cell. At each step `j = 0, 1, 2, …` one of the
`j + 1` living cells is chosen uniformly at random and divides (pure birth). Each of the two
daughters inherits the mutations of its mother and acquires a `Poisson(μ)` number of new
mutations, all of them distinct (infinite sites). The lineage of a cell is the list of division
labels on its path from the progenitor; the label `(j, b)` stands for daughter `b ∈ {0, 1}` of
the division at step `j`. The division count of a cell is the length of its lineage and its
mutational burden is the total number of new mutations along the lineage.

Morison, Stark and Huang express the expected division distribution (`D_{ℓ,i}`, the number of
cells with `ℓ` divisions after `i` steps) and the expected single-cell mutational burden
distribution (`B_{k,i}`, the number of cells carrying `k` mutations after `i` steps) through the
unsigned Stirling numbers of the first kind `[i, ℓ]` (`Nat.stirlingFirst i ℓ`):

* `E[D_{ℓ,i}] = [i, ℓ] 2^ℓ / i!` (`IsYuleModel.expected_divisionCount`);
* `E[B_{k,i}] = ∑_{ℓ=0}^{i} [i, ℓ] 2^ℓ / i! · e^{-ℓμ} (ℓμ)^k / k!`
  (`IsYuleModel.expected_burdenCount`).

The random population is modelled on a probability space `(Ω, P)` by the choices
`C j : Ω → Fin (j + 1)` and the mutation counts `U (j, b) : Ω → ℕ` (`IsYuleModel`): every choice
and every mutation count is measurable, every choice is uniform, every mutation count has law
`Poisson(μ)`, the choices are mutually independent, the mutation counts are mutually independent,
and the family of choices is independent of the family of mutation counts. The lineages after
`i` steps are the deterministic function `lineage i` of the first `i` choices.

The file also proves the exact algebraic content of Proposition S5 of the preprint: the
normalized Stirling weights `[i, ℓ] 2^ℓ (1 - δ/β)^{-ℓ}`, scaled by `(β - δ) i + 1`, satisfy the
first-order birth–death recurrence of its proof whenever `δ < β` and `β + δ = 1`, and reduce to
the pure-birth formula for `β = 1`, `δ = 0`.

## Main definitions

* `ChoiceHistory i`, `divide`, `lineage`: the deterministic lineage tree after `i` steps.
* `divisionCount`, `burden`, `burdenCount`: the division and mutational burden distributions.
* `IsYuleModel P μ C U`: the probabilistic model.
* `firstOrderDivision β δ i ℓ`: the first-order birth–death division formula.

## Main results

* `sum_divisionCount_lineage`: summed over all `i!` choice histories, the number of cells with
  `ℓ` divisions is `[i, ℓ] 2^ℓ`.
* `IsYuleModel.expected_divisionCount`, `IsYuleModel.expected_divisionCount_succ`,
  `IsYuleModel.sum_expected_divisionCount`: the expected division distribution, its recurrence
  and its total `i + 1`.
* `IsYuleModel.measureReal_burden`: the burden along a lineage of `ℓ` divisions is
  `Poisson(ℓμ)`.
* `IsYuleModel.expected_burdenCount`: the expected mutational burden distribution.
* `division_and_burden_distributions`: the expected division and mutational burden
  distributions in one statement.
* `firstOrderDivision_zero`, `firstOrderDivision_succ`, `sum_firstOrderDivision`,
  `firstOrderDivision_one_zero`: the first-order birth–death formula.

## References

* C. Morison, D. Stark and W. Huang, *Single-cell mutational burden distributions in
  birth–death processes*, PLOS Comput. Biol. 21(7) (2025), e1013241,
  <https://doi.org/10.1371/journal.pcbi.1013241>: Eqs. (4), (5), (8), (9). Preprint
  arXiv:2309.06355v3, <https://doi.org/10.48550/arXiv.2309.06355>: Results, Eqs. (5)–(7), (9),
  (10), and Supplementary Information, Proposition S5 and Lemma S2, Eqs. (S20)–(S22).
* W. C. Lynch, *More combinatorial properties of certain trees*, Comput. J. 7(4) (1965),
  299–302.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.YuleMutationalBurden

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

/-! ### The lineage tree -/

/-- **Choice histories of the discrete-time Yule process.** `ChoiceHistory i` is the type of
tuples `a` with `a j : Fin (j + 1)` for every `j : Fin i`; the entry `a j` is the index of the
cell that divides at step `j`, when the population has `j + 1` cells.

Source: C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Results,
subsection “Dynamical matrices to unite the SFS, DD and MBD in a birth–death process”
(preprint arXiv:2309.06355v3, Model). -/
abbrev ChoiceHistory (i : ℕ) : Type := (j : Fin i) → Fin ((j : ℕ) + 1)

/-- **One division step.** For cell lineages `L : Fin (n + 1) → List (ℕ × Fin 2)`, a step `j`
and a cell `x : Fin (n + 1)`, `divide L j x : Fin (n + 2) → List (ℕ × Fin 2)` gives cell `x` the
lineage `(j, 0) :: L x`, gives every other cell `k : Fin (n + 1)` the lineage `L k`, and gives
the new last cell `Fin.last (n + 1)` the lineage `(j, 1) :: L x`.

Source: C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Results,
subsection “Dynamical matrices to unite the SFS, DD and MBD in a birth–death process”
(preprint arXiv:2309.06355v3, Model). -/
def divide {n : ℕ} (L : Fin (n + 1) → List (ℕ × Fin 2)) (j : ℕ) (x : Fin (n + 1)) :
    Fin (n + 2) → List (ℕ × Fin 2) :=
  Fin.snoc (α := fun _ => List (ℕ × Fin 2)) (Function.update L x ((j, 0) :: L x))
    ((j, 1) :: L x)

/-- **Cell lineages of the discrete-time Yule process.** For a choice history `a` of the first
`i` steps, `lineage i a k` is the list of division labels on the path from the progenitor to
cell `k : Fin (i + 1)`, most recent first. The progenitor has the empty lineage,
`lineage 0 a = fun _ => []`, and
`lineage (i + 1) a = divide (lineage i (Fin.init a)) i (a (Fin.last i))`.

Source: C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Results,
subsection “Dynamical matrices to unite the SFS, DD and MBD in a birth–death process”
and Fig 1b (preprint arXiv:2309.06355v3, Model, Figure 1b). -/
def lineage : (i : ℕ) → ChoiceHistory i → Fin (i + 1) → List (ℕ × Fin 2)
  | 0, _ => fun _ => []
  | i + 1, a => divide (lineage i (Fin.init a)) i (a (Fin.last i))

/-- **Division distribution.** For cell lineages `L : Fin (n + 1) → List (ℕ × Fin 2)`,
`divisionCount L ℓ` is the number of cells `k` whose lineage `L k` has length `ℓ`.

Source: C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Results,
subsection “Dynamical matrices to unite the SFS, DD and MBD in a birth–death process”
(`D_{ℓ,i}`; preprint arXiv:2309.06355v3, Model). -/
def divisionCount {n : ℕ} (L : Fin (n + 1) → List (ℕ × Fin 2)) (ℓ : ℕ) : ℕ :=
  (univ.filter fun k => (L k).length = ℓ).card

/-- **Mutational burden of a lineage.** For mutation counts `u : ℕ × Fin 2 → ℕ`, where `u (j, b)`
is the number of new mutations of daughter `b` of the division at step `j`, the burden of a
lineage `l` is the sum `(l.map u).sum` of `u` over the labels of `l`.

Source: C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Results,
subsection “Dynamical matrices to unite the SFS, DD and MBD in a birth–death process”
and Fig 1b (preprint arXiv:2309.06355v3, Model, Figure 1b). -/
def burden (u : ℕ × Fin 2 → ℕ) (l : List (ℕ × Fin 2)) : ℕ :=
  (l.map u).sum

/-- **Mutational burden distribution.** For mutation counts `u : ℕ × Fin 2 → ℕ` and cell
lineages `L : Fin (n + 1) → List (ℕ × Fin 2)`, `burdenCount u L k` is the number of cells `m`
with `burden u (L m) = k`.

Source: C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Results,
subsection “Dynamical matrices to unite the SFS, DD and MBD in a birth–death process”
(`B_{k,i}`; preprint arXiv:2309.06355v3, Model). -/
def burdenCount {n : ℕ} (u : ℕ × Fin 2 → ℕ) (L : Fin (n + 1) → List (ℕ × Fin 2)) (k : ℕ) : ℕ :=
  (univ.filter fun m => burden u (L m) = k).card

/-! ### The probabilistic model -/

/-- **Probabilistic model of the discrete-time Yule process with mutations.** For a measure `P`
on `Ω`, a mutational mean `μ : ℝ≥0`, choices `C j : Ω → Fin (j + 1)` (the index of the cell that
divides at step `j`) and mutation counts `U (j, b) : Ω → ℕ` (the new mutations of daughter `b` of
the division at step `j`), `IsYuleModel P μ C U` asks for the following fields:

* every `C j` and every `U s` is measurable;
* `P.real (C j ⁻¹' {a}) = 1 / (j + 1)` for every step `j` and every `a : Fin (j + 1)`;
* the family `C` is mutually independent under `P`;
* every `U s` has law `poissonMeasure μ` under `P`;
* the family `U` is mutually independent under `P`;
* the vector `(C j)_j` is independent of the vector `(U s)_s` under `P`.

Source: C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Results,
subsection “Dynamical matrices to unite the SFS, DD and MBD in a birth–death process”
and Division distribution subsection (preprint arXiv:2309.06355v3, Model and Results,
Division distribution). -/
structure IsYuleModel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (μ : ℝ≥0)
    (C : (j : ℕ) → Ω → Fin (j + 1)) (U : ℕ × Fin 2 → Ω → ℕ) : Prop where
  measurable_choice : ∀ j, Measurable (C j)
  measurable_mutations : ∀ s, Measurable (U s)
  choice_uniform : ∀ j (a : Fin (j + 1)), P.real (C j ⁻¹' {a}) = 1 / (j + 1)
  iIndepFun_choice : iIndepFun C P
  hasLaw_mutations : ∀ s, HasLaw (U s) (poissonMeasure μ) P
  iIndepFun_mutations : iIndepFun U P
  indepFun_choice_mutations : IndepFun (fun ω j => C j ω) (fun ω s => U s ω) P

/-! ### The first-order birth–death formula -/

/-- **First-order birth–death division formula.** For birth and death probabilities `β` and
`δ`, `firstOrderDivision β δ i ℓ = f i ℓ / (∑_{ℓ' = 0}^{i} f i ℓ') * ((β - δ) i + 1)`, where
`f i ℓ = [i, ℓ] 2^ℓ (1 - δ / β)^{-ℓ}` and `[i, ℓ] = Nat.stirlingFirst i ℓ`. Lean's conventions
`x / 0 = 0` and `0⁻¹ = 0` apply.

Source: C. Morison, D. Stark and W. Huang, preprint arXiv:2309.06355v3, Eq. (S20) of
Proposition S5 (Proposition E of S1 Appendix of PLOS Comput. Biol. 21(7) (2025), e1013241),
with `E[N_i]` replaced by `(β - δ) i + 1` as in its proof. -/
noncomputable def firstOrderDivision (β δ : ℝ) (i ℓ : ℕ) : ℝ :=
  (Nat.stirlingFirst i ℓ : ℝ) * 2 ^ ℓ * ((1 - δ / β) ^ ℓ)⁻¹ /
      (∑ ℓ' ∈ range (i + 1), (Nat.stirlingFirst i ℓ' : ℝ) * 2 ^ ℓ' * ((1 - δ / β) ^ ℓ')⁻¹) *
    ((β - δ) * i + 1)

/-! ### Combinatorics of the lineage tree -/

private theorem sum_divide {M : Type*} [AddCommMonoid M] {n : ℕ} (g : List (ℕ × Fin 2) → M)
    (L : Fin (n + 1) → List (ℕ × Fin 2)) (j : ℕ) (x : Fin (n + 1)) :
    (∑ k, g (divide L j x k)) + g (L x) =
      (∑ k, g (L k)) + (g ((j, 0) :: L x) + g ((j, 1) :: L x)) := by
  rw [Fin.sum_univ_castSucc]
  simp only [divide, Fin.snoc_castSucc, Fin.snoc_last]
  have hu : ∀ k, g (Function.update L x ((j, 0) :: L x) k) =
      Function.update (fun k => g (L k)) x (g ((j, 0) :: L x)) k := fun k =>
    Function.apply_update (fun _ => g) L x _ k
  simp only [hu]
  rw [Finset.sum_update_of_mem (Finset.mem_univ x), Finset.sdiff_singleton_eq_erase,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  abel

private theorem sum_divisionCount_divide {n : ℕ} (L : Fin (n + 1) → List (ℕ × Fin 2))
    (j ℓ : ℕ) :
    ∑ x, divisionCount (divide L j x) ℓ =
      n * divisionCount L ℓ + 2 * (univ.filter fun k => (L k).length + 1 = ℓ).card := by
  have key : ∀ x, divisionCount (divide L j x) ℓ + (if (L x).length = ℓ then 1 else 0) =
      divisionCount L ℓ + 2 * (if (L x).length + 1 = ℓ then 1 else 0) := by
    intro x
    have h := sum_divide (fun l : List (ℕ × Fin 2) => if l.length = ℓ then 1 else 0) L j x
    simp only [List.length_cons] at h
    simp only [divisionCount, Finset.card_filter]
    rw [h]
    ring
  have hsum := Finset.sum_congr rfl (fun x (_ : x ∈ (univ : Finset (Fin (n + 1)))) => key x)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Finset.mul_sum, smul_eq_mul] at hsum
  have hD : ∑ x : Fin (n + 1), (if (L x).length = ℓ then 1 else 0) = divisionCount L ℓ := by
    simp only [divisionCount, Finset.card_filter]
  have hE : ∑ x : Fin (n + 1), (if (L x).length + 1 = ℓ then 1 else 0) =
      (univ.filter fun k => (L k).length + 1 = ℓ).card := by
    simp only [Finset.card_filter]
  rw [hD, hE] at hsum
  exact Nat.add_right_cancel (hsum.trans (by ring))

private theorem sum_history_succ {M : Type*} [AddCommMonoid M] (i : ℕ)
    (F : ChoiceHistory (i + 1) → M) :
    ∑ a, F a = ∑ a' : ChoiceHistory i, ∑ x : Fin (i + 1), F (Fin.snoc a' x) := by
  rw [← (Fin.snocEquiv (fun j : Fin (i + 1) => Fin ((j : ℕ) + 1))).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  rfl

private theorem lineage_snoc (i : ℕ) (a' : ChoiceHistory i) (x : Fin (i + 1)) :
    lineage (i + 1) (Fin.snoc a' x) = divide (lineage i a') i x := by
  rw [lineage, Fin.init_snoc, Fin.snoc_last]

private theorem lineage_spec : ∀ (i : ℕ) (a : ChoiceHistory i) (k : Fin (i + 1)),
    (lineage i a k).Nodup ∧ (∀ s ∈ lineage i a k, s.1 < i) ∧ (lineage i a k).length ≤ i
  | 0, _, _ => by simp [lineage]
  | i + 1, a, k => by
    have ih := lineage_spec i (Fin.init a)
    have key : ∀ b : Fin 2, ((i, b) :: lineage i (Fin.init a) (a (Fin.last i))).Nodup ∧
        (∀ s ∈ (i, b) :: lineage i (Fin.init a) (a (Fin.last i)), s.1 < i + 1) ∧
        ((i, b) :: lineage i (Fin.init a) (a (Fin.last i))).length ≤ i + 1 := by
      intro b
      obtain ⟨h1, h2, h3⟩ := ih (a (Fin.last i))
      refine ⟨List.nodup_cons.2 ⟨fun hm => lt_irrefl i (h2 _ hm), h1⟩, ?_, by simpa using h3⟩
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact Nat.lt_succ_self i
      · exact Nat.lt_succ_of_lt (h2 s hs)
    rw [lineage]
    induction k using Fin.lastCases with
    | last => simpa [divide] using key 1
    | cast k =>
      simp only [divide, Fin.snoc_castSucc, Function.update_apply]
      split_ifs with hk
      · exact key 0
      · obtain ⟨h1, h2, h3⟩ := ih k
        exact ⟨h1, fun s hs => Nat.lt_succ_of_lt (h2 s hs), Nat.le_succ_of_le h3⟩

private theorem length_lineage_le (i : ℕ) (a : ChoiceHistory i) (k : Fin (i + 1)) :
    (lineage i a k).length ≤ i :=
  (lineage_spec i a k).2.2

private theorem nodup_lineage (i : ℕ) (a : ChoiceHistory i) (k : Fin (i + 1)) :
    (lineage i a k).Nodup :=
  (lineage_spec i a k).1

/-- **Division counts summed over all choice histories.** For every number of steps `i` and
every `ℓ`, the number of cells with `ℓ` divisions after `i` steps, summed over all `i!` choice
histories, is `[i, ℓ] 2^ℓ`:
`∑_a divisionCount (lineage i a) ℓ = Nat.stirlingFirst i ℓ * 2 ^ ℓ`.

Source: C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241,
Eqs. (4)–(5) (preprint arXiv:2309.06355v3, Eqs. (5)–(7)); W. C. Lynch, Comput. J. 7(4) (1965),
299–302. -/
theorem sum_divisionCount_lineage (i ℓ : ℕ) :
    ∑ a : ChoiceHistory i, divisionCount (lineage i a) ℓ = Nat.stirlingFirst i ℓ * 2 ^ ℓ := by
  induction i generalizing ℓ with
  | zero =>
    rcases ℓ with _ | ℓ
    · simp [lineage, divisionCount]
    · simp [lineage, divisionCount, Nat.stirlingFirst]
  | succ i ih =>
    rw [sum_history_succ]
    simp only [lineage_snoc, sum_divisionCount_divide, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ih]
    rcases ℓ with _ | ℓ
    · rcases i with _ | i
      · simp [Nat.stirlingFirst]
      · simp [Nat.stirlingFirst]
    · have h : ∀ a : ChoiceHistory i,
          (univ.filter fun k => (lineage i a k).length + 1 = ℓ + 1).card =
            divisionCount (lineage i a) ℓ := by
        intro a
        simp [divisionCount]
      simp only [h, ih, Nat.stirlingFirst_succ_succ]
      ring

private theorem eval_two_ascPochhammer (i : ℕ) :
    (ascPochhammer ℕ i).eval 2 = (i + 1).factorial := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (i + 1), Nat.cast_id]
    ring

private theorem sum_stirlingFirst_mul_two_pow (i : ℕ) :
    ∑ ℓ ∈ range (i + 1), Nat.stirlingFirst i ℓ * 2 ^ ℓ = (i + 1).factorial := by
  have h := Nat.sum_stirlingFirst_mul_pow (S := ℕ) i 2
  simp only [Nat.cast_id] at h
  rw [h, eval_two_ascPochhammer]

/-! ### Probabilities under the model -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : ℝ≥0}
  {C : (j : ℕ) → Ω → Fin (j + 1)} {U : ℕ × Fin 2 → Ω → ℕ}

/-- **The model measure is a probability measure.** If `IsYuleModel P μ C U` holds (measurable,
uniform and mutually independent choices `C j`, measurable and mutually independent mutation counts
`U s` with law `Poisson(μ)`, and the family of choices independent of the family of mutation
counts), then `P` is a probability measure.

Source: C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Results,
subsection “Dynamical matrices to unite the SFS, DD and MBD in a birth–death process”
(preprint arXiv:2309.06355v3, Model). -/
theorem IsYuleModel.isProbabilityMeasure (h : IsYuleModel P μ C U) : IsProbabilityMeasure P :=
  (h.hasLaw_mutations (0, 0)).isProbabilityMeasure

/-- **Uniform choice histories.** If `IsYuleModel P μ C U` holds (measurable, uniform and mutually
independent choices `C j`, measurable and mutually independent mutation counts `U s` with law
`Poisson(μ)`, and the family of choices independent of the family of mutation counts), then for
every number of steps `i` every choice history `a : ChoiceHistory i` of the first `i` steps has
probability `1 / i!`: `P.real {ω | (fun j => C j ω) = a} = 1 / i!`.

Source: C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Results,
subsection “Dynamical matrices to unite the SFS, DD and MBD in a birth–death process”
(preprint arXiv:2309.06355v3, Model). -/
theorem IsYuleModel.measureReal_history (h : IsYuleModel P μ C U) (i : ℕ)
    (a : ChoiceHistory i) :
    P.real {ω | (fun j : Fin i => C j ω) = a} = 1 / i.factorial := by
  classical
  let S : (j : ℕ) → Set (Fin (j + 1)) := fun j => if hj : j < i then {a ⟨j, hj⟩} else Set.univ
  have hset : {ω | (fun j : Fin i => C j ω) = a} = ⋂ j ∈ Finset.range i, C j ⁻¹' S j := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Finset.mem_range,
      funext_iff]
    constructor
    · intro hω j hj
      simp only [S, hj, dite_true, Set.mem_singleton_iff]
      exact hω ⟨j, hj⟩
    · intro hω j
      have hj := hω j j.isLt
      simpa [S, j.isLt] using hj
  have hmeas : ∀ j ∈ Finset.range i, MeasurableSet (S j) := fun j _ => MeasurableSet.of_discrete
  rw [hset, measureReal_def, h.iIndepFun_choice.measure_inter_preimage_eq_mul _ hmeas,
    ENNReal.toReal_prod]
  have hj : ∀ j ∈ Finset.range i, (P (C j ⁻¹' S j)).toReal = 1 / ((j : ℝ) + 1) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    simp only [S, hj', dite_true]
    rw [← measureReal_def]
    exact h.choice_uniform j _
  rw [Finset.prod_congr rfl hj, Finset.prod_div_distrib, Finset.prod_const_one,
    ← Finset.prod_range_add_one_eq_factorial]
  push_cast
  rfl

private theorem IsYuleModel.measurable_history (h : IsYuleModel P μ C U) (i : ℕ) :
    Measurable (fun ω => (fun j : Fin i => C j ω) : Ω → ChoiceHistory i) :=
  measurable_pi_iff.2 fun j => h.measurable_choice j

private theorem IsYuleModel.integral_history (h : IsYuleModel P μ C U) (i : ℕ)
    (F : ChoiceHistory i → ℝ) :
    ∫ ω, F (fun j => C j ω) ∂P = ∑ a, F a / i.factorial := by
  have := h.isProbabilityMeasure
  have hm := h.measurable_history i
  have hpt : ∀ ω, F (fun j => C j ω) =
      ∑ a, ({ω | (fun j : Fin i => C j ω) = a}.indicator (fun _ => F a) ω) := by
    intro ω
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_ite_eq]
    simp
  simp_rw [hpt]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_indicator (s := {ω | (fun j : Fin i => C j ω) = a})
      (hm (measurableSet_singleton a)), setIntegral_const,
      h.measureReal_history, smul_eq_mul]
    ring
  · intro a _
    exact (integrable_const _).indicator (hm (measurableSet_singleton a))

private theorem measurable_burden (l : List (ℕ × Fin 2)) :
    Measurable (fun u : ℕ × Fin 2 → ℕ => burden u l) := by
  induction l with
  | nil => simp [burden]
  | cons s l ih =>
    simp only [burden, List.map_cons, List.sum_cons] at ih ⊢
    exact (measurable_pi_apply s).add ih

/-- **The burden along a lineage is Poisson.** If `IsYuleModel P μ C U` holds (measurable, uniform
and mutually independent choices `C j`, measurable and mutually independent mutation counts `U s`
with law `Poisson(μ)`, and the family of choices independent of the family of mutation counts) and
the list `l` of division labels has no repeated entry, then the burden along `l` has the Poisson law
with mean `ℓμ`, where `ℓ` is the length of `l`: for every `k`,
`P.real {ω | burden (fun s => U s ω) l = k} = e^{-ℓμ} (ℓμ)^k / k!`.

Source: C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241,
Mutational burden distribution section (preprint arXiv:2309.06355v3, Results, Mutational burden
distribution). -/
theorem IsYuleModel.measureReal_burden (h : IsYuleModel P μ C U) {l : List (ℕ × Fin 2)}
    (hl : l.Nodup) (k : ℕ) :
    P.real {ω | burden (fun s => U s ω) l = k} =
      Real.exp (-(l.length * μ)) * (l.length * μ) ^ k / k.factorial := by
  have := h.isProbabilityMeasure
  have hlaw := iIndepFun.hasLaw_sum_poissonMeasure (r := fun _ => μ) h.iIndepFun_mutations
    h.hasLaw_mutations l.toFinset
  have hfun : (∑ s ∈ l.toFinset, U s) = fun ω => burden (fun s => U s ω) l := by
    funext ω
    simp only [Finset.sum_apply, burden]
    exact List.sum_toFinset _ hl
  rw [hfun] at hlaw
  rw [hlaw.measureReal_eq (p := fun n => n = k) (measurableSet_singleton k)]
  rw [Set.ofPred_eq_eq_singleton, poissonMeasure_real_singleton, Finset.sum_const,
    List.toFinset_card_of_nodup hl, nsmul_eq_mul]
  push_cast
  rfl

private theorem IsYuleModel.integral_history_mul_burden (h : IsYuleModel P μ C U) (i : ℕ)
    (a : ChoiceHistory i) {l : List (ℕ × Fin 2)} (hl : l.Nodup) (k : ℕ) :
    ∫ ω, (if (fun j : Fin i => C j ω) = a then (1 : ℝ) else 0) *
        (if burden (fun s => U s ω) l = k then (1 : ℝ) else 0) ∂P =
      1 / i.factorial * (Real.exp (-(l.length * μ)) * (l.length * μ) ^ k / k.factorial) := by
  have := h.isProbabilityMeasure
  let φ : ((j : ℕ) → Fin (j + 1)) → ℝ := fun c => if (fun j : Fin i => c j) = a then 1 else 0
  let ψ : (ℕ × Fin 2 → ℕ) → ℝ := fun u => if burden u l = k then 1 else 0
  have hres : Measurable (fun c : (j : ℕ) → Fin (j + 1) => (fun j : Fin i => c j)) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply _
  have hφ : Measurable φ :=
    (measurable_of_countable (fun b : ChoiceHistory i => if b = a then (1 : ℝ) else 0)).comp hres
  have hψ : Measurable ψ :=
    (measurable_of_countable (fun n : ℕ => if n = k then (1 : ℝ) else 0)).comp
      (measurable_burden l)
  have hC : Measurable (fun ω j => C j ω) := measurable_pi_iff.2 h.measurable_choice
  have hU : Measurable (fun ω s => U s ω) := measurable_pi_iff.2 h.measurable_mutations
  have hind := h.indepFun_choice_mutations.comp hφ hψ
  have hmul := hind.integral_fun_mul_eq_mul_integral (hφ.comp hC).aestronglyMeasurable
    (hψ.comp hU).aestronglyMeasurable
  simp only [Function.comp_apply] at hmul
  change ∫ ω, φ (fun j => C j ω) * ψ (fun s => U s ω) ∂P = _
  rw [hmul]
  have h1 : ∫ ω, φ (fun j => C j ω) ∂P = 1 / i.factorial := by
    have := h.integral_history i (fun b => if b = a then (1 : ℝ) else 0)
    simp only [ite_div, zero_div, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
    exact this
  have h2 : ∫ ω, ψ (fun s => U s ω) ∂P = P.real {ω | burden (fun s => U s ω) l = k} := by
    have hs : MeasurableSet {ω | burden (fun s => U s ω) l = k} :=
      (measurable_burden l).comp hU (measurableSet_singleton k)
    rw [← integral_indicator_one hs]
    congr 1
    funext ω
    simp only [ψ, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [h1, h2, h.measureReal_burden hl]

/-! ### The expected division and mutational burden distributions -/

/-- **Expected division distribution of the discrete-time Yule process.** If `IsYuleModel P μ C U`
holds (measurable, uniform and mutually independent choices `C j`, measurable and mutually
independent mutation counts `U s` with law `Poisson(μ)`, and the family of choices independent of
the family of mutation counts), then for every number of steps `i` and every `ℓ` the expected number
of cells with `ℓ` divisions after `i` steps is `[i, ℓ] 2^ℓ / i!`:
`E[divisionCount (lineage i (C · ω)) ℓ] = Nat.stirlingFirst i ℓ * 2 ^ ℓ / i!`.

Source: C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Eq. (5)
(preprint arXiv:2309.06355v3, Eq. (6)); W. C. Lynch, Comput. J. 7(4) (1965), 299–302. -/
theorem IsYuleModel.expected_divisionCount (h : IsYuleModel P μ C U) (i ℓ : ℕ) :
    ∫ ω, (divisionCount (lineage i fun j => C j ω) ℓ : ℝ) ∂P =
      Nat.stirlingFirst i ℓ * 2 ^ ℓ / i.factorial := by
  rw [h.integral_history i (fun a => (divisionCount (lineage i a) ℓ : ℝ)), ← Finset.sum_div]
  congr 1
  exact_mod_cast sum_divisionCount_lineage i ℓ

/-- **Recurrence for the expected division distribution.** If `IsYuleModel P μ C U` holds
(measurable, uniform and mutually independent choices `C j`, measurable and mutually independent
mutation counts `U s` with law `Poisson(μ)`, and the family of choices independent of the family of
mutation counts), then for every number of steps `i`, writing `d_{ℓ,i}` for the expected number of
cells with `ℓ` divisions after `i` steps, `d_{0,i+1} = (1 - 1 / (i + 1)) d_{0,i}` and, for every
`ℓ`, `d_{ℓ+1,i+1} = (1 - 1 / (i + 1)) d_{ℓ+1,i} + 2 / (i + 1) · d_{ℓ,i}`.

Source: C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Eq. (4)
(preprint arXiv:2309.06355v3, Eq. (5)). -/
theorem IsYuleModel.expected_divisionCount_succ (h : IsYuleModel P μ C U) (i : ℕ) :
    ∫ ω, (divisionCount (lineage (i + 1) fun j => C j ω) 0 : ℝ) ∂P =
        (1 - 1 / ((i : ℝ) + 1)) * ∫ ω, (divisionCount (lineage i fun j => C j ω) 0 : ℝ) ∂P ∧
      ∀ ℓ, ∫ ω, (divisionCount (lineage (i + 1) fun j => C j ω) (ℓ + 1) : ℝ) ∂P =
        (1 - 1 / ((i : ℝ) + 1)) *
            ∫ ω, (divisionCount (lineage i fun j => C j ω) (ℓ + 1) : ℝ) ∂P +
          2 / ((i : ℝ) + 1) * ∫ ω, (divisionCount (lineage i fun j => C j ω) ℓ : ℝ) ∂P := by
  have hi : (i : ℝ) + 1 ≠ 0 := by positivity
  have hf : (i.factorial : ℝ) ≠ 0 := by positivity
  refine ⟨?_, fun ℓ => ?_⟩
  · rw [h.expected_divisionCount, h.expected_divisionCount]
    rcases i with _ | i
    · simp [Nat.stirlingFirst]
    · simp [Nat.stirlingFirst]
  · rw [h.expected_divisionCount, h.expected_divisionCount, h.expected_divisionCount,
      Nat.stirlingFirst_succ_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

/-- **Total of the expected division distribution.** If `IsYuleModel P μ C U` holds (measurable,
uniform and mutually independent choices `C j`, measurable and mutually independent mutation counts
`U s` with law `Poisson(μ)`, and the family of choices independent of the family of mutation
counts), then for every number of steps `i` the expected division distribution sums to the
population size: `∑_{ℓ = 0}^{i} E[divisionCount (lineage i (C · ω)) ℓ] = i + 1`.

Source: C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241,
Eqs. (4)–(5) and the population size `N_i = i + 1` (preprint arXiv:2309.06355v3, Results and
Eq. (6)). -/
theorem IsYuleModel.sum_expected_divisionCount (h : IsYuleModel P μ C U) (i : ℕ) :
    ∑ ℓ ∈ range (i + 1), ∫ ω, (divisionCount (lineage i fun j => C j ω) ℓ : ℝ) ∂P = i + 1 := by
  simp only [h.expected_divisionCount, ← Finset.sum_div]
  have hs : (∑ ℓ ∈ range (i + 1), (Nat.stirlingFirst i ℓ : ℝ) * 2 ^ ℓ) =
      ((i + 1).factorial : ℝ) := by
    exact_mod_cast sum_stirlingFirst_mul_two_pow i
  rw [hs, Nat.factorial_succ]
  push_cast
  field_simp

/-- **Expected mutational burden distribution of the discrete-time Yule process.** If
`IsYuleModel P μ C U` holds (measurable, uniform and mutually independent choices `C j`, measurable
and mutually independent mutation counts `U s` with law `Poisson(μ)`, and the family of choices
independent of the family of mutation counts), then for every number of steps `i` and every `k` the
expected number `E[B_{k,i}]` of cells carrying `k` mutations after `i` steps, where
`B_{k,i} = burdenCount (U · ω) (lineage i (C · ω)) k`, is
`∑_{ℓ = 0}^{i} [i, ℓ] 2^ℓ / i! · e^{-ℓμ} (ℓμ)^k / k!`: the expected division distribution with each
class `ℓ` replaced by the `Poisson(ℓμ)` mass function.

Source: C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241,
Eqs. (8)–(9) (preprint arXiv:2309.06355v3, Eqs. (9)–(10)). -/
theorem IsYuleModel.expected_burdenCount (h : IsYuleModel P μ C U) (i k : ℕ) :
    ∫ ω, (burdenCount (fun s => U s ω) (lineage i fun j => C j ω) k : ℝ) ∂P =
      ∑ ℓ ∈ range (i + 1), Nat.stirlingFirst i ℓ * 2 ^ ℓ / i.factorial *
        (Real.exp (-(ℓ * μ)) * (ℓ * μ) ^ k / k.factorial) := by
  have := h.isProbabilityMeasure
  set g : ℕ → ℝ := fun ℓ => Real.exp (-(ℓ * μ)) * (ℓ * μ) ^ k / k.factorial with hg
  have hpt : ∀ ω, (burdenCount (fun s => U s ω) (lineage i fun j => C j ω) k : ℝ) =
      ∑ m : Fin (i + 1), ∑ a : ChoiceHistory i,
        (if (fun j : Fin i => C j ω) = a then (1 : ℝ) else 0) *
          (if burden (fun s => U s ω) (lineage i a m) = k then (1 : ℝ) else 0) := by
    intro ω
    simp only [burdenCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [hpt]
  have hint : ∀ (m : Fin (i + 1)) (a : ChoiceHistory i), Integrable (fun ω =>
      (if (fun j : Fin i => C j ω) = a then (1 : ℝ) else 0) *
        (if burden (fun s => U s ω) (lineage i a m) = k then (1 : ℝ) else 0)) P := by
    intro m a
    have hU : Measurable (fun ω s => U s ω) := measurable_pi_iff.2 h.measurable_mutations
    have hm1 : Measurable (fun ω => if (fun j : Fin i => C j ω) = a then (1 : ℝ) else 0) :=
      (measurable_of_countable (fun b : ChoiceHistory i => if b = a then (1 : ℝ) else 0)).comp
        (h.measurable_history i)
    have hm2 : Measurable
        (fun ω => if burden (fun s => U s ω) (lineage i a m) = k then (1 : ℝ) else 0) :=
      (measurable_of_countable (fun n : ℕ => if n = k then (1 : ℝ) else 0)).comp
        ((measurable_burden _).comp hU)
    refine (integrable_const (1 : ℝ)).mono' (hm1.mul hm2).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    split_ifs <;> norm_num
  rw [integral_finsetSum _ fun m _ => integrable_finsetSum _ fun a _ => hint m a]
  simp_rw [integral_finsetSum _ fun a _ => hint _ a]
  simp_rw [fun m a => h.integral_history_mul_burden i a (nodup_lineage i a m) k]
  rw [Finset.sum_comm]
  have hfib : ∀ a : ChoiceHistory i, ∑ m : Fin (i + 1), 1 / (i.factorial : ℝ) *
      g (lineage i a m).length =
        ∑ ℓ ∈ range (i + 1), 1 / (i.factorial : ℝ) * (divisionCount (lineage i a) ℓ * g ℓ) := by
    intro a
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := range (i + 1))
      (g := fun m => (lineage i a m).length)
      (fun m _ => Finset.mem_range.2 (Nat.lt_succ_of_le (length_lineage_le i a m)))]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => 1 / (i.factorial : ℝ) * g ℓ)
      (fun m hm => by rw [(Finset.mem_filter.1 hm).2]), Finset.sum_const, nsmul_eq_mul,
      divisionCount]
    ring
  simp only [hg] at hfib
  simp_rw [hfib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hs : (∑ a : ChoiceHistory i, (divisionCount (lineage i a) ℓ : ℝ)) =
      Nat.stirlingFirst i ℓ * 2 ^ ℓ := by
    exact_mod_cast sum_divisionCount_lineage i ℓ
  rw [← Finset.mul_sum, ← Finset.sum_mul, hs]
  ring

/-- **Expected division and mutational burden distributions of the discrete-time Yule
process.** Let `P` be a measure on `Ω`, `μ : ℝ≥0` the mutational mean, `C j : Ω → Fin (j + 1)`
the index of the cell that divides at step `j`, and `U (j, b) : Ω → ℕ` the number of new mutations
of daughter `b` of that division. Assume that every `C j` and every `U s` is measurable, that
`P.real (C j ⁻¹' {a}) = 1 / (j + 1)` for every `j` and `a`, that the `C j` are mutually
independent, that every `U s` has law `Poisson(μ)`, that the `U s` are mutually independent, and
that the family `(C j)_j` is independent of the family `(U s)_s` (`IsYuleModel P μ C U`). Then for
every number of steps `i`, with `[i, ℓ] = Nat.stirlingFirst i ℓ`:

* for every `ℓ`, the expected number of cells with `ℓ` divisions is `[i, ℓ] 2^ℓ / i!`;
* for every `k`, the expected number of cells carrying `k` mutations is
  `∑_{ℓ = 0}^{i} [i, ℓ] 2^ℓ / i! · e^{-ℓμ} (ℓμ)^k / k!`.

Source: C. Morison, D. Stark and W. Huang, PLOS Comput. Biol. 21(7) (2025), e1013241, Eqs. (5)
and (9) (preprint arXiv:2309.06355v3, Results, Eqs. (6) and (10)). -/
theorem division_and_burden_distributions {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : ℝ≥0} {C : (j : ℕ) → Ω → Fin (j + 1)} {U : ℕ × Fin 2 → Ω → ℕ}
    (h : IsYuleModel P μ C U) (i : ℕ) :
    (∀ ℓ, ∫ ω, (divisionCount (lineage i fun j => C j ω) ℓ : ℝ) ∂P =
        Nat.stirlingFirst i ℓ * 2 ^ ℓ / i.factorial) ∧
      ∀ k, ∫ ω, (burdenCount (fun s => U s ω) (lineage i fun j => C j ω) k : ℝ) ∂P =
        ∑ ℓ ∈ range (i + 1), Nat.stirlingFirst i ℓ * 2 ^ ℓ / i.factorial *
          (Real.exp (-(ℓ * μ)) * (ℓ * μ) ^ k / k.factorial) :=
  ⟨h.expected_divisionCount i, h.expected_burdenCount i⟩

/-! ### The first-order birth–death formula: algebra -/

private theorem firstOrderDivision_eq {β δ : ℝ} (hβδ : δ < β) (hsum : β + δ = 1) (i ℓ : ℕ) :
    firstOrderDivision β δ i ℓ = Nat.stirlingFirst i ℓ * (2 * β / (β - δ)) ^ ℓ /
      (ascPochhammer ℝ i).eval (2 * β / (β - δ)) * ((β - δ) * i + 1) := by
  have hβ : 0 < β := by linarith
  have hd : β - δ ≠ 0 := by linarith
  have hw : ∀ m : ℕ, (2 : ℝ) ^ m * ((1 - δ / β) ^ m)⁻¹ = (2 * β / (β - δ)) ^ m := by
    intro m
    rw [← inv_pow, ← mul_pow]
    congr 1
    field_simp
  unfold firstOrderDivision
  simp only [mul_assoc (Nat.stirlingFirst _ _ : ℝ), hw]
  rw [Nat.sum_stirlingFirst_mul_pow]

/-- **Initial value of the first-order birth–death formula.** For all `β`, `δ` and `ℓ`,
`firstOrderDivision β δ 0 ℓ` is `1` for `ℓ = 0` and `0` otherwise.

Source: C. Morison, D. Stark and W. Huang, preprint arXiv:2309.06355v3, Eq. (S20) of
Proposition S5, and the initial population `N_0 = 1` (Model). -/
theorem firstOrderDivision_zero (β δ : ℝ) (ℓ : ℕ) :
    firstOrderDivision β δ 0 ℓ = if ℓ = 0 then 1 else 0 := by
  rcases ℓ with _ | ℓ
  · simp [firstOrderDivision]
  · simp [firstOrderDivision, Nat.stirlingFirst]

/-- **The first-order birth–death formula solves the first-order recurrence.** If `δ < β` and
`β + δ = 1`, then for every number of steps `i`, with `n_i = (β - δ) i + 1` and
`F i ℓ = firstOrderDivision β δ i ℓ`, one has `F (i + 1) 0 = (1 - 1 / n_i) F i 0` and, for every
`ℓ`, `F (i + 1) (ℓ + 1) = (1 - 1 / n_i) F i (ℓ + 1) + 2β / n_i · F i ℓ`. This is the
recurrence in the proof of Proposition S5 with the expected population `E[N_i]` replaced by
`n_i`.

Source: C. Morison, D. Stark and W. Huang, preprint arXiv:2309.06355v3, proof of Proposition S5,
Eqs. (S20)–(S22) and Lemma S2 (Proposition E of S1 Appendix of PLOS Comput. Biol. 21(7) (2025),
e1013241). -/
theorem firstOrderDivision_succ {β δ : ℝ} (hβδ : δ < β) (hsum : β + δ = 1) (i : ℕ) :
    firstOrderDivision β δ (i + 1) 0 =
        (1 - 1 / ((β - δ) * i + 1)) * firstOrderDivision β δ i 0 ∧
      ∀ ℓ, firstOrderDivision β δ (i + 1) (ℓ + 1) =
        (1 - 1 / ((β - δ) * i + 1)) * firstOrderDivision β δ i (ℓ + 1) +
          2 * β / ((β - δ) * i + 1) * firstOrderDivision β δ i ℓ := by
  refine ⟨?_, fun ℓ => ?_⟩
  · rcases i with _ | i
    · simp [firstOrderDivision]
    · simp [firstOrderDivision, Nat.stirlingFirst]
  · rw [firstOrderDivision_eq hβδ hsum, firstOrderDivision_eq hβδ hsum,
      firstOrderDivision_eq hβδ hsum, ascPochhammer_succ_eval, Nat.stirlingFirst_succ_succ]
    have hd0 : 0 < β - δ := by linarith
    have hy0 : 0 < 2 * β / (β - δ) := div_pos (by linarith) hd0
    have hyd : 2 * β / (β - δ) * (β - δ) = 2 * β := div_mul_cancel₀ _ hd0.ne'
    have hZ : 0 < (ascPochhammer ℝ i).eval (2 * β / (β - δ)) := ascPochhammer_pos i _ hy0
    have h2β : 2 * β = (β - δ) + 1 := by linarith
    generalize (ascPochhammer ℝ i).eval (2 * β / (β - δ)) = Z at hZ ⊢
    generalize 2 * β / (β - δ) = y at hy0 hyd ⊢
    rw [h2β] at hyd ⊢
    generalize β - δ = d at hd0 hyd ⊢
    have hn : 0 < d * (i : ℝ) + 1 := by positivity
    have hyi : 0 < y + (i : ℝ) := by positivity
    have hkey : d * ((i : ℝ) + 1) + 1 = d * (y + i) := by linear_combination -1 * hyd
    rw [← hyd]
    push_cast
    rw [hkey]
    field_simp
    ring

/-- **The first-order birth–death formula partitions the population.** If `δ < β` and
`β + δ = 1`, then for every number of steps `i`,
`∑_{ℓ = 0}^{i} firstOrderDivision β δ i ℓ = (β - δ) i + 1`.

Source: C. Morison, D. Stark and W. Huang, preprint arXiv:2309.06355v3, Eq. (S20) of
Proposition S5 and the remark after Eq. (8) (PLOS Comput. Biol. 21(7) (2025), e1013241, the
remark after Eq. (7)). -/
theorem sum_firstOrderDivision {β δ : ℝ} (hβδ : δ < β) (hsum : β + δ = 1) (i : ℕ) :
    ∑ ℓ ∈ range (i + 1), firstOrderDivision β δ i ℓ = (β - δ) * i + 1 := by
  simp only [firstOrderDivision_eq hβδ hsum]
  have hd0 : 0 < β - δ := by linarith
  have hy0 : 0 < 2 * β / (β - δ) := div_pos (by linarith) hd0
  have hZ : 0 < (ascPochhammer ℝ i).eval (2 * β / (β - δ)) := ascPochhammer_pos i _ hy0
  rw [← Finset.sum_mul, ← Finset.sum_div, Nat.sum_stirlingFirst_mul_pow]
  field_simp

/-- **The first-order formula without death is the pure-birth formula.** For every number of
steps `i` and every `ℓ`, `firstOrderDivision 1 0 i ℓ = [i, ℓ] 2^ℓ / i!`.

Source: C. Morison, D. Stark and W. Huang, preprint arXiv:2309.06355v3, Eqs. (6) and (S20)
(PLOS Comput. Biol. 21(7) (2025), e1013241, Eqs. (5) and (7)). -/
theorem firstOrderDivision_one_zero (i ℓ : ℕ) :
    firstOrderDivision 1 0 i ℓ = Nat.stirlingFirst i ℓ * 2 ^ ℓ / i.factorial := by
  have hs : (∑ ℓ' ∈ range (i + 1), (Nat.stirlingFirst i ℓ' : ℝ) * 2 ^ ℓ') =
      ((i + 1).factorial : ℝ) := by
    exact_mod_cast sum_stirlingFirst_mul_two_pow i
  simp only [firstOrderDivision, zero_div, sub_zero, one_pow, inv_one, mul_one]
  rw [hs, Nat.factorial_succ]
  push_cast
  field_simp

end Domains.Biology.CancerGenomics.YuleMutationalBurden
