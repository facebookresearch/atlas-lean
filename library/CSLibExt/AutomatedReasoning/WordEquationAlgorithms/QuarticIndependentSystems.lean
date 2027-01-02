/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.AutomatedReasoning.WordEquationAlgorithms.NonperiodicIndependentSize
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import CSLibExt.AutomatedReasoning.CommutingWords
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Independent systems of quartic size

Over `4m` unknowns `xᵣ, yᵣ, zᵣ, tᵣ` with `1 ≤ r ≤ m`, the constant-free equations
`xᵢxⱼxₖ yᵢyⱼyₖ zᵢzⱼzₖ tₗ = tₗ xᵢxⱼxₖ yᵢyⱼyₖ zᵢzⱼzₖ` with `i < j < k` form an independent system
with a nonperiodic solution, `independent_quarticSystem`. So such systems can have size of order
`n⁴` for `n` unknowns.

The unknowns are the elements of `Fin (4 * m)`, split into four blocks of `m` by
`finProdFinEquiv`; indices start at `0`.

## References

* [J. Karhumäki and A. Saarela, *On maximal chains of systems of word equations*
  (§6, Theorem 6.1)][karhumakiSaarela2015chains].
-/

@[expose] public section

namespace Cslib.AutomatedReasoning.ConstantFreeWordEquations

open StringConstraints Filter Topology

variable {A : Type*} {m : ℕ}

/-- **Unknowns of the quartic system.** The unknown with index `r` in the block `c` of `4m`
unknowns, where the blocks `0, 1, 2, 3` are `x, y, z, t`. -/
def quarticUnknown (c : Fin 4) (r : Fin m) : Fin (4 * m) := finProdFinEquiv (c, r)

/-- **Word of the quartic system.** The word `xᵢxⱼxₖ yᵢyⱼyₖ zᵢzⱼzₖ` in the unknowns
`quarticUnknown`. -/
def quarticWord (i j k : Fin m) : List (Fin (4 * m)) :=
  [quarticUnknown 0 i, quarticUnknown 0 j, quarticUnknown 0 k,
    quarticUnknown 1 i, quarticUnknown 1 j, quarticUnknown 1 k,
    quarticUnknown 2 i, quarticUnknown 2 j, quarticUnknown 2 k]

/-- **Equation of the quartic system.** The constant-free equation
`xᵢxⱼxₖ yᵢyⱼyₖ zᵢzⱼzₖ tₗ = tₗ xᵢxⱼxₖ yᵢyⱼyₖ zᵢzⱼzₖ` over the `4m` unknowns `quarticUnknown`, for any
indices `i, j, k, l`. -/
def quarticEquation (i j k l : Fin m) : Equation (Fin (4 * m)) :=
  .ofWords (quarticWord i j k ++ [quarticUnknown 3 l]) ([quarticUnknown 3 l] ++ quarticWord i j k)

/-- **Quartic system.** The set of the equations
`xᵢxⱼxₖ yᵢyⱼyₖ zᵢzⱼzₖ tₗ = tₗ xᵢxⱼxₖ yᵢyⱼyₖ zᵢzⱼzₖ` over `4m` unknowns for all indices `i, j, k, l`
with `i < j < k`. -/
def quarticSystem (m : ℕ) : System (Fin (4 * m)) :=
  {e | ∃ i j k l : Fin m, i < j ∧ j < k ∧ quarticEquation i j k l = e}

private theorem quarticUnknown_inj {c c' : Fin 4} {r r' : Fin m} :
    quarticUnknown c r = quarticUnknown c' r' ↔ c = c' ∧ r = r' := by
  simp [quarticUnknown]

-- Different indices give different equations.
private theorem quarticEquation_inj {i j k l i' j' k' l' : Fin m} :
    quarticEquation i j k l = quarticEquation i' j' k' l' ↔ i = i' ∧ j = j' ∧ k = k' ∧ l = l' := by
  constructor
  · intro h
    have h₁ := congrArg WordEq.lhs h
    simp only [quarticEquation, Equation.ofWords, quarticWord, List.map_cons,
      List.map_nil, List.cons_append, List.nil_append, List.cons.injEq, Sum.inr.injEq,
      quarticUnknown_inj, true_and, and_true] at h₁
    exact ⟨h₁.1, h₁.2.1, h₁.2.2.1, h₁.2.2.2.2.2.2.2.2.2⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

-- The substitution that maps the unknown `r` of the block `c` to `f c r`.
private def assign (f : Fin 4 → Fin m → List A) (x : Fin (4 * m)) : List A :=
  f (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2

private theorem assign_quarticUnknown (f : Fin 4 → Fin m → List A) (c : Fin 4) (r : Fin m) :
    assign f (quarticUnknown c r) = f c r := by
  simp [assign, quarticUnknown]

private theorem satisfiedBy_assign (f : Fin 4 → Fin m → List A) (i j k l : Fin m) :
    (quarticEquation i j k l).SatisfiedBy (assign f) ↔
      (f 0 i ++ f 0 j ++ f 0 k ++ f 1 i ++ f 1 j ++ f 1 k ++ f 2 i ++ f 2 j ++ f 2 k) ++ f 3 l =
        f 3 l ++
          (f 0 i ++ f 0 j ++ f 0 k ++ f 1 i ++ f 1 j ++ f 1 k ++ f 2 i ++ f 2 j ++ f 2 k) := by
  simp [quarticEquation, quarticWord, assign_quarticUnknown, List.append_assoc]

-- Map `x₁` to `a`, `y₁` to `b` and all other unknowns to the empty word.
private theorem quarticSystem_hasNonperiodicSolution [Nontrivial A] (hm : 1 ≤ m) :
    HasNonperiodicSolution A (quarticSystem m) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  let f : Fin 4 → Fin m → List A := fun c r =>
    if r = ⟨0, hm⟩ then ![[a], [b], [], []] c else []
  refine ⟨assign f, ?_, ?_⟩
  · rintro _ ⟨i, j, k, l, -, -, rfl⟩
    have hl : f 3 l = [] := by simp [f]
    rw [satisfiedBy_assign, hl, List.append_nil, List.nil_append]
  · rintro ⟨t, ht⟩
    obtain ⟨p, hp⟩ := ht (quarticUnknown 0 ⟨0, hm⟩)
    obtain ⟨q, hq⟩ := ht (quarticUnknown 1 ⟨0, hm⟩)
    rw [assign_quarticUnknown] at hp hq
    have h := append_comm_iff_exists_flatten_replicate.mpr ⟨t, p, q, hp, hq⟩
    simp [f, hab] at h

-- For the equation with indices `i, j, k, l`, map `xᵣ`, `yᵣ`, `zᵣ` with `r ∈ {i, j, k}` to `ab`,
-- `a`, `ba`, map `tₗ` to `ababa`, and all other unknowns to the empty word. Another equation with
-- this `l` has at most two of its other indices in `{i, j, k}`, and then `xxx yyy zzz` becomes a
-- power of `ababa`. For the equation itself it becomes `ababab aaa bababa`.
private theorem quarticSystem_independent [Nontrivial A] : Independent A (quarticSystem m) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  rw [independent_iff_witness]
  rintro _ ⟨i, j, k, l, hij, hjk, rfl⟩
  let f : Fin 4 → Fin m → List A := fun c r =>
    if c = 3 then if r = l then [a, b, a, b, a] else []
    else if r = i ∨ r = j ∨ r = k then ![[a, b], [a], [b, a], []] c else []
  have f3 (r : Fin m) : f 3 r = if r = l then [a, b, a, b, a] else [] := by simp [f]
  have fc (c : Fin 3) (r : Fin m) : f c.castSucc r =
      if r = i ∨ r = j ∨ r = k then ![[a, b], [a], [b, a]] c else [] := by
    fin_cases c <;> simp [f]
  have f0 := fc 0
  have f1 := fc 1
  have f2 := fc 2
  simp only [Fin.castSucc_zero, Fin.castSucc_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    show Fin.castSucc (2 : Fin 3) = (2 : Fin 4) from rfl, Matrix.cons_val] at f0 f1 f2
  refine ⟨assign f, ?_, ?_⟩
  · rintro _ ⟨⟨i', j', k', l', hij', hjk', rfl⟩, hne⟩
    rw [Set.mem_singleton_iff, quarticEquation_inj] at hne
    rw [satisfiedBy_assign, f3]
    by_cases hl : l' = l
    · have h3 : ¬ ((i' = i ∨ i' = j ∨ i' = k) ∧ (j' = i ∨ j' = j ∨ j' = k) ∧
          (k' = i ∨ k' = j ∨ k' = k)) := by
        omega
      simp only [f0, f1, f2, hl]
      by_cases hi : i' = i ∨ i' = j ∨ i' = k <;> by_cases hj : j' = i ∨ j' = j ∨ j' = k <;>
        by_cases hk : k' = i ∨ k' = j ∨ k' = k <;>
        simp only [hi, hj, hk, and_self, not_true_eq_false, ite_true, ite_false] at h3 ⊢ <;> simp
    · simp [hl]
  · rw [satisfiedBy_assign]
    simp [f0, f1, f2, f3, hab.symm]

-- Increasing triples correspond to three-element subsets.
private theorem card_increasingTriples (m : ℕ) :
    (Finset.univ.filter fun p : Fin m × Fin m × Fin m => p.1 < p.2.1 ∧ p.2.1 < p.2.2).card =
      m.choose 3 := by
  rw [← Finset.card_fin m, ← Finset.card_powersetCard, Finset.card_fin]
  refine Finset.card_nbij (fun p => {p.1, p.2.1, p.2.2}) ?_ ?_ ?_
  · rintro ⟨i, j, k⟩ h
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_eq_three.mpr ⟨i, j, k, h.1.ne, (h.1.trans h.2).ne, h.2.ne, rfl⟩⟩
  · rintro ⟨i, j, k⟩ h ⟨i', j', k'⟩ h' he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h h'
    simp only [Finset.ext_iff, Finset.mem_insert, Finset.mem_singleton] at he
    have h1 := he i; have h2 := he j; have h3 := he k
    have h4 := he i'; have h5 := he j'; have h6 := he k'
    simp only [Prod.mk.injEq]
    omega
  · intro s hs
    have hc := (Finset.mem_powersetCard.mp hs).2
    let g := s.orderEmbOfFin hc
    refine ⟨(g 0, g 1, g 2), by simp [g], ?_⟩
    ext x
    have hx : x ∈ s ↔ ∃ i, g i = x := by
      rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin s hc, Set.mem_range]
    rw [hx, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp

private theorem encard_quarticSystem (m : ℕ) :
    (quarticSystem m).encard = (m.choose 3 * m : ℕ) := by
  let T := (Finset.univ.filter fun p : Fin m × Fin m × Fin m => p.1 < p.2.1 ∧ p.2.1 < p.2.2) ×ˢ
    (Finset.univ : Finset (Fin m))
  let e (p : (Fin m × Fin m × Fin m) × Fin m) := quarticEquation p.1.1 p.1.2.1 p.1.2.2 p.2
  have hS : quarticSystem m = e '' T := by
    ext x
    simp [quarticSystem, T, e, and_assoc]
  rw [hS, Function.Injective.encard_image, Set.encard_coe_eq_coe_finsetCard, Finset.card_product,
    card_increasingTriples, Finset.card_fin]
  rintro ⟨⟨i, j, k⟩, l⟩ ⟨⟨i', j', k'⟩, l'⟩ h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := quarticEquation_inj.mp h
  rfl

private theorem six_mul_choose_three_mul (m : ℕ) :
    6 * (m.choose 3 * m) = m ^ 2 * (m - 1) * (m - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose m 3
  simp only [Nat.descFactorial, Nat.factorial, Nat.sub_zero, Nat.mul_one] at h
  calc 6 * (m.choose 3 * m) = (3 * 2 * m.choose 3) * m := by ring
    _ = _ := by rw [← h]; ring

private theorem choose_three_mul (m : ℕ) : m.choose 3 * m = m ^ 2 * (m - 1) * (m - 2) / 6 :=
  (Nat.div_eq_of_eq_mul_right (by omega) (six_mul_choose_three_mul m).symm).symm

/-- **Independent systems can have quartic size.** Let `A` be an alphabet with at least two
letters. For `m ≥ 1` take `4m` unknowns `xᵣ, yᵣ, zᵣ, tᵣ` with `1 ≤ r ≤ m`, and let
`quarticSystem m` consist of the constant-free equations
`xᵢxⱼxₖ yᵢyⱼyₖ zᵢzⱼzₖ tₗ = tₗ xᵢxⱼxₖ yᵢyⱼyₖ zᵢzⱼzₖ` for all `i, j, k, l` with `i < j < k`. This
system is independent over `A`, it has a nonperiodic solution over `A`, and it has exactly
`(m choose 3) · m = m²(m - 1)(m - 2)/6` equations. Hence `IS'(4m) ≥ m²(m - 1)(m - 2)/6`, where
`IS'(n)` is the maximal size of an independent system over `n` unknowns with a nonperiodic
solution; it is defined here, and it may be a natural number, unbounded or infinite.

The bound is positive for `m ≥ 3`. For `n = 4m` its quotient by `n⁴` tends to `1/1536` as `m`
tends to infinity. In the statement, `m - 1` and `m - 2` are truncated at zero and the division
is exact.

Source: [J. Karhumäki and A. Saarela, *On maximal chains of systems of word equations*
(§6, Theorem 6.1)][karhumakiSaarela2015chains]. -/
theorem independent_quarticSystem (A : Type*) [Nontrivial A] :
    (∀ m : ℕ, 1 ≤ m → Independent A (quarticSystem m) ∧
      HasNonperiodicSolution A (quarticSystem m) ∧
      (quarticSystem m).encard = (m.choose 3 * m : ℕ) ∧
      m.choose 3 * m = m ^ 2 * (m - 1) * (m - 2) / 6 ∧
      ∃ s, nonperiodicIndependentSize A (4 * m) = some s ∧
        ((m ^ 2 * (m - 1) * (m - 2) / 6 : ℕ) : SizeLimit) ≤ s) ∧
    (∀ m : ℕ, 3 ≤ m → 0 < m ^ 2 * (m - 1) * (m - 2) / 6) ∧
    Tendsto (fun m : ℕ => ((m ^ 2 * (m - 1) * (m - 2) / 6 : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ) ^ 4) atTop
      (𝓝 (1 / 1536)) := by
  refine ⟨fun m hm => ?_, fun m hm => ?_, ?_⟩
  · have hi := quarticSystem_independent (A := A) (m := m)
    have hn := quarticSystem_hasNonperiodicSolution (A := A) hm
    refine ⟨hi, hn, encard_quarticSystem m, choose_three_mul m,
      independentSize A (Fin (4 * m)) true, ?_, ?_⟩
    · rw [nonperiodicIndependentSize_def, ite_eq_left ⟨by omega, inferInstance⟩]
    · rw [← choose_three_mul, independentSize, sizeLimit]
      split
      · exact le_top
      · exact WithTop.coe_le_coe.mpr (le_iSup_of_le
          ⟨m.choose 3 * m, quarticSystem m, ⟨hi, fun _ => hn⟩, encard_quarticSystem m⟩ le_rfl)
  · rw [← choose_three_mul]
    exact Nat.mul_pos (Nat.choose_pos hm) (by omega)
  · have h (m : ℕ) (hm : 2 ≤ m) :
        ((m ^ 2 * (m - 1) * (m - 2) / 6 : ℕ) : ℝ) / ((4 * m : ℕ) : ℝ) ^ 4 =
          1 / 1536 * (1 - 1 / m) * (1 - 2 / m) := by
      have h6 : 6 * (m ^ 2 * (m - 1) * (m - 2) / 6) = m ^ 2 * (m - 1) * (m - 2) := by
        rw [← choose_three_mul, six_mul_choose_three_mul]
      have h6' := congrArg (Nat.cast : ℕ → ℝ) h6
      push_cast [Nat.cast_sub hm, Nat.cast_sub (show 1 ≤ m by omega)] at h6' ⊢
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      field_simp
      linarith
    have h1 (c : ℝ) : Tendsto (fun m : ℕ => 1 - c / m) atTop (𝓝 1) := by
      simpa using (tendsto_const_div_atTop_nhds_zero_nat c).const_sub 1
    have h2 := ((h1 1).const_mul (1 / 1536)).mul (h1 2)
    rw [mul_one, mul_one] at h2
    exact h2.congr' (eventually_atTop.mpr ⟨2, fun m hm => (h m hm).symm⟩)

end Cslib.AutomatedReasoning.ConstantFreeWordEquations
