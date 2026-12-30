/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Monotone.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Effective cooperativity in an allosteric ensemble

The model records equilibrium probabilities and path-independent binding weights. For independent
sites identical within each conformation, effective cooperativity is a moment ratio. The ratio
increases strictly with binding order when the conformations have different affinities.
-/

namespace Domains.Biology.Biochemistry.AllostericEnsemble

/-- A molecule with `n` sites and `N` conformations in equilibrium. `prob` is the strictly
positive probability distribution conditional on no site being occupied. `K c i S h` is the
positive association constant in conformation `c` at a free site `i` with occupied set `S`;
`h` witnesses that `i` is free. `μ c S` is the product of the constants along any path adding
the sites of `S`, with initial weight one. Association constants are numerical values in a
common inverse concentration unit; the weight of `S` uses its `S.card`-th power. The distribution
excludes `N = 0`; for `n = 0` only the empty pattern occurs.

Source: [J. W. Biddle, R. Martinez-Corral, F. Wong and J. Gunawardena, *Allosteric conformational
ensembles have unlimited capacity for integrating information*, eLife 10 (2021), e65498
(Results, HOC definition and Eq. 18) (not read; unverified)][biddle2021allosteric]. -/
public structure BindingEnsemble (n N : ℕ) where
  prob : Fin N → ℝ
  prob_pos : ∀ c, 0 < prob c
  prob_sum : ∑ c, prob c = 1
  K : Fin N → (i : Fin n) → (S : Finset (Fin n)) → i ∉ S → ℝ
  K_pos : ∀ c i S h, 0 < K c i S h
  μ : Fin N → Finset (Fin n) → ℝ
  empty : ∀ c, μ c ∅ = 1
  step : ∀ c i S (h : i ∉ S), μ c (insert i S) = K c i S h * μ c S

namespace BindingEnsemble

variable {n N : ℕ}

/-- At a free site `i` with occupied set `S`, the effective association constant is the mean
of `K` reweighted by the path weights of `S` under the empty-state distribution. It has the
units of `K` and takes no ligand concentration argument.

Source: [J. W. Biddle et al., *Allosteric conformational ensembles have unlimited capacity for
integrating information* (Results, Eq. 18) (not read; unverified)][biddle2021allosteric]. -/
public noncomputable def effectiveAssociation (E : BindingEnsemble n N) (i : Fin n)
    (S : Finset (Fin n)) (h : i ∉ S) : ℝ :=
  (∑ c, E.prob c * (E.K c i S h * E.μ c S)) / (∑ c, E.prob c * E.μ c S)

/-- Effective higher-order cooperativity at free site `i` is the effective association constant
for `S` divided by the empty-state mean of the bare constant at `i`. This dimensionless ratio
has order `S.card` and takes no ligand concentration argument.

Source: [J. W. Biddle et al., *Allosteric conformational ensembles have unlimited capacity for
integrating information* (Results, Eq. 18) (not read; unverified)][biddle2021allosteric]. -/
public noncomputable def effectiveHOC (E : BindingEnsemble n N) (i : Fin n)
    (S : Finset (Fin n)) (h : i ∉ S) : ℝ :=
  E.effectiveAssociation i S h / (∑ c, E.prob c * E.K c i ∅ (Finset.notMem_empty i))

/-- For a free site `i` with occupied set `S`, let `A` be the empty-state mean of the
product of its association constant and the path weight, `B` the mean path weight, and `C`
the mean bare constant at `i`. The effective association constant is `A / B` and the effective
cooperativity is `A / (C * B)`. Both denominator factors are positive (derived here).

Source: [J. W. Biddle et al., *Allosteric conformational ensembles have unlimited capacity for
integrating information* (Results, Eq. 18) (not read; unverified)][biddle2021allosteric]. -/
public theorem effectiveParameters_eq (E : BindingEnsemble n N) (i : Fin n)
    (S : Finset (Fin n)) (h : i ∉ S) :
    let A := ∑ c, E.prob c * (E.K c i S h * E.μ c S)
    let B := ∑ c, E.prob c * E.μ c S
    let C := ∑ c, E.prob c * E.K c i ∅ (Finset.notMem_empty i)
    0 < B ∧ 0 < C ∧ E.effectiveAssociation i S h = A / B ∧ E.effectiveHOC i S h = A / (C * B) := by
  have hw (c T) : 0 < E.μ c T := by
    induction T using Finset.induction_on with
    | empty => simp [E.empty]
    | @insert j T hj ih =>
      rw [E.step c j T hj]
      exact mul_pos (E.K_pos c j T hj) ih
  have hne := Finset.nonempty_of_sum_ne_zero (E.prob_sum.trans_ne one_ne_zero)
  intro A B C
  refine ⟨Finset.sum_pos (fun c _ ↦ mul_pos (E.prob_pos c) (hw c S)) hne,
    Finset.sum_pos (fun c _ ↦ mul_pos (E.prob_pos c) (E.K_pos c _ _ _)) hne, rfl, ?_⟩
  change A / B / C = A / (C * B)
  rw [div_div, mul_comm B]

/-- With no sites occupied the effective association constant is the empty-state mean of the
bare constants, and effective cooperativity is one.

Source: [J. W. Biddle et al., *Allosteric conformational ensembles have unlimited capacity for
integrating information* (Results, Eq. 18) (not read; unverified)][biddle2021allosteric]. -/
public theorem effectiveParameters_empty (E : BindingEnsemble n N) (i : Fin n) :
    E.effectiveAssociation i ∅ (Finset.notMem_empty i) =
      (∑ c, E.prob c * E.K c i ∅ (Finset.notMem_empty i)) ∧
    E.effectiveHOC i ∅ (Finset.notMem_empty i) = 1 := by
  have hpos := (E.effectiveParameters_eq i ∅ (Finset.notMem_empty i)).2.1
  simp [effectiveHOC, effectiveAssociation, E.empty, E.prob_sum, hpos.ne']

/-- With one conformation the association constant and the ratio to its bare value at each
free site coincide with their effective counterparts.

Source: [J. W. Biddle et al., *Allosteric conformational ensembles have unlimited capacity for
integrating information* (Results, Eq. 18) (not read; unverified)][biddle2021allosteric]. -/
public theorem effectiveParameters_single (E : BindingEnsemble n 1) (i : Fin n)
    (S : Finset (Fin n)) (h : i ∉ S) :
    E.effectiveAssociation i S h = E.K 0 i S h ∧
    E.effectiveHOC i S h = E.K 0 i S h / E.K 0 i ∅ (Finset.notMem_empty i) := by
  have hp : E.prob 0 = 1 := by simpa using E.prob_sum
  have hw : 0 < E.μ 0 S := by simpa [hp] using (E.effectiveParameters_eq i S h).1
  simp [effectiveHOC, effectiveAssociation, hp, mul_div_cancel_right₀ _ hw.ne']

private theorem tiltedMoment_lt (E : BindingEnsemble n N) (K : Fin N → ℝ)
    (hK : ∀ c, 0 < K c) (hd : ∃ c d, K c ≠ K d) (s : ℕ) :
    let M := fun r : ℕ ↦ ∑ c, E.prob c * K c ^ r
    M (s + 1) * M (s + 1) < M (s + 2) * M s := by
  intro M
  have hw (c) := mul_pos (E.prob_pos c) (pow_pos (hK c) s)
  have hs : 0 < M s := Finset.sum_pos (fun c _ ↦ hw c)
    (Finset.nonempty_of_sum_ne_zero (E.prob_sum.trans_ne one_ne_zero))
  -- Some affinity differs from the mean under weights proportional to p(c) K(c)^s.
  have hex : ∃ c, M s * K c - M (s + 1) ≠ 0 := by
    by_contra! h
    obtain ⟨c, d, hcd⟩ := hd
    exact hcd (mul_left_cancel₀ hs.ne' ((sub_eq_zero.mp (h c)).trans (sub_eq_zero.mp (h d)).symm))
  rw [← sub_pos, ← mul_pos_iff_of_pos_left hs]
  calc
    0 < ∑ c, E.prob c * K c ^ s * (M s * K c - M (s + 1)) ^ 2 := by
      obtain ⟨c, hc⟩ := hex
      exact Finset.sum_pos' (fun d _ ↦ mul_nonneg (hw d).le (sq_nonneg _))
        ⟨c, Finset.mem_univ _, mul_pos (hw c) (sq_pos_of_ne_zero hc)⟩
    _ = M s ^ 2 * M (s + 2) - (2 * M s * M (s + 1)) * M (s + 1) + M (s + 1) ^ 2 * M s := by
      rw [Finset.mul_sum _ _ (M s ^ 2), Finset.mul_sum _ _ (2 * M s * M (s + 1)),
        Finset.mul_sum _ _ (M (s + 1) ^ 2), ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro c _
      ring
    _ = _ := by ring

/-- **MWC-like cooperativity.** Suppose each conformation `c` has a positive association
constant `K c` common to every free site and every occupied set. Let `M s` be its order-`s`
moment under the empty-state probabilities. For every free `i` the effective cooperativity
at `S` equals $ω_s=M_{s+1}/(M_1 M_s)$ with $s=|S|$. The ratio sequence starts at one, has
$ω_1=M_2/M_1^2$, is never below one, and increases strictly if two conformations have
distinct constants. The ratios are defined at all natural orders; only orders less than `n`
occur at a free site.

Source: [J. W. Biddle et al., *Allosteric conformational ensembles have unlimited capacity for
integrating information* (Results, Eqs. 19–20) (not read; unverified)][biddle2021allosteric]. -/
public theorem mwcLike_cooperativity (E : BindingEnsemble n N) (K : Fin N → ℝ)
    (hK : ∀ c, 0 < K c) (hident : ∀ c i S h, E.K c i S h = K c) :
    let M := fun r : ℕ ↦ ∑ c, E.prob c * K c ^ r
    let ω := fun s : ℕ ↦ M (s + 1) / (M 1 * M s)
    (∀ i S h, E.effectiveHOC i S h = ω S.card) ∧
      ω 0 = 1 ∧ ω 1 = M 2 / M 1 ^ 2 ∧ (∀ s, 1 ≤ ω s) ∧
      ((∃ c d, K c ≠ K d) → StrictMono ω) := by
  intro M ω
  have hne := Finset.nonempty_of_sum_ne_zero (E.prob_sum.trans_ne one_ne_zero)
  have hm (r) : 0 < M r :=
    Finset.sum_pos (fun c _ ↦ mul_pos (E.prob_pos c) (pow_pos (hK c) r)) hne
  have hzero : ω 0 = 1 := by
    have h0 : M 0 = 1 := by simp [M, E.prob_sum]
    simp [ω, h0, (hm 1).ne']
  refine ⟨?_, hzero, by simp [ω, sq], ?_⟩
  · have hμ (c S) : E.μ c S = K c ^ S.card := by
      induction S using Finset.induction_on with
      | empty => simp [E.empty]
      | @insert i S hi ih =>
        rw [E.step c i S hi, hident, ih, Finset.card_insert_of_notMem hi, pow_succ']
    intro i S h
    rw [(E.effectiveParameters_eq i S h).2.2.2]
    simp only [hident, hμ, ω, M, pow_succ', pow_zero, mul_one]
  · by_cases hd : ∃ c d, K c ≠ K d
    · have hmono : StrictMono ω := by
        apply strictMono_nat_of_lt_succ
        intro s
        apply (div_lt_div_iff₀ (mul_pos (hm 1) (hm s)) (mul_pos (hm 1) (hm (s + 1)))).mpr
        rw [mul_left_comm, mul_left_comm (M (s + 1 + 1))]
        exact mul_lt_mul_of_pos_left (E.tiltedMoment_lt K hK hd s) (hm 1)
      exact ⟨fun s ↦ hzero ▸ hmono.monotone (Nat.zero_le s), fun _ ↦ hmono⟩
    · push Not at hd
      obtain ⟨c, _⟩ := hne
      have hconst (s) : M s = K c ^ s := by
        simp only [M, fun d ↦ hd d c, ← Finset.sum_mul, E.prob_sum, one_mul]
      refine ⟨fun s ↦ ?_, fun ⟨a, b, hab⟩ ↦ (hab (hd a b)).elim⟩
      simp only [ω, hconst, pow_succ', pow_zero, mul_one]
      exact le_of_eq (div_self (mul_pos (hK c) (pow_pos (hK c) s)).ne').symm

end BindingEnsemble

end Domains.Biology.Biochemistry.AllostericEnsemble
