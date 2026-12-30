/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.NonAveragingSetSizeQuarterExponent.IntegralLift
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.IntervalCases

/-!
# Induction on the size of non-averaging configurations

A smaller index set may carry completely new coordinates and a different positive real scale.
The fifth dimension has exponent zero: an integral nonzero minor suffices there, without an
induction hypothesis. All inequalities comparing powers are independent of the final constant.
-/

noncomputable section

open Filter Finset

namespace NonAveraging

/-- The exponent `(5 - d)(1 - 16δ)` for the scaled determinant in dimension `d`. -/
@[expose] public def exponent (δ : ℝ) (d : ℕ) : ℝ := (5 - d : ℝ) * (1 - 16 * δ)

/-- Mesh `m^(-δ/16)` for grouping nearby points and normals at size `m`. -/
@[expose] public def mesh (δ m : ℝ) : ℝ := m ^ (-δ / 16)

/-- The size threshold `m h^(d-1) / (16 · 7³)` for a cap, where `h = mesh δ m` and `d - 1`
is natural subtraction. -/
@[expose] public def capSize (δ : ℝ) (d : ℕ) (m : ℝ) : ℝ :=
  (1 / (16 * 7 ^ 3)) * m * mesh δ m ^ (d - 1)

/-- The factor `24 · 13³ · 130 · h^(d+1)` in the cap determinant bound, where `h = mesh δ m`. -/
@[expose] public def capFactor (δ : ℝ) (d : ℕ) (m : ℝ) : ℝ :=
  (24 * 13 ^ 3 * 130) * mesh δ m ^ (d + 1)

/-- A smaller regular configuration, with dimension between one and five, whose determinant
bound divided by its size to the dimension-dependent exponent does not exceed the old ratio.
The comparison is cross-multiplied, and the new size must be positive. -/
@[expose] public def Descent (δ : ℝ) (d m : ℕ) (D : ℝ) : Prop :=
  ∃ (B : Finset ℕ) (e : ℕ) (y : ℕ → Fin e → ℝ) (s E : ℝ),
    0 < B.card ∧ B.card < m ∧ 1 ≤ e ∧ e ≤ 5 ∧ Regular B y s E ∧
    (m : ℝ) ^ exponent δ d * E ≤ D * (B.card : ℝ) ^ exponent δ e

variable {δ D s : ℝ} {d m : ℕ} {B : Finset ℕ} {x : ℕ → Fin d → ℝ}

private lemma exponent_range (hδ : 0 < δ) (hδ' : δ < 1 / 200) (hd : 1 ≤ d) (hd' : d ≤ 5) :
    0 ≤ exponent δ d ∧ exponent δ d ≤ 4 := by
  unfold exponent
  have h1 : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have h5 : (d : ℝ) ≤ 5 := by exact_mod_cast hd'
  exact ⟨mul_nonneg (by linarith) (by linarith),
    (mul_le_of_le_one_right (by linarith) (show 1 - 16 * δ ≤ 1 by linarith)).trans (by linarith)⟩

private lemma half_pow {p m n : ℝ} (hm : 0 ≤ m) (hn : 9 / 10 * m ≤ n)
    (hp : 0 ≤ p) (hp' : p ≤ 4) : m ^ p / 2 ≤ n ^ p := by
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hn hp)
  rw [Real.mul_rpow (by norm_num) hm, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp')
  norm_num [Real.rpow_ofNat]

/-- For sufficiently large sizes `m`, each smaller subset of size at least `9m/10` gives a
descent in dimensions `1 ≤ d ≤ 4` if it has a regular configuration with determinant bound
at most `D/2` in dimension `d`, or at most `D m^(-1 + 10δ)` in dimension `d + 1`.
Here `0 < δ < 1/200`, and both configurations may use arbitrary positive scales. -/
public theorem eventual_large_descent (hδ : 0 < δ) (hδ' : δ < 1 / 200) :
    ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∀ (B : Finset ℕ) (D : ℝ),
      B.card < m → 9 / 10 * (m : ℝ) ≤ B.card →
      ((∃ (x : ℕ → Fin d → ℝ) (s E : ℝ), Regular B x s E ∧ E ≤ D / 2) ∨
       (∃ (y : ℕ → Fin (d + 1) → ℝ) (s E : ℝ), Regular B y s E ∧
         E ≤ D * (m : ℝ) ^ (-1 + 10 * δ))) → Descent δ d m D := by
  have ht : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (6 * δ)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < 6 * δ)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 2), eventually_gt_atTop 0] with m hg hm
  intro d hd hd' B D hlt hn h
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn' : 0 < B.card := by
    exact_mod_cast (lt_of_lt_of_le (by positivity : (0 : ℝ) < 9 / 10 * m) hn)
  have hh (e : ℕ) (he : 1 ≤ e) (he' : e ≤ 5) :=
    half_pow hm'.le hn (exponent_range hδ hδ' he he').1 (exponent_range hδ hδ' he he').2
  rcases h with ⟨x, s, E, hr, he⟩ | ⟨y, s, E, hr, he⟩
  · refine ⟨B, d, x, s, E, hn', hlt, hd, by omega, hr, ?_⟩
    calc
      _ ≤ (m : ℝ) ^ exponent δ d * (D / 2) := mul_le_mul_of_nonneg_left he (by positivity)
      _ = D * ((m : ℝ) ^ exponent δ d / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hh d hd (by omega)) (by linarith [hr.one_le])
  · refine ⟨B, d + 1, y, s, E, hn', hlt, by omega, by omega, hr, ?_⟩
    have hD : 0 ≤ D := nonneg_of_mul_nonneg_left ((le_trans (by norm_num) hr.one_le).trans he)
      (by positivity)
    have heq : exponent δ d + (-1 + 10 * δ) = exponent δ (d + 1) - 6 * δ := by
      unfold exponent
      push_cast
      ring
    calc
      _ ≤ (m : ℝ) ^ exponent δ d * (D * (m : ℝ) ^ (-1 + 10 * δ)) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = D * ((m : ℝ) ^ exponent δ (d + 1) / (m : ℝ) ^ (6 * δ)) := by
        rw [mul_left_comm, ← Real.rpow_add hm', heq, Real.rpow_sub hm']
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_left (by positivity)
        (by norm_num) hg).trans (hh _ (by omega) (by omega))) hD

private lemma compare_powers {a C p q r : ℝ} (ha : 0 < a) (hg : p < q * r) :
    ∀ᶠ m : ℝ in atTop, C * m ^ p ≤ (a * m ^ q) ^ r := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr hg)).eventually
    (eventually_ge_atTop (C / a ^ r)), eventually_gt_atTop 0] with m h hm
  rw [Real.mul_rpow ha.le (by positivity), ← Real.rpow_mul hm.le]
  change C / a ^ r ≤ m ^ (q * r - p) at h
  rw [Real.rpow_sub hm] at h
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mp h |>.trans_eq (mul_comm _ _)

private lemma cap_comparison (hδ : 0 < δ) (hδ' : δ < 1 / 200) :
    ∀ᶠ m : ℝ in atTop, ∀ d ∈ Set.Icc 1 (4 : ℕ), ∀ e ∈ Set.Icc 1 d,
      m ^ exponent δ d * (if e = d then capFactor δ d m else 1) ≤
        capSize δ d m ^ exponent δ e := by
  rw [eventually_all_finite (Set.finite_Icc _ _)]
  rintro d ⟨hd, hd'⟩
  rw [eventually_all_finite (Set.finite_Icc _ _)]
  rintro e ⟨he, he'⟩
  let q := 1 + (-δ / 16) * ((d - 1 : ℕ) : ℝ)
  let a : ℝ := 1 / (16 * 7 ^ 3)
  have hs (m : ℝ) (hm : 0 < m) : capSize δ d m = a * m ^ q := by
    unfold capSize mesh q a
    rw [Real.rpow_add hm, Real.rpow_one, Real.rpow_mul_natCast hm.le, mul_assoc]
  by_cases h : e = d
  · subst e
    have hgap : exponent δ d + (-δ / 16) * ((d + 1 : ℕ) : ℝ) < q * exponent δ d := by
      unfold q exponent
      interval_cases d <;> norm_num <;> nlinarith [sq_pos_of_pos hδ]
    filter_upwards [compare_powers (C := 24 * 13 ^ 3 * 130) (show 0 < a by unfold a; norm_num)
      hgap, eventually_gt_atTop 0] with m hm hm'
    rw [hs m hm', ite_eq_left rfl, capFactor, mesh, mul_left_comm,
      ← Real.rpow_mul_natCast hm'.le, ← Real.rpow_add hm']
    exact hm
  · have hgap : exponent δ d < q * exponent δ e := by
      unfold q exponent
      interval_cases d <;> interval_cases e <;> first | omega | (norm_num; nlinarith [sq_nonneg δ])
    filter_upwards [compare_powers (C := 1) (show 0 < a by unfold a; norm_num) hgap,
      eventually_gt_atTop 0] with m hm hm'
    rw [hs m hm', ite_eq_right h, mul_one]
    rwa [one_mul] at hm

/-- If `0 < δ < 1/200`, then for sufficiently large `m` a smaller configuration of at least
`capSize δ d m` points in dimension `1 ≤ e ≤ d ≤ 4` gives a descent if it is regular with
bound `D` for `e < d`, or with bound `D * capFactor δ d m` for `e = d`. -/
public theorem eventual_cap_descent (hδ : 0 < δ) (hδ' : δ < 1 / 200) :
    ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, d ≤ 4 → ∀ (B : Finset ℕ) (D : ℝ), B.card < m →
      capSize δ d m ≤ B.card → ∀ e : ℕ, 1 ≤ e → e ≤ d → ∀ (y : ℕ → Fin e → ℝ) (s E : ℝ),
      Regular B y s E → E ≤ D * (if e = d then capFactor δ d m else 1) → Descent δ d m D := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (cap_comparison hδ hδ'),
    eventually_gt_atTop 0] with m h hm
  intro d hd B D hlt hn e he he' y s E hr hE
  have hpos : 0 < capSize δ d m := by unfold capSize mesh; positivity
  have hB : 0 < B.card := by exact_mod_cast (hpos.trans_le hn)
  have hfactor : 0 < (if e = d then capFactor δ d m else 1) := by
    split
    · unfold capFactor mesh
      positivity
    · norm_num
  have hD := nonneg_of_mul_nonneg_left ((le_trans (by norm_num : (0 : ℝ) ≤ 1)
    hr.one_le).trans hE) hfactor
  refine ⟨B, e, y, s, E, hB, hlt, he, by omega, hr, ?_⟩
  refine (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ (m : ℝ) ^ exponent δ d)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((h d ⟨by omega, hd⟩ e ⟨he, he'⟩).trans
    (Real.rpow_le_rpow hpos.le hn (exponent_range hδ hδ' he (by omega)).1)) hD

private lemma size_bound (hδ : 0 < δ) (hδ' : δ < 1 / 200) (hd : 1 ≤ d) (hd' : d ≤ 4)
    {M : ℕ} (hM : 1 ≤ M) (hm : m ≤ M) : (m : ℝ) ^ exponent δ d ≤ (M : ℝ) ^ 4 := by
  obtain ⟨hp, hp'⟩ := exponent_range hδ hδ' hd (show d ≤ 5 by omega)
  refine (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hm : (m : ℝ) ≤ M) hp).trans ?_
  simpa only [Real.rpow_ofNat] using Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hM : 1 ≤ (M : ℝ)) hp'

/-- For `0 < δ < 1/200`, suppose all sufficiently large regular configurations in dimensions
one to four with determinant bound at most the fourth power of their size satisfy `Descent`.
Then one positive constant gives the determinant lower bound with exponent `exponent δ d`
for all regular configurations in these dimensions, at every size and every positive scale. -/
public theorem determinant_induction (hδ : 0 < δ) (hδ' : δ < 1 / 200)
    (step : ∀ᶠ m : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∀ (A : Finset ℕ), A.card = m →
      ∀ (x : ℕ → Fin d → ℝ) (s D : ℝ), Regular A x s D → D ≤ (m : ℝ) ^ 4 → Descent δ d m D) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∀ (A : Finset ℕ) (x : ℕ → Fin d → ℝ)
      (s D : ℝ), Regular A x s D → c * (A.card : ℝ) ^ exponent δ d ≤ D := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (step.and (eventually_ge_atTop 1))
  have hM1 := (hM M le_rfl).2
  have hMr : 1 ≤ (M : ℝ) := by exact_mod_cast hM1
  let c := ((M : ℝ) ^ 4)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hMr)
  refine ⟨c, hc, ?_⟩
  suffices ∀ m : ℕ, ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∀ (A : Finset ℕ), A.card = m →
      ∀ (x : ℕ → Fin d → ℝ) (s D : ℝ), Regular A x s D → c * (m : ℝ) ^ exponent δ d ≤ D from
    fun d hd hd' A ↦ this A.card d hd hd' A rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro d hd hd' A hA x s D h
    by_cases hm : m ≤ M
    · exact (inv_mul_le_iff₀ (by positivity : 0 < (M : ℝ) ^ 4)).2
        ((size_bound hδ hδ' hd hd' hM1 hm).trans (le_mul_of_one_le_right
          (by positivity) h.one_le))
    have hm1 : 1 ≤ m := by omega
    by_cases hD : D ≤ (m : ℝ) ^ 4
    · obtain ⟨B, e, y, t, E, hn, hn', he, he', hB, hcomp⟩ :=
        (hM m (by omega)).1 d hd hd' A hA x s D h hD
      have hrec : c * (B.card : ℝ) ^ exponent δ e ≤ E := by
        by_cases h5 : e = 5
        · subst e
          simpa [exponent] using (hc1.trans hB.one_le)
        exact ih _ hn' e he (by omega) B rfl y t E hB
      apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos
        (show 0 < (B.card : ℝ) by exact_mod_cast hn) (exponent δ e))
      calc
        _ = (m : ℝ) ^ exponent δ d * (c * (B.card : ℝ) ^ exponent δ e) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hrec (by positivity)).trans hcomp
    exact (mul_le_of_le_one_left (by positivity) hc1).trans
      ((size_bound hδ hδ' hd hd' hm1 le_rfl).trans (le_of_not_ge hD))

end NonAveraging
