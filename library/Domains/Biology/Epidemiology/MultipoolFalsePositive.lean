/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# False-positive bound for multipool testing

`WantedExt.Biology.MultipoolFalsePositiveWanted.IsMultipool` specifies pool size, sample
multiplicity, and at most one shared pool for distinct samples.
`WantedExt.Biology.MultipoolFalsePositiveWanted.declaredPositive` specifies error-free
pool testing followed by COMP decoding.

## Main results

With `ρ : unitInterval`, a chosen sample `x : Fin N`, and a multipool (note `IsMultipool n k pools`
already determines the pool structure without a separate `n ∣ N * k` premise),
`WantedExt.Biology.MultipoolFalsePositiveWanted.falsePositiveProbability_le` proves that
infected samples are always declared positive, computes conditional positivity when
`ρ < 1`, and computes the posterior when the positive event has nonzero mass.
For `n ≥ 2`, `0 < ρ ≤ 1/2`, and `0 < ε_fp < 1`, its logarithmic lower bound on `k`
ensures a posterior at most `ε_fp`. Removing the chosen sample from the `k` pools that
contain it leaves pairwise disjoint sets of `n - 1` samples by (M3); cylinder probabilities
establish independence of the events that these sets avoid infection, and logarithm
monotonicity establishes the bound.

Source: M. Täufer, "Rapid, large-scale, and effective detection of COVID-19 via non-adaptive
testing", Journal of Theoretical Biology 506 (2020), 110450, Definition 1, Eqs. (3.6)–(3.10)
and Theorem 1, https://doi.org/10.1016/j.jtbi.2020.110450.
-/

@[expose] public section

namespace WantedExt.Biology.MultipoolFalsePositiveWanted

open MeasureTheory ProbabilityTheory

/-- A finite indexed family of pools satisfies (M1) pool size `n`, (M2) multiplicity `k`
for every sample, and (M3) at most one common pool for distinct samples. -/
def IsMultipool {N M : ℕ} (n k : ℕ) (pools : Fin M → Finset (Fin N)) : Prop :=
  (∀ j, (pools j).card = n) ∧
  (∀ x, (Finset.univ.filter fun j => x ∈ pools j).card = k) ∧
  (∀ x y, x ≠ y → (Finset.univ.filter fun j => x ∈ pools j ∧ y ∈ pools j).card ≤ 1)

/-- Error-free testing of every pool once, in parallel, followed by COMP decoding:
`x` is positive exactly when each pool containing it contains an infected sample. -/
def declaredPositive {N M : ℕ} (pools : Fin M → Finset (Fin N)) (x : Fin N) :
    Set (Set (Fin N)) :=
  {infected | ∀ j, x ∈ pools j → ∃ y ∈ pools j, y ∈ infected}

private def avoid {N : ℕ} (S : Finset (Fin N)) : Set (Set (Fin N)) :=
  {s | ∀ y ∈ S, y ∉ s}

private theorem avoid_mass (N : ℕ) (ρ : unitInterval) (S : Finset (Fin N)) :
    (setBernoulli (Set.univ : Set (Fin N)) ρ).real (avoid S) =
      (1 - (ρ : ℝ)) ^ S.card := by
  classical
  have he : (fun p : Fin N → Prop => {i | p i}) ⁻¹' avoid S =
      MeasureTheory.cylinder (α := fun _ : Fin N => Prop) S {fun _ : S => False} := by
    ext p
    simp [avoid, MeasureTheory.cylinder, funext_iff]
  rw [measureReal_def, setBernoulli_apply', he]
  rw [Measure.infinitePi_cylinder (μ := fun i : Fin N =>
    bernoulliMeasure (i ∈ (Set.univ : Set (Fin N))) False ρ) (measurableSet_singleton _),
    Measure.pi_singleton, ENNReal.toReal_prod]
  simp [bernoulliMeasure_def]

private theorem avoid_independent {ι : Type*} (N : ℕ) (ρ : unitInterval)
    (S : ι → Finset (Fin N)) (hd : Pairwise (fun i j => Disjoint (S i) (S j))) :
    iIndepSet (fun i => avoid (S i)) (setBernoulli (Set.univ : Set (Fin N)) ρ) := by
  classical
  apply (iIndepSet_iff_meas_biInter (fun _ => (Set.toFinite _).measurableSet)).2
  intro t
  have he : (⋂ i ∈ t, avoid (S i)) = avoid (t.biUnion S) := by
    ext s
    simp only [avoid, Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_biUnion]
    constructor
    · intro h y hy
      obtain ⟨i, hi, hy⟩ := hy
      exact h i hi y hy
    · intro h i hi y hy
      exact h y ⟨i, hi, hy⟩
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) ?_).mp
  · rw [he, ENNReal.toReal_prod]
    change (setBernoulli Set.univ ρ).real (avoid (t.biUnion S)) =
      ∏ i ∈ t, (setBernoulli Set.univ ρ).real (avoid (S i))
    simp_rw [avoid_mass]
    rw [Finset.card_biUnion (fun i _ j _ hij => hd hij), Finset.prod_pow_eq_pow_sum]
  · exact ENNReal.prod_ne_top (fun i _ => measure_ne_top _ _)

private theorem avoid_and_hit {ι : Type*} [Fintype ι] (N : ℕ) (ρ : unitInterval)
    (B : Finset (Fin N)) (S : ι → Finset (Fin N))
    (hd : Pairwise (fun i j => Disjoint (S i) (S j))) (hB : ∀ i, Disjoint B (S i)) :
    (setBernoulli (Set.univ : Set (Fin N)) ρ).real
      (avoid B ∩ ⋂ i, (avoid (S i))ᶜ) =
      (1 - (ρ : ℝ)) ^ B.card * ∏ i, (1 - (1 - (ρ : ℝ)) ^ (S i).card) := by
  classical
  let T : Option ι → Finset (Fin N) := fun i => i.elim B S
  have hT : Pairwise (fun i j => Disjoint (T i) (T j)) := by
    intro i j hij
    cases i with
    | none => cases j with
      | none => exact (hij rfl).elim
      | some j => exact hB j
    | some i => cases j with
      | none => exact (hB i).symm
      | some j => exact hd (fun h => hij (congrArg some h))
  let E : Option ι → Set (Set (Fin N)) := fun i =>
    i.elim (avoid B) (fun j => (avoid (S j))ᶜ)
  have hE : ∀ i, MeasurableSet[MeasurableSpace.generateFrom {avoid (T i)}] (E i) := by
    intro i
    cases i with
    | none => exact MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)
    | some i => exact (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton _)).compl
  have h := (iIndepSet_iff_iIndep _ _).1 (avoid_independent N ρ T hT)
  have he : (⋂ i, E i) = avoid B ∩ ⋂ i, (avoid (S i))ᶜ := by
    ext s
    simp [E, Set.mem_iInter, Option.forall]
  have hm := h.meas_iInter hE
  rw [he] at hm
  rw [measureReal_def, hm, ENNReal.toReal_prod]
  simp only [Fintype.prod_option, E, Option.elim_none, Option.elim_some]
  change (setBernoulli Set.univ ρ).real (avoid B) *
    (∏ i, (setBernoulli Set.univ ρ).real (avoid (S i))ᶜ) = _
  rw [avoid_mass]
  simp_rw [measureReal_compl (Set.toFinite _).measurableSet, avoid_mass]
  simp

private theorem positive_of_infected (N M : ℕ) (pools : Fin M → Finset (Fin N))
    (x : Fin N) (infected : Set (Fin N)) (hx : x ∈ infected) :
    infected ∈ declaredPositive pools x := fun _ h => ⟨x, h, hx⟩

private theorem uninfected_positive_mass (N n k M : ℕ)
    (pools : Fin M → Finset (Fin N)) (ρ : unitInterval) (x : Fin N)
    (hmulti : IsMultipool n k pools) :
    (setBernoulli (Set.univ : Set (Fin N)) ρ).real
      ({s | x ∉ s} ∩ declaredPositive pools x) =
      (1 - (ρ : ℝ)) * (1 - (1 - (ρ : ℝ)) ^ (n - 1)) ^ k := by
  classical
  let J := {j : Fin M // x ∈ pools j}
  let S : J → Finset (Fin N) := fun j => (pools j).erase x
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro y hyi hyj
    obtain ⟨hyx, hyi⟩ := Finset.mem_erase.mp hyi
    obtain ⟨_, hyj⟩ := Finset.mem_erase.mp hyj
    have he : i.val = j.val := (Finset.card_le_one.mp (hmulti.2.2 x y hyx.symm))
      i.val (by simp [i.property, hyi]) j.val (by simp [j.property, hyj])
    exact hij (Subtype.ext he)
  have hB : ∀ i, Disjoint ({x} : Finset (Fin N)) (S i) := by
    intro i
    simp [S]
  have hc : ∀ i, (S i).card = n - 1 := by
    intro i
    exact (Finset.card_erase_of_mem i.property).trans (congrArg (· - 1) (hmulti.1 i))
  have hJ : Fintype.card J = k := by
    simpa [J, Fintype.card_subtype] using hmulti.2.1 x
  have he : {s : Set (Fin N) | x ∉ s} ∩ declaredPositive pools x =
      avoid {x} ∩ ⋂ i : J, (avoid (S i))ᶜ := by
    ext s
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, declaredPositive, Set.mem_iInter,
      Set.mem_compl_iff, avoid]
    constructor
    · rintro ⟨hx, hp⟩
      refine ⟨by simpa using hx, fun i h => ?_⟩
      obtain ⟨y, hy, hys⟩ := hp i i.property
      exact h y (Finset.mem_erase.mpr ⟨fun he => hx (he ▸ hys), hy⟩) hys
    · rintro ⟨hx, hp⟩
      have hx' : x ∉ s := by simpa using hx
      refine ⟨hx', fun j hj => ?_⟩
      have hp' := hp ⟨j, hj⟩
      simp only [not_forall] at hp'
      obtain ⟨y, hy, hys⟩ := hp'
      exact ⟨y, (Finset.mem_erase.mp hy).2, Classical.not_not.mp hys⟩
  rw [he, avoid_and_hit N ρ {x} S hd hB]
  simp only [Finset.card_singleton, pow_one, hc, Finset.prod_const, Finset.card_univ, hJ]

private theorem posterior_bound (n k : ℕ) (ρ ε : ℝ) (hn : 2 ≤ n)
    (hρ : 0 < ρ) (hρhalf : ρ ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hk : (Real.log (ε / (1 - ε)) + Real.log (ρ / (1 - ρ))) /
      Real.log (1 - (1 - ρ) ^ (n - 1)) ≤ (k : ℝ)) :
    (1 - ρ) * (1 - (1 - ρ) ^ (n - 1)) ^ k /
      (ρ + (1 - ρ) * (1 - (1 - ρ) ^ (n - 1)) ^ k) ≤ ε := by
  have hρ1 : ρ < 1 := by linarith
  have hr : 0 < 1 - ρ := sub_pos.mpr hρ1
  have he : 0 < 1 - ε := sub_pos.mpr hε1
  have hn' : n - 1 ≠ 0 := by omega
  let q := 1 - (1 - ρ) ^ (n - 1)
  have hq0 : 0 < q := sub_pos.mpr (pow_lt_one₀ hr.le (by linarith) hn')
  have hq1 : q < 1 := sub_lt_self _ (pow_pos hr _)
  have hlog : Real.log q < 0 := Real.log_neg hq0 hq1
  have hlogs : (k : ℝ) * Real.log q ≤
      Real.log (ε / (1 - ε)) + Real.log (ρ / (1 - ρ)) :=
    (div_le_iff_of_neg hlog).mp hk
  have hpow : q ^ k ≤ (ε / (1 - ε)) * (ρ / (1 - ρ)) := by
    apply (Real.log_le_log_iff (pow_pos hq0 _) (mul_pos (div_pos hε0 he)
      (div_pos hρ hr))).mp
    rw [Real.log_pow, Real.log_mul (div_ne_zero hε0.ne' he.ne')
      (div_ne_zero hρ.ne' hr.ne')]
    exact hlogs
  rw [div_mul_div_comm] at hpow
  have hmul := (le_div_iff₀ (mul_pos he hr)).mp hpow
  apply (div_le_iff₀ (show 0 < ρ + (1 - ρ) * q ^ k by positivity)).mpr
  nlinarith

/-- **False-positive bound for multipool testing.** In an `(N,n,k)`-multipool with
independent infection probability `ρ`, no infected sample is missed. Given that a sample
is uninfected, COMP declares it positive with probability `q^k`, where
`q = 1 - (1 - ρ)^(n - 1)`. Given a positive result, the probability of no infection is
`(1 - ρ)*q^k / (ρ + (1 - ρ)*q^k)`. For `n ≥ 2`, `0 < ρ ≤ 1/2` and `0 < ε_fp < 1`,
the stated logarithmic lower bound on `k` makes this posterior probability at most `ε_fp`.

The infection law is Mathlib's `setBernoulli` on all `N` samples. A specified sample
`x : Fin N` ensures a nonempty population. The conditional positivity formula requires
`ρ < 1`, so the uninfected event has positive mass; the posterior formula requires a
positive-mass positive event. These are the nonzero conditioning conditions for the
source's conditional probabilities. The bound's assumptions are local to its clause.

Source: M. Täufer, "Rapid, large-scale, and effective detection of COVID-19 via non-adaptive
testing", Journal of Theoretical Biology 506 (2020), 110450, Definition 1, Eqs. (3.6)–(3.10)
and Theorem 1, https://doi.org/10.1016/j.jtbi.2020.110450. -/
public theorem falsePositiveProbability_le (N n k M : ℕ)
    (pools : Fin M → Finset (Fin N)) (ρ : unitInterval) (x : Fin N)
    (hmulti : IsMultipool n k pools) :
    let μ := setBernoulli (Set.univ : Set (Fin N)) ρ
    let positive := declaredPositive pools x
    let uninfected : Set (Set (Fin N)) := {s | x ∉ s}
    let q : ℝ := 1 - (1 - (ρ : ℝ)) ^ (n - 1)
    (∀ (infected : Set (Fin N)) (hx : x ∈ infected), infected ∈ positive) ∧
    (∀ (hρ1 : (ρ : ℝ) < 1), (cond μ uninfected).real positive = q ^ k) ∧
    (∀ (hcpositive : μ positive ≠ 0),
      (cond μ positive).real uninfected =
        (1 - (ρ : ℝ)) * q ^ k / ((ρ : ℝ) + (1 - (ρ : ℝ)) * q ^ k)) ∧
    (∀ (ε_fp : ℝ) (hn : 2 ≤ n) (hρ : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
      (hε0 : 0 < ε_fp) (hε1 : ε_fp < 1)
      (hk : (Real.log (ε_fp / (1 - ε_fp)) + Real.log ((ρ : ℝ) / (1 - (ρ : ℝ)))) /
        Real.log q ≤ (k : ℝ)),
      (cond μ positive).real uninfected ≤ ε_fp)
    := by
  classical
  dsimp only
  let μ := setBernoulli (Set.univ : Set (Fin N)) ρ
  let positive := declaredPositive pools x
  let uninfected : Set (Set (Fin N)) := {s | x ∉ s}
  let q : ℝ := 1 - (1 - (ρ : ℝ)) ^ (n - 1)
  have hU : μ.real uninfected = 1 - (ρ : ℝ) := by
    simpa [avoid, uninfected] using avoid_mass N ρ {x}
  have hI : μ.real (uninfected ∩ positive) = (1 - (ρ : ℝ)) * q ^ k :=
    uninfected_positive_mass N n k M pools ρ x hmulti
  have he : positive = uninfectedᶜ ∪ (uninfected ∩ positive) := by
    ext s
    constructor
    · intro hs
      by_cases hx : x ∈ s
      · exact Or.inl (by simpa [uninfected] using hx)
      · exact Or.inr ⟨hx, hs⟩
    · rintro (hs | ⟨_, hs⟩)
      · exact positive_of_infected N M pools x s (by simpa [uninfected] using hs)
      · exact hs
  have hP : μ.real positive = (ρ : ℝ) + (1 - (ρ : ℝ)) * q ^ k := by
    have hd : Disjoint uninfectedᶜ (uninfected ∩ positive) :=
      Set.disjoint_left.mpr fun _ hs ht => hs ht.1
    rw [he, measureReal_union hd (Set.toFinite _).measurableSet,
      measureReal_compl (Set.toFinite _).measurableSet, hU, hI]
    simp [μ]
  have hpost : (cond μ positive).real uninfected =
      (1 - (ρ : ℝ)) * q ^ k / ((ρ : ℝ) + (1 - (ρ : ℝ)) * q ^ k) := by
    rw [measureReal_def, cond_apply' (Set.toFinite _).measurableSet, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, Set.inter_comm,
      hP, hI, ← div_eq_inv_mul]
  refine ⟨positive_of_infected N M pools x, ?_, fun _ => hpost, ?_⟩
  · intro hρ1
    change (cond μ uninfected).real positive = q ^ k
    rw [measureReal_def, cond_apply (Set.toFinite _).measurableSet, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, hU, hI]
    rw [← mul_assoc, inv_mul_cancel₀ (sub_pos.mpr hρ1).ne', one_mul]
  · intro ε_fp hn hρ hρhalf hε0 hε1 hk
    rw [hpost]
    exact posterior_bound n k (ρ : ℝ) ε_fp hn hρ hρhalf hε0 hε1 hk

end WantedExt.Biology.MultipoolFalsePositiveWanted
