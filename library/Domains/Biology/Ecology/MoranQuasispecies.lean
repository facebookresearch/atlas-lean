/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Moran model converges to Eigen's quasispecies equation

The infinite-population limit of the Moran model with replication errors is Eigen's
deterministic quasispecies dynamics. This module proves Dalmau's Theorem 3.1,
`tendsto_moran_quasispecies`.

## Proof outline

Write `X_n = Z_n / m` for the rescaled chain and `F` for `eigenField`. Then
`X_{n+1} = X_n + F(X_n) / (λ m) + ξ_{n+1}`: by the joint Markov property, integrating a function
of the next state over a history event gives its mean under the one-step Moran kernel. So the
increments `ξ` have mean zero given any history, and almost surely `|ξ| ≤ 2 / m`. The martingale
part `M_k = ξ_1 + ⋯ + ξ_k` therefore has `E[M_k²] ≤ 4 k / m²`. Chebyshev's inequality on a grid
whose mesh is a fixed fraction of `m` steps, together with the pathwise bound between grid points,
shows that `max_{k ≤ λ m T} ‖M_k‖` tends to zero in probability. A discrete Gronwall argument,
using that `F` is Lipschitz on bounded sets and the mean value theorem for the solution, then
compares `X_k` with `x (k / (λ m))` for `k ≤ λ m T`. Uniform continuity of `x` handles the times
between grid points.
-/

@[expose] public section

namespace WantedExt.Biology.MoranQuasispeciesWanted

open MeasureTheory Filter Topology

/-- Eigen's quasispecies vector field, `xᵢ' = ∑ₖ fₖ Qₖᵢ xₖ - xᵢ ∑ₖ fₖ xₖ`, where `f`
are the genotype fitnesses and `Qₖᵢ` is the probability that an offspring of genotype `k`
has genotype `i`. A polynomial in `x`, hence defined for all real inputs. -/
def eigenField (N : ℕ) (f : Fin N → ℝ) (Q : Fin N → Fin N → ℝ) (x : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  (∑ k, f k * Q k i * x k) - x i * (∑ k, f k * x k)

/-- `x` solves Eigen's quasispecies system from `x0`: `x 0 = x0` and every coordinate
satisfies the field equation on `[0, ∞)`. -/
def IsEigenSolution (N : ℕ) (f : Fin N → ℝ) (Q : Fin N → Fin N → ℝ)
    (x0 : Fin N → ℝ) (x : ℝ → Fin N → ℝ) : Prop :=
  x 0 = x0 ∧ ∀ t : ℝ, 0 ≤ t → ∀ i : Fin N,
    HasDerivAt (fun s => x s i) (eigenField N f Q (x t) i) t

/-- The Moran replacement move `z - eᵢ + eⱼ`: one `i` individual dies and is replaced by
a `j` individual. Natural subtraction is totalized at `z i = 0`. -/
def moranMove (N : ℕ) (z : Fin N → ℕ) (i j : Fin N) : Fin N → ℕ :=
  z - Pi.single i 1 + Pi.single j 1

/-- The one-step Moran transition probability `p(z, z - eᵢ + eⱼ) =
(zᵢ / m) · (1 / (λ m)) ∑ₖ fₖ Qₖⱼ zₖ` for `i ≠ j`: a uniformly chosen `i` individual dies
and is replaced by the (possibly mutated) offspring of a fitness-proportionally chosen
parent. Real division is totalized at `λ = 0` or `m = 0`. -/
noncomputable def moranTransProb (N : ℕ) (f : Fin N → ℝ) (Q : Fin N → Fin N → ℝ)
    (m : ℕ) (lam : ℝ) (z : Fin N → ℕ) (i j : Fin N) : ℝ :=
  ((z i : ℝ) / (m : ℝ)) * ((1 / (lam * (m : ℝ))) * ∑ k, f k * Q k j * (z k : ℝ))

/-- The history event that the chain followed `past` at times `0, …, n - 1` and is at `z`
at time `n`. -/
def moranPastEvent (N : ℕ) {Ω : Type*} (Z : ℕ → Ω → (Fin N → ℕ)) (n : ℕ)
    (past : Fin n → (Fin N → ℕ)) (z : Fin N → ℕ) : Set Ω :=
  {ω | (∀ k : Fin n, Z k.val ω = past k) ∧ Z n ω = z}

/-- A Moran chain with population size `m`: the process takes values in
`{z : ∑ i, z i = m}`, is measurable at every time, and from any history takes the
one-step transition probabilities `moranTransProb` to the moves `z - eᵢ + eⱼ` (`i ≠ j`),
staying put or making such a move almost surely. The Markov property is stated in joint
form (`P(next ∧ history) = p · P(history)`) so null histories satisfy it vacuously. -/
def IsMoranChain (N : ℕ) {Ω : Type*} [MeasurableSpace Ω] (f : Fin N → ℝ)
    (Q : Fin N → Fin N → ℝ) (m : ℕ) (lam : ℝ) (Z : ℕ → Ω → (Fin N → ℕ))
    (P : Measure Ω) : Prop :=
  (∀ n ω, ∑ i, Z n ω i = m) ∧
  (∀ n, Measurable (Z n)) ∧
  (∀ (n : ℕ) (past : Fin n → (Fin N → ℕ)) (z : Fin N → ℕ) (i j : Fin N),
    i ≠ j →
      P.real ({ω | Z (n + 1) ω = moranMove N z i j} ∩ moranPastEvent N Z n past z) =
        moranTransProb N f Q m lam z i j * P.real (moranPastEvent N Z n past z)) ∧
  (∀ (n : ℕ) (past : Fin n → (Fin N → ℕ)) (z : Fin N → ℕ),
    P.real ({ω | Z (n + 1) ω = z ∨
        ∃ i j : Fin N, i ≠ j ∧ Z (n + 1) ω = moranMove N z i j} ∩
      moranPastEvent N Z n past z) = P.real (moranPastEvent N Z n past z))

/-- Genotype frequencies `z i / m` of a count vector. Real division is totalized at
`m = 0`. -/
noncomputable def scaledCount (N : ℕ) (m : ℕ) (z : Fin N → ℕ) : Fin N → ℝ :=
  fun i => (z i : ℝ) / (m : ℝ)

/-- The event that the rescaled Moran chain at population size `m` deviates from `x` by
more than `δ` somewhere on `[0, T]`, with time measured in units of `λ m` Moran steps:
`δ < sup_{0 ≤ t ≤ T} ‖Z_{⌊λ m t⌋₊} / m - x t‖`, where `‖·‖` is the sup norm on
`Fin N → ℝ`. -/
noncomputable def moranExceedEvent (N : ℕ) {Ω : Type*} (Z : ℕ → Ω → (Fin N → ℕ))
    (x : ℝ → Fin N → ℝ) (m : ℕ) (lam δ T : ℝ) : Set Ω :=
  {ω | δ < sSup ((fun t => ‖scaledCount N m (Z (Nat.floor (lam * (m : ℝ) * t)) ω) - x t‖) ''
    Set.Icc 0 T)}

section Helpers

variable {N : ℕ}

private lemma measurableSet_states (S : Set (Fin N → ℕ)) : MeasurableSet S :=
  S.to_countable.measurableSet

private lemma coord_le_of_sum {m : ℕ} {z : Fin N → ℕ} (hz : ∑ i, z i = m) (l : Fin N) :
    z l ≤ m := by
  rw [← hz]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (z i)) (Finset.mem_univ l)

private lemma Q_le_one {Q : Fin N → Fin N → ℝ} (hQnn : ∀ i j, 0 ≤ Q i j)
    (hQstoch : ∀ i, ∑ j, Q i j = 1) (i j : Fin N) : Q i j ≤ 1 := by
  rw [← hQstoch i]
  exact Finset.single_le_sum (fun j _ => hQnn i j) (Finset.mem_univ j)

private lemma scaledCount_nonneg (m : ℕ) (z : Fin N → ℕ) (i : Fin N) :
    0 ≤ scaledCount N m z i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma scaledCount_le_one {m : ℕ} (hm : 0 < m) {z : Fin N → ℕ} (hz : ∑ i, z i = m)
    (i : Fin N) : scaledCount N m z i ≤ 1 := by
  unfold scaledCount
  rw [div_le_one (by exact_mod_cast hm)]
  exact_mod_cast coord_le_of_sum hz i

private lemma scaledCount_sum {m : ℕ} (hm : 0 < m) {z : Fin N → ℕ} (hz : ∑ i, z i = m) :
    ∑ i, scaledCount N m z i = 1 := by
  unfold scaledCount
  rw [← Finset.sum_div, ← Nat.cast_sum, hz]
  exact div_self (by exact_mod_cast hm.ne')

private lemma norm_scaledCount_le {m : ℕ} (hm : 0 < m) {z : Fin N → ℕ} (hz : ∑ i, z i = m) :
    ‖scaledCount N m z‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (scaledCount_nonneg m z i)]
  exact scaledCount_le_one hm hz i

private lemma abs_eigenField_le {f : Fin N → ℝ} {Q : Fin N → Fin N → ℝ} {lam : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hQnn : ∀ i j, 0 ≤ Q i j) (hQstoch : ∀ i, ∑ j, Q i j = 1)
    (hlam : ∀ i, f i ≤ lam) {y : Fin N → ℝ} (hy : ∀ i, 0 ≤ y i) (hy1 : ∑ i, y i = 1)
    (l : Fin N) : |eigenField N f Q y l| ≤ lam := by
  unfold eigenField
  have hA0 : 0 ≤ ∑ k, f k * Q k l * y k :=
    Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hf k) (hQnn k l)) (hy k)
  have hA1 : ∑ k, f k * Q k l * y k ≤ lam := by
    calc ∑ k, f k * Q k l * y k ≤ ∑ k, lam * y k := by
          refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (hy k)
          calc f k * Q k l ≤ lam * 1 :=
                mul_le_mul (hlam k) (Q_le_one hQnn hQstoch k l) (hQnn k l)
                  ((hf k).trans (hlam k))
            _ = lam := mul_one lam
      _ = lam := by rw [← Finset.mul_sum, hy1, mul_one]
  have hB0 : 0 ≤ ∑ k, f k * y k := Finset.sum_nonneg fun k _ => mul_nonneg (hf k) (hy k)
  have hB1 : ∑ k, f k * y k ≤ lam := by
    calc ∑ k, f k * y k ≤ ∑ k, lam * y k :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hlam k) (hy k)
      _ = lam := by rw [← Finset.mul_sum, hy1, mul_one]
  have hyl : y l ≤ 1 := by
    rw [← hy1]
    exact Finset.single_le_sum (fun k _ => hy k) (Finset.mem_univ l)
  have h1 : 0 ≤ y l * ∑ k, f k * y k := mul_nonneg (hy l) hB0
  have h2 : y l * ∑ k, f k * y k ≤ lam := by
    calc y l * ∑ k, f k * y k ≤ 1 * lam := mul_le_mul hyl hB1 hB0 zero_le_one
      _ = lam := one_mul lam
  rw [abs_le]
  constructor <;> linarith

/-! ### Combinatorics of Moran moves -/

private lemma moranMove_apply {z : Fin N → ℕ} {i j : Fin N} (hij : i ≠ j) (l : Fin N) :
    moranMove N z i j l = if l = j then z j + 1 else if l = i then z i - 1 else z l := by
  simp only [moranMove, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> simp_all

private lemma moranMove_ne {z : Fin N → ℕ} {i j : Fin N} (hij : i ≠ j) :
    moranMove N z i j ≠ z := by
  intro h
  have := congrFun h j
  rw [moranMove_apply hij] at this
  simp at this

private lemma one_le_of_moranMove_sum {z : Fin N → ℕ} {i j : Fin N} (hij : i ≠ j)
    (h : ∑ l, moranMove N z i j l = ∑ l, z l) : 1 ≤ z i := by
  by_contra hzi
  have hz0 : z i = 0 := by omega
  have hle : ∀ l ∈ Finset.univ, z l ≤ moranMove N z i j l := by
    intro l _
    rw [moranMove_apply hij]
    by_cases h1 : l = j
    · simp [h1]
    · by_cases h2 : l = i
      · subst h2
        simp [h1, hz0]
      · simp [h1, h2]
  have hlt : ∃ l ∈ Finset.univ, z l < moranMove N z i j l :=
    ⟨j, Finset.mem_univ j, by rw [moranMove_apply hij]; simp⟩
  have := Finset.sum_lt_sum hle hlt
  omega

private lemma moranMove_inj {z : Fin N → ℕ} {i j i' j' : Fin N} (hij : i ≠ j) (hij' : i' ≠ j')
    (hzi : 1 ≤ z i) (h : moranMove N z i j = moranMove N z i' j') : i = i' ∧ j = j' := by
  have hj := congrFun h j
  have hi := congrFun h i
  rw [moranMove_apply hij, moranMove_apply hij'] at hj hi
  by_cases hjj : j = j'
  · subst hjj
    by_cases hii : i = i'
    · exact ⟨hii, rfl⟩
    · exfalso
      simp [hij, hii] at hi
      omega
  · exfalso
    by_cases hji : j = i'
    · subst hji
      simp [hjj] at hj
      omega
    · simp [hjj, hji] at hj

private lemma cast_moranMove {z : Fin N → ℕ} {i j : Fin N} (hij : i ≠ j) (hzi : 1 ≤ z i)
    (l : Fin N) :
    (moranMove N z i j l : ℝ) =
      z l + ((if l = j then 1 else 0) - (if l = i then 1 else 0)) := by
  rw [moranMove_apply hij]
  by_cases h1 : l = j
  · subst h1
    have : l ≠ i := fun h => hij h.symm
    simp [this]
  · by_cases h2 : l = i
    · subst h2
      simp [h1, Nat.cast_sub hzi, sub_eq_add_neg]
    · simp [h1, h2]


/-! ### One Moran step from a fixed history -/

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The event that step `n → n + 1` stays put or makes a Moran move from `z`. -/
private def goodStep (Z : ℕ → Ω → (Fin N → ℕ)) (n : ℕ) (z : Fin N → ℕ) : Set Ω :=
  {ω | Z (n + 1) ω = z ∨ ∃ i j : Fin N, i ≠ j ∧ Z (n + 1) ω = moranMove N z i j}

private lemma measurableSet_pastEvent {Z : ℕ → Ω → (Fin N → ℕ)} (hZ : ∀ n, Measurable (Z n))
    (n : ℕ) (past : Fin n → (Fin N → ℕ)) (z : Fin N → ℕ) :
    MeasurableSet (moranPastEvent N Z n past z) := by
  have : moranPastEvent N Z n past z =
      (⋂ k : Fin n, Z k.val ⁻¹' {past k}) ∩ Z n ⁻¹' {z} := by
    ext ω
    simp [moranPastEvent]
  rw [this]
  exact (MeasurableSet.iInter fun k => hZ _ (measurableSet_singleton _)).inter
    (hZ n (measurableSet_singleton _))

private lemma measurableSet_goodStep {Z : ℕ → Ω → (Fin N → ℕ)} (hZ : ∀ n, Measurable (Z n))
    (n : ℕ) (z : Fin N → ℕ) : MeasurableSet (goodStep Z n z) :=
  hZ (n + 1) (measurableSet_states {c | c = z ∨ ∃ i j : Fin N, i ≠ j ∧ c = moranMove N z i j})

private lemma null_pastEvent_diff_goodStep {f : Fin N → ℝ} {Q : Fin N → Fin N → ℝ} {m : ℕ}
    {lam : ℝ} {Z : ℕ → Ω → (Fin N → ℕ)} {P : Measure Ω} [IsFiniteMeasure P]
    (hchain : IsMoranChain N f Q m lam Z P) (n : ℕ) (past : Fin n → (Fin N → ℕ))
    (z : Fin N → ℕ) : P (moranPastEvent N Z n past z \ goodStep Z n z) = 0 := by
  have hH := measurableSet_pastEvent hchain.2.1 n past z
  have hG := measurableSet_goodStep hchain.2.1 n z
  have h4 : P.real (goodStep Z n z ∩ moranPastEvent N Z n past z) =
      P.real (moranPastEvent N Z n past z) := hchain.2.2.2 n past z
  have heq : moranPastEvent N Z n past z \ goodStep Z n z =
      moranPastEvent N Z n past z \ (goodStep Z n z ∩ moranPastEvent N Z n past z) := by
    ext ω
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto
  rw [← measureReal_eq_zero_iff, heq, measureReal_sdiff Set.inter_subset_right (hG.inter hH), h4,
    sub_self]

private lemma ae_goodStep {f : Fin N → ℝ} {Q : Fin N → Fin N → ℝ} {m : ℕ}
    {lam : ℝ} {Z : ℕ → Ω → (Fin N → ℕ)} {P : Measure Ω} [IsFiniteMeasure P]
    (hchain : IsMoranChain N f Q m lam Z P) (n : ℕ) :
    ∀ᵐ ω ∂P, ω ∈ goodStep Z n (Z n ω) := by
  rw [ae_iff]
  refine measure_mono_null (fun ω hω => ?_) (measure_iUnion_null
    fun p : (Fin n → (Fin N → ℕ)) × (Fin N → ℕ) => null_pastEvent_diff_goodStep hchain n p.1 p.2)
  exact Set.mem_iUnion.2 ⟨(fun k => Z k.val ω, Z n ω), ⟨fun k => rfl, rfl⟩, hω⟩

/-- Integrating a function of the next state over a history event: the joint Markov property
turns it into the expectation under the one-step Moran kernel. -/
private lemma setIntegral_pastEvent_next {f : Fin N → ℝ} {Q : Fin N → Fin N → ℝ} {m : ℕ}
    {lam : ℝ} {Z : ℕ → Ω → (Fin N → ℕ)} {P : Measure Ω} [IsFiniteMeasure P]
    (hchain : IsMoranChain N f Q m lam Z P) (n : ℕ) (past : Fin n → (Fin N → ℕ))
    (z : Fin N → ℕ) (hz : ∑ i, z i = m) (G : (Fin N → ℕ) → ℝ) :
    ∫ ω in moranPastEvent N Z n past z, G (Z (n + 1) ω) ∂P =
      P.real (moranPastEvent N Z n past z) * (G z + ∑ i, ∑ j, if i = j then 0 else
        moranTransProb N f Q m lam z i j * (G (moranMove N z i j) - G z)) := by
  have hZ := hchain.2.1
  have hH : MeasurableSet (moranPastEvent N Z n past z) := measurableSet_pastEvent hZ n past z
  have hA : ∀ i j, MeasurableSet {ω | Z (n + 1) ω = moranMove N z i j} :=
    fun i j => hZ (n + 1) (measurableSet_singleton _)
  have hgood : ∀ᵐ ω ∂P, ω ∈ moranPastEvent N Z n past z → ω ∈ goodStep Z n z := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (null_pastEvent_diff_goodStep hchain n past z)
    simp only [Set.mem_ofPred_eq, Classical.not_imp] at hω
    exact hω
  have hpt : ∀ᵐ ω ∂P, ω ∈ moranPastEvent N Z n past z → G (Z (n + 1) ω) =
      G z + ∑ i, ∑ j, if i = j then 0 else
        {ω | Z (n + 1) ω = moranMove N z i j}.indicator
          (fun _ => G (moranMove N z i j) - G z) ω := by
    filter_upwards [hgood] with ω hω hωH
    have hsum : ∑ l, Z (n + 1) ω l = ∑ l, z l := by rw [hchain.1, hz]
    rcases hω hωH with hstay | ⟨i0, j0, hij0, hmove⟩
    · rw [hstay, left_eq_add]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · rfl
      · exact Set.indicator_of_notMem
          (fun (h : Z (n + 1) ω = moranMove N z i j) => moranMove_ne hij (h.symm.trans hstay)) _
    · have hzi0 : 1 ≤ z i0 := one_le_of_moranMove_sum hij0 (by rw [← hmove]; exact hsum)
      have hterm : ∀ i j, (if i = j then (0 : ℝ) else
          {ω | Z (n + 1) ω = moranMove N z i j}.indicator
            (fun _ => G (moranMove N z i j) - G z) ω) =
          if i = i0 ∧ j = j0 then G (Z (n + 1) ω) - G z else 0 := by
        intro i j
        by_cases hij : i = j
        · subst hij
          have hne : ¬ (i = i0 ∧ i = j0) := fun h => hij0 (h.1.symm.trans h.2)
          simp only [hne, ↓reduceIte]
        · by_cases hmem : ω ∈ {ω | Z (n + 1) ω = moranMove N z i j}
          · have h' : Z (n + 1) ω = moranMove N z i j := hmem
            have hzi : 1 ≤ z i := one_le_of_moranMove_sum hij (by rw [← h']; exact hsum)
            obtain ⟨rfl, rfl⟩ := moranMove_inj hij hij0 hzi (h'.symm.trans hmove)
            simp [h', hij]
          · have hne : ¬ (i = i0 ∧ j = j0) := by
              rintro ⟨rfl, rfl⟩
              exact hmem hmove
            simp only [hij, hne, ↓reduceIte, Set.indicator_of_notMem hmem]
      simp_rw [hterm]
      rw [show (∑ i, ∑ j, if i = i0 ∧ j = j0 then G (Z (n + 1) ω) - G z else 0) =
        G (Z (n + 1) ω) - G z by simp [ite_and]]
      ring
  have hint : ∀ i j, Integrable (fun ω => if i = j then (0 : ℝ) else
      {ω | Z (n + 1) ω = moranMove N z i j}.indicator
        (fun _ => G (moranMove N z i j) - G z) ω) (P.restrict (moranPastEvent N Z n past z)) := by
    intro i j
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      exact integrable_zero _ _ _
    · simp only [hij, ↓reduceIte]
      exact (integrable_const _).indicator (hA i j)
  have hval : ∀ i j, ∫ ω in moranPastEvent N Z n past z, (if i = j then (0 : ℝ) else
      {ω | Z (n + 1) ω = moranMove N z i j}.indicator
        (fun _ => G (moranMove N z i j) - G z) ω) ∂P =
      if i = j then 0 else moranTransProb N f Q m lam z i j *
        P.real (moranPastEvent N Z n past z) * (G (moranMove N z i j) - G z) := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, ↓reduceIte]
      rw [integral_indicator_const _ (hA i j), measureReal_restrict_apply (hA i j), smul_eq_mul,
        hchain.2.2.1 n past z i j hij]
  rw [setIntegral_congr_ae hH hpt, integral_add (integrable_const _)
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j),
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j,
    setIntegral_const, smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hval i j]
  split_ifs <;> ring

/-! ### The drift of the rescaled chain is Eigen's field -/

/-- The centred increment of the rescaled chain from state `a` to state `b`. -/
private noncomputable def incrV (N : ℕ) (f : Fin N → ℝ) (Q : Fin N → Fin N → ℝ) (m : ℕ)
    (lam : ℝ) (a b : Fin N → ℕ) : Fin N → ℝ :=
  scaledCount N m b - scaledCount N m a -
    (1 / (lam * m)) • eigenField N f Q (scaledCount N m a)

private lemma incrV_apply (f : Fin N → ℝ) (Q : Fin N → Fin N → ℝ) (m : ℕ) (lam : ℝ)
    (a b : Fin N → ℕ) (l : Fin N) :
    incrV N f Q m lam a b l = (b l : ℝ) / m - (a l : ℝ) / m -
      1 / (lam * m) * eigenField N f Q (scaledCount N m a) l := by
  simp [incrV, scaledCount]

private lemma drift_incrV {f : Fin N → ℝ} {Q : Fin N → Fin N → ℝ}
    (hQstoch : ∀ i, ∑ j, Q i j = 1) {m : ℕ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {z : Fin N → ℕ}
    (hz : ∑ i, z i = m) (l : Fin N) :
    incrV N f Q m lam z z l + ∑ i, ∑ j, (if i = j then 0 else
      moranTransProb N f Q m lam z i j *
        (incrV N f Q m lam z (moranMove N z i j) l - incrV N f Q m lam z z l)) = 0 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  set c : ℝ := 1 / (lam * m) with hc
  set g : Fin N → ℝ := fun j => ∑ k, f k * Q k j * (z k : ℝ) with hg
  set S : ℝ := ∑ k, f k * (z k : ℝ) with hS
  have ha : ∑ i, (z i : ℝ) / m = 1 := scaledCount_sum hm hz
  have hp : ∀ i j, moranTransProb N f Q m lam z i j = (z i : ℝ) / m * (c * g j) := fun i j => rfl
  have hstep : ∀ i j, (if i = j then 0 else moranTransProb N f Q m lam z i j *
      (incrV N f Q m lam z (moranMove N z i j) l - incrV N f Q m lam z z l)) =
      (z i : ℝ) / m * (c * g j) * ((if l = j then 1 else 0) - (if l = i then 1 else 0)) / m := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp only [hij, ↓reduceIte]
      rw [hp]
      by_cases hzi : z i = 0
      · simp [hzi]
      · rw [incrV_apply, incrV_apply, cast_moranMove hij (Nat.one_le_iff_ne_zero.2 hzi)]
        field_simp
        ring
  have hgsum : ∑ j, g j = S := by
    simp only [hg, hS]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hQstoch, mul_one]
  have hF : eigenField N f Q (scaledCount N m z) l = g l / m - (z l : ℝ) / m * (S / m) := by
    simp only [eigenField, scaledCount, hg, hS, Finset.sum_div]
    congr 1
    · exact Finset.sum_congr rfl fun k _ => by ring
    · congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
  have hD : ∑ i, ∑ j, (z i : ℝ) / m * (c * g j) *
      ((if l = j then 1 else 0) - (if l = i then 1 else 0)) / m =
      (c * g l - (z l : ℝ) / m * (c * S)) / m := by
    have h1 : ∀ i, ∑ j, (z i : ℝ) / m * (c * g j) *
        ((if l = j then 1 else 0) - (if l = i then 1 else 0)) / m =
        ((z i : ℝ) / m * (c * g l) - (if l = i then (z i : ℝ) / m * (c * S) else 0)) / m := by
      intro i
      rw [← Finset.sum_div]
      congr 1
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      congr 1
      split_ifs
      · rw [← Finset.mul_sum, ← Finset.mul_sum, hgsum]
      · simp
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.sum_div, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ha, one_mul, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hstep i j, hD,
    incrV_apply, hF, hc]
  have hl : lam ≠ 0 := hlam.ne'
  field_simp
  ring


/-! ### Second moments of the martingale part -/

/-- The martingale part of the rescaled chain after `k` steps. -/
private noncomputable def mart (N : ℕ) (f : Fin N → ℝ) (Q : Fin N → Fin N → ℝ) (m : ℕ)
    (lam : ℝ) (Z : ℕ → Ω → (Fin N → ℕ)) (k : ℕ) (ω : Ω) : Fin N → ℝ :=
  ∑ j ∈ Finset.range k, incrV N f Q m lam (Z j ω) (Z (j + 1) ω)

omit [MeasurableSpace Ω] in
private lemma mart_apply (f : Fin N → ℝ) (Q : Fin N → Fin N → ℝ) (m : ℕ) (lam : ℝ)
    (Z : ℕ → Ω → (Fin N → ℕ)) (k : ℕ) (ω : Ω) (l : Fin N) :
    mart N f Q m lam Z k ω l =
      ∑ j ∈ Finset.range k, incrV N f Q m lam (Z j ω) (Z (j + 1) ω) l := by
  simp [mart, Finset.sum_apply]

private lemma measurable_incrV_comp (f : Fin N → ℝ) (Q : Fin N → Fin N → ℝ) (m : ℕ) (lam : ℝ)
    {Z : ℕ → Ω → (Fin N → ℕ)} (hZ : ∀ n, Measurable (Z n)) (j : ℕ) (l : Fin N) :
    Measurable fun ω => incrV N f Q m lam (Z j ω) (Z (j + 1) ω) l := by
  have e : (fun ω => incrV N f Q m lam (Z j ω) (Z (j + 1) ω) l) = fun ω =>
      (fun b : Fin N → ℕ => (b l : ℝ) / m) (Z (j + 1) ω) -
        (fun a : Fin N → ℕ => (a l : ℝ) / m +
          1 / (lam * m) * eigenField N f Q (scaledCount N m a) l) (Z j ω) := by
    funext ω
    simp only [incrV_apply]
    ring
  rw [e]
  exact ((measurable_of_countable (fun b : Fin N → ℕ => (b l : ℝ) / m)).comp (hZ (j + 1))).sub
    ((measurable_of_countable (fun a : Fin N → ℕ => (a l : ℝ) / m +
      1 / (lam * m) * eigenField N f Q (scaledCount N m a) l)).comp (hZ j))

private lemma measurable_mart_apply (f : Fin N → ℝ) (Q : Fin N → Fin N → ℝ) (m : ℕ) (lam : ℝ)
    {Z : ℕ → Ω → (Fin N → ℕ)} (hZ : ∀ n, Measurable (Z n)) (k : ℕ) (l : Fin N) :
    Measurable fun ω => mart N f Q m lam Z k ω l := by
  simp only [mart_apply]
  exact Finset.measurable_fun_sum _ fun j _ => measurable_incrV_comp f Q m lam hZ j l

private lemma integrable_of_abs_le {P : Measure Ω} [IsFiniteMeasure P] {g : Ω → ℝ}
    (hg : Measurable g) (C : ℝ) (h : ∀ ω, |g ω| ≤ C) : Integrable g P :=
  Integrable.of_bound hg.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h ω)

private lemma abs_incrV_le_aux {f : Fin N → ℝ} {Q : Fin N → Fin N → ℝ} {lam : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hQnn : ∀ i j, 0 ≤ Q i j) (hQstoch : ∀ i, ∑ j, Q i j = 1)
    (hlam : ∀ i, f i ≤ lam) (hlampos : 0 < lam) {m : ℕ} (hm : 0 < m) {a b : Fin N → ℕ}
    (ha : ∑ i, a i = m) (l : Fin N) {D : ℝ} (hD : |(b l : ℝ) - a l| ≤ D) :
    |incrV N f Q m lam a b l| ≤ D / m + 1 / m := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hw := abs_le.1 (abs_eigenField_le hf hQnn hQstoch hlam (scaledCount_nonneg m a)
    (scaledCount_sum hm ha) l)
  have hD' := abs_le.1 hD
  set w := eigenField N f Q (scaledCount N m a) l
  have hc : 0 < 1 / (lam * m) := by positivity
  have hcl : 1 / (lam * m) * lam = 1 / m := by field_simp
  have h1 : 1 / (lam * m) * w ≤ 1 / m := by
    rw [← hcl]; exact mul_le_mul_of_nonneg_left hw.2 hc.le
  have h2 : -(1 / m) ≤ 1 / (lam * m) * w := by
    rw [← hcl, ← mul_neg]; exact mul_le_mul_of_nonneg_left hw.1 hc.le
  rw [incrV_apply, abs_le]
  have e1 : (b l : ℝ) / m - a l / m = ((b l : ℝ) - a l) / m := by ring
  have e2 : ((b l : ℝ) - a l) / m ≤ D / m := div_le_div_of_nonneg_right hD'.2 hmr.le
  have e3 : -D / m ≤ ((b l : ℝ) - a l) / m := div_le_div_of_nonneg_right hD'.1 hmr.le
  rw [neg_div] at e3
  constructor <;> linarith

private lemma abs_incrV_le_two {f : Fin N → ℝ} {Q : Fin N → Fin N → ℝ} {lam : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hQnn : ∀ i j, 0 ≤ Q i j) (hQstoch : ∀ i, ∑ j, Q i j = 1)
    (hlam : ∀ i, f i ≤ lam) (hlampos : 0 < lam) {m : ℕ} (hm : 0 < m) {a b : Fin N → ℕ}
    (ha : ∑ i, a i = m) (hb : ∑ i, b i = m) (l : Fin N) :
    |incrV N f Q m lam a b l| ≤ 2 := by
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hal := coord_le_of_sum ha l
  have hbl := coord_le_of_sum hb l
  have hD : |(b l : ℝ) - a l| ≤ m := by
    rw [abs_le]
    constructor
    · have : (a l : ℝ) ≤ m := by exact_mod_cast hal
      linarith [(Nat.cast_nonneg (b l) : (0 : ℝ) ≤ b l)]
    · have : (b l : ℝ) ≤ m := by exact_mod_cast hbl
      linarith [(Nat.cast_nonneg (a l) : (0 : ℝ) ≤ a l)]
  have h := abs_incrV_le_aux hf hQnn hQstoch hlam hlampos hm ha l hD
  have e1 : (m : ℝ) / m = 1 := div_self (by positivity)
  have e2 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hmr
  linarith

private lemma abs_incrV_le_of_step {f : Fin N → ℝ} {Q : Fin N → Fin N → ℝ} {lam : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hQnn : ∀ i j, 0 ≤ Q i j) (hQstoch : ∀ i, ∑ j, Q i j = 1)
    (hlam : ∀ i, f i ≤ lam) (hlampos : 0 < lam) {m : ℕ} (hm : 0 < m) {a b : Fin N → ℕ}
    (ha : ∑ i, a i = m) (hstep : b = a ∨ ∃ i j : Fin N, i ≠ j ∧ b = moranMove N a i j)
    (l : Fin N) : |incrV N f Q m lam a b l| ≤ 2 / m := by
  have hD : |(b l : ℝ) - a l| ≤ 1 := by
    have hn : b l ≤ a l + 1 ∧ a l ≤ b l + 1 := by
      rcases hstep with rfl | ⟨i, j, hij, rfl⟩
      · omega
      · rw [moranMove_apply hij]
        split_ifs with h1 h2 <;> subst_vars <;> omega
    rw [abs_le]
    constructor
    · have : (a l : ℝ) ≤ b l + 1 := by exact_mod_cast hn.2
      linarith
    · have : (b l : ℝ) ≤ a l + 1 := by exact_mod_cast hn.1
      linarith
  have h := abs_incrV_le_aux hf hQnn hQstoch hlam hlampos hm ha l hD
  have e : 1 / (m : ℝ) + 1 / m = 2 / m := by ring
  linarith

omit [MeasurableSpace Ω] in
private lemma abs_mart_le {f : Fin N → ℝ} {Q : Fin N → Fin N → ℝ} {lam : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hQnn : ∀ i j, 0 ≤ Q i j) (hQstoch : ∀ i, ∑ j, Q i j = 1)
    (hlam : ∀ i, f i ≤ lam) (hlampos : 0 < lam) {m : ℕ} (hm : 0 < m)
    {Z : ℕ → Ω → (Fin N → ℕ)} (hsum : ∀ n ω, ∑ i, Z n ω i = m) (k : ℕ) (ω : Ω) (l : Fin N) :
    |mart N f Q m lam Z k ω l| ≤ 2 * k := by
  rw [mart_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Finset.range k, |incrV N f Q m lam (Z j ω) (Z (j + 1) ω) l|
      ≤ ∑ _j ∈ Finset.range k, (2 : ℝ) := Finset.sum_le_sum fun j _ =>
        abs_incrV_le_two hf hQnn hQstoch hlam hlampos hm (hsum j ω) (hsum (j + 1) ω) l
    _ = 2 * k := by simp [mul_comm]

private lemma integral_mart_mul_incrV {f : Fin N → ℝ} {Q : Fin N → Fin N → ℝ} {lam : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hQnn : ∀ i j, 0 ≤ Q i j) (hQstoch : ∀ i, ∑ j, Q i j = 1)
    (hlam : ∀ i, f i ≤ lam) (hlampos : 0 < lam) {m : ℕ} (hm : 0 < m)
    {Z : ℕ → Ω → (Fin N → ℕ)} {P : Measure Ω} [IsFiniteMeasure P]
    (hchain : IsMoranChain N f Q m lam Z P) (k : ℕ) (l : Fin N) :
    ∫ ω, mart N f Q m lam Z k ω l * incrV N f Q m lam (Z k ω) (Z (k + 1) ω) l ∂P = 0 := by
  have hZ := hchain.2.1
  have hcover : (⋃ p : (Fin k → (Fin N → ℕ)) × (Fin N → ℕ),
      moranPastEvent N Z k p.1 p.2) = Set.univ :=
    Set.eq_univ_of_forall fun ω =>
      Set.mem_iUnion.2 ⟨(fun j => Z j.val ω, Z k ω), fun j => rfl, rfl⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun p : (Fin k → (Fin N → ℕ)) × (Fin N → ℕ) =>
      moranPastEvent N Z k p.1 p.2) := by
    intro p q hpq
    refine Set.disjoint_left.2 fun ω hp hq => hpq ?_
    exact Prod.ext (funext fun j => (hp.1 j).symm.trans (hq.1 j)) (hp.2.symm.trans hq.2)
  have hint : Integrable (fun ω => mart N f Q m lam Z k ω l *
      incrV N f Q m lam (Z k ω) (Z (k + 1) ω) l) P := by
    refine integrable_of_abs_le ((measurable_mart_apply f Q m lam hZ k l).mul
      (measurable_incrV_comp f Q m lam hZ k l)) (2 * k * 2) fun ω => ?_
    rw [abs_mul]
    exact mul_le_mul (abs_mart_le hf hQnn hQstoch hlam hlampos hm hchain.1 k ω l)
      (abs_incrV_le_two hf hQnn hQstoch hlam hlampos hm (hchain.1 k ω) (hchain.1 (k + 1) ω) l)
      (abs_nonneg _) (by positivity)
  rw [← setIntegral_univ, ← hcover,
    integral_iUnion (s := fun p : (Fin k → (Fin N → ℕ)) × (Fin N → ℕ) =>
      moranPastEvent N Z k p.1 p.2) (fun p => measurableSet_pastEvent hZ k p.1 p.2) hdisj
      hint.integrableOn]
  refine (tsum_congr fun p => ?_).trans tsum_zero
  obtain ⟨past, z⟩ := p
  rcases Set.eq_empty_or_nonempty (moranPastEvent N Z k past z) with hE | ⟨ω0, hω0⟩
  · simp only [hE, Measure.restrict_empty, integral_zero_measure]
  · have hz : ∑ i, z i = m := by rw [← hω0.2]; exact hchain.1 k ω0
    have hconst : Set.EqOn (fun ω => mart N f Q m lam Z k ω l *
        incrV N f Q m lam (Z k ω) (Z (k + 1) ω) l)
        (fun ω => mart N f Q m lam Z k ω0 l * incrV N f Q m lam z (Z (k + 1) ω) l)
        (moranPastEvent N Z k past z) := by
      intro ω hω
      have hZeq : ∀ j ≤ k, Z j ω = Z j ω0 := by
        intro j hj
        rcases hj.lt_or_eq with hj | rfl
        · exact (hω.1 ⟨j, hj⟩).trans (hω0.1 ⟨j, hj⟩).symm
        · exact hω.2.trans hω0.2.symm
      simp only
      rw [hω.2, mart_apply, mart_apply]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      rw [hZeq j hj'.le, hZeq (j + 1) hj']
    have hgen := setIntegral_pastEvent_next hchain k past z hz
      (fun c => incrV N f Q m lam z c l)
    simp only [drift_incrV hQstoch hm hlampos hz l, mul_zero] at hgen
    rw [setIntegral_congr_fun (measurableSet_pastEvent hZ k past z) hconst, integral_const_mul,
      hgen, mul_zero]

private lemma integral_mart_sq_le {f : Fin N → ℝ} {Q : Fin N → Fin N → ℝ} {lam : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hQnn : ∀ i j, 0 ≤ Q i j) (hQstoch : ∀ i, ∑ j, Q i j = 1)
    (hlam : ∀ i, f i ≤ lam) (hlampos : 0 < lam) {m : ℕ} (hm : 0 < m)
    {Z : ℕ → Ω → (Fin N → ℕ)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hchain : IsMoranChain N f Q m lam Z P) (l : Fin N) (k : ℕ) :
    ∫ ω, (mart N f Q m lam Z k ω l) ^ 2 ∂P ≤ 4 * k / (m : ℝ) ^ 2 := by
  have hZ := hchain.2.1
  induction k with
  | zero => simp [mart_apply]
  | succ k ih =>
    have hsplit : ∀ ω, (mart N f Q m lam Z (k + 1) ω l) ^ 2 =
        (mart N f Q m lam Z k ω l) ^ 2 + 2 * (mart N f Q m lam Z k ω l *
          incrV N f Q m lam (Z k ω) (Z (k + 1) ω) l) +
          (incrV N f Q m lam (Z k ω) (Z (k + 1) ω) l) ^ 2 := by
      intro ω
      rw [mart_apply, Finset.sum_range_succ, ← mart_apply]
      ring
    have hM := measurable_mart_apply f Q m lam hZ k l
    have hI := measurable_incrV_comp f Q m lam hZ k l
    have hMb := abs_mart_le hf hQnn hQstoch hlam hlampos hm hchain.1 k
    have hIb : ∀ ω, |incrV N f Q m lam (Z k ω) (Z (k + 1) ω) l| ≤ 2 := fun ω =>
      abs_incrV_le_two hf hQnn hQstoch hlam hlampos hm (hchain.1 k ω) (hchain.1 (k + 1) ω) l
    have i1 : Integrable (fun ω => (mart N f Q m lam Z k ω l) ^ 2) P :=
      integrable_of_abs_le (hM.pow_const 2) ((2 * k) ^ 2) fun ω => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMb ω l) 2
    have i2 : Integrable (fun ω => 2 * (mart N f Q m lam Z k ω l *
        incrV N f Q m lam (Z k ω) (Z (k + 1) ω) l)) P :=
      integrable_of_abs_le (measurable_const.mul (hM.mul hI)) (2 * (2 * k * 2)) fun ω => by
        rw [abs_mul, abs_mul, abs_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hMb ω l) (hIb ω) (abs_nonneg _)
          (by positivity)) zero_le_two
    have i3 : Integrable (fun ω => (incrV N f Q m lam (Z k ω) (Z (k + 1) ω) l) ^ 2) P :=
      integrable_of_abs_le (hI.pow_const 2) (2 ^ 2) fun ω => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hIb ω) 2
    have h3 : ∫ ω, (incrV N f Q m lam (Z k ω) (Z (k + 1) ω) l) ^ 2 ∂P ≤ 4 / (m : ℝ) ^ 2 := by
      calc ∫ ω, (incrV N f Q m lam (Z k ω) (Z (k + 1) ω) l) ^ 2 ∂P
          ≤ ∫ _ω, 4 / (m : ℝ) ^ 2 ∂P := by
            refine integral_mono_ae i3 (integrable_const _) ?_
            filter_upwards [ae_goodStep hchain k] with ω hω
            have h := abs_incrV_le_of_step hf hQnn hQstoch hlam hlampos hm (hchain.1 k ω) hω l
            calc (incrV N f Q m lam (Z k ω) (Z (k + 1) ω) l) ^ 2
                = |incrV N f Q m lam (Z k ω) (Z (k + 1) ω) l| ^ 2 := (sq_abs _).symm
              _ ≤ (2 / (m : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
              _ = 4 / (m : ℝ) ^ 2 := by ring
        _ = 4 / (m : ℝ) ^ 2 := by simp
    simp_rw [hsplit]
    have i12 : Integrable (fun ω => (mart N f Q m lam Z k ω l) ^ 2 + 2 * (mart N f Q m lam Z k ω l *
        incrV N f Q m lam (Z k ω) (Z (k + 1) ω) l)) P := i1.add i2
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul,
      integral_mart_mul_incrV hf hQnn hQstoch hlam hlampos hm hchain k l, mul_zero, add_zero]
    push_cast
    calc (∫ ω, (mart N f Q m lam Z k ω l) ^ 2 ∂P) +
          ∫ ω, (incrV N f Q m lam (Z k ω) (Z (k + 1) ω) l) ^ 2 ∂P
        ≤ 4 * k / (m : ℝ) ^ 2 + 4 / (m : ℝ) ^ 2 := add_le_add ih h3
      _ = 4 * (k + 1) / (m : ℝ) ^ 2 := by ring

private lemma prob_abs_mart_ge {f : Fin N → ℝ} {Q : Fin N → Fin N → ℝ} {lam : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hQnn : ∀ i j, 0 ≤ Q i j) (hQstoch : ∀ i, ∑ j, Q i j = 1)
    (hlam : ∀ i, f i ≤ lam) (hlampos : 0 < lam) {m : ℕ} (hm : 0 < m)
    {Z : ℕ → Ω → (Fin N → ℕ)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hchain : IsMoranChain N f Q m lam Z P) (l : Fin N) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ |mart N f Q m lam Z k ω l|} ≤ 4 * k / (m : ℝ) ^ 2 / ε ^ 2 := by
  have hZ := hchain.2.1
  have hMb := abs_mart_le hf hQnn hQstoch hlam hlampos hm hchain.1 k
  have hint : Integrable (fun ω => (mart N f Q m lam Z k ω l) ^ 2) P :=
    integrable_of_abs_le ((measurable_mart_apply f Q m lam hZ k l).pow_const 2) ((2 * k) ^ 2)
      fun ω => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hMb ω l) 2
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => sq_nonneg (mart N f Q m lam Z k ω l)) hint (ε ^ 2)
  have hsub : {ω | ε ≤ |mart N f Q m lam Z k ω l|} ⊆
      {ω | ε ^ 2 ≤ (mart N f Q m lam Z k ω l) ^ 2} := fun ω hω => by
    have hω' : ε ≤ |mart N f Q m lam Z k ω l| := hω
    change ε ^ 2 ≤ (mart N f Q m lam Z k ω l) ^ 2
    calc ε ^ 2 ≤ |mart N f Q m lam Z k ω l| ^ 2 := pow_le_pow_left₀ hε.le hω' 2
      _ = (mart N f Q m lam Z k ω l) ^ 2 := sq_abs _
  have hsq := integral_mart_sq_le hf hQnn hQstoch hlam hlampos hm hchain l k
  rw [le_div_iff₀ (by positivity)]
  calc P.real {ω | ε ≤ |mart N f Q m lam Z k ω l|} * ε ^ 2
      ≤ P.real {ω | ε ^ 2 ≤ (mart N f Q m lam Z k ω l) ^ 2} * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (measureReal_mono hsub) (sq_nonneg _)
    _ ≤ 4 * k / (m : ℝ) ^ 2 := by linarith


/-! ### A maximal inequality on a coarse grid -/

private lemma prob_exists_mart_gt {f : Fin N → ℝ} {Q : Fin N → Fin N → ℝ} {lam : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hQnn : ∀ i j, 0 ≤ Q i j) (hQstoch : ∀ i, ∑ j, Q i j = 1)
    (hlam : ∀ i, f i ≤ lam) (hlampos : 0 < lam) {m : ℕ} (hm : 0 < m)
    {Z : ℕ → Ω → (Fin N → ℕ)} {P : Measure Ω} [IsProbabilityMeasure P]
    (hchain : IsMoranChain N f Q m lam Z P) {η T : ℝ} (hη : 0 < η) (hT : 0 ≤ T) (K : ℕ)
    (hK : (K : ℝ) ≤ lam * m * T) :
    P.real {ω | ∃ k ≤ K, η < ‖mart N f Q m lam Z k ω‖} ≤
      N * (4 * lam * T / η + 1) * (16 * lam * T / η ^ 2) / m := by
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set s : ℕ := ⌊η * m / 4⌋₊ + 1 with hs_def
  have hs : 0 < s := Nat.succ_pos _
  have hs_lt : η * m / 4 < s := by
    rw [hs_def]
    push_cast
    exact Nat.lt_floor_add_one _
  have hs_le : ((s - 1 : ℕ) : ℝ) ≤ η * m / 4 := by
    rw [hs_def, Nat.add_sub_cancel]
    exact Nat.floor_le (by positivity)
  have hBad0 : P.real {ω | ¬ ∀ n, ω ∈ goodStep Z n (Z n ω)} = 0 := by
    rw [measureReal_eq_zero_iff]
    have := ae_all_iff.2 fun n => ae_goodStep hchain n
    rwa [ae_iff] at this
  have hsub : {ω | ∃ k ≤ K, η < ‖mart N f Q m lam Z k ω‖} ⊆
      {ω | ¬ ∀ n, ω ∈ goodStep Z n (Z n ω)} ∪
        ⋃ l ∈ (Finset.univ : Finset (Fin N)), ⋃ q ∈ Finset.range (K / s + 1),
          {ω | η / 2 ≤ |mart N f Q m lam Z (s * q) ω l|} := by
    rintro ω ⟨k, hk, hgt⟩
    by_cases hgood : ∀ n, ω ∈ goodStep Z n (Z n ω)
    · right
      obtain ⟨l, hl⟩ : ∃ l, η < |mart N f Q m lam Z k ω l| := by
        by_contra hcon
        simp only [not_exists, not_lt] at hcon
        exact absurd ((pi_norm_le_iff_of_nonneg hη.le).2 fun l =>
          (Real.norm_eq_abs _).trans_le (hcon l)) (not_le.2 hgt)
      have hgk : s * (k / s) ≤ k := Nat.mul_div_le k s
      have hrem : k - s * (k / s) ≤ s - 1 := by
        have h1 := Nat.mod_lt k hs
        have h2 := Nat.mod_add_div k s
        omega
      have hdiff : |mart N f Q m lam Z k ω l - mart N f Q m lam Z (s * (k / s)) ω l| ≤
          η / 2 := by
        rw [mart_apply, mart_apply, ← Finset.sum_range_add_sum_Ico _ hgk, add_sub_cancel_left]
        calc |∑ j ∈ Finset.Ico (s * (k / s)) k, incrV N f Q m lam (Z j ω) (Z (j + 1) ω) l|
            ≤ ∑ j ∈ Finset.Ico (s * (k / s)) k,
                |incrV N f Q m lam (Z j ω) (Z (j + 1) ω) l| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j ∈ Finset.Ico (s * (k / s)) k, 2 / (m : ℝ) := Finset.sum_le_sum fun j _ =>
                abs_incrV_le_of_step hf hQnn hQstoch hlam hlampos hm (hchain.1 j ω) (hgood j) l
          _ = ((k - s * (k / s) : ℕ) : ℝ) * (2 / m) := by
                rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          _ ≤ (η * m / 4) * (2 / m) :=
                mul_le_mul_of_nonneg_right ((Nat.cast_le.2 hrem).trans hs_le) (by positivity)
          _ = η / 2 := by field_simp; ring
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.mem_univ, Finset.mem_range,
        exists_true_left]
      refine ⟨l, k / s, Nat.lt_succ_of_le (Nat.div_le_div_right hk), ?_⟩
      have := abs_sub_abs_le_abs_sub (mart N f Q m lam Z k ω l)
        (mart N f Q m lam Z (s * (k / s)) ω l)
      linarith
    · left
      exact hgood
  have hterm : ∀ l, ∀ q ∈ Finset.range (K / s + 1),
      P.real {ω | η / 2 ≤ |mart N f Q m lam Z (s * q) ω l|} ≤ 16 * K / (m ^ 2 * η ^ 2) := by
    intro l q hq
    have hsq : s * q ≤ K := by
      have := Finset.mem_range.1 hq
      calc s * q ≤ s * (K / s) := Nat.mul_le_mul_left _ (Nat.lt_succ_iff.1 this)
        _ ≤ K := Nat.mul_div_le K s
    refine (prob_abs_mart_ge hf hQnn hQstoch hlam hlampos hm hchain l (s * q)
      (half_pos hη)).trans ?_
    have : ((s * q : ℕ) : ℝ) ≤ K := by exact_mod_cast hsq
    calc 4 * ((s * q : ℕ) : ℝ) / (m : ℝ) ^ 2 / (η / 2) ^ 2
        ≤ 4 * K / (m : ℝ) ^ 2 / (η / 2) ^ 2 := by gcongr
      _ = 16 * K / (m ^ 2 * η ^ 2) := by field_simp; ring
  have hcount : ((K / s + 1 : ℕ) : ℝ) ≤ 4 * lam * T / η + 1 := by
    have h1 : ((K / s : ℕ) : ℝ) ≤ (K : ℝ) / s := Nat.cast_div_le
    have h2 : (K : ℝ) / s ≤ lam * m * T / (η * m / 4) := by
      calc (K : ℝ) / s ≤ lam * m * T / s := by gcongr
        _ ≤ lam * m * T / (η * m / 4) := by gcongr
    have h3 : lam * m * T / (η * m / 4) = 4 * lam * T / η := by field_simp
    push_cast
    linarith
  calc P.real {ω | ∃ k ≤ K, η < ‖mart N f Q m lam Z k ω‖}
      ≤ P.real ({ω | ¬ ∀ n, ω ∈ goodStep Z n (Z n ω)} ∪
        ⋃ l ∈ (Finset.univ : Finset (Fin N)), ⋃ q ∈ Finset.range (K / s + 1),
          {ω | η / 2 ≤ |mart N f Q m lam Z (s * q) ω l|}) := measureReal_mono hsub
    _ ≤ P.real {ω | ¬ ∀ n, ω ∈ goodStep Z n (Z n ω)} +
        P.real (⋃ l ∈ (Finset.univ : Finset (Fin N)), ⋃ q ∈ Finset.range (K / s + 1),
          {ω | η / 2 ≤ |mart N f Q m lam Z (s * q) ω l|}) := measureReal_union_le _ _
    _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin N)), P.real (⋃ q ∈ Finset.range (K / s + 1),
          {ω | η / 2 ≤ |mart N f Q m lam Z (s * q) ω l|}) := by
        rw [hBad0, zero_add]
        exact measureReal_biUnion_finset_le _ _
    _ ≤ ∑ l ∈ (Finset.univ : Finset (Fin N)), ∑ q ∈ Finset.range (K / s + 1),
          P.real {ω | η / 2 ≤ |mart N f Q m lam Z (s * q) ω l|} :=
        Finset.sum_le_sum fun l _ => measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _l ∈ (Finset.univ : Finset (Fin N)), ∑ _q ∈ Finset.range (K / s + 1),
          16 * (K : ℝ) / (m ^ 2 * η ^ 2) :=
        Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun q hq => hterm l q hq
    _ = N * ((K / s + 1 : ℕ) : ℝ) * (16 * K / (m ^ 2 * η ^ 2)) := by
        rw [Finset.sum_const, Finset.sum_const, Finset.card_range, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
        ring
    _ ≤ N * (4 * lam * T / η + 1) * (16 * (lam * m * T) / (m ^ 2 * η ^ 2)) := by gcongr
    _ = N * (4 * lam * T / η + 1) * (16 * lam * T / η ^ 2) / m := by field_simp


/-! ### Deterministic estimates: Lipschitz field, discrete Gronwall, Euler steps -/

omit [MeasurableSpace Ω] in
private lemma norm_eigenField_sub_le {f : Fin N → ℝ} {Q : Fin N → Fin N → ℝ} {lam : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hQnn : ∀ i j, 0 ≤ Q i j) (hQstoch : ∀ i, ∑ j, Q i j = 1)
    (hlam : ∀ i, f i ≤ lam) (hlampos : 0 < lam) {R : ℝ} (hR : 0 ≤ R) {y y' : Fin N → ℝ}
    (hy : ‖y‖ ≤ R) (hy' : ‖y'‖ ≤ R) :
    ‖eigenField N f Q y - eigenField N f Q y'‖ ≤ N * lam * (1 + 2 * R) * ‖y - y'‖ := by
  have hd0 : 0 ≤ ‖y - y'‖ := norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply]
  have hd : ∀ k, |y k - y' k| ≤ ‖y - y'‖ := fun k => by
    have := norm_le_pi_norm (y - y') k
    rwa [Real.norm_eq_abs, Pi.sub_apply] at this
  have hyk : ∀ k, |y k| ≤ R := fun k => by
    have := norm_le_pi_norm y k
    rw [Real.norm_eq_abs] at this
    linarith
  have hy'k : ∀ k, |y' k| ≤ R := fun k => by
    have := norm_le_pi_norm y' k
    rw [Real.norm_eq_abs] at this
    linarith
  have hfk : ∀ k, |f k| ≤ lam := fun k => by rw [abs_of_nonneg (hf k)]; exact hlam k
  have hsum : ∀ (c w : Fin N → ℝ) (W : ℝ), (∀ k, |c k| ≤ lam) → (∀ k, |w k| ≤ W) →
      |∑ k, c k * w k| ≤ N * lam * W := by
    intro c w W hc hw
    calc |∑ k, c k * w k| ≤ ∑ k, |c k * w k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin N, lam * W := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          exact mul_le_mul (hc k) (hw k) (abs_nonneg _) hlampos.le
      _ = N * lam * W := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have A := hsum (fun k => f k * Q k l) (fun k => y k - y' k) _ (fun k => by
    rw [abs_mul, abs_of_nonneg (hQnn k l)]
    calc |f k| * Q k l ≤ lam * 1 :=
          mul_le_mul (hfk k) (Q_le_one hQnn hQstoch k l) (hQnn k l) hlampos.le
      _ = lam := mul_one lam) hd
  have B := hsum f y R hfk hyk
  have C := hsum f (fun k => y k - y' k) _ hfk hd
  have key : eigenField N f Q y l - eigenField N f Q y' l =
      ∑ k, (f k * Q k l) * (y k - y' k) -
        ((y l - y' l) * ∑ k, f k * y k + y' l * ∑ k, f k * (y k - y' k)) := by
    simp only [eigenField, mul_sub, Finset.sum_sub_distrib]
    ring
  have B1 : |(y l - y' l) * ∑ k, f k * y k| ≤ ‖y - y'‖ * (N * lam * R) := by
    rw [abs_mul]; exact mul_le_mul (hd l) B (abs_nonneg _) hd0
  have B2 : |y' l * ∑ k, f k * (y k - y' k)| ≤ R * (N * lam * ‖y - y'‖) := by
    rw [abs_mul]; exact mul_le_mul (hy'k l) C (abs_nonneg _) hR
  rw [key]
  have a1 := abs_le.1 A
  have a2 := abs_le.1 B1
  have a3 := abs_le.1 B2
  rw [abs_le]
  constructor <;> nlinarith

private lemma discrete_gronwall {a : ℕ → ℝ} {A c : ℝ} (hc : 0 ≤ c) {K : ℕ}
    (h : ∀ k ≤ K, a k ≤ A + c * ∑ j ∈ Finset.range k, a j) :
    ∀ k ≤ K, a k ≤ A * (1 + c) ^ k := by
  have geom : ∀ k : ℕ, A + c * ∑ j ∈ Finset.range k, A * (1 + c) ^ j = A * (1 + c) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih]
      ring
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    calc a k ≤ A + c * ∑ j ∈ Finset.range k, a j := h k hk
      _ ≤ A + c * ∑ j ∈ Finset.range k, A * (1 + c) ^ j := by
        gcongr with j hj
        exact ih j (Finset.mem_range.1 hj) ((Finset.mem_range.1 hj).le.trans hk)
      _ = A * (1 + c) ^ k := geom k

omit [MeasurableSpace Ω] in
private lemma norm_ode_step_le {f : Fin N → ℝ} {Q : Fin N → Fin N → ℝ} {x : ℝ → Fin N → ℝ}
    (hx : ∀ t : ℝ, 0 ≤ t → ∀ i, HasDerivAt (fun s => x s i) (eigenField N f Q (x t) i) t)
    {T ρ dF : ℝ} (hρ : 0 ≤ ρ)
    (hdF : ∀ s ∈ Set.Icc 0 T, ∀ s' ∈ Set.Icc 0 T, dist s s' < dF →
      dist (eigenField N f Q (x s)) (eigenField N f Q (x s')) < ρ)
    {a h : ℝ} (ha : 0 ≤ a) (hh : 0 < h) (hhd : h < dF) (haT : a + h ≤ T) :
    ‖x (a + h) - x a - h • eigenField N f Q (x a)‖ ≤ h * ρ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
  have hcont : ContinuousOn (fun s => x s l) (Set.Icc a (a + h)) := fun s hs =>
    (hx s (ha.trans hs.1) l).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun s => x s l)
    (fun s => eigenField N f Q (x s) l) (by linarith : a < a + h) hcont
    (fun s hs => hx s (ha.trans hs.1.le) l)
  rw [add_sub_cancel_left] at hceq
  have hxe : x (a + h) l - x a l = h * eigenField N f Q (x c) l := by
    rw [hceq]
    field_simp
  rw [Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hxe, ← mul_sub,
    abs_mul, abs_of_pos hh]
  refine mul_le_mul_of_nonneg_left ?_ hh.le
  have hdist : dist c a < dF := by
    rw [Real.dist_eq, abs_of_pos (by linarith [hc.1])]
    linarith [hc.2]
  have hd := hdF c ⟨by linarith [hc.1], by linarith [hc.2]⟩ a ⟨ha, by linarith⟩ hdist
  have := dist_le_pi_dist (eigenField N f Q (x c)) (eigenField N f Q (x a)) l
  rw [Real.dist_eq] at this
  linarith

omit [MeasurableSpace Ω] in
/-- The deterministic core: on the event that the initial error and the martingale part are
small, the rescaled chain stays close to the solution at the grid times. -/
private lemma pathwise_bound {f : Fin N → ℝ} {Q : Fin N → Fin N → ℝ} {lam : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hQnn : ∀ i j, 0 ≤ Q i j) (hQstoch : ∀ i, ∑ j, Q i j = 1)
    (hlam : ∀ i, f i ≤ lam) (hlampos : 0 < lam) {m : ℕ} (hm : 0 < m)
    {x : ℝ → Fin N → ℝ}
    (hx : ∀ t : ℝ, 0 ≤ t → ∀ i, HasDerivAt (fun s => x s i) (eigenField N f Q (x t) i) t)
    {T R ρ dF η : ℝ} (hT : 0 ≤ T) (hR : 1 ≤ R) (hxR : ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ R)
    (hρ : 0 ≤ ρ) (hη : 0 ≤ η)
    (hdF : ∀ s ∈ Set.Icc 0 T, ∀ s' ∈ Set.Icc 0 T, dist s s' < dF →
      dist (eigenField N f Q (x s)) (eigenField N f Q (x s')) < ρ)
    (hhd : 1 / (lam * m) < dF) {z : ℕ → (Fin N → ℕ)} (hz : ∀ n, ∑ i, z n i = m) (K : ℕ)
    (hK : (K : ℝ) ≤ lam * m * T) (h0 : ‖scaledCount N m (z 0) - x 0‖ ≤ η)
    (hM : ∀ k ≤ K, ‖∑ j ∈ Finset.range k, incrV N f Q m lam (z j) (z (j + 1))‖ ≤ η) :
    ∀ k ≤ K, ‖scaledCount N m (z k) - x (k * (1 / (lam * m)))‖ ≤
      (2 * η + T * ρ) * Real.exp (N * lam * (1 + 2 * R) * T) := by
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = 1 / (lam * m) := ⟨_, rfl⟩
  rw [← hh] at hhd ⊢
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hpos : 0 < h := by rw [hh]; positivity
  have hKT : (K : ℝ) * h ≤ T := by
    rw [hh, ← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  have hR0 : 0 ≤ R := by linarith
  have hL0 : 0 ≤ N * lam * (1 + 2 * R) := by positivity
  have hincr : ∀ a b, incrV N f Q m lam a b = scaledCount N m b - scaledCount N m a -
      h • eigenField N f Q (scaledCount N m a) := by
    intro a b
    rw [hh]
    rfl
  have hid : ∀ k, scaledCount N m (z k) - x (k * h) =
      (scaledCount N m (z 0) - x 0) + ∑ j ∈ Finset.range k, incrV N f Q m lam (z j) (z (j + 1)) +
        h • ∑ j ∈ Finset.range k,
          (eigenField N f Q (scaledCount N m (z j)) - eigenField N f Q (x (j * h))) -
        ∑ j ∈ Finset.range k,
          (x (((j + 1 : ℕ) : ℝ) * h) - x (j * h) - h • eigenField N f Q (x (j * h))) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, smul_add, hincr]
      have e : scaledCount N m (z (k + 1)) - x (((k + 1 : ℕ) : ℝ) * h) =
          (scaledCount N m (z k) - x (k * h)) +
            (scaledCount N m (z (k + 1)) - scaledCount N m (z k) -
              h • eigenField N f Q (scaledCount N m (z k))) +
            h • (eigenField N f Q (scaledCount N m (z k)) - eigenField N f Q (x (k * h))) -
            (x (((k + 1 : ℕ) : ℝ) * h) - x (k * h) - h • eigenField N f Q (x (k * h))) := by
        rw [smul_sub]
        abel
      rw [e, ih]
      abel
  have hstep : ∀ k ≤ K, ‖scaledCount N m (z k) - x (k * h)‖ ≤ (2 * η + T * ρ) +
      h * (N * lam * (1 + 2 * R)) *
        ∑ j ∈ Finset.range k, ‖scaledCount N m (z j) - x (j * h)‖ := by
    intro k hk
    have hkT : (k : ℝ) * h ≤ T :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hpos.le) hKT
    have htj : ∀ j ∈ Finset.range k, (j : ℝ) * h ∈ Set.Icc 0 T ∧ ((j + 1 : ℕ) : ℝ) * h ≤ T := by
      intro j hj
      have hj1 : ((j + 1 : ℕ) : ℝ) * h ≤ k * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.1 hj) hpos.le
      have hj2 : (j : ℝ) * h ≤ ((j + 1 : ℕ) : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hpos.le
      exact ⟨⟨by positivity, by linarith⟩, by linarith⟩
    rw [hid k]
    have hF : ‖h • ∑ j ∈ Finset.range k,
        (eigenField N f Q (scaledCount N m (z j)) - eigenField N f Q (x (j * h)))‖ ≤
        h * (N * lam * (1 + 2 * R)) *
          ∑ j ∈ Finset.range k, ‖scaledCount N m (z j) - x (j * h)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hpos.le, mul_assoc]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) hpos.le
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j hj => norm_eigenField_sub_le hf hQnn hQstoch hlam hlampos hR0
        ((norm_scaledCount_le hm (hz j)).trans hR) (hxR _ (htj j hj).1)
    have hr : ‖∑ j ∈ Finset.range k,
        (x (((j + 1 : ℕ) : ℝ) * h) - x (j * h) - h • eigenField N f Q (x (j * h)))‖ ≤ T * ρ := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.range k,
            ‖x (((j + 1 : ℕ) : ℝ) * h) - x (j * h) - h • eigenField N f Q (x (j * h))‖
          ≤ ∑ _j ∈ Finset.range k, h * ρ := Finset.sum_le_sum fun j hj => by
            have e : (j : ℝ) * h + h = ((j + 1 : ℕ) : ℝ) * h := by push_cast; ring
            have := norm_ode_step_le hx hρ hdF (htj j hj).1.1 hpos hhd
              (by rw [e]; exact (htj j hj).2)
            rwa [e] at this
        _ = k * h * ρ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            ring
        _ ≤ T * ρ := mul_le_mul_of_nonneg_right hkT hρ
    have n1 := norm_sub_le ((scaledCount N m (z 0) - x 0) +
      ∑ j ∈ Finset.range k, incrV N f Q m lam (z j) (z (j + 1)) +
        h • ∑ j ∈ Finset.range k,
          (eigenField N f Q (scaledCount N m (z j)) - eigenField N f Q (x (j * h))))
      (∑ j ∈ Finset.range k,
          (x (((j + 1 : ℕ) : ℝ) * h) - x (j * h) - h • eigenField N f Q (x (j * h))))
    have n2 := norm_add₃_le (a := scaledCount N m (z 0) - x 0)
      (b := ∑ j ∈ Finset.range k, incrV N f Q m lam (z j) (z (j + 1)))
      (c := h • ∑ j ∈ Finset.range k,
          (eigenField N f Q (scaledCount N m (z j)) - eigenField N f Q (x (j * h))))
    linarith [hM k hk]
  intro k hk
  have hg := discrete_gronwall (a := fun k => ‖scaledCount N m (z k) - x (k * h)‖)
    (mul_nonneg hpos.le hL0) hstep k hk
  have hA : 0 ≤ 2 * η + T * ρ := by positivity
  have hkT : (k : ℝ) * h ≤ T :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hpos.le) hKT
  refine hg.trans (mul_le_mul_of_nonneg_left ?_ hA)
  calc (1 + h * (N * lam * (1 + 2 * R))) ^ k ≤ (Real.exp (h * (N * lam * (1 + 2 * R)))) ^ k :=
        pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (h * (N * lam * (1 + 2 * R)))]) k
    _ = Real.exp (k * (h * (N * lam * (1 + 2 * R)))) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (N * lam * (1 + 2 * R) * T) := by
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_right hkT hL0
        linarith

end Helpers

set_option linter.unusedVariables false in
/-- **Convergence of the Moran model to Eigen's quasispecies model (Dalmau, Theorem 3.1).**
With `N` genotypes of nonnegative fitnesses `f`, a stochastic mutation matrix `Q` and a
constant `λ` dominating the fitnesses, let each `Z m` be a Moran chain with population
size `m`, and let `x` solve Eigen's system from `x0`. If the rescaled initial counts
`Z m 0 / m` converge in probability to `x0`, then for every `δ > 0` and `T > 0` the
probability that the chain rescaled by `m` and run at `⌊λ m t⌋₊` steps deviates from `x`
by more than `δ` anywhere on `[0, T]` tends to zero as `m → ∞`: Eigen's deterministic
dynamics is the infinite-population limit of the Moran model, with time measured in units
of `λ m` Moran steps.

The source's "`Z_0/m → x^0`" is read as convergence in probability, the standard
hypothesis for density-dependent Markov-chain limits; positivity of `λ` is presupposed by
the division by `λ m` in the transition probabilities, alongside the source's `λ ≥ max f`.
The chains for all `m` share one probability space; the conclusion involves only their marginal
laws.

Source: J. Dalmau, "Convergence of a Moran model to Eigen's quasispecies model",
arXiv:1404.2133 (2014), Theorem 3.1, https://doi.org/10.48550/arXiv.1404.2133. Published
version: Journal of Theoretical Biology 420 (2017), 36–40,
https://doi.org/10.1016/j.jtbi.2017.02.035; locators refer to the arXiv version. -/
public theorem tendsto_moran_quasispecies
    {N : ℕ} (f : Fin N → ℝ) (Q : Fin N → Fin N → ℝ)
    (hf : ∀ i, 0 ≤ f i)
    (hQnn : ∀ i j, 0 ≤ Q i j) (hQstoch : ∀ i, ∑ j, Q i j = 1)
    (lam : ℝ) (hlam : ∀ i, f i ≤ lam) (hlampos : 0 < lam)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : ℕ → ℕ → Ω → (Fin N → ℕ))
    (hchain : ∀ m : ℕ, 0 < m → IsMoranChain N f Q m lam (Z m) P)
    (x0 : Fin N → ℝ) (hx0 : (∀ i, 0 ≤ x0 i) ∧ ∑ i, x0 i = 1)
    (hinit : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun m => P.real {ω | ε < ‖scaledCount N m (Z m 0 ω) - x0‖}) atTop (𝓝 0))
    (x : ℝ → Fin N → ℝ) (hxsol : IsEigenSolution N f Q x0 x)
    (δ : ℝ) (hδ : 0 < δ) (T : ℝ) (hT : 0 < T) :
    Tendsto (fun m => P.real (moranExceedEvent N (Z m) x m lam δ T)) atTop (𝓝 0)
    := by
  have hxcont : ContinuousOn x (Set.Icc 0 T) :=
    continuousOn_pi.2 fun i t ht => (hxsol.2 t ht.1 i).continuousAt.continuousWithinAt
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hxcont
  have hR : (1 : ℝ) ≤ max 1 B := le_max_left _ _
  have hxR : ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ max 1 B := fun t ht => (hB t ht).trans (le_max_right _ _)
  have hE1 : 1 ≤ Real.exp (N * lam * (1 + 2 * max 1 B) * T) := by
    refine Real.one_le_exp ?_
    have : (0 : ℝ) ≤ max 1 B := zero_le_one.trans hR
    positivity
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (N * lam * (1 + 2 * max 1 B) * T) := ⟨_, rfl⟩
  rw [← hE] at hE1
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = δ / (4 * E + 2) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; positivity
  have hkey : 3 * η * E + η < δ := by
    have h4 : 0 < 4 * E + 2 := by positivity
    have : η * (4 * E + 2) = δ := by rw [hηdef]; field_simp
    nlinarith
  have hFcont : Continuous fun y : Fin N → ℝ => eigenField N f Q y := by
    refine continuous_pi fun i => ?_
    unfold eigenField
    fun_prop
  have hFx : ContinuousOn (fun t => eigenField N f Q (x t)) (Set.Icc 0 T) :=
    hFcont.comp_continuousOn hxcont
  obtain ⟨dx, hdx, hdxspec⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hxcont) η hη
  obtain ⟨dF, hdF, hdFspec⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hFx) (η / T) (by positivity)
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = N * (4 * lam * T / η + 1) * (16 * lam * T / η ^ 2) := ⟨_, rfl⟩
  have hlim : Tendsto (fun m : ℕ => P.real {ω | η < ‖scaledCount N m (Z m 0 ω) - x0‖} + C / m)
      atTop (𝓝 0) := by
    simpa using (hinit η hη).add (tendsto_const_div_atTop_nhds_zero_nat C)
  refine squeeze_zero' (Filter.Eventually.of_forall fun m => measureReal_nonneg) ?_ hlim
  have hsmall : ∀ᶠ m : ℕ in atTop, 1 / (lam * m) < min dx dF := by
    have h1 : Tendsto (fun m : ℕ => 1 / (lam * m)) atTop (𝓝 0) :=
      (tendsto_const_div_atTop_nhds_zero_nat (1 / lam)).congr fun m => by rw [div_div]
    exact (tendsto_order.1 h1).2 _ (lt_min hdx hdF)
  filter_upwards [hsmall, Filter.eventually_gt_atTop 0] with m hhd hm
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hch := hchain m hm
  have hK : ((⌊lam * m * T⌋₊ : ℕ) : ℝ) ≤ lam * m * T := Nat.floor_le (by positivity)
  have hmart := prob_exists_mart_gt hf hQnn hQstoch hlam hlampos hm hch hη hT.le _ hK
  rw [← hC] at hmart
  have hsub : moranExceedEvent N (Z m) x m lam δ T ⊆
      {ω | η < ‖scaledCount N m (Z m 0 ω) - x0‖} ∪
        {ω | ∃ k ≤ ⌊lam * m * T⌋₊, η < ‖mart N f Q m lam (Z m) k ω‖} := by
    intro ω hω
    by_contra hcon
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_exists, not_and] at hcon
    obtain ⟨h0, hM⟩ := hcon
    have hpath := pathwise_bound hf hQnn hQstoch hlam hlampos hm hxsol.2 hT.le hR hxR
      (ρ := η / T) (by positivity) hη.le hdFspec (hhd.trans_le (min_le_right _ _))
      (z := fun n => Z m n ω) (fun n => hch.1 n ω) _ hK (by rw [hxsol.1]; exact h0) hM
    rw [← hE, show 2 * η + T * (η / T) = 3 * η by field_simp; ring] at hpath
    have hbound : ∀ t ∈ Set.Icc 0 T,
        ‖scaledCount N m (Z m ⌊lam * m * t⌋₊ ω) - x t‖ ≤ 3 * η * E + η := by
      intro t ht
      have hk : ⌊lam * m * t⌋₊ ≤ ⌊lam * m * T⌋₊ :=
        Nat.floor_le_floor (mul_le_mul_of_nonneg_left ht.2 (by positivity))
      have hlo : (⌊lam * m * t⌋₊ : ℝ) ≤ lam * m * t :=
        Nat.floor_le (mul_nonneg (by positivity) ht.1)
      have hhi : lam * m * t < ⌊lam * m * t⌋₊ + 1 := Nat.lt_floor_add_one _
      have hlm : 0 < lam * m := by positivity
      have htk1 : (⌊lam * m * t⌋₊ : ℝ) * (1 / (lam * m)) ≤ t := by
        rw [← div_eq_mul_one_div, div_le_iff₀ hlm]
        linarith
      have htk2 : t - (⌊lam * m * t⌋₊ : ℝ) * (1 / (lam * m)) < 1 / (lam * m) := by
        have h1 : t < ((⌊lam * m * t⌋₊ : ℝ) + 1) / (lam * m) := by
          rw [lt_div_iff₀ hlm]
          linarith
        have e : ((⌊lam * m * t⌋₊ : ℝ) + 1) / (lam * m) =
            (⌊lam * m * t⌋₊ : ℝ) * (1 / (lam * m)) + 1 / (lam * m) := by ring
        linarith
      have htk0 : 0 ≤ (⌊lam * m * t⌋₊ : ℝ) * (1 / (lam * m)) := by positivity
      have hdist : dist t ((⌊lam * m * t⌋₊ : ℝ) * (1 / (lam * m))) < dx := by
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        exact htk2.trans (hhd.trans_le (min_le_left _ _))
      have hxt := hdxspec t ht _ ⟨htk0, htk1.trans ht.2⟩ hdist
      rw [dist_eq_norm] at hxt
      calc ‖scaledCount N m (Z m ⌊lam * m * t⌋₊ ω) - x t‖
          ≤ ‖scaledCount N m (Z m ⌊lam * m * t⌋₊ ω) -
              x ((⌊lam * m * t⌋₊ : ℝ) * (1 / (lam * m)))‖ +
            ‖x ((⌊lam * m * t⌋₊ : ℝ) * (1 / (lam * m))) - x t‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 3 * η * E + η := by
            rw [norm_sub_rev (x _) (x t)]
            linarith [hpath _ hk]
    have hsup : sSup ((fun t => ‖scaledCount N m (Z m ⌊lam * m * t⌋₊ ω) - x t‖) ''
        Set.Icc 0 T) ≤ 3 * η * E + η :=
      csSup_le ((Set.nonempty_Icc.2 hT.le).image _) (by
        rintro y ⟨t, ht, rfl⟩
        exact hbound t ht)
    have hω' : δ < sSup ((fun t => ‖scaledCount N m (Z m ⌊lam * m * t⌋₊ ω) - x t‖) ''
        Set.Icc 0 T) := hω
    linarith
  calc P.real (moranExceedEvent N (Z m) x m lam δ T)
      ≤ P.real ({ω | η < ‖scaledCount N m (Z m 0 ω) - x0‖} ∪
        {ω | ∃ k ≤ ⌊lam * m * T⌋₊, η < ‖mart N f Q m lam (Z m) k ω‖}) := measureReal_mono hsub
    _ ≤ P.real {ω | η < ‖scaledCount N m (Z m 0 ω) - x0‖} +
        P.real {ω | ∃ k ≤ ⌊lam * m * T⌋₊, η < ‖mart N f Q m lam (Z m) k ω‖} :=
        measureReal_union_le _ _
    _ ≤ P.real {ω | η < ‖scaledCount N m (Z m 0 ω) - x0‖} + C / m := by linarith


end WantedExt.Biology.MoranQuasispeciesWanted
