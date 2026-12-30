/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.Topology.Constructions
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.Data.Finsupp.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.InnerProductSpace.MeanErgodic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.Dynamics.BirkhoffSum.Average
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic

@[expose] public section

namespace MathlibExt.Combinatorics.Additive.SarkozyWanted

open scoped InnerProductSpace

/-!
# Furstenberg–Sárközy square-difference theorem

Records the Furstenberg–Sárközy theorem that positive upper density sets contain two
elements differing by a nonzero square.
-/

/-- **Initial segment count.** For a set $A$ of natural numbers and a natural number $N$, the
initial segment count of $A$ at $N$ is the number of elements of $A$ that are less than $N$, that
is, $|A \cap \{0, 1, \dots, N - 1\}|$. -/
noncomputable def initialSegmentCount (A : Set ℕ) (N : ℕ) : ℕ :=
  by classical exact ((Finset.range N).filter (fun n => n ∈ A)).card

/-- Finite initial segment of `A`: elements of `A` below `N`. -/
private noncomputable def sarkozyFin (A : Set ℕ) (N : ℕ) : Finset ℕ :=
  by classical exact (Finset.range N).filter (fun n => n ∈ A)

/-- `sarkozyFin` counts the same as `initialSegmentCount`. -/
private lemma sarkozyFin_card (A : Set ℕ) (N : ℕ) :
    (sarkozyFin A N).card = initialSegmentCount A N :=
  rfl

/-- Membership in `sarkozyFin`. -/
private lemma sarkozyFin_mem (A : Set ℕ) (N : ℕ) (n : ℕ) :
    n ∈ sarkozyFin A N ↔ n ∈ Finset.range N ∧ n ∈ A := by
  simp only [sarkozyFin, Finset.mem_filter]

/-- Correlation count: pairs in `A_N × A_N` with difference `d`. -/
private noncomputable def sarkozyCorr (A : Set ℕ) (N : ℕ) (d : ℤ) : ℕ :=
  (((sarkozyFin A N) ×ˢ (sarkozyFin A N)).filter
    (fun p : ℕ × ℕ => (p.1 : ℤ) - (p.2 : ℤ) = d)).card

/-- Image of `A_N × s` under `(a, i) ↦ a - e i`. -/
private noncomputable def sarkozyIm {ι : Type*} (A : Set ℕ) (N : ℕ) (s : Finset ι)
    (e : ι → ℤ) : Finset ℤ :=
  ((sarkozyFin A N) ×ˢ s).image (fun p : ℕ × ι => (p.1 : ℤ) - e p.2)

/-- Fiber weight for the sum-of-squares identity. -/
private noncomputable def sarkozyW {ι : Type*} (A : Set ℕ) (N : ℕ) (s : Finset ι)
    (e : ι → ℤ) (c : ι → ℝ) (t : ℤ) : ℝ :=
  ∑ a ∈ sarkozyFin A N, ∑ i ∈ s, (if (a : ℤ) - e i = t then c i else 0)

/-- Each correlation count as a sum of indicators over the product. -/
private lemma sarkozyCorr_eq_sum (A : Set ℕ) (N : ℕ) {ι : Type*} (e : ι → ℤ)
    (i j : ι) :
    ((sarkozyCorr A N (e i - e j) : ℕ) : ℝ)
      = ∑ x ∈ (sarkozyFin A N) ×ˢ (sarkozyFin A N),
        (if (x.1 : ℤ) - (x.2 : ℤ) = e i - e j then (1 : ℝ) else 0) := by
  simp only [sarkozyCorr, ← Finset.sum_boole]

/-- The fiber weight as a single sum over the product. -/
private lemma sarkozyW_eq_sum {ι : Type*} (A : Set ℕ) (N : ℕ) (s : Finset ι)
    (e : ι → ℤ) (c : ι → ℝ) (t : ℤ) :
    sarkozyW A N s e c t
      = ∑ x ∈ (sarkozyFin A N) ×ˢ s,
        (if (x.1 : ℤ) - e x.2 = t then c x.2 else 0) := by
  simp only [sarkozyW, Finset.sum_product]

/-- Left-hand side of the identity as a four-fold sum. -/
private lemma sarkozyLHS_eq {ι : Type*} (A : Set ℕ) (N : ℕ) (s : Finset ι)
    (e : ι → ℤ) (c : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, c i * c j * ((sarkozyCorr A N (e i - e j) : ℕ) : ℝ))
      = ∑ i ∈ s, ∑ j ∈ s, ∑ a ∈ sarkozyFin A N, ∑ b ∈ sarkozyFin A N,
        (if (a : ℤ) - e i = (b : ℤ) - e j then c i * c j else 0) := by
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [sarkozyCorr_eq_sum A N e i j,
    Finset.mul_sum _ _ (c i * c j), Finset.sum_product]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : (a : ℤ) - (b : ℤ) = e i - e j
  · have h' : (a : ℤ) - e i = (b : ℤ) - e j :=
      sub_eq_sub_iff_sub_eq_sub.mp h
    simp [h, h']
  · have h' : ¬ ((a : ℤ) - e i = (b : ℤ) - e j) :=
      fun hh => h (sub_eq_sub_iff_sub_eq_sub.mpr hh)
    simp [h, h']

/-- The inner `t`-sum collapses to a single Kronecker term. -/
private lemma sarkozyTsum_eq {ι : Type*} (A : Set ℕ) (N : ℕ) (s : Finset ι)
    (e : ι → ℤ) (c : ι → ℝ) (x y : ℕ × ι)
    (hx : x ∈ (sarkozyFin A N) ×ˢ s) :
    (∑ t ∈ sarkozyIm A N s e,
      ((if (x.1 : ℤ) - e x.2 = t then c x.2 else 0)
        * (if (y.1 : ℤ) - e y.2 = t then c y.2 else 0)))
    = (if (x.1 : ℤ) - e x.2 = (y.1 : ℤ) - e y.2 then c x.2 * c y.2 else 0) := by
  by_cases hxy : (x.1 : ℤ) - e x.2 = (y.1 : ℤ) - e y.2
  · have hmem : (x.1 : ℤ) - e x.2 ∈ sarkozyIm A N s e := by
      simp only [sarkozyIm, Finset.mem_image]
      exact ⟨x, hx, rfl⟩
    have hterm : ∀ t ∈ sarkozyIm A N s e,
        (if (x.1 : ℤ) - e x.2 = t then c x.2 else 0)
          * (if (y.1 : ℤ) - e y.2 = t then c y.2 else 0)
        = (if (x.1 : ℤ) - e x.2 = t then c x.2 * c y.2 else 0) := by
      intro t _
      rw [← hxy]
      by_cases h : (x.1 : ℤ) - e x.2 = t <;> simp [h]
    have hval : (∑ t ∈ sarkozyIm A N s e,
        ((if (x.1 : ℤ) - e x.2 = t then c x.2 else 0)
          * (if (y.1 : ℤ) - e y.2 = t then c y.2 else 0)))
        = c x.2 * c y.2 := by
      rw [(Finset.sum_congr rfl hterm), Finset.sum_ite_eq, ite_eq_left hmem]
    rw [hval, ite_eq_left hxy]
  · have hterm : ∀ t ∈ sarkozyIm A N s e,
        (if (x.1 : ℤ) - e x.2 = t then c x.2 else 0)
          * (if (y.1 : ℤ) - e y.2 = t then c y.2 else 0) = 0 := by
      intro t _
      by_cases h1 : (x.1 : ℤ) - e x.2 = t
      · by_cases h2 : (y.1 : ℤ) - e y.2 = t
        · exact absurd (h1.trans h2.symm) hxy
        · simp [h2]
      · simp [h1]
    have hzero : (∑ t ∈ sarkozyIm A N s e,
        ((if (x.1 : ℤ) - e x.2 = t then c x.2 else 0)
          * (if (y.1 : ℤ) - e y.2 = t then c y.2 else 0))) = 0 :=
      Finset.sum_eq_zero hterm
    rw [hzero, ite_eq_right hxy]

/-- Product sums unfold to iterated sums. -/
private lemma sarkozyProd_eq {ι : Type*} (A : Set ℕ) (N : ℕ) (s : Finset ι)
    (G : (ℕ × ι) → (ℕ × ι) → ℝ) :
    (∑ x ∈ (sarkozyFin A N) ×ˢ s, ∑ y ∈ (sarkozyFin A N) ×ˢ s, G x y)
      = ∑ a ∈ sarkozyFin A N, ∑ i ∈ s, ∑ b ∈ sarkozyFin A N, ∑ j ∈ s,
        G (a, i) (b, j) := by
  simp only [Finset.sum_product]

/-- Right-hand side of the identity as a four-fold sum. -/
private lemma sarkozyRHS_eq {ι : Type*} (A : Set ℕ) (N : ℕ) (s : Finset ι)
    (e : ι → ℤ) (c : ι → ℝ) :
    (∑ t ∈ sarkozyIm A N s e, (sarkozyW A N s e c t) ^ 2)
      = ∑ a ∈ sarkozyFin A N, ∑ i ∈ s, ∑ b ∈ sarkozyFin A N, ∑ j ∈ s,
        (if (a : ℤ) - e i = (b : ℤ) - e j then c i * c j else 0) := by
  have hexpand : ∀ t ∈ sarkozyIm A N s e,
      (sarkozyW A N s e c t) ^ 2
        = ∑ x ∈ (sarkozyFin A N) ×ˢ s, ∑ y ∈ (sarkozyFin A N) ×ˢ s,
          ((if (x.1 : ℤ) - e x.2 = t then c x.2 else 0)
            * (if (y.1 : ℤ) - e y.2 = t then c y.2 else 0)) := by
    intro t _
    rw [sarkozyW_eq_sum A N s e c t, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    exact Finset.mul_sum _ _ _
  rw [Finset.sum_congr rfl hexpand]
  trans ∑ x ∈ (sarkozyFin A N) ×ˢ s, ∑ y ∈ (sarkozyFin A N) ×ˢ s,
    ∑ t ∈ sarkozyIm A N s e,
      ((if (x.1 : ℤ) - e x.2 = t then c x.2 else 0)
        * (if (y.1 : ℤ) - e y.2 = t then c y.2 else 0))
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    exact Finset.sum_comm
  · rw [Finset.sum_congr rfl (fun x hx =>
      Finset.sum_congr rfl (fun y _ => sarkozyTsum_eq A N s e c x y hx))]
    exact sarkozyProd_eq A N s _

/-- The correlation sum-of-squares identity (N1). -/
private lemma sarkozy_corr_sum_sq_identity {ι : Type*} (A : Set ℕ) (N : ℕ)
    (s : Finset ι) (e : ι → ℤ) (c : ι → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, c i * c j * ((sarkozyCorr A N (e i - e j) : ℕ) : ℝ))
      = ∑ t ∈ (sarkozyIm A N s e), (sarkozyW A N s e c t) ^ 2 := by
  have step1 : (∑ i ∈ s, ∑ j ∈ s, ∑ a ∈ sarkozyFin A N, ∑ b ∈ sarkozyFin A N,
        (if (a : ℤ) - e i = (b : ℤ) - e j then c i * c j else 0))
      = ∑ i ∈ s, ∑ a ∈ sarkozyFin A N, ∑ j ∈ s, ∑ b ∈ sarkozyFin A N,
        (if (a : ℤ) - e i = (b : ℤ) - e j then c i * c j else 0) :=
    Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  have step2 : (∑ i ∈ s, ∑ a ∈ sarkozyFin A N, ∑ j ∈ s, ∑ b ∈ sarkozyFin A N,
        (if (a : ℤ) - e i = (b : ℤ) - e j then c i * c j else 0))
      = ∑ a ∈ sarkozyFin A N, ∑ i ∈ s, ∑ j ∈ s, ∑ b ∈ sarkozyFin A N,
        (if (a : ℤ) - e i = (b : ℤ) - e j then c i * c j else 0) :=
    Finset.sum_comm
  have step3 : (∑ a ∈ sarkozyFin A N, ∑ i ∈ s, ∑ j ∈ s, ∑ b ∈ sarkozyFin A N,
        (if (a : ℤ) - e i = (b : ℤ) - e j then c i * c j else 0))
      = ∑ a ∈ sarkozyFin A N, ∑ i ∈ s, ∑ b ∈ sarkozyFin A N, ∑ j ∈ s,
        (if (a : ℤ) - e i = (b : ℤ) - e j then c i * c j else 0) :=
    Finset.sum_congr rfl
      (fun a _ => Finset.sum_congr rfl (fun i _ => Finset.sum_comm))
  rw [sarkozyLHS_eq A N s e c, step1, step2, step3, sarkozyRHS_eq A N s e c]

/-- Positive semidefiniteness of the finite correlations (N1 consequence). -/
private lemma sarkozy_corr_nonneg {ι : Type*} (A : Set ℕ) (N : ℕ) (s : Finset ι)
    (e : ι → ℤ) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * ((sarkozyCorr A N (e i - e j) : ℕ) : ℝ) := by
  rw [sarkozy_corr_sum_sq_identity A N s e c]
  exact Finset.sum_nonneg (fun t _ => sq_nonneg _)

/-- Correlations are even (N2a). -/
private lemma sarkozy_corr_neg (A : Set ℕ) (N : ℕ) (d : ℤ) :
    sarkozyCorr A N (-d) = sarkozyCorr A N d := by
  simp only [sarkozyCorr]
  apply Finset.card_bij (fun p _ => p.swap)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
      Prod.snd_swap] at hp ⊢
    obtain ⟨⟨ha, hb⟩, h⟩ := hp
    exact ⟨⟨hb, ha⟩, by omega⟩
  · intro a₁ _ a₂ _ h
    simpa using congrArg Prod.swap h
  · intro b hb
    rw [Finset.mem_filter] at hb
    obtain ⟨hmem, h⟩ := hb
    rw [Finset.mem_product] at hmem
    refine ⟨b.swap, ?_, Prod.swap_swap b⟩
    rw [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_product]
      simp only [Prod.fst_swap, Prod.snd_swap]
      exact ⟨hmem.2, hmem.1⟩
    · simp only [Prod.fst_swap, Prod.snd_swap]
      omega

/-- Correlations are bounded by the initial segment count (N2b). -/
private lemma sarkozy_corr_le_card (A : Set ℕ) (N : ℕ) (d : ℤ) :
    sarkozyCorr A N d ≤ (sarkozyFin A N).card := by
  simp only [sarkozyCorr]
  apply Finset.card_le_card_of_injOn (fun p : ℕ × ℕ => p.1)
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
    simp only [Finset.mem_coe]
    exact hp.1.1
  · intro p hp q hq h
    simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
    obtain ⟨_, hp2⟩ := hp
    obtain ⟨_, hq2⟩ := hq
    have h1 : p.1 = q.1 := h
    have h2 : p.2 = q.2 := by omega
    exact Prod.ext h1 h2

/-- The initial segment count is bounded by `N` (N2b). -/
private lemma sarkozy_card_le (A : Set ℕ) (N : ℕ) :
    (sarkozyFin A N).card ≤ N := by
  have hsub : sarkozyFin A N ⊆ Finset.range N := by
    intro n hn
    exact (sarkozyFin_mem A N n |>.mp hn).1
  calc (sarkozyFin A N).card ≤ (Finset.range N).card := Finset.card_le_card hsub
    _ = N := Finset.card_range N

/-- Correlations vanish at positive squares under NSD (N2c). -/
private lemma sarkozy_corr_sq_eq_zero (A : Set ℕ) (N : ℕ) (k : ℕ) (hk : 0 < k)
    (hNSD : ∀ a b k : ℕ, a ∈ A → b ∈ A → 0 < k → a < b → b ≠ a + k * k) :
    sarkozyCorr A N ((k : ℤ) * k) = 0 := by
  simp only [sarkozyCorr]
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  simp only [Finset.mem_product] at hp
  obtain ⟨ha, hb⟩ := hp
  rw [sarkozyFin_mem] at ha hb
  intro hcon
  have hpos : (0 : ℤ) < (k : ℤ) * k :=
    mul_pos (by exact_mod_cast hk) (by exact_mod_cast hk)
  have hlt : p.2 < p.1 := by omega
  have heq : p.1 = p.2 + k * k := by
    have hcast : ((p.1 : ℕ) : ℤ) = ((p.2 + k * k : ℕ) : ℤ) := by
      push_cast
      omega
    exact Nat.cast_injective hcast
  exact hNSD p.2 p.1 k hb.2 ha.2 hk hlt heq

/-- Total fiber weight for the Fejér bound (N3 helper). -/
private lemma sarkozyW_tot (A : Set ℕ) (N L : ℕ) :
    (∑ t ∈ sarkozyIm A N (Finset.range L) (fun i => (i : ℤ)),
      sarkozyW A N (Finset.range L) (fun i => (i : ℤ)) (fun _ => 1) t)
      = (L : ℝ) * ((sarkozyFin A N).card : ℝ) := by
  have h1 : (∑ t ∈ sarkozyIm A N (Finset.range L) (fun i => (i : ℤ)),
        sarkozyW A N (Finset.range L) (fun i => (i : ℤ)) (fun _ => 1) t)
      = ∑ a ∈ sarkozyFin A N, ∑ h ∈ Finset.range L,
        ∑ t ∈ sarkozyIm A N (Finset.range L) (fun i => (i : ℤ)),
          (if (a : ℤ) - (h : ℤ) = t then (1 : ℝ) else 0) := by
    simp only [sarkozyW]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    exact Finset.sum_comm
  rw [h1]
  have h2 : ∀ a ∈ sarkozyFin A N, ∀ h ∈ Finset.range L,
      (∑ t ∈ sarkozyIm A N (Finset.range L) (fun i => (i : ℤ)),
        (if (a : ℤ) - (h : ℤ) = t then (1 : ℝ) else 0)) = 1 := by
    intro a ha h hh
    rw [Finset.sum_ite_eq]
    have hmem : (a : ℤ) - (h : ℤ)
        ∈ sarkozyIm A N (Finset.range L) (fun i => (i : ℤ)) := by
      simp only [sarkozyIm, Finset.mem_image]
      exact ⟨(a, h), Finset.mk_mem_product ha hh, rfl⟩
    rw [ite_eq_left hmem]
  rw [Finset.sum_congr rfl (fun a ha =>
    Finset.sum_congr rfl (fun h hh => h2 a ha h hh))]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  ring

/-- The fiber image lies in an integer interval (N3 helper). -/
private lemma sarkozyIm_sub (A : Set ℕ) (N L : ℕ) :
    sarkozyIm A N (Finset.range L) (fun i => (i : ℤ))
      ⊆ Finset.Ioo (-(L : ℤ)) (N : ℤ) := by
  intro t ht
  simp only [sarkozyIm, Finset.mem_image, Finset.mem_product] at ht
  obtain ⟨⟨a, h⟩, ⟨ha, hh⟩, rfl⟩ := ht
  have ha' : a ∈ sarkozyFin A N := ha
  have hh' : h ∈ Finset.range L := hh
  rw [sarkozyFin_mem, Finset.mem_range] at ha'
  rw [Finset.mem_range] at hh'
  simp only [Finset.mem_Ioo]
  constructor <;> omega

/-- Cardinality bound for the fiber image (N3 helper). -/
private lemma sarkozyIm_card (A : Set ℕ) (N L : ℕ) :
    (sarkozyIm A N (Finset.range L) (fun i => (i : ℤ))).card ≤ N + L := by
  calc (sarkozyIm A N (Finset.range L) (fun i => (i : ℤ))).card
      ≤ (Finset.Ioo (-(L : ℤ)) (N : ℤ)).card :=
        Finset.card_le_card (sarkozyIm_sub A N L)
    _ = (((N : ℤ) - (-(L : ℤ)) - 1).toNat) := Int.card_Ioo _ _
    _ ≤ (((N + L : ℕ) : ℤ)).toNat := by
        apply Int.toNat_le_toNat
        push_cast
        omega
    _ = N + L := Int.toNat_natCast (N + L)

/-- Fejér lower bound for the finite correlations (N3). -/
private lemma sarkozy_corr_fejer_lower_bound (A : Set ℕ) (N L : ℕ) :
    (L : ℝ) ^ 2 * ((sarkozyFin A N).card : ℝ) ^ 2
      ≤ ((N : ℝ) + L) * (∑ h ∈ Finset.range L, ∑ h' ∈ Finset.range L,
        ((sarkozyCorr A N ((h : ℤ) - h') : ℕ) : ℝ)) := by
  have hN1 := sarkozy_corr_sum_sq_identity A N (Finset.range L)
    (fun i => (i : ℤ)) (fun _ => 1)
  have hSeq : (∑ h ∈ Finset.range L, ∑ h' ∈ Finset.range L,
        ((sarkozyCorr A N ((h : ℤ) - h') : ℕ) : ℝ))
      = ∑ t ∈ sarkozyIm A N (Finset.range L) (fun i => (i : ℤ)),
        (sarkozyW A N (Finset.range L) (fun i => (i : ℤ)) (fun _ => 1) t) ^ 2 := by
    simpa using hN1
  have hCS := sq_sum_le_card_mul_sum_sq
    (s := sarkozyIm A N (Finset.range L) (fun i => (i : ℤ)))
    (f := sarkozyW A N (Finset.range L) (fun i => (i : ℤ)) (fun _ => 1))
  rw [sarkozyW_tot A N L] at hCS
  have hcardR : ((sarkozyIm A N (Finset.range L) (fun i => (i : ℤ))).card : ℝ)
      ≤ (N : ℝ) + (L : ℝ) := by
    have h := sarkozyIm_card A N L
    have h2 : ((sarkozyIm A N (Finset.range L) (fun i => (i : ℤ))).card : ℝ)
        ≤ ((N + L : ℕ) : ℝ) := by
      exact_mod_cast h
    rwa [Nat.cast_add] at h2
  have hG2nn : 0 ≤ ∑ t ∈ sarkozyIm A N (Finset.range L) (fun i => (i : ℤ)),
      (sarkozyW A N (Finset.range L) (fun i => (i : ℤ)) (fun _ => 1) t) ^ 2 :=
    Finset.sum_nonneg (fun t _ => sq_nonneg _)
  rw [hSeq]
  calc (L : ℝ) ^ 2 * ((sarkozyFin A N).card : ℝ) ^ 2
        = ((L : ℝ) * ((sarkozyFin A N).card : ℝ)) ^ 2 := by ring
    _ ≤ ((sarkozyIm A N (Finset.range L) (fun i => (i : ℤ))).card : ℝ) *
        (∑ t ∈ sarkozyIm A N (Finset.range L) (fun i => (i : ℤ)),
          (sarkozyW A N (Finset.range L) (fun i => (i : ℤ)) (fun _ => 1) t) ^ 2) :=
        hCS
    _ ≤ ((N : ℝ) + (L : ℝ)) *
        (∑ t ∈ sarkozyIm A N (Finset.range L) (fun i => (i : ℤ)),
          (sarkozyW A N (Finset.range L) (fun i => (i : ℤ)) (fun _ => 1) t) ^ 2) :=
        mul_le_mul_of_nonneg_right hcardR hG2nn

/-- Type synonym for the GNS construction: finitely supported real functions on `ℤ`. -/
private def sarkozyToep (_γ : ℤ → ℝ) : Type :=
  ℤ →₀ ℝ

private noncomputable instance sarkozyToep_addCommGroup {γ : ℤ → ℝ} :
    AddCommGroup (sarkozyToep γ) :=
  inferInstanceAs (AddCommGroup (ℤ →₀ ℝ))

private noncomputable instance sarkozyToep_module {γ : ℤ → ℝ} :
    Module ℝ (sarkozyToep γ) :=
  inferInstanceAs (Module ℝ (ℤ →₀ ℝ))

/-- The Toeplitz inner product from `γ`, on plain finitely supported functions. -/
private noncomputable def sarkozyToepInnerAux (γ : ℤ → ℝ) (cf df : ℤ →₀ ℝ) : ℝ :=
  ∑ i ∈ cf.support, ∑ j ∈ df.support, cf i * df j * γ (i - j)

/-- The inner sum extends by zero to any larger finite index set. -/
private lemma sarkozyToepInnerAux_extend (γ : ℤ → ℝ) (cf df : ℤ →₀ ℝ)
    (t : Finset ℤ) (hsub : cf.support ⊆ t) :
    sarkozyToepInnerAux γ cf df
      = ∑ i ∈ t, ∑ j ∈ df.support, cf i * df j * γ (i - j) := by
  simp only [sarkozyToepInnerAux]
  exact Finset.sum_subset hsub (fun i _ hi =>
    Finset.sum_eq_zero (fun j _ => by
      rw [Finsupp.notMem_support_iff.mp hi]
      ring))

/-- Additivity of the Toeplitz inner product in the first slot. -/
private lemma sarkozyToepInnerAux_add_left (γ : ℤ → ℝ) (c₁ c₂ d : ℤ →₀ ℝ) :
    sarkozyToepInnerAux γ (c₁ + c₂) d
      = sarkozyToepInnerAux γ c₁ d + sarkozyToepInnerAux γ c₂ d := by
  rw [sarkozyToepInnerAux_extend γ (c₁ + c₂) d (c₁.support ∪ c₂.support)
      Finsupp.support_add,
    sarkozyToepInnerAux_extend γ c₁ d (c₁.support ∪ c₂.support)
      Finset.subset_union_left,
    sarkozyToepInnerAux_extend γ c₂ d (c₁.support ∪ c₂.support)
      Finset.subset_union_right]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.add_apply]
  trans ∑ j ∈ d.support, ((c₁ i * d j * γ (i - j)) + (c₂ i * d j * γ (i - j)))
  · apply Finset.sum_congr rfl
    intro j _
    ring
  · exact Finset.sum_add_distrib

/-- Homogeneity of the Toeplitz inner product in the first slot. -/
private lemma sarkozyToepInnerAux_smul_left (γ : ℤ → ℝ) (r : ℝ) (c d : ℤ →₀ ℝ) :
    sarkozyToepInnerAux γ (r • c) d = r * sarkozyToepInnerAux γ c d := by
  rw [sarkozyToepInnerAux_extend γ (r • c) d c.support Finsupp.support_smul]
  simp only [sarkozyToepInnerAux]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finsupp.smul_apply, smul_eq_mul]
  ring

/-- Symmetry of the Toeplitz inner product. -/
private lemma sarkozyToepInnerAux_symm (γ : ℤ → ℝ) (hsymm : ∀ d, γ (-d) = γ d)
    (c d : ℤ →₀ ℝ) :
    sarkozyToepInnerAux γ d c = sarkozyToepInnerAux γ c d := by
  simp only [sarkozyToepInnerAux]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hγ : γ (j - i) = γ (i - j) := by
    have h : j - i = -(i - j) := by ring
    rw [h]
    exact hsymm (i - j)
  rw [hγ]
  ring

/-- The inner product of basis vectors recovers `γ`. -/
private lemma sarkozyToepInnerAux_single (γ : ℤ → ℝ) (m n : ℤ) :
    sarkozyToepInnerAux γ (Finsupp.single m 1) (Finsupp.single n 1)
      = γ (m - n) := by
  simp only [sarkozyToepInnerAux]
  rw [Finsupp.support_single _ one_ne_zero, Finsupp.support_single _ one_ne_zero,
    Finset.sum_singleton, Finset.sum_singleton, Finsupp.single_apply,
    Finsupp.single_apply]
  simp

/-- Nonnegativity on the diagonal from positive semidefiniteness. -/
private lemma sarkozyToepInnerAux_nonneg (γ : ℤ → ℝ)
    (hpos : ∀ s : Finset ℤ, ∀ c : ℤ → ℝ,
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * γ (i - j))
    (c : ℤ →₀ ℝ) : 0 ≤ sarkozyToepInnerAux γ c c := by
  simp only [sarkozyToepInnerAux]
  exact hpos _ _

/-- The shift preserves the Toeplitz inner product. -/
private lemma sarkozyShift_inner_aux (γ : ℤ → ℝ) (c d : ℤ →₀ ℝ) :
    sarkozyToepInnerAux γ (Finsupp.mapDomain (fun i : ℤ => i + 1) c)
      (Finsupp.mapDomain (fun i : ℤ => i + 1) d)
      = sarkozyToepInnerAux γ c d := by
  have hinj : Function.Injective (fun i : ℤ => i + 1) := by
    intro a b h
    simpa using h
  have hsup1 : (Finsupp.mapDomain (fun i : ℤ => i + 1) c).support
      = Finset.image (fun i : ℤ => i + 1) c.support :=
    Finsupp.mapDomain_support_of_injective hinj c
  have hsup2 : (Finsupp.mapDomain (fun i : ℤ => i + 1) d).support
      = Finset.image (fun i : ℤ => i + 1) d.support :=
    Finsupp.mapDomain_support_of_injective hinj d
  have happ : ∀ a : ℤ, (Finsupp.mapDomain (fun i : ℤ => i + 1) c) (a + 1) = c a := by
    intro a
    exact Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _)
      hinj.injOn (Set.mem_univ a)
  have happd : ∀ b : ℤ, (Finsupp.mapDomain (fun i : ℤ => i + 1) d) (b + 1) = d b := by
    intro b
    exact Finsupp.mapDomain_apply' Set.univ _ (Set.subset_univ _)
      hinj.injOn (Set.mem_univ b)
  have hdiff : ∀ a b : ℤ, (a + 1) - (b + 1) = a - b := fun a b => by ring
  simp only [sarkozyToepInnerAux, hsup1, hsup2]
  rw [Finset.sum_image hinj.injOn]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_image hinj.injOn]
  apply Finset.sum_congr rfl
  intro b _
  simp only [happ a, happd b, hdiff a b]

/-- The GNS core structure from `γ`. -/
@[instance_reducible]
private noncomputable def sarkozyToepCore (γ : ℤ → ℝ) (hsymm : ∀ d, γ (-d) = γ d)
    (hpos : ∀ s : Finset ℤ, ∀ c : ℤ → ℝ,
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * γ (i - j)) :
    PreInnerProductSpace.Core ℝ (sarkozyToep γ) where
  inner c d := sarkozyToepInnerAux γ c d
  conj_inner_symm c d := sarkozyToepInnerAux_symm γ hsymm c d
  re_inner_nonneg c := sarkozyToepInnerAux_nonneg γ hpos c
  add_left c₁ c₂ d := sarkozyToepInnerAux_add_left γ c₁ c₂ d
  smul_left c d r := sarkozyToepInnerAux_smul_left γ r c d

@[instance_reducible]
private noncomputable def sarkozyToep_seminormed (γ : ℤ → ℝ)
    (hsymm : ∀ d, γ (-d) = γ d)
    (hpos : ∀ s : Finset ℤ, ∀ c : ℤ → ℝ,
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * γ (i - j)) :
    SeminormedAddCommGroup (sarkozyToep γ) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup
    (c := sarkozyToepCore γ hsymm hpos)

@[instance_reducible]
private noncomputable def sarkozyToep_innerProd (γ : ℤ → ℝ)
    (hsymm : ∀ d, γ (-d) = γ d)
    (hpos : ∀ s : Finset ℤ, ∀ c : ℤ → ℝ,
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * γ (i - j)) := by
  letI := sarkozyToep_seminormed γ hsymm hpos
  exact InnerProductSpace.ofCore (sarkozyToepCore γ hsymm hpos)

/-- The forward shift on the type synonym. -/
private noncomputable def sarkozyShift (γ : ℤ → ℝ) :
    sarkozyToep γ →ₗ[ℝ] sarkozyToep γ :=
  Finsupp.lmapDomain ℝ ℝ (fun i : ℤ => i + 1)

/-- The shift as a linear isometry of the synonym (a real linear isometry). -/
private noncomputable def sarkozyShiftIso (γ : ℤ → ℝ)
    (hsymm : ∀ d, γ (-d) = γ d)
    (hpos : ∀ s : Finset ℤ, ∀ c : ℤ → ℝ,
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * γ (i - j)) := by
  letI := sarkozyToep_seminormed γ hsymm hpos
  letI := sarkozyToep_innerProd γ hsymm hpos
  refine @LinearMap.isometryOfInner ℝ (sarkozyToep γ) _ _ _ (sarkozyToep γ) _ _
    (sarkozyShift γ) (fun c d => ?_)
  have e1 : ∀ c : sarkozyToep γ, ((sarkozyShift γ) c : ℤ →₀ ℝ)
      = Finsupp.mapDomain (fun i : ℤ => i + 1) (c : ℤ →₀ ℝ) :=
    fun c => rfl
  have hAux : sarkozyToepInnerAux γ ((sarkozyShift γ) c) ((sarkozyShift γ) d)
      = sarkozyToepInnerAux γ c d := by
    rw [e1 c, e1 d]
    exact sarkozyShift_inner_aux γ _ _
  exact hAux

/-- The shift moves basis vectors forward by one. -/
private lemma sarkozyShiftIso_single (γ : ℤ → ℝ)
    (hsymm : ∀ d, γ (-d) = γ d)
    (hpos : ∀ s : Finset ℤ, ∀ c : ℤ → ℝ,
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * γ (i - j)) (a : ℤ) :
    (sarkozyShiftIso γ hsymm hpos) (((Finsupp.single a 1 : ℤ →₀ ℝ)) : sarkozyToep γ)
      = (((Finsupp.single (a + 1) 1 : ℤ →₀ ℝ)) : sarkozyToep γ) := by
  have h1 : ((sarkozyShiftIso γ hsymm hpos)
      (((Finsupp.single a 1 : ℤ →₀ ℝ)) : sarkozyToep γ) : ℤ →₀ ℝ)
      = Finsupp.mapDomain (fun i : ℤ => i + 1) (Finsupp.single a 1) := rfl
  have hgoal : ((sarkozyShiftIso γ hsymm hpos)
      (((Finsupp.single a 1 : ℤ →₀ ℝ)) : sarkozyToep γ) : ℤ →₀ ℝ)
      = Finsupp.single (a + 1) 1 := by
    rw [h1, Finsupp.mapDomain_single]
  exact hgoal

/-- Iterates of the shift move the zeroth basis vector forward (N5). -/
private lemma sarkozyShiftIso_iterate_single (γ : ℤ → ℝ)
    (hsymm : ∀ d, γ (-d) = γ d)
    (hpos : ∀ s : Finset ℤ, ∀ c : ℤ → ℝ,
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * γ (i - j)) (m : ℕ) :
    (⇑(sarkozyShiftIso γ hsymm hpos)) ^[m]
      (((Finsupp.single 0 1 : ℤ →₀ ℝ)) : sarkozyToep γ)
      = (((Finsupp.single (m : ℤ) 1 : ℤ →₀ ℝ)) : sarkozyToep γ) := by
  induction m with
  | zero =>
    rw [Function.iterate_zero, Nat.cast_zero]
    rfl
  | succ m ih =>
    have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    have hstep : (⇑(sarkozyShiftIso γ hsymm hpos)) ^[m.succ]
        (((Finsupp.single 0 1 : ℤ →₀ ℝ)) : sarkozyToep γ)
        = (⇑(sarkozyShiftIso γ hsymm hpos))
          (((⇑(sarkozyShiftIso γ hsymm hpos)) ^[m]
            (((Finsupp.single 0 1 : ℤ →₀ ℝ)) : sarkozyToep γ))) :=
      Function.iterate_succ_apply' _ _ _
    have hbridge := congrArg (fun n : ℕ => (⇑(sarkozyShiftIso γ hsymm hpos)) ^[n]
      (((Finsupp.single 0 1 : ℤ →₀ ℝ)) : sarkozyToep γ))
      (Nat.succ_eq_add_one m)
    have hsingle := sarkozyShiftIso_single γ hsymm hpos ((m : ℤ))
    have hinner : (⇑(sarkozyShiftIso γ hsymm hpos))
        (((⇑(sarkozyShiftIso γ hsymm hpos)) ^[m]
          (((Finsupp.single 0 1 : ℤ →₀ ℝ)) : sarkozyToep γ)))
        = (((Finsupp.single ((m : ℤ) + 1) 1 : ℤ →₀ ℝ)) : sarkozyToep γ) :=
      Eq.trans (congrArg (⇑(sarkozyShiftIso γ hsymm hpos)) ih) hsingle
    have hchain : (⇑(sarkozyShiftIso γ hsymm hpos)) ^[m.succ]
        (((Finsupp.single 0 1 : ℤ →₀ ℝ)) : sarkozyToep γ)
        = (((Finsupp.single ((m : ℤ) + 1) 1 : ℤ →₀ ℝ)) : sarkozyToep γ) :=
      Eq.trans hstep hinner
    rw [hcast]
    exact Eq.trans hbridge.symm hchain

/-- Powers of the shift move the zeroth basis vector forward (N5). -/
private lemma sarkozyShiftIso_pow_single (γ : ℤ → ℝ)
    (hsymm : ∀ d, γ (-d) = γ d)
    (hpos : ∀ s : Finset ℤ, ∀ c : ℤ → ℝ,
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * γ (i - j)) (m : ℕ) :
    ((sarkozyShiftIso γ hsymm hpos) ^ m)
      (((Finsupp.single 0 1 : ℤ →₀ ℝ)) : sarkozyToep γ)
      = (((Finsupp.single (m : ℤ) 1 : ℤ →₀ ℝ)) : sarkozyToep γ) := by
  have hiter := sarkozyShiftIso_iterate_single γ hsymm hpos m
  have hcoe := @LinearIsometry.coe_pow ℝ (sarkozyToep γ) inferInstance
    (sarkozyToep_seminormed γ hsymm hpos) (sarkozyToep_module)
    (sarkozyShiftIso γ hsymm hpos) m
  have hrewrite : ((sarkozyShiftIso γ hsymm hpos) ^ m)
      (((Finsupp.single 0 1 : ℤ →₀ ℝ)) : sarkozyToep γ)
      = (⇑(sarkozyShiftIso γ hsymm hpos)) ^[m]
        (((Finsupp.single 0 1 : ℤ →₀ ℝ)) : sarkozyToep γ) := by
    rw [hcoe]
  rw [hrewrite]
  exact hiter

/-- GNS dilation: isometric shift on the Hilbert completion with correlations γ (N6). -/
private lemma sarkozy_dilation (γ : ℤ → ℝ)
    (hsymm : ∀ d, γ (-d) = γ d)
    (hpos : ∀ s : Finset ℤ, ∀ c : ℤ → ℝ,
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * γ (i - j)) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
      (_ : CompleteSpace E),
      ∃ (U : E →ₗᵢ[ℝ] E) (v : E), ∀ m n : ℕ,
        inner ℝ ((U ^ m) v) ((U ^ n) v) = γ ((m : ℤ) - n) := by
  let instN : SeminormedAddCommGroup (sarkozyToep γ) :=
    sarkozyToep_seminormed γ hsymm hpos
  let instI : InnerProductSpace ℝ (sarkozyToep γ) :=
    sarkozyToep_innerProd γ hsymm hpos
  set S : (sarkozyToep γ) →ₗᵢ[ℝ] (sarkozyToep γ) :=
    sarkozyShiftIso γ hsymm hpos with hS
  set T : UniformSpace.Completion (sarkozyToep γ) →L[ℝ]
      UniformSpace.Completion (sarkozyToep γ) :=
    S.toContinuousLinearMap.completion with hT
  have hTnorm : ∀ x : UniformSpace.Completion (sarkozyToep γ), ‖T x‖ = ‖x‖ := by
    intro x
    refine UniformSpace.Completion.induction_on x
      (isClosed_eq (Continuous.norm T.continuous) continuous_norm) (fun a => ?_)
    rw [ContinuousLinearMap.completion_apply_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
    exact S.norm_map a
  set U : UniformSpace.Completion (sarkozyToep γ) →ₗᵢ[ℝ]
      UniformSpace.Completion (sarkozyToep γ) :=
    ⟨T.toLinearMap, hTnorm⟩ with hU
  have hUcoe : ∀ x : sarkozyToep γ, U (↑x) = ↑(S x) := fun x =>
    ContinuousLinearMap.completion_apply_coe _ x
  have hcomm : ∀ (m : ℕ) (x : sarkozyToep γ), (U ^ m) (↑x) = ↑((S ^ m) x) := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      have e1 : (U ^ (m + 1)) (↑x) = (U ^ m) (U (↑x)) := by
        rw [pow_succ, LinearIsometry.coe_mul, Function.comp_apply]
      have e2 : ((S ^ (m + 1)) x : sarkozyToep γ) = (S ^ m) (S x) := by
        rw [pow_succ, LinearIsometry.coe_mul, Function.comp_apply]
      rw [e1, hUcoe, ih, e2]
  set s0 : sarkozyToep γ :=
    (((Finsupp.single (0 : ℤ) 1 : ℤ →₀ ℝ)) : sarkozyToep γ) with hs0
  refine ⟨UniformSpace.Completion (sarkozyToep γ), inferInstance, inferInstance,
    inferInstance, U, (↑s0 : UniformSpace.Completion (sarkozyToep γ)), ?_⟩
  intro m n
  rw [hcomm, hcomm, UniformSpace.Completion.inner_coe,
    sarkozyShiftIso_pow_single γ hsymm hpos m,
    sarkozyShiftIso_pow_single γ hsymm hpos n]
  exact sarkozyToepInnerAux_single γ (m : ℤ) (n : ℤ)

/-- Correlation limit along a density subsequence (N4). -/
private lemma sarkozy_corr_limit (A : Set ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hfreq : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
      δ * (N : ℝ) ≤ ((initialSegmentCount A N : ℕ) : ℝ))
    (hNSD : ∀ a b k : ℕ, a ∈ A → b ∈ A → 0 < k → a < b → b ≠ a + k * k) :
    ∃ γ : ℤ → ℝ, (∀ d : ℤ, γ (-d) = γ d)
      ∧ (∀ s : Finset ℤ, ∀ c : ℤ → ℝ,
        0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * γ (i - j))
      ∧ (∀ k : ℕ, 0 < k → γ ((k : ℤ) * k) = 0)
      ∧ (∀ L : ℕ, 0 < L → (L : ℝ) ^ 2 * δ ^ 2 ≤
        ∑ h ∈ Finset.range L, ∑ h' ∈ Finset.range L, γ ((h : ℤ) - h')) := by
  choose Nseq hNseq hdens using fun k => hfreq (k + 1)
  have hNpos : ∀ k : ℕ, (0 : ℝ) < (Nseq k : ℝ) := fun k =>
    Nat.cast_pos.mpr ((Nat.zero_lt_succ k).trans_le (hNseq k))
  have hmem : ∀ k : ℕ, (fun d : ℤ => ((sarkozyCorr A (Nseq k) d : ℕ) : ℝ) / (Nseq k : ℝ))
      ∈ Set.univ.pi (fun _ : ℤ => Set.Icc (0 : ℝ) 1) := fun k => Set.mem_univ_pi.mpr fun d =>
    ⟨by positivity, (div_le_one (hNpos k)).mpr
      (Nat.cast_le.mpr ((sarkozy_corr_le_card A _ d).trans (sarkozy_card_le A _)))⟩
  obtain ⟨γ, -, φ, hφmono, hφlim⟩ :=
    (isCompact_univ_pi fun _ : ℤ => isCompact_Icc).tendsto_subseq hmem
  have hpt : ∀ d : ℤ, Filter.Tendsto
      (fun k : ℕ => ((sarkozyCorr A (Nseq (φ k)) d : ℕ) : ℝ) / (Nseq (φ k) : ℝ))
      Filter.atTop (nhds (γ d)) := tendsto_pi_nhds.mp hφlim
  refine ⟨γ, fun d => ?_, fun s c => ?_, fun k hk => ?_, fun L _ => ?_⟩
  · refine tendsto_nhds_unique (hpt (-d)) ?_
    simpa only [sarkozy_corr_neg] using hpt d
  · refine ge_of_tendsto' (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (hpt (i - j)).const_mul (c i * c j)) fun k => ?_
    simpa only [Finset.sum_div, mul_div_assoc] using
      div_nonneg (sarkozy_corr_nonneg A (Nseq (φ k)) s (fun d => d) c) (hNpos (φ k)).le
  · refine tendsto_nhds_unique (hpt ((k : ℤ) * k)) ?_
    simp [sarkozy_corr_sq_eq_zero A _ k hk hNSD]
  · have hNtop : Filter.Tendsto (fun k => Nseq (φ k)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono
        (fun k => hφmono.le_apply.trans ((Nat.le_succ _).trans (hNseq (φ k)))) Filter.tendsto_id
    have hlow := ((tendsto_natCast_div_add_atTop (L : ℝ)).comp hNtop).const_mul
      ((L : ℝ) ^ 2 * δ ^ 2)
    rw [mul_one] at hlow
    refine le_of_tendsto_of_tendsto' hlow (tendsto_finsetSum _ fun h _ =>
      tendsto_finsetSum _ fun h' _ => hpt ((h : ℤ) - h')) fun k => ?_
    have hN := hNpos (φ k)
    simp only [← Finset.sum_div, Function.comp_apply]
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hN]
    calc (L : ℝ) ^ 2 * δ ^ 2 * (Nseq (φ k) : ℝ) * (Nseq (φ k) : ℝ)
        = (L : ℝ) ^ 2 * (δ * (Nseq (φ k) : ℝ)) ^ 2 := by ring
      _ ≤ (L : ℝ) ^ 2 * ((sarkozyFin A (Nseq (φ k))).card : ℝ) ^ 2 := by
        gcongr
        rw [sarkozyFin_card]
        exact hdens (φ k)
      _ ≤ _ := (sarkozy_corr_fejer_lower_bound A (Nseq (φ k)) L).trans_eq (mul_comm _ _)

/-- Shift bound for range sums (N7 helper): shifting the summation index by `h` moves the sum by at
most `2 * h * B` when every term has norm at most `B`. -/
private lemma sarkozy_norm_sum_shift_sub_le {G : Type*} [SeminormedAddCommGroup G] (g : ℕ → G)
    (B : ℝ) (hg : ∀ n, ‖g n‖ ≤ B) (M h : ℕ) :
    ‖∑ n ∈ Finset.range M, g (n + h) - ∑ n ∈ Finset.range M, g n‖ ≤ 2 * (h : ℝ) * B := by
  have hdiff : ∑ n ∈ Finset.range M, g (n + h) - ∑ n ∈ Finset.range M, g n
      = ∑ k ∈ Finset.range h, g (M + k) - ∑ k ∈ Finset.range h, g k := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm, add_comm (∑ k ∈ Finset.range h, g (M + k)),
      ← Finset.sum_range_add, add_comm M h, Finset.sum_range_add]
    simp only [add_comm h]
  rw [hdiff]
  refine (norm_sub_le_of_le (norm_sum_le_of_le _ fun k _ => hg (M + k))
    (norm_sum_le_of_le _ fun k _ => hg k)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- Van der Corput shift bound (N7(i)): averaging over shifts barely moves the sum. -/
private lemma sarkozy_vdc_avg_shift {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : ℕ → E) (C : ℝ) (hC : 0 ≤ C)
    (hx : ∀ n, ‖x n‖ ≤ C) (M H : ℕ) :
    ‖(H : ℝ) • ∑ n ∈ Finset.range M, x n
      - ∑ n ∈ Finset.range M, ∑ h ∈ Finset.range H, x (n + h)‖
      ≤ 2 * (H : ℝ)^2 * C := by
  have hH : (H : ℝ) • ∑ n ∈ Finset.range M, x n
      = ∑ _h ∈ Finset.range H, ∑ n ∈ Finset.range M, x n := by
    rw [Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  rw [hH, Finset.sum_comm (s := Finset.range M), ← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le (n := fun _ => 2 * (H : ℝ) * C) _ fun h hh => ?_).trans_eq ?_
  · rw [norm_sub_rev]
    refine (sarkozy_norm_sum_shift_sub_le x C hx M h).trans ?_
    gcongr
    exact (Finset.mem_range.mp hh).le
  · simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring

/-- Square of the norm of a finite sum as a double sum of inner products. -/
private lemma sarkozy_norm_sum_sq {ι E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ι) (y : ι → E) :
    ‖∑ i ∈ s, y i‖^2 = ∑ i ∈ s, ∑ j ∈ s, inner ℝ (y i) (y j) := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  simp only [inner_sum]

/-- Van der Corput square bound (N7(ii)): the double-shifted sum via correlations. -/
private lemma sarkozy_vdc_sq_bound {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : ℕ → E) (M H : ℕ) :
    ‖∑ n ∈ Finset.range M, ∑ h ∈ Finset.range H, x (n + h)‖^2
      ≤ (M : ℝ) * (∑ h ∈ Finset.range H, ∑ h' ∈ Finset.range H,
        ∑ n ∈ Finset.range M,
        inner ℝ (x (n + h)) (x (n + h'))) := by
  calc ‖∑ n ∈ Finset.range M, ∑ h ∈ Finset.range H, x (n + h)‖^2
      ≤ (∑ n ∈ Finset.range M, ‖∑ h ∈ Finset.range H, x (n + h)‖)^2 := by
        gcongr
        exact norm_sum_le _ _
    _ ≤ (M : ℝ) * ∑ n ∈ Finset.range M, ‖∑ h ∈ Finset.range H, x (n + h)‖^2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range M)
          (f := fun n => ‖∑ h ∈ Finset.range H, x (n + h)‖)
    _ = _ := by
        simp only [sarkozy_norm_sum_sq]
        rw [Finset.sum_comm]
        exact congrArg _ (Finset.sum_congr rfl fun h _ => Finset.sum_comm)

/-- Van der Corput correlation stability (N7(iii)): the correlations of any two distinct shifts
vanish in the mean when all the lag-correlations do. -/
private lemma sarkozy_vdc_corr_tendsto {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : ℕ → E) (C : ℝ) (hC : 0 ≤ C) (hx : ∀ n, ‖x n‖ ≤ C)
    (hcorr : ∀ d : ℕ, 1 ≤ d → Filter.Tendsto
      (fun (M : ℕ) => (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, inner ℝ (x (n + d)) (x n))
      Filter.atTop (nhds 0)) {h h' : ℕ} (hne : h ≠ h') :
    Filter.Tendsto (fun (M : ℕ) =>
      (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, inner ℝ (x (n + h)) (x (n + h')))
      Filter.atTop (nhds 0) := by
  wlog hlt : h' < h generalizing h h'
  · simpa only [real_inner_comm] using this hne.symm (by omega)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlt.le
  have hshift : ∀ M : ℕ, ‖(M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, inner ℝ (x (n + (h' + d))) (x (n + h'))
      - (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, inner ℝ (x (n + d)) (x n)‖
      ≤ 2 * (h' : ℝ) * (C * C) / M := by
    intro M
    have hS := sarkozy_norm_sum_shift_sub_le (fun m => inner ℝ (x (m + d)) (x m)) (C * C)
      (fun m => (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
        (mul_le_mul (hx _) (hx _) (norm_nonneg _) hC)) M h'
    rw [← mul_sub, norm_mul, norm_inv, Real.norm_natCast, div_eq_inv_mul]
    simp only [add_assoc] at hS
    gcongr
  simpa using (squeeze_zero_norm hshift (tendsto_const_div_atTop_nhds_zero_nat _)).add
    (hcorr d (by omega))

/-- Hilbert-space van der Corput lemma (N8): vanishing lag-correlations kill the mean. -/
lemma sarkozy_vdc_tendsto {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : ℕ → E) (C : ℝ) (hC : 0 ≤ C)
    (hx : ∀ n, ‖x n‖ ≤ C)
    (hcorr : ∀ d : ℕ, 1 ≤ d → Filter.Tendsto
      (fun (M : ℕ) => (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, inner ℝ (x (n + d)) (x n))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun (M : ℕ) => (M : ℝ)⁻¹ • ∑ n ∈ Finset.range M, x n)
      Filter.atTop (nhds 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨H, hHε, hH⟩ := (((tendsto_const_div_atTop_nhds_zero_nat (C^2)).eventually_lt_const
    (pow_pos hε 2)).and (Filter.eventually_gt_atTop 0)).exists
  -- bound the diagonal correlations by `C ^ 2`; the off-diagonal ones vanish in the limit
  let F : ℕ → ℝ := fun M => ∑ h ∈ Finset.range H, ∑ h' ∈ Finset.range H, if h = h' then C^2 else
    (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, inner ℝ (x (n + h)) (x (n + h'))
  have hF : Filter.Tendsto F Filter.atTop (nhds (H * C^2)) := by
    have hsum : (H * C^2 : ℝ)
        = ∑ h ∈ Finset.range H, ∑ h' ∈ Finset.range H, if h = h' then C^2 else 0 := by
      simp +contextual
    rw [hsum]
    refine tendsto_finsetSum _ fun h _ => tendsto_finsetSum _ fun h' _ => ?_
    split_ifs with hne
    · exact tendsto_const_nhds
    · exact sarkozy_vdc_corr_tendsto x C hC hx hcorr hne
  have hlim : Filter.Tendsto (fun M : ℕ => √((H : ℝ)⁻¹^2 * F M) + 2 * (H : ℝ) * C / M)
      Filter.atTop (nhds √(C^2 / H)) := by
    convert (hF.const_mul ((H : ℝ)⁻¹^2)).sqrt.add
      (tendsto_const_div_atTop_nhds_zero_nat (2 * (H : ℝ) * C)) using 2
    rw [add_zero]
    congr 1
    field_simp
  filter_upwards [hlim.eventually_lt_const ((Real.sqrt_lt' hε).mpr hHε),
    Filter.eventually_gt_atTop 0] with M hM hM0
  rw [dist_zero_right]
  refine lt_of_le_of_lt ?_ hM
  -- compare the average with the average over all shifts below `H`
  have hdecomp : (M : ℝ)⁻¹ • ∑ n ∈ Finset.range M, x n
      = ((M : ℝ) * H)⁻¹ • ∑ n ∈ Finset.range M, ∑ h ∈ Finset.range H, x (n + h)
        + ((M : ℝ) * H)⁻¹ • ((H : ℝ) • ∑ n ∈ Finset.range M, x n
          - ∑ n ∈ Finset.range M, ∑ h ∈ Finset.range H, x (n + h)) := by
    rw [← smul_add, add_sub_cancel, smul_smul]
    congr 1
    field_simp
  rw [hdecomp]
  refine norm_add_le_of_le ?_ ?_
  · refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity)]
    calc ((M : ℝ) * H)⁻¹^2 * ‖∑ n ∈ Finset.range M, ∑ h ∈ Finset.range H, x (n + h)‖^2
        ≤ ((M : ℝ) * H)⁻¹^2 * ((M : ℝ) * ∑ h ∈ Finset.range H, ∑ h' ∈ Finset.range H,
            ∑ n ∈ Finset.range M, inner ℝ (x (n + h)) (x (n + h'))) := by
          gcongr
          exact sarkozy_vdc_sq_bound x M H
      _ = (H : ℝ)⁻¹^2 * ∑ h ∈ Finset.range H, ∑ h' ∈ Finset.range H,
            (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, inner ℝ (x (n + h)) (x (n + h')) := by
          simp only [← Finset.mul_sum]
          field_simp
      _ ≤ (H : ℝ)⁻¹^2 * F M := by
          dsimp only [F]
          gcongr with h _ h' _
          split_ifs with heq
          · subst heq
            rw [inv_mul_le_iff₀ (by positivity)]
            refine (Finset.sum_le_card_nsmul _ _ (C^2) fun n _ => ?_).trans_eq (by simp)
            rw [real_inner_self_eq_norm_sq]
            gcongr
            exact hx _
          · exact le_rfl
  · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ ((M : ℝ) * H)⁻¹ * (2 * (H : ℝ)^2 * C) := by
          gcongr
          exact sarkozy_vdc_avg_shift x C hC hx M H
      _ = 2 * (H : ℝ) * C / M := by field_simp

/-- Fixed-point submodule of a power of an isometry (N9–N12 setup). -/
private def sarkozyFix {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H →ₗᵢ[ℝ] H) (m : ℕ) : Submodule ℝ H :=
  LinearMap.eqLocus ((U ^ m).toLinearMap) LinearMap.id

/-- Closed span of all nontrivial fixed-point submodules (N9–N12 setup). -/
private def sarkozyWclos {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (U : H →ₗᵢ[ℝ] H) : Submodule ℝ H :=
  (⨆ j : ℕ, sarkozyFix U (j + 1)).topologicalClosure

/-- Mean ergodic theorem for a power of an isometry (N9, N12 helper): for a linear isometry `U`
of a real Hilbert space, `m : ℕ` and `v`, the averages `M⁻¹ • ∑_{n < M} (U ^ m) ^ n v` converge
to a vector `p ∈ sarkozyFix U m`, and `v - p` is orthogonal to every vector of
`sarkozyFix U m`. -/
private lemma sarkozyFix_mean_ergodic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (U : H →ₗᵢ[ℝ] H) (m : ℕ) (v : H) :
    ∃ p ∈ sarkozyFix U m,
      Filter.Tendsto (fun M : ℕ => (M:ℝ)⁻¹ • ∑ n ∈ Finset.range M, ((U ^ m) ^ n) v)
        Filter.atTop (nhds p) ∧
      ∀ z ∈ sarkozyFix U m, inner ℝ z (v - p) = 0 := by
  have hnormT : ‖((U ^ m).toContinuousLinearMap : H →L[ℝ] H)‖ ≤ 1 :=
    LinearIsometry.norm_toContinuousLinearMap_le _
  have hergodic := ContinuousLinearMap.tendsto_birkhoffAverage_orthogonalProjection
    ((U ^ m).toContinuousLinearMap) hnormT v
  -- the fixed-point submodule of the mean ergodic theorem, which is `sarkozyFix U m`
  let K := (U ^ m).toContinuousLinearMap.toLinearMap.eqLocus (1 : H →L[ℝ] H).toLinearMap
  let p := K.orthogonalProjectionOnto v
  refine ⟨(p : H), p.property, hergodic.congr fun M => ?_, fun z hz =>
    Submodule.inner_right_of_mem_orthogonal hz
      (Submodule.sub_starProjection_mem_orthogonal (K := K) v)⟩
  -- Birkhoff averages are scaled orbit sums
  simp only [birkhoffAverage, birkhoffSum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  simp only [LinearIsometry.coe_pow, LinearIsometry.coe_toContinuousLinearMap, id_eq]

/-- Quadratic correlations vanish on the orthocomplement (N9). -/
private lemma sarkozy_quad_corr_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (U : H →ₗᵢ[ℝ] H)
    (w : H) (hw : w ∈ (sarkozyWclos U)ᗮ) (Q h : ℕ) (hQ : 1 ≤ Q) (hh : 1 ≤ h) :
    Filter.Tendsto
      (fun (M : ℕ) => (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M,
        inner ℝ ((U ^ (Q*Q*((n+h)*(n+h)))) w) ((U ^ (Q*Q*(n*n))) w))
      Filter.atTop (nhds 0) := by
  have ha1 : 1 ≤ 2*Q*Q*h :=
    calc (1:ℕ) = 1*1*1*1 := by ring
      _ ≤ 2*Q*Q*h :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) hQ) hQ) hh
  -- per-term reduction to a linear orbit correlation
  have hexp : ∀ n : ℕ, inner ℝ ((U^(Q*Q*((n+h)*(n+h)))) w) ((U^(Q*Q*(n*n))) w)
      = inner ℝ ((((U^(2*Q*Q*h))^n)) ((U^(Q*Q*(h*h))) w)) w := by
    intro n
    have he : Q*Q*((n+h)*(n+h))
        = Q*Q*(n*n) + ((2*Q*Q*h)*n + Q*Q*(h*h)) := by ring
    have hinner : ((U^((2*Q*Q*h)*n + Q*Q*(h*h))) w)
        = ((((U^(2*Q*Q*h))^n)) ((U^(Q*Q*(h*h))) w)) := by
      rw [pow_add, LinearIsometry.coe_mul, Function.comp_apply, pow_mul]
    have hU : ((U^(Q*Q*((n+h)*(n+h)))) w)
        = ((U^(Q*Q*(n*n))) (((U^((2*Q*Q*h)*n + Q*Q*(h*h))) w))) := by
      rw [he, pow_add, LinearIsometry.coe_mul, Function.comp_apply]
    rw [hU, hinner]
    exact LinearIsometry.inner_map_map _ _ _
  obtain ⟨p, hpfix, hconv, -⟩ :=
    sarkozyFix_mean_ergodic U (2*Q*Q*h) ((U^(Q*Q*(h*h))) w)
  have hMeq : ∀ M : ℕ, (M:ℝ)⁻¹ * ∑ n ∈ Finset.range M,
        inner ℝ ((U ^ (Q*Q*((n+h)*(n+h)))) w) ((U ^ (Q*Q*(n*n))) w)
      = inner ℝ ((M:ℝ)⁻¹ • ∑ n ∈ Finset.range M,
        ((((U^(2*Q*Q*h))^n)) ((U^(Q*Q*(h*h))) w))) w := by
    intro M
    rw [real_inner_smul_left, sum_inner]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    exact hexp n
  -- the ergodic limit lies in W
  have haW : p ∈ sarkozyWclos U := by
    have h1 : sarkozyFix U (2*Q*Q*h) ≤ ⨆ j : ℕ, sarkozyFix U (j + 1) := by
      have heq : sarkozyFix U (2*Q*Q*h) = sarkozyFix U ((2*Q*Q*h - 1) + 1) := by
        congr 1
        omega
      rw [heq]
      exact le_iSup (fun j => sarkozyFix U (j + 1)) _
    exact Submodule.le_topologicalClosure _ (h1 hpfix)
  have hzero : inner ℝ p w = 0 :=
    Submodule.inner_right_of_mem_orthogonal haW hw
  have hlim : Filter.Tendsto (fun M : ℕ => inner ℝ ((M:ℝ)⁻¹ • ∑ n ∈ Finset.range M,
      ((((U^(2*Q*Q*h))^n)) ((U^(Q*Q*(h*h))) w))) w)
      Filter.atTop (nhds (inner ℝ p w)) :=
    Filter.Tendsto.inner hconv tendsto_const_nhds
  rw [hzero] at hlim
  exact Filter.Tendsto.congr (fun M => (hMeq M).symm) hlim

/-- Quadratic averages vanish on the orthocomplement (N10). -/
private lemma sarkozy_quad_avg_tendsto {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (U : H →ₗᵢ[ℝ] H)
    (w : H) (hw : w ∈ (sarkozyWclos U)ᗮ) (Q : ℕ) (hQ : 1 ≤ Q) :
    Filter.Tendsto
      (fun (M : ℕ) => (M : ℝ)⁻¹ • ∑ n ∈ Finset.range M, ((U ^ (Q*Q*(n*n))) w))
      Filter.atTop (nhds 0) := by
  have h := sarkozy_vdc_tendsto (x := fun n => ((U ^ (Q*Q*(n*n))) w)) (C := ‖w‖)
    (norm_nonneg _) (fun n => le_of_eq (((U ^ (Q*Q*(n*n))).norm_map) w))
    (fun d hd => sarkozy_quad_corr_tendsto U w hw Q d hQ hd)
  exact h

/-- Membership in a fixed-point submodule from the isometry equation (N11 helper). -/
private lemma sarkozyFix_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H →ₗᵢ[ℝ] H) (m : ℕ) (x : H) (h : (U ^ m) x = x) : x ∈ sarkozyFix U m := by
  change x ∈ LinearMap.eqLocus ((U ^ m).toLinearMap) (LinearMap.id : H →ₗ[ℝ] H)
  rw [LinearMap.mem_eqLocus]
  change (((U ^ m) x = x))
  exact h

/-- Isometry equation from fixed-point submodule membership (N11 helper). -/
private lemma sarkozyFix_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H →ₗᵢ[ℝ] H) (m : ℕ) (x : H) (h : x ∈ sarkozyFix U m) : (U ^ m) x = x := by
  have h2 : ((U ^ m).toLinearMap) x = (LinearMap.id : H →ₗ[ℝ] H) x := by
    have := h
    change x ∈ LinearMap.eqLocus ((U ^ m).toLinearMap) (LinearMap.id : H →ₗ[ℝ] H) at this
    rwa [LinearMap.mem_eqLocus] at this
  change (((U ^ m) x = x))
  exact h2

/-- Iterating a fixed point stays fixed (N11 helper). -/
private lemma sarkozyFix_pow_iter {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H →ₗᵢ[ℝ] H) {m : ℕ} {x : H} (h : (U ^ m) x = x) (k : ℕ) :
    (((U ^ m) ^ k) x = x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, LinearIsometry.coe_mul, Function.comp_apply, h]
    exact ih

/-- Fixed-point submodules grow along divisibility (N11 helper). -/
private lemma sarkozyFix_mono_div {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (U : H →ₗᵢ[ℝ] H) {a c : ℕ} (h : a ∣ c) : sarkozyFix U a ≤ sarkozyFix U c := by
  intro x hx
  obtain ⟨k, rfl⟩ := h
  have hxa := sarkozyFix_eq U a x hx
  have hkk : (((U ^ a) ^ k) x = x) := sarkozyFix_pow_iter U hxa k
  have hck : (U ^ (a * k)) x = x := by
    rw [pow_mul]
    exact hkk
  exact sarkozyFix_mem U (a * k) x hck

/-- Hilbert-space Sárközy recurrence (N11): square-return correlations force orthogonality
to every fixed vector. -/
private lemma sarkozy_hilbert_sarkozy {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (U : H →ₗᵢ[ℝ] H) (v : H)
    (hhyp : ∀ k : ℕ, 0 < k → inner ℝ ((U ^ (k*k)) v) v = 0) :
    ∀ u : H, U u = u → inner ℝ u v = 0 := by
  let _hWcomplete : CompleteSpace ↥(sarkozyWclos U) :=
    completeSpace_coe_iff_isComplete.mpr (Submodule.isClosed_topologicalClosure _).isComplete
  -- split `v` into its projection `r` on `sarkozyWclos U` and an orthogonal remainder `w`
  obtain ⟨r, hr_mem, w, hw_mem, rfl⟩ := (sarkozyWclos U).exists_add_mem_mem_orthogonal v
  have hrv : inner ℝ r (r + w) = ‖r‖^2 := by
    rw [inner_add_right, real_inner_self_eq_norm_sq,
      Submodule.inner_right_of_mem_orthogonal hr_mem hw_mem, add_zero]
  have hdirected : Directed (· ≤ ·) (fun j => sarkozyFix U (j + 1)) := fun i j =>
    ⟨i * j + i + j, sarkozyFix_mono_div U ⟨j + 1, by ring⟩, sarkozyFix_mono_div U ⟨i + 1, by ring⟩⟩
  -- the per-threshold estimate
  have hmain : ∀ ε : ℝ, 0 < ε → ‖r‖^2 ≤ 2*ε*‖r + w‖ := by
    intro ε hε
    obtain ⟨b, hbmem, hdist⟩ := Metric.mem_closure_iff.mp hr_mem ε hε
    obtain ⟨j, hjb⟩ := (Submodule.mem_iSup_of_directed _ hdirected).mp hbmem
    rw [dist_eq_norm] at hdist
    have hbQ : ∀ n : ℕ, (U^((j+1)*(j+1)*(n*n))) b = b := fun n =>
      sarkozyFix_eq U _ b (sarkozyFix_mono_div U ⟨(j+1)*(n*n), by ring⟩ hjb)
    -- the averages of `v` against itself collapse to their `n = 0` term
    have hv : ∀ M : ℕ, (M:ℝ)⁻¹ * ∑ n ∈ Finset.range M,
        inner ℝ ((U^((j+1)*(j+1)*(n*n))) (r + w)) (r + w) = ‖r + w‖^2 / M := by
      rintro (_ | M)
      · simp
      · rw [Finset.sum_range_succ', Finset.sum_eq_zero fun n _ => ?_]
        · simp [div_eq_inv_mul]
        · rw [show (j+1)*(j+1)*((n+1)*(n+1)) = ((j+1)*(n+1))*((j+1)*(n+1)) by ring]
          exact hhyp _ (by positivity)
    have hw : Filter.Tendsto (fun M : ℕ => (M:ℝ)⁻¹ * ∑ n ∈ Finset.range M,
        inner ℝ ((U^((j+1)*(j+1)*(n*n))) w) (r + w)) Filter.atTop (nhds 0) := by
      simpa only [real_inner_smul_left, sum_inner, inner_zero_left] using
        (sarkozy_quad_avg_tendsto U w hw_mem (j+1) (Nat.le_add_left 1 j)).inner (𝕜 := ℝ)
          (tendsto_const_nhds (x := r + w))
    have hr : Filter.Tendsto (fun M : ℕ => (M:ℝ)⁻¹ * ∑ n ∈ Finset.range M,
        inner ℝ ((U^((j+1)*(j+1)*(n*n))) r) (r + w)) Filter.atTop (nhds 0) := by
      have h := (tendsto_const_div_atTop_nhds_zero_nat (‖r + w‖^2)).sub hw
      rw [sub_zero] at h
      refine h.congr fun M => ?_
      rw [← hv, ← mul_sub, ← Finset.sum_sub_distrib]
      simp only [← inner_sub_left (𝕜 := ℝ), ← map_sub, add_sub_cancel_right]
    have hbound : ∀ y : H, ‖y‖ = ‖r - b‖ → |inner ℝ y (r + w)| ≤ ε*‖r + w‖ := fun y hy =>
      (abs_real_inner_le_norm y _).trans (by rw [hy]; gcongr)
    have hterm_lb : ∀ n : ℕ, ‖r‖^2 - 2*ε*‖r + w‖
        ≤ inner ℝ ((U^((j+1)*(j+1)*(n*n))) r) (r + w) := by
      intro n
      have h1 := (abs_le.mp (hbound (r - b) rfl)).2
      have h2 := (abs_le.mp (hbound _ ((U^((j+1)*(j+1)*(n*n))).norm_map (r - b)))).1
      rw [inner_sub_left, hrv] at h1
      rw [map_sub, hbQ, inner_sub_left] at h2
      linarith
    refine sub_nonpos.mp (ge_of_tendsto hr ((Filter.eventually_gt_atTop 0).mono fun M hM => ?_))
    rw [le_inv_mul_iff₀ (Nat.cast_pos.mpr hM)]
    simpa using Finset.card_nsmul_le_sum (Finset.range M) _ _ fun n _ => hterm_lb n
  have hr0 : r = 0 := by
    have hsq : ‖r‖^2 ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
      refine (hmain (ε / (2 * (‖r + w‖ + 1))) (by positivity)).trans ?_
      rw [zero_add, show 2 * (ε / (2 * (‖r + w‖ + 1))) * ‖r + w‖
        = ε * (‖r + w‖ / (‖r + w‖ + 1)) by field_simp]
      exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr (by linarith))
    simpa using hsq
  intro u hu
  have huW : u ∈ sarkozyWclos U := Submodule.le_topologicalClosure _
    (le_iSup (fun j => sarkozyFix U (j + 1)) 0 (sarkozyFix_mem U 1 u (by rwa [pow_one])))
  rw [hr0, zero_add]
  exact Submodule.inner_right_of_mem_orthogonal huW hw_mem

/-- Mean-ergodic fixed vector with positive correlation (N12). -/
private lemma sarkozy_fixed_inner_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (U : H →ₗᵢ[ℝ] H) (v : H) (δ : ℝ)
    (hδ : 0 < δ)
    (hfej : ∀ L : ℕ, 0 < L → (L:ℝ)^2 * δ^2 ≤ ∑ h ∈ Finset.range L, ∑ h' ∈ Finset.range L,
      inner ℝ ((U^h) v) ((U^h') v)) :
    ∃ u : H, (U u = u) ∧ 0 < inner ℝ u v := by
  obtain ⟨p, hpfix, hconv, hporth⟩ := sarkozyFix_mean_ergodic U 1 v
  simp only [pow_one] at hconv
  have hple : δ ≤ ‖p‖ := by
    refine ge_of_tendsto hconv.norm ((Filter.eventually_gt_atTop 0).mono fun L hL => ?_)
    have hL' : (0:ℝ) < L := Nat.cast_pos.mpr hL
    rw [norm_smul, norm_inv, Real.norm_natCast, le_inv_mul_iff₀ hL']
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), mul_pow, sarkozy_norm_sum_sq]
    exact hfej L hL
  refine ⟨p, by simpa only [pow_one] using sarkozyFix_eq U 1 p hpfix, ?_⟩
  have hinner : inner ℝ p v = ‖p‖^2 := by
    rw [← sub_eq_zero, ← real_inner_self_eq_norm_sq, ← inner_sub_right]
    exact hporth p hpfix
  rw [hinner]
  exact pow_pos (hδ.trans_le hple) 2

/--
**Furstenberg–Sárközy theorem.** Let $A$ be a set of natural numbers, and suppose there is a
real number $\delta > 0$ such that for every natural number $M$ there is a natural number $N \ge M$
with $\delta N \le |A \cap \{0, 1, \dots, N - 1\}|$. Then there are $a, b \in A$ and a natural
number $k > 0$ with $a < b$ and $b = a + k^2$.

Proves `Wanted` entry `furstenberg_sarkozy`.

Source: A. Sárközy, Acta Math. Acad. Sci. Hungar. 31 (1978) and H. Furstenberg,
J. Analyse Math. 31 (1977); Lean states positive upper density via `initialSegmentCount` with
arbitrarily large N.
-/
public theorem furstenberg_sarkozy :
    ∀ A : Set ℕ,
      (∃ δ : ℝ, 0 < δ ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
        δ * (N : ℝ) ≤ ((initialSegmentCount A N : ℕ) : ℝ)) →
      ∃ a b k : ℕ, a ∈ A ∧ b ∈ A ∧ 0 < k ∧ a < b ∧ b = a + k * k := by
  intro A hA
  obtain ⟨δ, hδ, hfreq⟩ := hA
  by_contra hcon
  push Not at hcon
  obtain ⟨γ, hsymm, hpos, hzero, hfej⟩ := sarkozy_corr_limit A δ hδ hfreq hcon
  obtain ⟨E, hN, hI, hC, U, v, huv⟩ := sarkozy_dilation γ hsymm hpos
  let hN' := hN
  let hI' := hI
  let hC' := hC
  have hU0 : ((U ^ (0:ℕ)) v) = v := by simp
  have h11hyp : ∀ k : ℕ, 0 < k → inner ℝ ((U ^ (k*k)) v) v = 0 := by
    intro k hk
    have h1 : inner ℝ ((U ^ (k*k)) v) ((U ^ (0:ℕ)) v)
        = γ ((((k*k : ℕ)):ℤ) - (((0:ℕ)):ℤ)) := huv (k*k) 0
    rw [hU0] at h1
    rw [h1]
    have ecast : ((((k*k : ℕ)):ℤ) - (((0:ℕ)):ℤ)) = (k:ℤ)*(k:ℤ) := by
      rw [Nat.cast_mul, Nat.cast_zero, sub_zero]
    rw [ecast]
    exact hzero k hk
  have h12hyp : ∀ L : ℕ, 0 < L → (L:ℝ)^2 * δ^2 ≤ ∑ h ∈ Finset.range L,
      ∑ h' ∈ Finset.range L, inner ℝ ((U^h) v) ((U^h') v) := by
    intro L hL
    calc (L:ℝ)^2 * δ^2
        ≤ ∑ h ∈ Finset.range L, ∑ h' ∈ Finset.range L, γ ((h:ℤ) - h') :=
          hfej L hL
      _ = ∑ h ∈ Finset.range L, ∑ h' ∈ Finset.range L,
          inner ℝ ((U^h) v) ((U^h') v) := by
          apply Finset.sum_congr rfl
          intro h _
          apply Finset.sum_congr rfl
          intro h' _
          exact (huv h h').symm
  obtain ⟨u, hu, hpos_inner⟩ := sarkozy_fixed_inner_pos U v δ hδ h12hyp
  have h11 := sarkozy_hilbert_sarkozy U v h11hyp u hu
  linarith

end MathlibExt.Combinatorics.Additive.SarkozyWanted
