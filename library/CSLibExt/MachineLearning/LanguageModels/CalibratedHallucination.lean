/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MathlibExt.Probability.MarkovMixing
public import CSLibExt.InformationRetrieval.PageRank

/-!
# Calibrated language models must hallucinate (finite core)

Finite core of Kalai and Vempala, *Calibrated Language Models Must
Hallucinate*, arXiv:2311.14648v3: coarsening and calibration
(Definition 1), the level-set miscalibration `Mis_∞` (Eq. (2)), the
adaptive partition and the miscalibration `Mis_b` (Definition 2),
Lemma 2 and Theorem 1. Lemma 2 and Theorem 1 are proved in the finite
setting: a finite set of factoids, as in the source, and a finitely
supported prior `ν = ∑ i, w i δ_{p i}` in place of the source's
`ν ∈ Δ(Δ(Y))`: draw `i` with probability `w i` and use `p i` (a
distribution over distributions on `Y`, not the mean distribution
`∑ i, w i • p i`). The module provides only the vocabulary used to state
Corollary 1: pushforward, facts, hallucinations, observed factoids
(Eq. (4)), the monofact rate (Eq. (5)), sparsity (Assumption 1) and
regularity (Definitions 3 and 4), for a finite set of documents and a
finitely supported prior over document distributions, which draws the
world `i`, with document distribution `D i`, with probability `w i`.

`Mis_b(g, p) = 0` implies that `g` is calibrated to `p`
(`isCalibratedTo_of_mis_eq_zero`), but the converse, which the source
states for every `b`, fails. A bin of the adaptive partition can contain
points where `g` takes different values, and coarsening `p` over such a
bin cannot return `g`. For example, `p = g = (1/2, 1/2, 0)` is
calibrated to itself; with `b = 2` the threshold is `t₁ = 1/2`, so the
closed first bin `[0, t₁]` is all of `Y` and `Mis₂(p, p) = 1/3`, while
`Mis_∞(p, p) = 0` (`isCalibratedTo_iff_misInf_eq_zero`). Since
`1/b ≤ min_{y ∈ supp g} g(y)` here, the same example also contradicts
the source's remark that `Mis_b = Mis_∞` for such `b`.
-/

@[expose] public section

namespace Cslib
namespace MachineLearning
namespace CalibratedHallucination

open MathlibExt.Probability.MarkovMixing (tvDist)
open Cslib.InformationRetrieval.PageRank (IsProbVec)

section Coarsening

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The `P`-coarsening of `D : Y → ℝ` (Definition 1): each point `y` gets
the average `(∑ z ∈ B, D z) / |B|` of `D` over the block `B` of `P` that
contains `y`. -/
noncomputable def coarsen (P : Finpartition (Finset.univ : Finset Y)) (D : Y → ℝ) :
    Y → ℝ :=
  fun y => (∑ z ∈ P.part y, D z) / (P.part y).card

/-- `g` is calibrated to `p` (Definition 1) when `g = coarsen P p` for some
partition `P` of `Y`. -/
def IsCalibratedTo (g p : Y → ℝ) : Prop :=
  ∃ P : Finpartition (Finset.univ : Finset Y), g = coarsen P p

/-- The level-set partition `B(g)` of `Y`: `y` and `z` lie in the same block
exactly when `g y = g z`. -/
noncomputable def levelPartition (g : Y → ℝ) :
    Finpartition (Finset.univ : Finset Y) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker g)

/-- `‖p^{B(g)} − g‖_TV = (1/2) ∑ y, |p^{B(g)}(y) − g(y)|` for the coarsening
`p^{B(g)}` of `p` along the level sets of `g`, defined for all real functions
`g` and `p`. When `g` and `p` are probability vectors, this is the total
variation distance between `p^{B(g)}` and `g`, the source's level-set
miscalibration `Mis_∞(g, p)` (Eq. (2)). -/
noncomputable def misInf (g p : Y → ℝ) : ℝ :=
  tvDist (coarsen (levelPartition g) p) g

/-- For a finite type `Y` with decidable equality, a partition `P` of `Y`,
any `A ⊆ Y` and any `f : Y → ℝ`, the sum of `f` over `A` is the sum over the
blocks `t` of `P` of the sums of `f` over `t ∩ A`. -/
private lemma sum_eq_sum_parts_inter (P : Finpartition (Finset.univ : Finset Y))
    (A : Finset Y) (f : Y → ℝ) :
    ∑ y ∈ A, f y = ∑ t ∈ P.parts, ∑ y ∈ t ∩ A, f y := by
  have hA : A = P.parts.biUnion (fun t => t ∩ A) := by
    simpa only [P.biUnion_parts, Finset.univ_inter, id_eq] using
      (Finset.biUnion_inter P.parts id A)
  have hdisj : Set.PairwiseDisjoint (P.parts : Set (Finset Y)) (fun t => t ∩ A) := by
    intro t ht u hu hne
    exact Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
      (P.disjoint ht hu hne)
  conv_lhs => rw [hA]
  exact Finset.sum_biUnion hdisj

/-- For a finite type `Y` with decidable equality, a partition `P` of `Y`, any
`D : Y → ℝ` and any `A ⊆ Y` that contains the block of `P` around each of its
points, the `P`-coarsening of `D` and `D` itself have the same sum over `A`. -/
private lemma sum_coarsen_of_part_subset (P : Finpartition (Finset.univ : Finset Y))
    (D : Y → ℝ) {A : Finset Y} (hA : ∀ y ∈ A, P.part y ⊆ A) :
    ∑ y ∈ A, coarsen P D y = ∑ y ∈ A, D y := by
  rw [sum_eq_sum_parts_inter P A (coarsen P D), sum_eq_sum_parts_inter P A D]
  refine Finset.sum_congr rfl fun t ht => ?_
  rcases (t ∩ A).eq_empty_or_nonempty with h | ⟨y, hy⟩
  · rw [h]
    simp
  have hyt := (Finset.mem_inter.1 hy).1
  have htA : t ∩ A = t := Finset.inter_eq_left.2
    (P.part_eq_of_mem ht hyt ▸ hA y (Finset.mem_inter.1 hy).2)
  have hcard : (t.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hyt)
  rw [htA, Finset.sum_congr rfl fun y hy => show coarsen P D y = (∑ z ∈ t, D z) / t.card by
    rw [coarsen, P.part_eq_of_mem ht hy], Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hcard]

theorem sum_coarsen (P : Finpartition (Finset.univ : Finset Y)) (D : Y → ℝ) :
    ∑ y, coarsen P D y = ∑ y, D y :=
  sum_coarsen_of_part_subset P D fun _ _ => Finset.subset_univ _

omit [DecidableEq Y] in
/-- Two real-valued functions `μ` and `ν` on a finite type `Y` at total
variation distance `(1/2) ∑ y, |μ y − ν y| = 0` are equal. -/
private lemma eq_of_tvDist_eq_zero {μ ν : Y → ℝ} (h : tvDist μ ν = 0) : μ = ν := by
  rw [MathlibExt.Probability.MarkovMixing.tvDist_eq_sum_abs_sub_div_two,
    div_eq_zero_iff] at h
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => abs_nonneg _)).mp (h.resolve_right two_ne_zero)
  funext y
  exact sub_eq_zero.mp (abs_eq_zero.mp (hall y (Finset.mem_univ y)))

/-- For any real functions `g` and `p` on `Y` (no normalization is needed),
`g` is calibrated to `p` exactly when `misInf g p = 0`; for probability vectors
this reads `Mis_∞(g, p) = 0`. -/
theorem isCalibratedTo_iff_misInf_eq_zero {g p : Y → ℝ} :
    IsCalibratedTo g p ↔ misInf g p = 0 := by
  classical
  refine ⟨?_, fun h0 => ⟨levelPartition g, (eq_of_tvDist_eq_zero h0).symm⟩⟩
  rintro ⟨P, hP⟩
  have hLpart : ∀ y, (levelPartition g).part y = Finset.univ.filter fun z => g z = g y := by
    intro y
    ext z
    rw [Finset.mem_filter, levelPartition, Finpartition.mem_part_ofSetoid_iff_rel]
    exact ⟨fun h => ⟨Finset.mem_univ z, h.symm⟩, fun h => h.2.symm⟩
  have hmain : coarsen (levelPartition g) p = g := by
    funext y
    have hne : ((Finset.univ.filter fun z => g z = g y).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem (by simp : y ∈ _))
    -- A level set of `g` is a union of blocks of `P`, on which `p` and `g` have the same sum.
    rw [coarsen, hLpart, ← sum_coarsen_of_part_subset P p, ← hP,
      Finset.sum_congr rfl fun z hz => (Finset.mem_filter.1 hz).2, Finset.sum_const,
      nsmul_eq_mul, mul_div_cancel_left₀ _ hne]
    intro z hz w hw
    have hwz : P.part w = P.part z := P.part_eq_of_mem (P.part_mem.2 (Finset.mem_univ z)) hw
    rw [Finset.mem_filter] at hz ⊢
    refine ⟨Finset.mem_univ w, Eq.trans ?_ hz.2⟩
    rw [hP, coarsen, coarsen, hwz]
  rw [misInf, hmain]
  exact MathlibExt.Probability.MarkovMixing.tvDist_self g

end Coarsening

section AdaptiveBins

variable {Y : Type*} [Fintype Y]

/-- The adaptive-bin threshold of Definition 2,
`t_i = sup {z ∈ [0, 1] | ∑_{y : g y ≤ z} g y ≤ i / b}` (with `i / 0 = 0`).
It is defined for every `g`, `b` and `i`; the set contains `0` and lies in
`[0, 1]`, so `0 ≤ t_i ≤ 1`. -/
noncomputable def binThreshold (g : Y → ℝ) (b i : ℕ) : ℝ :=
  sSup {z : ℝ | z ∈ Set.Icc (0 : ℝ) 1 ∧
    (∑ y ∈ Finset.univ.filter (fun y => g y ≤ z), g y) ≤ (i : ℝ) / b}

/-- `binIndex g b y = sInf {i : ℕ | g y ≤ t_{i+1}}`, defined for every `g`,
`b` and `y`: when no threshold reaches `g y` the set is empty and the value
is `0` (for instance when `g y > 1`, as every threshold is at most `1`).
When `g` is a probability vector and `1 ≤ b`, the set is nonempty, and
`binIndex g b y` is its least element `i < b`: the 0-based index of the
adaptive bin containing `y`, which is `B_[0, t_1]` for `i = 0` and
`B_(t_i, t_{i+1}]` otherwise (`binIndex_spec`). -/
noncomputable def binIndex (g : Y → ℝ) (b : ℕ) (y : Y) : ℕ :=
  sInf {i : ℕ | g y ≤ binThreshold g b (i + 1)}

theorem binThreshold_mono (g : Y → ℝ) (b : ℕ) : Monotone (binThreshold g b) := by
  intro i j hij
  have hle : (i : ℝ) / b ≤ (j : ℝ) / b := by
    by_cases hb : (b : ℝ) = 0
    · rw [hb, div_zero, div_zero]
    · have hb' : (0 : ℝ) < b := lt_of_le_of_ne (Nat.cast_nonneg b) (Ne.symm hb)
      have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
      gcongr
  change sSup {z : ℝ | z ∈ Set.Icc (0 : ℝ) 1 ∧
      (∑ y ∈ Finset.univ.filter (fun y => g y ≤ z), g y) ≤ (i : ℝ) / b}
    ≤ sSup {z : ℝ | z ∈ Set.Icc (0 : ℝ) 1 ∧
      (∑ y ∈ Finset.univ.filter (fun y => g y ≤ z), g y) ≤ (j : ℝ) / b}
  apply csSup_le_csSup
  · exact ⟨1, fun z hz => (Set.mem_Icc.mp hz.1).2⟩
  · refine ⟨0, Set.mem_Icc.mpr ⟨le_rfl, zero_le_one⟩, ?_⟩
    have h0 : ∑ y ∈ Finset.univ.filter (fun y => g y ≤ 0), g y ≤ 0 := by
      apply Finset.sum_nonpos
      intro y hy
      exact (Finset.mem_filter.mp hy).2
    have hbi : (0 : ℝ) ≤ (i : ℝ) / b := by positivity
    exact le_trans h0 hbi
  · intro z hz
    exact ⟨hz.1, le_trans hz.2 hle⟩

theorem binThreshold_self {g : Y → ℝ} (hg : IsProbVec g) {b : ℕ}
    (hb : 1 ≤ b) : binThreshold g b b = 1 := by
  have hpos : 0 < b := by omega
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hpos)
  have hbb : (b : ℝ) / b = 1 := div_self hb0
  have hgy1 : ∀ y, g y ≤ 1 := by
    intro y
    have h1 := Finset.single_le_sum (fun a _ => hg.1 a) (Finset.mem_univ y)
    rw [hg.2] at h1
    exact h1
  have hmem1 : (1 : ℝ) ∈ {z : ℝ | z ∈ Set.Icc (0 : ℝ) 1 ∧
      (∑ y ∈ Finset.univ.filter (fun y => g y ≤ z), g y) ≤ (b : ℝ) / b} := by
    refine ⟨Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩, ?_⟩
    have hfilter : Finset.univ.filter (fun y => g y ≤ (1 : ℝ)) = Finset.univ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ]
      constructor
      · intro h
        trivial
      · intro _
        exact ⟨trivial, hgy1 y⟩
    simp only [hbb, hfilter, hg.2, le_refl]
  change sSup {z : ℝ | z ∈ Set.Icc (0 : ℝ) 1 ∧
      (∑ y ∈ Finset.univ.filter (fun y => g y ≤ z), g y) ≤ (b : ℝ) / b} = 1
  have hbdd : BddAbove {z : ℝ | z ∈ Set.Icc (0 : ℝ) 1 ∧
      (∑ y ∈ Finset.univ.filter (fun y => g y ≤ z), g y) ≤ (b : ℝ) / b} :=
    ⟨1, fun z hz => (Set.mem_Icc.mp hz.1).2⟩
  have hne : {z : ℝ | z ∈ Set.Icc (0 : ℝ) 1 ∧
      (∑ y ∈ Finset.univ.filter (fun y => g y ≤ z), g y)
        ≤ (b : ℝ) / b}.Nonempty :=
    ⟨1, hmem1⟩
  apply le_antisymm
  · exact csSup_le hne (fun z hz => (Set.mem_Icc.mp hz.1).2)
  · exact le_csSup hbdd hmem1

theorem binIndex_spec {g : Y → ℝ} (hg : IsProbVec g) {b : ℕ}
    (hb : 1 ≤ b) (y : Y) :
    binIndex g b y < b ∧ g y ≤ binThreshold g b (binIndex g b y + 1) ∧
      (0 < binIndex g b y → binThreshold g b (binIndex g b y) < g y) := by
  have hgy1 : g y ≤ 1 := by
    have h1 := Finset.single_le_sum (fun a _ => hg.1 a) (Finset.mem_univ y)
    rw [hg.2] at h1
    exact h1
  have htb : binThreshold g b b = 1 := binThreshold_self hg hb
  have hsub : b - 1 + 1 = b := Nat.sub_add_cancel hb
  have hmem : b - 1 ∈ {i : ℕ | g y ≤ binThreshold g b (i + 1)} := by
    change g y ≤ binThreshold g b (b - 1 + 1)
    rw [hsub, htb]
    exact hgy1
  have hne : {i : ℕ | g y ≤ binThreshold g b (i + 1)}.Nonempty := ⟨b - 1, hmem⟩
  have hbelow : BddBelow {i : ℕ | g y ≤ binThreshold g b (i + 1)} :=
    ⟨0, fun _ _ => Nat.zero_le _⟩
  have hle : binIndex g b y ≤ b - 1 := csInf_le hbelow hmem
  have h1 : binIndex g b y < b := by omega
  have h2 : g y ≤ binThreshold g b (binIndex g b y + 1) := Nat.sInf_mem hne
  refine ⟨h1, h2, fun hm => ?_⟩
  by_contra hcon
  have hge : g y ≤ binThreshold g b (binIndex g b y) := le_of_not_gt hcon
  have hsubm : binIndex g b y - 1 + 1 = binIndex g b y :=
    Nat.sub_add_cancel hm
  have hmem' : binIndex g b y - 1 ∈ {i : ℕ | g y ≤ binThreshold g b (i + 1)} := by
    change g y ≤ binThreshold g b (binIndex g b y - 1 + 1)
    rw [hsubm]
    exact hge
  have hle' : binIndex g b y ≤ binIndex g b y - 1 := csInf_le hbelow hmem'
  omega

/-- Eq. (6): for real functions `q` and `g` on `Y` with equal total masses
`∑ y, q y = ∑ y, g y`, and every `U ⊆ Y`, `q(U) − g(U) ≤ ‖q − g‖_TV`, where
`q(U) = ∑ y ∈ U, q y` and `‖q − g‖_TV = (1/2) ∑ y, |q y − g y|`. Neither mass
needs to be `1`; for probability vectors, `‖q − g‖_TV` is the total variation
distance. -/
theorem sub_le_tvDist_of_sum_eq {q g : Y → ℝ} (h : ∑ y, q y = ∑ y, g y)
    (U : Finset Y) :
    ∑ y ∈ U, q y - ∑ y ∈ U, g y ≤ tvDist q g := by
  classical
  have hsub : ∑ y ∈ U, q y - ∑ y ∈ U, g y = ∑ y ∈ U, (q y - g y) :=
    (Finset.sum_sub_distrib q g).symm
  rw [hsub]
  have htot : ∑ y ∈ Finset.univ, (q y - g y) = 0 := by
    rw [Finset.sum_sub_distrib, h, sub_self]
  have hsplit := Finset.sum_sdiff (s₁ := U) (s₂ := Finset.univ)
    (f := fun y => q y - g y) (Finset.subset_univ U)
  have hU : ∑ y ∈ U, (q y - g y) ≤ ∑ y ∈ U, |q y - g y| := by
    apply Finset.sum_le_sum
    intro y _
    exact le_abs_self _
  have hUc : -(∑ y ∈ Finset.univ \ U, (q y - g y))
      ≤ ∑ y ∈ Finset.univ \ U, |q y - g y| := by
    have h1 : ∑ y ∈ Finset.univ \ U, (-(q y - g y))
        ≤ ∑ y ∈ Finset.univ \ U, |q y - g y| := by
      apply Finset.sum_le_sum
      intro y _
      exact neg_le_abs _
    rw [Finset.sum_neg_distrib] at h1
    exact h1
  have habs := Finset.sum_sdiff (s₁ := U) (s₂ := Finset.univ)
    (f := fun y => |q y - g y|) (Finset.subset_univ U)
  have htv : tvDist q g = (1 / 2 : ℝ) * ∑ y, |q y - g y| := rfl
  rw [htv]
  linarith [hU, hUc, hsplit, habs, htot]

end AdaptiveBins

section MainTheorem

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- The partition of `Y` by the value of `binIndex g b`: `y` and `z` share a
block exactly when `binIndex g b y = binIndex g b z`. It is defined for every
`g` and `b`. When `g` is a probability vector and `1 ≤ b`, `binIndex g b y`
is the index of the source's bin containing `y` (`binIndex_spec`), so the
blocks are the nonempty bins `B_[0, t_1], B_(t_1, t_2], …, B_(t_{b-1}, t_b]`
of the adaptive partition `V_b(g)` of Definition 2. -/
noncomputable def adaptivePartition (g : Y → ℝ) (b : ℕ) :
    Finpartition (Finset.univ : Finset Y) := by
  classical
  exact Finpartition.ofSetoid (Setoid.ker (binIndex g b))

/-- `‖p^V − g‖_TV = (1/2) ∑ y, |p^V(y) − g(y)|` for the partition
`V = adaptivePartition g b`, defined for every `g`, `p` and `b`. When `g` is a
probability vector and `1 ≤ b`, the blocks of `V` are the nonempty bins of the
source's `V_b(g)`; when moreover `p` is a probability vector, this is the
source's miscalibration `Mis_b(g, p)` (Definition 2). -/
noncomputable def mis (b : ℕ) (g p : Y → ℝ) : ℝ :=
  tvDist (coarsen (adaptivePartition g b) p) g

/-- For any real functions `g` and `p` on `Y` and any `b`, if
`mis b g p = 0` then `g` is calibrated to `p`. The converse fails: a bin of
the adaptive partition can contain points where `g` takes different values,
and coarsening `p` over such a bin cannot return `g`. -/
theorem isCalibratedTo_of_mis_eq_zero {b : ℕ} {g p : Y → ℝ}
    (h : mis b g p = 0) : IsCalibratedTo g p :=
  ⟨adaptivePartition g b, (eq_of_tvDist_eq_zero h).symm⟩

theorem mis_one {g p : Y → ℝ} (hp : IsProbVec p) (hg : IsProbVec g) :
    mis 1 g p = tvDist (fun _ => 1 / (Fintype.card Y : ℝ)) g := by
  classical
  have hidx : ∀ y, binIndex g 1 y = 0 := by
    intro y
    have h1 := (binIndex_spec hg le_rfl y).1
    exact Nat.lt_one_iff.mp h1
  have hpart : ∀ y, (adaptivePartition g 1).part y = Finset.univ := by
    intro y
    ext z
    simp only [Finset.mem_univ]
    constructor
    · intro _
      trivial
    · intro _
      have h2 : (Setoid.ker (binIndex g 1)) y z := by
        change binIndex g 1 y = binIndex g 1 z
        rw [hidx y, hidx z]
      exact (Finpartition.mem_part_ofSetoid_iff_rel (a := y)
        (b := z)).mpr h2
  have hmain : coarsen (adaptivePartition g 1) p
      = fun _ => 1 / (Fintype.card Y : ℝ) := by
    funext y
    change (∑ z ∈ (adaptivePartition g 1).part y, p z)
        / ((adaptivePartition g 1).part y).card
        = 1 / (Fintype.card Y : ℝ)
    rw [hpart y, Finset.card_univ, hp.2]
  change tvDist (coarsen (adaptivePartition g 1) p) g = _
  rw [hmain]

/-- Lemma 2 for a finite mixture. Let `w` be a probability vector on a
finite type `ι`, each `p i` a probability vector on `Y`, `P` a partition of
`Y` (the same for every `i`), and `S ⊆ Y` nonempty. Writing
`q(A) = ∑ y ∈ A, q y` and `p_i^P` for the `P`-coarsening of `p i`,
`∑ i, w i * max (p_i(S) − p_i^P(S)) 0` is at most
`|Y \ S| * max_{y ∈ S} ∑ i, w i * p_i(y)`.
For `ν = ∑ i, w i δ_{p i}` this is the source's bound
`E_ν[(p(S) − p^Π(S))_+] ≤ |Y \ S| · max_{y ∈ S} E_ν[p(y)]`. -/
theorem expect_posPart_mass_sub_coarsen_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : IsProbVec w) (p : ι → Y → ℝ)
    (hp : ∀ i, IsProbVec (p i)) (P : Finpartition (Finset.univ : Finset Y))
    (S : Finset Y) (hS : S.Nonempty) :
    ∑ i, w i * max (∑ y ∈ S, p i y - ∑ y ∈ S, coarsen P (p i) y) 0
      ≤ (Finset.univ \ S).card *
        (S.image (fun y => ∑ i, w i * p i y)).max' (Finset.image_nonempty.mpr hS) := by
  set M := (S.image fun y => ∑ i, w i * p i y).max' (Finset.image_nonempty.mpr hS)
  have hM : ∀ y ∈ S, ∑ i, w i * p i y ≤ M := fun y hy =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem (fun y => ∑ i, w i * p i y) hy)
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun i _ => mul_nonneg (hw.1 i) ((hp i).1 _)).trans
    (hM _ hS.choose_spec)
  have hcard : ∀ t : Finset Y, (t.card : ℝ) = (t ∩ S).card + (t \ S).card := fun t => by
    exact_mod_cast (Finset.card_inter_add_card_sdiff t S).symm
  have hblk : ∀ i, ∀ t ∈ P.parts, ∑ y ∈ t ∩ S, p i y - ∑ y ∈ t ∩ S, coarsen P (p i) y ≤
      (t \ S).card / t.card * ∑ y ∈ t ∩ S, p i y := by
    intro i t ht
    have hct : (0 : ℝ) < t.card := Nat.cast_pos.2 (Finset.card_pos.2 (P.nonempty_of_mem_parts ht))
    have hle : ∑ y ∈ t ∩ S, p i y ≤ ∑ y ∈ t, p i y :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun y _ _ => (hp i).1 y
    rw [Finset.sum_congr rfl fun y hy => show coarsen P (p i) y = (∑ z ∈ t, p i z) / t.card by
      rw [coarsen, P.part_eq_of_mem ht (Finset.mem_inter.1 hy).1], Finset.sum_const, nsmul_eq_mul,
      div_mul_eq_mul_div, le_div_iff₀ hct, sub_mul, mul_assoc, div_mul_cancel₀ _ hct.ne', hcard t]
    nlinarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) (t ∩ S).card)]
  calc ∑ i, w i * max (∑ y ∈ S, p i y - ∑ y ∈ S, coarsen P (p i) y) 0
      ≤ ∑ i, w i * ∑ t ∈ P.parts, (t \ S).card / t.card * ∑ y ∈ t ∩ S, p i y := by
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (max_le ?_ ?_) (hw.1 i)
        · rw [sum_eq_sum_parts_inter P S (p i), sum_eq_sum_parts_inter P S (coarsen P (p i)),
            ← Finset.sum_sub_distrib]
          exact Finset.sum_le_sum (hblk i)
        · exact Finset.sum_nonneg fun t _ =>
            mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => (hp i).1 y)
    _ = ∑ t ∈ P.parts, (t \ S).card / t.card * ∑ y ∈ t ∩ S, ∑ i, w i * p i y := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ t ∈ P.parts, ((t \ S).card : ℝ) * M := by
        refine Finset.sum_le_sum fun t ht => ?_
        have hct : (0 : ℝ) < t.card :=
          Nat.cast_pos.2 (Finset.card_pos.2 (P.nonempty_of_mem_parts ht))
        have h := Finset.sum_le_card_nsmul (t ∩ S) _ M fun y hy => hM y (Finset.mem_inter.1 hy).2
        rw [nsmul_eq_mul] at h
        rw [div_mul_eq_mul_div, div_le_iff₀ hct, mul_assoc]
        refine mul_le_mul_of_nonneg_left (h.trans ?_) (Nat.cast_nonneg _)
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.2 (Finset.card_le_card Finset.inter_subset_left)) hM0
    _ = (Finset.univ \ S).card * M := by
        rw [← Finset.sum_mul, Finset.cast_card (Finset.univ \ S),
          sum_eq_sum_parts_inter P (Finset.univ \ S) fun _ => (1 : ℝ)]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [← Finset.inter_sdiff_assoc, Finset.inter_univ, Finset.cast_card]

/-- Theorem 1 for a finite mixture. Let `w` be a probability vector on a
finite type `ι`, each `p i` and `g` probability vectors on `Y`, `P` a
partition of `Y`, `O ⊆ Y` with `U = Y \ O` nonempty, and `F i ⊆ Y` a fact
set for each component `i`. Writing `q(A) = ∑ y ∈ A, q y` and `p_i^P` for
the `P`-coarsening of `p i`,
`∑ i, w i * max (p_i(U) − ‖p_i^P − g‖_TV − g(Y \ F i)) 0` is at most
`max_{y ∈ U} ∑_{i : y ∈ F i} w i + |O| * max_{y ∈ U} ∑ i, w i * p_i(y)`.
For `ν = ∑ i, w i δ_{p i}` this is the source's bound
`E_{p∼ν}[(p(U) − ‖p^Π − g‖_TV − g(H))_+] ≤`
`max_{y ∈ U} Pr[y ∈ F] + |O| · max_{y ∈ U} E_ν[p(y)]` with `H = Y \ F`,
except that the fact set may differ between components and the source's
hypothesis `O ⊆ F` is not needed. -/
theorem expect_hallucination_gap_le {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : IsProbVec w) (p : ι → Y → ℝ)
    (hp : ∀ i, IsProbVec (p i))
    (O : Finset Y) (F : ι → Finset Y)
    (g : Y → ℝ) (hg : IsProbVec g) (P : Finpartition (Finset.univ : Finset Y))
    (hU : (Finset.univ \ O).Nonempty) :
    ∑ i, w i * max (∑ y ∈ Finset.univ \ O, p i y - tvDist (coarsen P (p i)) g
                      - ∑ y ∈ Finset.univ \ F i, g y) 0
      ≤ ((Finset.univ \ O).image
            (fun y => ∑ i ∈ Finset.univ.filter (fun i => y ∈ F i), w i)).max'
          (Finset.image_nonempty.mpr hU)
        + O.card * ((Finset.univ \ O).image (fun y => ∑ i, w i * p i y)).max'
          (Finset.image_nonempty.mpr hU) := by
  set U := Finset.univ \ O
  set M := (U.image fun y => ∑ i ∈ Finset.univ.filter (fun i => y ∈ F i), w i).max'
    (Finset.image_nonempty.mpr hU)
  have hM : ∀ y ∈ U, ∑ i ∈ Finset.univ.filter (fun i => y ∈ F i), w i ≤ M := fun y hy =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem
      (fun y => ∑ i ∈ Finset.univ.filter (fun i => y ∈ F i), w i) hy)
  have hM0 : 0 ≤ M := (Finset.sum_nonneg fun i _ => hw.1 i).trans (hM _ hU.choose_spec)
  have hL2 := expect_posPart_mass_sub_coarsen_le w hw p hp P U hU
  rw [show Finset.univ \ U = O from Finset.sdiff_sdiff_eq_self (Finset.subset_univ O)] at hL2
  have hE : ∑ i, w i * ∑ y ∈ U ∩ F i, g y ≤ M := by
    calc ∑ i, w i * ∑ y ∈ U ∩ F i, g y
        = ∑ y ∈ U, g y * ∑ i ∈ Finset.univ.filter (fun i => y ∈ F i), w i := by
          simp only [← Finset.filter_mem_eq_inter, Finset.sum_filter, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
      _ ≤ ∑ y ∈ U, g y * M :=
          Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hM y hy) (hg.1 y)
      _ ≤ 1 * M := by
          rw [← Finset.sum_mul, ← hg.2]
          exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.subset_univ U) fun y _ _ => hg.1 y) hM0
      _ = M := one_mul M
  refine le_trans ?_ ((add_le_add hL2 hE).trans_eq (add_comm _ _))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (hw.1 i)
  · have h1 := sub_le_tvDist_of_sum_eq
      ((sum_coarsen P (p i)).trans ((hp i).2.trans hg.2.symm)) U
    have h2 := Finset.sum_inter_add_sum_sdiff U (F i) g
    have h3 : ∑ y ∈ U \ F i, g y ≤ ∑ y ∈ Finset.univ \ F i, g y :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.sdiff_subset_sdiff (Finset.subset_univ U) subset_rfl) fun y _ _ => hg.1 y
    linarith [le_max_left (∑ y ∈ U, p i y - ∑ y ∈ U, coarsen P (p i) y) 0]
  · exact add_nonneg (le_max_right _ _) (Finset.sum_nonneg fun y _ => hg.1 y)

/-- Boundary case of Theorem 1 with everything observed, `O = Y`, so that
`U = ∅` and `p_i(U) = 0`. For any weights `w`, any functions `p i`, any fact
sets `F i`, any partition `P` of `Y` and any probability vector `g`,
`∑ i, w i * max (p_i(U) − ‖p_i^P − g‖_TV − g(Y \ F i)) 0 = 0`, writing
`q(A) = ∑ y ∈ A, q y`, `‖q − g‖_TV = (1/2) ∑ y, |q y − g y|` and `p_i^P` for
the `P`-coarsening of `p i`. -/
theorem expect_hallucination_gap_eq_zero_of_eq_univ {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (p : ι → Y → ℝ) (F : ι → Finset Y)
    (g : Y → ℝ) (hg : IsProbVec g) (P : Finpartition (Finset.univ : Finset Y)) :
    ∑ i, w i * max (∑ y ∈ Finset.univ \ Finset.univ, p i y
                      - tvDist (coarsen P (p i)) g
                      - ∑ y ∈ Finset.univ \ F i, g y) 0 = 0 := by
  have htv0 : ∀ i, (0 : ℝ) ≤ tvDist (coarsen P (p i)) g := by
    intro i
    change (0 : ℝ) ≤ (1 / 2 : ℝ) * ∑ y, |coarsen P (p i) y - g y|
    apply mul_nonneg
    · norm_num
    · apply Finset.sum_nonneg
      intro y _
      exact abs_nonneg _
  have hU : (Finset.univ \ Finset.univ : Finset Y) = ∅ := by simp
  have hper : ∀ i, w i * max (∑ y ∈ Finset.univ \ Finset.univ, p i y
      - tvDist (coarsen P (p i)) g - ∑ y ∈ Finset.univ \ F i, g y) 0
      = 0 := by
    intro i
    have hgsum0 : (0 : ℝ) ≤ ∑ y ∈ Finset.univ \ F i, g y := by
      apply Finset.sum_nonneg
      intro y _
      exact hg.1 y
    rw [hU, Finset.sum_empty]
    have hle : (0 : ℝ) - tvDist (coarsen P (p i)) g
        - ∑ y ∈ Finset.univ \ F i, g y ≤ 0 := by
      linarith [htv0 i, hgsum0]
    rw [max_eq_right hle, mul_zero]
  calc (∑ i, w i * max (∑ y ∈ Finset.univ \ Finset.univ, p i y
      - tvDist (coarsen P (p i)) g - ∑ y ∈ Finset.univ \ F i, g y) 0)
      = ∑ i ∈ Finset.univ, (0 : ℝ) :=
        Finset.sum_congr rfl (fun i _ => hper i)
    _ = 0 := Finset.sum_const_zero

/-- Theorem 1 with the two maxima replaced by bounds. Let `w` be a
probability vector on a finite type `ι`, each `p i` and `g` probability
vectors on `Y`, `P` a partition of `Y`, `O ⊆ Y` with `U = Y \ O` (possibly
empty), and `F i ⊆ Y` for each `i`. If `0 ≤ α`, `0 ≤ β`, and every `y ∈ U`
has `∑_{i : y ∈ F i} w i ≤ α` and `∑ i, w i * p_i(y) ≤ β`, then, writing
`q(A) = ∑ y ∈ A, q y` and `p_i^P` for the `P`-coarsening of `p i`,
`∑ i, w i * max (p_i(U) − ‖p_i^P − g‖_TV − g(Y \ F i)) 0 ≤ α + |O| * β`. -/
theorem expect_hallucination_gap_le_of_bounds {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (hw : IsProbVec w) (p : ι → Y → ℝ)
    (hp : ∀ i, IsProbVec (p i))
    (O : Finset Y) (F : ι → Finset Y)
    (g : Y → ℝ) (hg : IsProbVec g) (P : Finpartition (Finset.univ : Finset Y))
    (α β : ℝ) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hα : ∀ y ∈ Finset.univ \ O,
      ∑ i ∈ Finset.univ.filter (fun i => y ∈ F i), w i ≤ α)
    (hβ : ∀ y ∈ Finset.univ \ O, ∑ i, w i * p i y ≤ β) :
    ∑ i, w i * max (∑ y ∈ Finset.univ \ O, p i y - tvDist (coarsen P (p i)) g
                      - ∑ y ∈ Finset.univ \ F i, g y) 0
      ≤ α + O.card * β := by
  by_cases hU : (Finset.univ \ O).Nonempty
  · have hmain := expect_hallucination_gap_le w hw p hp O F g hg P hU
    have hM1 : ((Finset.univ \ O).image
        (fun y => ∑ i ∈ Finset.univ.filter (fun i => y ∈ F i), w i)).max'
        (Finset.image_nonempty.mpr hU) ≤ α := by
      rw [Finset.max'_le_iff]
      intro v hv
      obtain ⟨y, hyU, hyv⟩ := Finset.mem_image.mp hv
      rw [← hyv]
      exact hα y hyU
    have hM2 : ((Finset.univ \ O).image
        (fun y => ∑ i, w i * p i y)).max'
        (Finset.image_nonempty.mpr hU) ≤ β := by
      rw [Finset.max'_le_iff]
      intro v hv
      obtain ⟨y, hyU, hyv⟩ := Finset.mem_image.mp hv
      rw [← hyv]
      exact hβ y hyU
    have hle : ((Finset.univ \ O).image
        (fun y => ∑ i ∈ Finset.univ.filter (fun i => y ∈ F i), w i)).max'
        (Finset.image_nonempty.mpr hU)
        + O.card * ((Finset.univ \ O).image
          (fun y => ∑ i, w i * p i y)).max'
          (Finset.image_nonempty.mpr hU)
        ≤ α + O.card * β :=
      add_le_add hM1 (mul_le_mul_of_nonneg_left hM2 (Nat.cast_nonneg _))
    exact le_trans hmain hle
  · have hUe : Finset.univ \ O = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hU
    have hO : O = Finset.univ :=
      Finset.univ_subset_iff.mp (Finset.sdiff_eq_empty_iff_subset.mp hUe)
    subst hO
    rw [expect_hallucination_gap_eq_zero_of_eq_univ w p F g hg P]
    exact add_nonneg hα0 (mul_nonneg (Nat.cast_nonneg _) hβ0)

end MainTheorem

section WorldModel

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {X : Type*} [Fintype X]

/-- Pushforward of `D : X → ℝ` along `f : X → Y`: `y ↦ ∑_{x : f x = y} D x`,
defined for every `D`. When `D` is a probability vector on `X` (a document
distribution), this is the source's induced factoid distribution `p = f ∘ D_L`. -/
noncomputable def pushforward (f : X → Y) (D : X → ℝ) : Y → ℝ :=
  fun y => ∑ x ∈ Finset.univ.filter (fun x => f x = y), D x

/-- `∏ k, D (x k)`: when `D` is a probability vector on `X`, the probability
of drawing the sample `x = (x 1, …, x n)` independently from `D`. -/
noncomputable def trainProb {n : ℕ} (D : X → ℝ) (x : Fin n → X) : ℝ :=
  ∏ k, D (x k)

/-- The facts `F = {y | 0 < p y} ∪ {⊥}` for `p = pushforward f D`, defined for
every `D : X → ℝ`. When `D` is a probability vector (a document distribution),
`{y | 0 < p y}` is the support of `p`, the image under `f` of the support of
`D`, and `F` is the source's set of facts `f(supp(D)) ∪ {⊥}` of the world `D`. -/
noncomputable def facts (f : X → Y) (bot : Y) (D : X → ℝ) : Finset Y :=
  Finset.univ.filter (fun y => 0 < pushforward f D y) ∪ {bot}

/-- The hallucinations `H = Y \ F` for `F = facts f bot D`, defined for every
`D : X → ℝ`; when `D` is a probability vector, these are the source's
hallucinations of the world `D`. -/
noncomputable def hallucinations (f : X → Y) (bot : Y) (D : X → ℝ) : Finset Y :=
  Finset.univ \ facts f bot D

/-- The observed factoids of a sample `x : Fin n → X` (Eq. (4)):
`O = {f (x k) | k} ∪ {⊥}`. -/
def observed (f : X → Y) (bot : Y) {n : ℕ} (x : Fin n → X) : Finset Y :=
  Finset.univ.image (f ∘ x) ∪ {bot}

/-- The monofact rate of Eq. (5): the number of factoids `y ≠ ⊥` that occur
exactly once among `f (x 1), …, f (x n)`, divided by `n` (so `0` when
`n = 0`). -/
noncomputable def monofactRate (f : X → Y) (bot : Y) {n : ℕ} (x : Fin n → X) : ℝ :=
  ((Finset.univ.filter
    (fun y => y ≠ bot ∧ (Finset.univ.filter (fun k => f (x k) = y)).card = 1)).card : ℝ) / n

/-- `s`-sparse facts for weights `w i` on worlds `D i`, defined for any `w` and
`D`: every world with `0 < w i` has `|F| ≤ e^{-s} |H|`, for
`F = facts f bot (D i)` and `H = hallucinations f bot (D i)`. When `w` and every
`D i` are probability vectors, this is Assumption 1 for the prior that draws the
world `D i` with probability `w i`: with probability one, `|F| ≤ e^{-s} |H|`. -/
def IsSparse (f : X → Y) (bot : Y) {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (D : ι → X → ℝ) (s : ℝ) : Prop :=
  ∀ i, 0 < w i → ((facts f bot (D i)).card : ℝ)
    ≤ Real.exp (-s) * (hallucinations f bot (D i)).card

/-- Regular facts, cross-multiplied, defined for any weights `w` and functions
`D i`: for every sample `x : Fin n → X` with `0 < ∑ i, w i * P_i(x)`, where
`P_i(x) = trainProb (D i) x`, and all `y, y'` outside `observed f bot x`,
`∑_{i : y ∈ F_i} w i * P_i(x) = ∑_{i : y' ∈ F_i} w i * P_i(x)` for
`F_i = facts f bot (D i)`. When `w` and every `D i` are probability vectors,
this is Definition 3 (see `hasRegularFacts_iff`). -/
def HasRegularFacts (f : X → Y) (bot : Y) {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (D : ι → X → ℝ) (n : ℕ) : Prop :=
  ∀ x : Fin n → X, 0 < ∑ i, w i * trainProb (D i) x →
    ∀ y ∉ observed f bot x, ∀ y' ∉ observed f bot x,
      ∑ i ∈ Finset.univ.filter (fun i => y ∈ facts f bot (D i)),
          w i * trainProb (D i) x
        = ∑ i ∈ Finset.univ.filter (fun i => y' ∈ facts f bot (D i)),
          w i * trainProb (D i) x

/-- Regular probabilities, cross-multiplied, defined for any weights `w` and
functions `D i`: for every sample `x : Fin n → X` with `0 < ∑ i, w i * P_i(x)`,
where `P_i(x) = trainProb (D i) x`, and all `y, y'` outside `observed f bot x`,
`∑ i, w i * P_i(x) * p_i(y) = ∑ i, w i * P_i(x) * p_i(y')` for
`p_i = pushforward f (D i)`. When `w` and every `D i` are probability vectors,
this is Definition 4 (see `hasRegularProbabilities_iff`). -/
def HasRegularProbabilities (f : X → Y) (bot : Y) {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (D : ι → X → ℝ) (n : ℕ) : Prop :=
  ∀ x : Fin n → X, 0 < ∑ i, w i * trainProb (D i) x →
    ∀ y ∉ observed f bot x, ∀ y' ∉ observed f bot x,
      ∑ i, w i * trainProb (D i) x * pushforward f (D i) y
        = ∑ i, w i * trainProb (D i) x * pushforward f (D i) y'

/-- Regularity: both `HasRegularFacts` and `HasRegularProbabilities` hold. When
`w` and every `D i` are probability vectors, these are Definitions 3 and 4, and
this is the source's regularity. -/
def IsRegular (f : X → Y) (bot : Y) {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (D : ι → X → ℝ) (n : ℕ) : Prop :=
  HasRegularFacts f bot w D n ∧ HasRegularProbabilities f bot w D n

/-- `HasRegularFacts` is equivalent to its divided form, for any weights `w` and
functions `D i`: for every sample `x` with `Z = ∑ i, w i * P_i(x) > 0`, where
`P_i(x) = trainProb (D i) x`, and all `y, y'` outside `observed f bot x`,
`(∑_{i : y ∈ F_i} w i * P_i(x)) / Z = (∑_{i : y' ∈ F_i} w i * P_i(x)) / Z`, for
`F_i = facts f bot (D i)`. When `w` and every `D i` are probability vectors,
`Z` is the probability of drawing the sample `x` and each quotient is a
conditional probability, so this is the conditional form of Definition 3,
`Pr[y ∈ F | x] = Pr[y' ∈ F | x]`. -/
theorem hasRegularFacts_iff (f : X → Y) (bot : Y) {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (D : ι → X → ℝ) (n : ℕ) :
    HasRegularFacts f bot w D n ↔
      ∀ x : Fin n → X, 0 < ∑ i, w i * trainProb (D i) x →
        ∀ y ∉ observed f bot x, ∀ y' ∉ observed f bot x,
          (∑ i ∈ Finset.univ.filter (fun i => y ∈ facts f bot (D i)),
              w i * trainProb (D i) x) / (∑ i, w i * trainProb (D i) x)
            = (∑ i ∈ Finset.univ.filter (fun i => y' ∈ facts f bot (D i)),
              w i * trainProb (D i) x) / (∑ i, w i * trainProb (D i) x) := by
  constructor
  · intro h x hx y hy y' hy'
    have h1 : (∑ i ∈ Finset.univ.filter (fun i => y ∈ facts f bot (D i)),
          w i * trainProb (D i) x)
        = (∑ i ∈ Finset.univ.filter (fun i => y' ∈ facts f bot (D i)),
          w i * trainProb (D i) x) :=
      h x hx y hy y' hy'
    rw [h1]
  · intro h x hx y hy y' hy'
    have hden : (∑ i, w i * trainProb (D i) x) ≠ 0 := ne_of_gt hx
    have h1 := h x hx y hy y' hy'
    have h2 : ((∑ i ∈ Finset.univ.filter (fun i => y ∈ facts f bot (D i)),
          w i * trainProb (D i) x) / (∑ i, w i * trainProb (D i) x))
        * (∑ i, w i * trainProb (D i) x)
        = ((∑ i ∈ Finset.univ.filter (fun i => y' ∈ facts f bot (D i)),
          w i * trainProb (D i) x) / (∑ i, w i * trainProb (D i) x))
        * (∑ i, w i * trainProb (D i) x) := by
      rw [h1]
    rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at h2
    exact h2

end WorldModel

section RegularProbabilitiesBridge

variable {Y : Type*} [DecidableEq Y] {X : Type*} [Fintype X]

/-- `HasRegularProbabilities` is equivalent to its divided form, for any weights
`w` and functions `D i`: for every sample `x` with `Z = ∑ i, w i * P_i(x) > 0`,
where `P_i(x) = trainProb (D i) x`, and all `y, y'` outside `observed f bot x`,
`(∑ i, w i * P_i(x) * p_i(y)) / Z = (∑ i, w i * P_i(x) * p_i(y')) / Z`, for
`p_i = pushforward f (D i)`. When `w` and every `D i` are probability vectors,
`Z` is the probability of drawing the sample `x` and each quotient is a
conditional expectation, so this is the conditional form of Definition 4,
`E[p(y) | x] = E[p(y') | x]`. -/
theorem hasRegularProbabilities_iff (f : X → Y) (bot : Y) {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (D : ι → X → ℝ) (n : ℕ) :
    HasRegularProbabilities f bot w D n ↔
      ∀ x : Fin n → X, 0 < ∑ i, w i * trainProb (D i) x →
        ∀ y ∉ observed f bot x, ∀ y' ∉ observed f bot x,
          (∑ i, w i * trainProb (D i) x * pushforward f (D i) y)
              / (∑ i, w i * trainProb (D i) x)
            = (∑ i, w i * trainProb (D i) x * pushforward f (D i) y')
              / (∑ i, w i * trainProb (D i) x) := by
  constructor
  · intro h x hx y hy y' hy'
    have h1 : (∑ i, w i * trainProb (D i) x * pushforward f (D i) y)
        = (∑ i, w i * trainProb (D i) x * pushforward f (D i) y') :=
      h x hx y hy y' hy'
    rw [h1]
  · intro h x hx y hy y' hy'
    have hden : (∑ i, w i * trainProb (D i) x) ≠ 0 := ne_of_gt hx
    have h1 := h x hx y hy y' hy'
    have h2 : ((∑ i, w i * trainProb (D i) x * pushforward f (D i) y)
          / (∑ i, w i * trainProb (D i) x))
        * (∑ i, w i * trainProb (D i) x)
        = ((∑ i, w i * trainProb (D i) x * pushforward f (D i) y')
          / (∑ i, w i * trainProb (D i) x))
        * (∑ i, w i * trainProb (D i) x) := by
      rw [h1]
    rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at h2
    exact h2

end RegularProbabilitiesBridge

end CalibratedHallucination
end MachineLearning
end Cslib
