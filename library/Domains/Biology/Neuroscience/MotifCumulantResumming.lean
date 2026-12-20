/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Matrix

/-!
# Motif-cumulant resumming formula for mean network coherence

This module proves `meanCoherence_eq_motifCumulantResummation`. For a finite nonempty linear
network with adjacency `W₀`, uniform weight `w`, response `a` and positive baseline spectrum
`Sₓ`, if the complex spectral radius of `a w W₀` is less than one, then the mean coherence
`⟨Sᵧ⟩ / Sₓ` equals both `N⁻¹ ∑ g^(n+m) μ(n, m)` (an absolutely convergent series) and the
motif-cumulant resummation `N⁻¹ (1 - ∑ gⁿ κ(n))⁻² (1 + ∑ g^(n+m) κ₂(n, m))`.

The moment series comes from the Neumann series of `(1 - a w W₀)⁻¹`. Gelfand's formula gives
the entries of its powers geometric decay. The resummation multiplies absolutely convergent
series as Cauchy products. Splitting each composition at its first block gives
`μ(n + 1, 0) = ∑ κ(i + 1) μ(n - i, 0)` and the matching two-branch identity. So the chain series
`F = ∑ gⁿ μ(n, 0)` satisfies `F = 1 + (∑ gⁿ κ(n)) F`, and the double moment series is
`F² (1 + ∑ g^(n+m) κ₂(n, m))`.

Source: Y. Hu, J. Trousdale, K. Josić and E. Shea-Brown, "Local paths to global coherence:
cutting networks down to size", arXiv:1212.4239, Section III, Theorem III.1.
-/

@[expose] public section

namespace WantedExt.Biology.MotifCumulantResummingWanted

open scoped BigOperators Matrix

/-- The average of all entries, including diagonal entries: `⟨M⟩ = (∑ i, ∑ j, M i j) / N²`.

Source: Y. Hu, J. Trousdale, K. Josić and E. Shea-Brown, "Local paths to global coherence:
cutting networks down to size", arXiv:1212.4239, Section III, the mean `⟨·⟩` of Equation (5). -/
noncomputable def meanEntries {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ) : ℝ :=
  (∑ i, ∑ j, M i j) / (N : ℝ) ^ 2

/-- The motif moment `μ(n, m) = N^(-(n+m+1)) ∑ i, ∑ j, (W₀ⁿ (W₀ᵀ)ᵐ) i j`. For a `0/1`
adjacency matrix with `W₀ i j = 1` for a connection from `j` to `i` (the source's convention), it
is the frequency of `(n, m)` motifs: pairs of directed walks of lengths `n` and `m` from a common
source. For any other real matrix it is the same weighted count. It gives `μ(0, 0) = 1` for a
nonempty network.

Source: Y. Hu, J. Trousdale, K. Josić and E. Shea-Brown, "Local paths to global coherence:
cutting networks down to size", arXiv:1212.4239, Section III, after Equation (5). -/
noncomputable def motifMoment {N : ℕ} (W₀ : Matrix (Fin N) (Fin N) ℝ)
    (n m : ℕ) : ℝ :=
  (∑ i, ∑ j, (W₀ ^ n * W₀ᵀ ^ m) i j) / (N : ℝ) ^ (n + m + 1)

/-- `κ` and `κ₂` are the chain and two-branch motif cumulants of `W₀`, where `μ` is
`motifMoment W₀`. For `n ≥ 1`, `μ(n, 0)` is the sum, over the compositions `(n₁, …, n_t)` of
`n`, of `κ(n₁) ⋯ κ(n_t)`. For `n, m ≥ 1`, `μ(n, m)` is the sum, over the compositions
`(n₁, …, n_t)` of `n` and `(m₁, …, m_s)` of `m`, of
`κ(n₂) ⋯ κ(n_t) · (κ₂(n₁, m₁) + κ(n₁) κ(m₁)) · κ(m₂) ⋯ κ(m_s)`.
Only positive lengths occur; a tail with no blocks has product one.

Source: Y. Hu, J. Trousdale, K. Josić and E. Shea-Brown, "Local paths to global coherence:
cutting networks down to size", arXiv:1212.4239, Section III, Equations (6)–(7). -/
def IsMotifCumulant {N : ℕ} (W₀ : Matrix (Fin N) (Fin N) ℝ)
    (κ : ℕ → ℝ) (κ₂ : ℕ → ℕ → ℝ) : Prop :=
  (∀ n : ℕ, motifMoment W₀ (n + 1) 0 =
    ∑ c : Composition (n + 1), (c.blocks.map κ).prod) ∧
  (∀ n m : ℕ, motifMoment W₀ (n + 1) (m + 1) =
    ∑ c : Composition (n + 1), ∑ d : Composition (m + 1),
      let i := c.blocksFun ⟨0, c.length_pos_of_pos (Nat.zero_lt_succ n)⟩
      let j := d.blocksFun ⟨0, d.length_pos_of_pos (Nat.zero_lt_succ m)⟩
      (c.blocks.tail.map κ).prod * (κ₂ i j + κ i * κ j) * (d.blocks.tail.map κ).prod)

section Helpers

open Finset

/-- Prepend a first block `i + 1` to a composition of `n - i`. -/
private def consComp (n : ℕ) (x : Σ i : Fin (n + 1), Composition (n - i)) :
    Composition (n + 1) where
  blocks := (x.1.val + 1) :: x.2.blocks
  blocks_pos := by
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hk
    · omega
    · exact x.2.blocks_pos hk
  blocks_sum := by
    have h1 := x.2.blocks_sum
    have h2 := x.1.isLt
    simp only [List.sum_cons, h1]
    omega

private lemma consComp_bijective (n : ℕ) : Function.Bijective (consComp n) := by
  constructor
  · rintro ⟨i, c⟩ ⟨j, d⟩ h
    have hb := congrArg Composition.blocks h
    simp only [consComp, List.cons.injEq] at hb
    obtain ⟨hij, hcd⟩ := hb
    have : i = j := Fin.ext (by omega)
    subst this
    have : c = d := Composition.ext hcd
    subst this
    rfl
  · intro c
    have hne : c.blocks ≠ [] := by
      intro h
      have := c.blocks_sum
      rw [h] at this
      simp at this
    obtain ⟨b, l, hbl⟩ := List.exists_cons_of_ne_nil hne
    have hb : 0 < b := c.blocks_pos (by rw [hbl]; exact List.mem_cons_self)
    have hsum : b + l.sum = n + 1 := by
      rw [← List.sum_cons, ← hbl, c.blocks_sum]
    have hl : ∀ {k}, k ∈ l → 0 < k := fun hk => c.blocks_pos (hbl ▸ List.mem_cons_of_mem _ hk)
    have hls : l.sum = n - (b - 1) := by omega
    refine ⟨⟨⟨b - 1, by omega⟩, ⟨l, hl, hls⟩⟩, ?_⟩
    apply Composition.ext
    change (b - 1 + 1) :: l = c.blocks
    rw [hbl, Nat.sub_add_cancel hb]

private lemma sum_composition_succ_blocks {R : Type*} [AddCommMonoid R] (n : ℕ)
    (G : List ℕ → R) :
    ∑ c : Composition (n + 1), G c.blocks =
      ∑ p ∈ antidiagonal n, ∑ c : Composition p.2, G ((p.1 + 1) :: c.blocks) := by
  rw [← Fintype.sum_bijective (consComp n) (consComp_bijective n)
    (fun x => G ((x.1.val + 1) :: x.2.blocks)) _ (fun _ => rfl), Fintype.sum_sigma,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ∑ c : Composition j, G ((i + 1) :: c.blocks))]
  exact Fin.sum_univ_eq_sum_range (fun i => ∑ c : Composition (n - i), G ((i + 1) :: c.blocks))
    (n + 1)

private lemma sum_composition_succ_head {R : Type*} [AddCommMonoid R] (n : ℕ)
    (F : ℕ → List ℕ → R) :
    ∑ c : Composition (n + 1),
      F (c.blocksFun ⟨0, c.length_pos_of_pos (Nat.zero_lt_succ n)⟩) c.blocks.tail =
      ∑ p ∈ antidiagonal n, ∑ c : Composition p.2, F (p.1 + 1) c.blocks := by
  rw [← Fintype.sum_bijective (consComp n) (consComp_bijective n)
    (fun x => F (x.1.val + 1) x.2.blocks) _ (fun _ => rfl), Fintype.sum_sigma,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => ∑ c : Composition j, F (i + 1) c.blocks)]
  exact Fin.sum_univ_eq_sum_range (fun i => ∑ c : Composition (n - i), F (i + 1) c.blocks)
    (n + 1)

private lemma sum_composition_zero {R : Type*} [AddCommMonoid R] (G : List ℕ → R) :
    ∑ c : Composition 0, G c.blocks = G [] := by
  have : Subsingleton (Composition 0) := ⟨fun c d => by
    rw [Composition.eq_ones_iff_le_length.mpr (Nat.zero_le c.length),
      Composition.eq_ones_iff_le_length.mpr (Nat.zero_le d.length)]⟩
  rw [Fintype.sum_subsingleton (fun c : Composition 0 => G c.blocks) (Composition.ones 0)]
  rfl

/-- The two-branch composition sum, split along the first blocks. -/
private lemma sum_two_compositions (κ : ℕ → ℝ) (κ₂ : ℕ → ℕ → ℝ) (n m : ℕ) :
    (∑ c : Composition (n + 1), ∑ d : Composition (m + 1),
      let i := c.blocksFun ⟨0, c.length_pos_of_pos (Nat.zero_lt_succ n)⟩
      let j := d.blocksFun ⟨0, d.length_pos_of_pos (Nat.zero_lt_succ m)⟩
      (c.blocks.tail.map κ).prod * (κ₂ i j + κ i * κ j) * (d.blocks.tail.map κ).prod) =
    ∑ p ∈ antidiagonal n, ∑ q ∈ antidiagonal m,
      (∑ c : Composition p.2, (c.blocks.map κ).prod) *
        (κ₂ (p.1 + 1) (q.1 + 1) + κ (p.1 + 1) * κ (q.1 + 1)) *
        (∑ d : Composition q.2, (d.blocks.map κ).prod) := by
  calc _ = ∑ p ∈ antidiagonal n, ∑ c : Composition p.2, ∑ d : Composition (m + 1),
        (c.blocks.map κ).prod *
          (κ₂ (p.1 + 1) (d.blocksFun ⟨0, d.length_pos_of_pos (Nat.zero_lt_succ m)⟩) +
            κ (p.1 + 1) * κ (d.blocksFun ⟨0, d.length_pos_of_pos (Nat.zero_lt_succ m)⟩)) *
          (d.blocks.tail.map κ).prod :=
        sum_composition_succ_head n (fun i tl => ∑ d : Composition (m + 1),
          (tl.map κ).prod *
            (κ₂ i (d.blocksFun ⟨0, d.length_pos_of_pos (Nat.zero_lt_succ m)⟩) +
              κ i * κ (d.blocksFun ⟨0, d.length_pos_of_pos (Nat.zero_lt_succ m)⟩)) *
            (d.blocks.tail.map κ).prod)
    _ = ∑ p ∈ antidiagonal n, ∑ c : Composition p.2, ∑ q ∈ antidiagonal m,
        ∑ d : Composition q.2, (c.blocks.map κ).prod *
          (κ₂ (p.1 + 1) (q.1 + 1) + κ (p.1 + 1) * κ (q.1 + 1)) * (d.blocks.map κ).prod := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
      exact sum_composition_succ_head m (fun j tl => (c.blocks.map κ).prod *
        (κ₂ (p.1 + 1) j + κ (p.1 + 1) * κ j) * (tl.map κ).prod)
    _ = _ := by
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Finset.sum_comm.trans (Finset.sum_congr rfl fun q _ => ?_)
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.mul_sum]

/-- The two-branch weights: `1` at `(0, 0)`, the scaled cumulant `h i j` at `(i + 1, j + 1)`,
and `0` on the rest of the axes. -/
private def branchWeight (h : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | i + 1, j + 1 => h i j

/-- Algebraic core: the composition relations turn the absolutely convergent moment series into
the cumulant resummation. -/
private lemma core (μ : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (κ₂ : ℕ → ℕ → ℝ) (g : ℝ)
    (h00 : μ 0 0 = 1) (hsymm : ∀ m, μ 0 m = μ m 0)
    (h1 : ∀ n : ℕ, μ (n + 1) 0 = ∑ c : Composition (n + 1), (c.blocks.map κ).prod)
    (h2 : ∀ n m : ℕ, μ (n + 1) (m + 1) =
      ∑ c : Composition (n + 1), ∑ d : Composition (m + 1),
        let i := c.blocksFun ⟨0, c.length_pos_of_pos (Nat.zero_lt_succ n)⟩
        let j := d.blocksFun ⟨0, d.length_pos_of_pos (Nat.zero_lt_succ m)⟩
        (c.blocks.tail.map κ).prod * (κ₂ i j + κ i * κ j) * (d.blocks.tail.map κ).prod)
    (hb : Summable (fun p : ℕ × ℕ => ‖g ^ (p.1 + p.2) * μ p.1 p.2‖))
    (hchain : Summable (fun n : ℕ => g ^ (n + 1) * κ (n + 1)))
    (hbranches : Summable (fun p : ℕ × ℕ =>
      g ^ (p.1 + 1 + (p.2 + 1)) * κ₂ (p.1 + 1) (p.2 + 1))) :
    ∑' p : ℕ × ℕ, g ^ (p.1 + p.2) * μ p.1 p.2 =
      ((1 - ∑' n : ℕ, g ^ (n + 1) * κ (n + 1))⁻¹) ^ 2 *
      (1 + ∑' p : ℕ × ℕ, g ^ (p.1 + 1 + (p.2 + 1)) * κ₂ (p.1 + 1) (p.2 + 1)) := by
  have hP : ∀ k, ∑ c : Composition k, (c.blocks.map κ).prod = μ k 0 := by
    intro k
    cases k with
    | zero => rw [sum_composition_zero (fun l => (l.map κ).prod), h00]; rfl
    | succ k => exact (h1 k).symm
  obtain ⟨A, hA⟩ : ∃ A : ℕ → ℝ, ∀ n, A n = g ^ n * μ n 0 := ⟨_, fun _ => rfl⟩
  have hA0 : A 0 = 1 := by rw [hA, h00]; ring
  have hrec : ∀ n, A (n + 1) =
      ∑ p ∈ antidiagonal n, (g ^ (p.1 + 1) * κ (p.1 + 1)) * A p.2 := by
    intro n
    rw [hA, h1, sum_composition_succ_blocks n (fun l => (l.map κ).prod), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [mem_antidiagonal] at hp
    simp only [List.map_cons, List.prod_cons, ← Finset.mul_sum, hP, hA]
    rw [← hp]
    ring
  have hA_norm : Summable fun n => ‖A n‖ := by
    refine (hb.prod_factor 0).congr fun m => ?_
    simp [hA, hsymm]
  have hkk_norm : Summable fun n => ‖g ^ (n + 1) * κ (n + 1)‖ := summable_norm_iff.mpr hchain
  obtain ⟨F, hF⟩ : ∃ F, F = ∑' n, A n := ⟨_, rfl⟩
  obtain ⟨K, hK'⟩ : ∃ K, K = ∑' n : ℕ, g ^ (n + 1) * κ (n + 1) := ⟨_, rfl⟩
  have hKF : K * F = F - 1 := by
    have e1 : K * F = ∑' n, A (n + 1) := by
      rw [hK', hF, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hkk_norm hA_norm]
      exact tsum_congr fun n => (hrec n).symm
    have e2 : F = A 0 + ∑' n, A (n + 1) := hF.trans hA_norm.of_norm.tsum_eq_zero_add
    rw [e1, e2, hA0]
    ring
  have hFK : F = (1 - K)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_sub, mul_one, mul_comm, hKF]
    ring
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℕ → ℝ,
      ∀ i j, h i j = g ^ (i + 1 + (j + 1)) * κ₂ (i + 1) (j + 1) := ⟨_, fun _ _ => rfl⟩
  have hbr : Summable (fun p : ℕ × ℕ => h p.1 p.2) :=
    hbranches.congr fun p => (hh p.1 p.2).symm
  have hbr_norm : Summable (fun p : ℕ × ℕ => ‖h p.1 p.2‖) := summable_norm_iff.mpr hbr
  have hY_norm : ∀ i, Summable fun j => ‖branchWeight h i j‖ := by
    intro i
    rw [← summable_nat_add_iff 1]
    cases i with
    | zero => simp [branchWeight]
    | succ i => simpa [branchWeight] using hbr_norm.prod_factor i
  have hy0 : ∑' j, branchWeight h 0 j = 1 := by
    rw [(hY_norm 0).of_norm.tsum_eq_zero_add]
    simp [branchWeight]
  have hysucc : ∀ i, ∑' j, branchWeight h (i + 1) j = ∑' j, h i j := by
    intro i
    rw [(hY_norm (i + 1)).of_norm.tsum_eq_zero_add]
    simp [branchWeight]
  have hy_norm : Summable fun i => ‖∑' j, branchWeight h i j‖ := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hbr_norm.prod
    rw [hysucc]
    exact norm_tsum_le_tsum_norm (hbr_norm.prod_factor i)
  have hysum : ∑' i, ∑' j, branchWeight h i j =
      1 + ∑' p : ℕ × ℕ, g ^ (p.1 + 1 + (p.2 + 1)) * κ₂ (p.1 + 1) (p.2 + 1) := by
    rw [hy_norm.of_norm.tsum_eq_zero_add, hy0]
    congr 1
    rw [hbranches.tsum_prod' fun i => hbranches.prod_factor i]
    exact tsum_congr fun i => (hysucc i).trans (tsum_congr fun j => hh i j)
  -- row and column identities
  have hrow0 : ∀ m, ∑ q ∈ antidiagonal m, branchWeight h 0 q.1 * A q.2 = A m := by
    intro m
    cases m with
    | zero => simp [branchWeight, hA0]
    | succ m => rw [Finset.Nat.sum_antidiagonal_succ]; simp [branchWeight]
  -- pointwise identity
  have hpt : ∀ n m, g ^ (n + m) * μ n m =
      ∑ p ∈ antidiagonal n, (∑ q ∈ antidiagonal m, branchWeight h p.1 q.1 * A q.2) * A p.2 := by
    intro n m
    cases n with
    | zero =>
      rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hrow0, hA0, mul_one, hA,
        hsymm, zero_add]
    | succ n =>
      rw [Finset.Nat.sum_antidiagonal_succ, hrow0]
      cases m with
      | zero =>
        simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, branchWeight, zero_mul,
          Finset.sum_const_zero, add_zero, hA0, one_mul]
        rw [hA]
      | succ m =>
        have hin : ∀ p : ℕ × ℕ, ∑ q ∈ antidiagonal (m + 1),
            branchWeight h (p.1 + 1) q.1 * A q.2 =
              ∑ q ∈ antidiagonal m, h p.1 q.1 * A q.2 := by
          intro p
          rw [Finset.Nat.sum_antidiagonal_succ]
          simp [branchWeight]
        simp only [hin]
        rw [h2, sum_two_compositions]
        simp only [hP]
        rw [mul_comm (A (m + 1)), hrec n, hrec m, Finset.sum_mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [mem_antidiagonal] at hp hq
        simp only [hA, hh]
        rw [← hp, ← hq]
        ring
  -- summing
  have hrowsum : ∀ n, ∑' m, g ^ (n + m) * μ n m =
      (∑ p ∈ antidiagonal n, (∑' j, branchWeight h p.1 j) * A p.2) * F := by
    intro n
    rw [tsum_congr (hpt n), Summable.tsum_finsetSum, Finset.sum_mul]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [tsum_mul_right, ← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (hY_norm p.1) hA_norm, ← hF]
      ring
    · intro p _
      exact (summable_norm_sum_mul_antidiagonal_of_summable_norm (hY_norm p.1)
        hA_norm).of_norm.mul_right _
  have hbs : Summable (fun p : ℕ × ℕ => g ^ (p.1 + p.2) * μ p.1 p.2) := hb.of_norm
  calc ∑' p : ℕ × ℕ, g ^ (p.1 + p.2) * μ p.1 p.2
      = ∑' n, ∑' m, g ^ (n + m) * μ n m := hbs.tsum_prod' fun n => hbs.prod_factor n
    _ = (∑' n, ∑ p ∈ antidiagonal n, (∑' j, branchWeight h p.1 j) * A p.2) * F := by
      rw [tsum_congr hrowsum, tsum_mul_right]
    _ = ((∑' i, ∑' j, branchWeight h i j) * F) * F := by
      rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hy_norm hA_norm, ← hF]
    _ = _ := by
      rw [hysum, hFK, hK']
      ring

/-- Geometric decay of the entries of the powers of a real matrix whose complex spectral radius
is less than one. -/
private lemma geom_bound {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hstable : spectralRadius ℂ (M.map Complex.ofReal) < 1) :
    ∃ C r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ n i k, ‖(M ^ n) i k‖ ≤ C * r ^ n := by
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix (Fin N) (Fin N) ℂ) := FiniteDimensional.completeSpace ℂ _
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.ofReal_lt_one] at hstable
  obtain ⟨C, -, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (M.map Complex.ofReal)
    (show gelfandRadius (M.map Complex.ofReal) < (gelfandRadius (M.map Complex.ofReal) + 1) / 2
      by linarith)
  refine ⟨C, (gelfandRadius (M.map Complex.ofReal) + 1) / 2,
    by linarith [gelfandRadius_nonneg (M.map Complex.ofReal)], by linarith, ?_⟩
  intro n i k
  have h1 : (M ^ n).map Complex.ofReal = M.map Complex.ofReal ^ n :=
    map_pow (Complex.ofRealHom.mapMatrix) M n
  calc ‖(M ^ n) i k‖ = ‖((M ^ n).map Complex.ofReal) i k‖ := by simp
    _ = ‖(M.map Complex.ofReal ^ n) i k‖ := by rw [h1]
    _ ≤ ‖M.map Complex.ofReal ^ n‖ := Matrix.norm_apply_le_linfty_opNorm _ i k
    _ ≤ _ := hC n

/-- Neumann series, entrywise. -/
private lemma neumann {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hs : ∀ i k, Summable (fun n => ‖(M ^ n) i k‖)) (i k : Fin N) :
    HasSum (fun n => (M ^ n) i k) ((1 - M)⁻¹ i k) := by
  obtain ⟨S, hS_def⟩ : ∃ S : Matrix (Fin N) (Fin N) ℝ,
      S = Matrix.of fun i k => ∑' n, (M ^ n) i k := ⟨_, rfl⟩
  have hS : HasSum (fun n => M ^ n) S := by
    rw [hS_def]
    refine Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun k => ?_
    exact (hs i k).of_norm.hasSum
  have h1 : HasSum (fun n => M ^ (n + 1)) (S - 1) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hS
  have h2 : HasSum (fun n => M ^ (n + 1)) (M * S) := by
    simpa [pow_succ'] using hS.mul_left M
  have h3 : (1 - M) * S = 1 := by
    rw [Matrix.sub_mul, Matrix.one_mul, h2.unique h1, sub_sub_cancel]
  rw [Matrix.inv_eq_right_inv h3, hS_def]
  exact (hs i k).of_norm.hasSum

end Helpers

set_option linter.unusedVariables false in
/-- At zero frequency, the mean coherence of a finite nonempty homogeneous linear network
with binary adjacency `W₀`, uniform weight `w`, real response `a = Ã(0)`, and positive baseline
spectrum `Sₓ` equals both the motif-moment series and its motif-cumulant resummation.
The covariance resolvent represents independent identically distributed baselines with spectral
matrix `Sₓ I`; the effective coupling is `g = N a w`. Stability uses the complex spectrum of
the real coupling matrix: the spectral radius of `a w W₀` over `ℂ` is less than `1`. The motif
moments are `μ(n, m) = N^(-(n+m+1)) ∑ i, ∑ j, (W₀ⁿ (W₀ᵀ)ᵐ) i j`.

The source's analytic convergence conditions are explicit: the series of `gⁿ κ(n)` over `n ≥ 1`
and of `g^(n+m) κ₂(n, m)` over `n, m ≥ 1` converge absolutely, and the absolute value of the
chain sum (over `n ≥ 1`) is less than one. Network stability makes the moment series converge
absolutely.

Source: Y. Hu, J. Trousdale, K. Josić and E. Shea-Brown, "Local paths to global coherence:
cutting networks down to size", arXiv:1212.4239, Section II, Equations (1)–(4);
Section III, Equations (5)–(8) and Theorem III.1; Theorem V.1 for the explicit convergence
conditions; Appendix D for the cumulant recursions.
https://doi.org/10.48550/arXiv.1212.4239. -/
public theorem meanCoherence_eq_motifCumulantResummation
    (N : ℕ) (hN : 0 < N) (W₀ Sᵧ : Matrix (Fin N) (Fin N) ℝ)
    (a w Sₓ g : ℝ) (κ : ℕ → ℝ) (κ₂ : ℕ → ℕ → ℝ)
    (hbinary : ∀ i j, W₀ i j = 0 ∨ W₀ i j = 1)
    (hbaseline : 0 < Sₓ) (hg : g = (N : ℝ) * a * w)
    (hstable : spectralRadius ℂ (((a * w) • W₀).map Complex.ofReal) < 1)
    (hcovariance : Sᵧ = (1 - (a * w) • W₀)⁻¹ * (Sₓ • 1) *
      (1 - (a * w) • W₀ᵀ)⁻¹)
    (hcumulants : IsMotifCumulant W₀ κ κ₂)
    (hchain : Summable (fun n : ℕ => g ^ (n + 1) * κ (n + 1)))
    (hbranches : Summable (fun p : ℕ × ℕ =>
      g ^ (p.1 + 1 + (p.2 + 1)) * κ₂ (p.1 + 1) (p.2 + 1)))
    (hsmall : |∑' n : ℕ, g ^ (n + 1) * κ (n + 1)| < 1) :
    Summable (fun p : ℕ × ℕ => g ^ (p.1 + p.2) * motifMoment W₀ p.1 p.2) ∧
    meanEntries Sᵧ / Sₓ = (1 / (N : ℝ)) *
      (∑' p : ℕ × ℕ, g ^ (p.1 + p.2) * motifMoment W₀ p.1 p.2) ∧
    meanEntries Sᵧ / Sₓ = (1 / (N : ℝ)) *
      ((1 - ∑' n : ℕ, g ^ (n + 1) * κ (n + 1))⁻¹) ^ 2 *
      (1 + ∑' p : ℕ × ℕ, g ^ (p.1 + 1 + (p.2 + 1)) * κ₂ (p.1 + 1) (p.2 + 1))
    := by
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin N) (Fin N) ℝ, M = (a * w) • W₀ := ⟨_, rfl⟩
  rw [← hM] at hstable hcovariance
  have hNR : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hSx : Sₓ ≠ 0 := hbaseline.ne'
  obtain ⟨C, r, hr0, hr1, hC⟩ := geom_bound M hstable
  have hs : ∀ i k, Summable (fun n => ‖(M ^ n) i k‖) := fun i k =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hC n i k)
      ((summable_geometric_of_lt_one hr0 hr1).mul_left C)
  have hR := neumann M hs
  have hRT : (1 - (a * w) • W₀ᵀ)⁻¹ = ((1 - M)⁻¹)ᵀ := by
    rw [Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_one, hM,
      Matrix.transpose_smul]
  rw [hRT] at hcovariance
  obtain ⟨R, hRdef⟩ : ∃ R, R = (1 - M)⁻¹ := ⟨_, rfl⟩
  rw [← hRdef] at hcovariance hR
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ i, ∑ j, ∑ k, R i k * R j k := ⟨_, rfl⟩
  have hpair : ∀ i j k, HasSum (fun p : ℕ × ℕ => (M ^ p.1) i k * (M ^ p.2) j k)
      (R i k * R j k) := by
    intro i j k
    have := (summable_mul_of_summable_norm (hs i k) (hs j k)).hasSum
    rwa [← tsum_mul_tsum_of_summable_norm (hs i k) (hs j k), (hR i k).tsum_eq,
      (hR j k).tsum_eq] at this
  have hu : HasSum (fun p : ℕ × ℕ => ∑ i, ∑ j, ∑ k, (M ^ p.1) i k * (M ^ p.2) j k) T := by
    rw [hT]
    exact hasSum_sum fun i _ => hasSum_sum fun j _ => hasSum_sum fun k _ => hpair i j k
  have hMpow : ∀ n i k, (M ^ n) i k = (a * w) ^ n * (W₀ ^ n) i k := by
    intro n i k
    rw [hM, smul_pow]
    rfl
  have hkey : ∀ n m, ∑ i, ∑ j, (W₀ ^ n * W₀ᵀ ^ m) i j =
      ∑ i, ∑ j, ∑ k, (W₀ ^ n) i k * (W₀ ^ m) j k := by
    intro n m
    simp only [Matrix.mul_apply, ← Matrix.transpose_pow, Matrix.transpose_apply]
  have hb_eq : ∀ p : ℕ × ℕ, g ^ (p.1 + p.2) * motifMoment W₀ p.1 p.2 =
      (∑ i, ∑ j, ∑ k, (M ^ p.1) i k * (M ^ p.2) j k) / N := by
    intro p
    have : (∑ i, ∑ j, ∑ k, (M ^ p.1) i k * (M ^ p.2) j k) =
        (a * w) ^ (p.1 + p.2) * ∑ i, ∑ j, ∑ k, (W₀ ^ p.1) i k * (W₀ ^ p.2) j k := by
      simp only [Finset.mul_sum, hMpow]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [this, motifMoment, hkey, hg]
    field_simp
    ring
  have hbsum : HasSum (fun p : ℕ × ℕ => g ^ (p.1 + p.2) * motifMoment W₀ p.1 p.2)
      (T / N) := by
    rw [funext hb_eq]
    exact hu.div_const _
  have hmean : meanEntries Sᵧ / Sₓ = T / (N : ℝ) ^ 2 := by
    have hSy : ∀ i j, Sᵧ i j = Sₓ * ∑ k, R i k * R j k := by
      intro i j
      rw [hcovariance, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.smul_apply,
        Matrix.mul_apply, smul_eq_mul]
      rfl
    rw [meanEntries]
    simp only [hSy, ← Finset.mul_sum, ← hT]
    field_simp
  have h00 : motifMoment W₀ 0 0 = 1 := by
    simp [motifMoment, Matrix.one_apply, hNR]
  have hsymm : ∀ m, motifMoment W₀ 0 m = motifMoment W₀ m 0 := by
    intro m
    rw [motifMoment, motifMoment, hkey, hkey, zero_add, add_zero]
    congr 1
    refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl
      fun j _ => Finset.sum_congr rfl fun k _ => mul_comm _ _)
  have hcore := core (motifMoment W₀) κ κ₂ g h00 hsymm hcumulants.1 hcumulants.2
    (summable_norm_iff.mpr hbsum.summable) hchain hbranches
  refine ⟨hbsum.summable, ?_, ?_⟩
  · rw [hmean, hbsum.tsum_eq]
    field_simp
  · rw [hmean, mul_assoc, ← hcore, hbsum.tsum_eq]
    field_simp

end WantedExt.Biology.MotifCumulantResummingWanted
