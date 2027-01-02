/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Prefix

import MathlibExt.GraphTheory.HamiltonCyclePacking.Assembly
import MathlibExt.GraphTheory.HamiltonCyclePacking.DenseRange
import MathlibExt.GraphTheory.HamiltonCyclePacking.StarReserve
import Mathlib.Tactic

/-!
# Packing the sparse remainder of a very dense graph
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

variable {n m A M κ : ℕ} {l p : ℝ} {c : ℕ → ℕ}

/-- A graph supplying regular pieces and a corrector. -/
structure Layers (S : Finset (Sym2 (Fin n))) (l p : ℝ) (m A M κ : ℕ) (c : ℕ → ℕ) : Prop where
  data : ∃ (U : ℕ → Finset (Sym2 (Fin n))) (J : Finset (Sym2 (Fin n))), U 0 = S ∧
    (∀ i < m + 1, U (i + 1) ⊆ U i) ∧ J ⊆ U 0 \ U 1 ∧ Ready J A M (l ^ 402) ∧
    IsCorrector n ((U 0 \ U 1) \ J) (p / 8) p (48 * l) κ ∧
    ∀ i < m, Piece n (U (i + 1) \ U (i + 2)) (p / 2 ^ (i + 2) * n) (c i)

/-- A graph on which every appropriate number of cycles can be packed even in the presence of
additional pairs. -/
def Adaptable (S : Finset (Sym2 (Fin n))) (l p : ℝ) : Prop :=
  ∀ G : Finset (Sym2 (Fin n)), S ⊆ G → G ⊆ completeBoard n →
    (∀ v, (#{u | s(v, u) ∈ G} : ℝ) ≤ l ^ 402) → ∀ X : Finset (Fin n),
    (#X : ℝ) ≤ Real.exp (l / 4) → Apart G X → ∀ b : ℕ,
    |2 * (b : ℝ) - p * n| ≤ p * n / 10 ^ 4 →
    (∀ v, 2 * b ≤ #{u | s(v, u) ∈ G}) →
    (∀ v ∉ X, 2 * (b : ℝ) + l / 2000 ≤ #{u | s(v, u) ∈ G}) →
    (∀ v, (#{u | s(v, u) ∈ G} : ℝ) ≤ 2 * b + l ^ 72) → HasCycles G b

/-- The size constraints for a sequence of layers. -/
structure LayerSize (n m A M κ : ℕ) (l p : ℝ) (c : ℕ → ℕ) : Prop where
  hl : l = Real.log n
  l0 : 10000 ≤ l
  p0 : 0 < p
  p1 : p ≤ 1
  m0 : 0 < m
  k4 : 4 ≤ κ
  x1 : Real.exp (l / 4) ≤ n / 100
  x2 : Real.exp (l / 4) * l ^ 402 ≤ A * (n : ℝ)
  gap : 4 * (A : ℝ) + 4 ≤ l / 2000
  top1 : 2 * l ^ 72 ≤ p / 8 * ((n : ℝ) - 1) / 4
  top2 : l ^ 72 ≤ 3 / 16 * (p / 8) * κ
  top3 : (l ^ 72 / 1 + 1) * (p * κ + 48 * l) + l ^ 72 + 48 * l + 1 ≤ p / 8 * ((n : ℝ) - 1) / 4
  piece : ∀ i < m, l ^ 30 ≤ p / 2 ^ (i + 2) * n ∧ p / 2 ^ (i + 2) * n ≤ n ∧
    |2 * (c i : ℝ) - (p / 2 ^ (i + 2) * n - p / 2 ^ (i + 2) * n / l ^ 7)| ≤ 4 ∧
    2 * (c i : ℝ) ≤ p / 2 ^ (i + 2) * n
  terminal : A ≤ c (m - 1) ∧ c (m - 1) ≤ M
  sumlo : p * n / 2 - p * n / 1000 ≤ 2 * ((∑ i ∈ range m, c i : ℕ) : ℝ)
  sumhi : 2 * ((∑ i ∈ range m, c i : ℕ) : ℝ) + 80 * M ≤ 6 / 10 * (p * n)

/-- For sufficiently large `n`, a graph with `Layers` at parameters satisfying `LayerSize` is
adaptable. -/
theorem layers_adapt : ∀ᶠ n : ℕ in Filter.atTop, ∀ {m A M κ : ℕ} {l p : ℝ} {c : ℕ → ℕ}
    {S : Finset (Sym2 (Fin n))}, LayerSize n m A M κ l p c → Layers S l p m A M κ c →
    Adaptable S l p := by
  filter_upwards [prepend_pieces] with n hpre m A M κ l p c S hs hL G hS hg hmax X hx hap b hb
    h0 h1 h2
  obtain ⟨U, J, rfl, hU, hj, hready, hcor, hp⟩ := hL.data
  let C := (U 0 \ U 1) \ J
  let P (i : ℕ) := U (i + 1) \ U (i + 2)
  obtain ⟨u1, u2, -⟩ := chain_disjoint hU
  have hJG := hj.trans (sdiff_subset.trans hS)
  have hpG (i) (hi : i < m) : P i ⊆ G := sdiff_subset.trans ((u1 0 (i + 1) (by omega)
    (by omega)).trans hS)
  have hp0 (i) (hi : i < m) : Disjoint (U 0 \ U 1) (P i) := u2 0 (i + 1) (by omega) (by omega)
  have hl := hs.l0
  have hl0 : 0 < l := by linarith
  have hd := hs.p0
  obtain ⟨F, hf, k, hk, hk'⟩ := hready G hg hJG hmax X (hx.trans hs.x1)
    ((mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ l ^ 402)).trans hs.x2)
    hap _ hs.terminal.1 hs.terminal.2
  let z := k - c (m - 1)
  have hkz : k = c (m - 1) + z := by have := hk.input; unfold z; omega
  let L := ∑ i ∈ range m, c i
  have hlb : L + z ≤ b := by
    have hzi : z ≤ 40 * M := by have := hs.terminal.2; unfold z; omega
    have hzr : (z : ℝ) ≤ 40 * M := by exact_mod_cast hzi
    have hlu : 2 * (L : ℝ) + 80 * M ≤ 6 / 10 * (p * n) := hs.sumhi
    exact Nat.cast_le (α := ℝ) |>.mp (by
      push_cast
      linarith [abs_le.mp hb, show 0 ≤ p * n by positivity])
  let a := b - (L + z)
  have ha : a + L + z = b := by unfold a; omega
  have ha0 : (a : ℝ) ≤ 101 / 100 * (p / 2 ^ (0 + 2 : ℕ) * n) := by
    have ha1 : (a : ℝ) + L + z = b := by exact_mod_cast ha
    have hlo : p * n / 2 - p * n / 1000 ≤ 2 * (L : ℝ) := hs.sumlo
    norm_num
    linarith [abs_le.mp hb, Nat.cast_nonneg (α := ℝ) z, show 0 ≤ p * n by positivity]
  let f : ℕ → ℕ := fun i => if i = 0 then a else c (i - 1)
  have fs (i) : f (i + 1) = c i := by simp [f]
  have fm : f m = c (m - 1) := ite_eq_right hs.m0.ne'
  have f0 : f 0 = a := ite_eq_left rfl
  have hsize (i) (hi : i < m) : (f i : ℝ) ≤ 101 / 100 * (p / 2 ^ (i + 2) * n) := by
    cases i with
    | zero => rwa [f0]
    | succ i =>
      rw [fs]
      obtain ⟨-, -, -, h3⟩ := hs.piece i (by omega)
      have e : p / 2 ^ (i + 1 + 2) * n = p / 2 ^ (i + 2) * n / 2 := by
        rw [show i + 1 + 2 = i + 2 + 1 by omega, pow_succ]; ring
      rw [e]; linarith [Nat.cast_nonneg (α := ℝ) (c i)]
  have hh : Finishes G F X A (f m) (f m + z) := by rw [fm, ← hkz]; exact hk
  obtain ⟨Y, hy, hY⟩ := hpre m A z X G F P (fun i => p / 2 ^ (i + 2) * n) f hg
    (hf.trans hJG) hpG (fun i hi => disjoint_of_subset_right (hf.trans hj) (hp0 i hi).symm)
    (fun i hi j hj hne => by
      rcases lt_or_gt_of_ne hne with h | h
      · exact u2 (i + 1) (j + 1) (by omega) (by omega)
      · exact (u2 (j + 1) (i + 1) (by omega) (by omega)).symm)
    (fun i hi => by rw [fs]; exact hp i hi)
    (fun i hi => ⟨by rw [← hs.hl]; exact (hs.piece i hi).1, (hs.piece i hi).2.1, hsize i hi⟩) hh
  have hYG : Y ⊆ G := hy.trans (union_subset (hf.trans hJG)
    (biUnion_subset.mpr fun i hi => hpG i (mem_range.mp hi)))
  have hCY : Disjoint C Y := by
    refine disjoint_of_subset_right hy (disjoint_union_right.mpr ⟨?_, ?_⟩)
    · exact disjoint_of_subset_right hf sdiff_disjoint
    · rw [disjoint_biUnion_right]
      exact fun i hi => disjoint_of_subset_left sdiff_subset (hp0 i (mem_range.mp hi))
  have hC : C ⊆ G := sdiff_subset.trans (sdiff_subset.trans hS)
  have hgap (v) (hv : v ∉ X) : 2 * (b : ℝ) + 4 * A + 2 * 1 + 2 ≤ #{u | s(v, u) ∈ G} := by
    linarith [h1 v hv, hs.gap]
  have hE : 1 / 2 ≤ l ^ 72 := by linarith [one_le_pow₀ (by linarith : 1 ≤ l) (n := 72)]
  have hu (v) : (#{u | s(v, u) ∈ G} : ℝ) + 1 ≤ 2 * b + 2 * l ^ 72 := by
    linarith [h2 v, one_le_pow₀ (by linarith : 1 ≤ l) (n := 72)]
  have hsum : (∑ i ∈ range m, f (i + 1)) = L := sum_congr rfl fun i _ => fs i
  rw [f0, hsum, add_assoc] at hY
  rw [add_assoc] at ha
  rw [← ha] at h0 hgap hu ⊢
  exact hY.saturate hap hYG hg hC hCY hcor (by positivity) hs.k4 hd.le (by positivity) hE
    (by norm_num : (0 : ℝ) < 1) h0 hgap hu hs.top1 hs.top2 hs.top3

end MathlibExt.GraphTheory.HamiltonCyclePacking
