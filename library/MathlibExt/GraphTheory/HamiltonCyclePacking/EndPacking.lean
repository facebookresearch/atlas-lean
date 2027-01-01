/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.Layers
public import MathlibExt.GraphTheory.HamiltonCyclePacking.DenseRange

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import MathlibExt.GraphTheory.HamiltonCyclePacking.StarReserve
import Mathlib.Tactic

/-!
# Combining a packing of the complement of a host with its sparse remainder
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

variable {n : ℕ} {G W R H : Finset (Sym2 (Fin n))} {a b : ℕ} {l p : ℝ}

/- Addition of two packings on disjoint sets of pairs. -/
private theorem HasCycles.plus (hn : 3 ≤ n) (hw : HasCycles W a) (hg : HasCycles G b)
    (hd : Disjoint W G) (hreg : ∀ v, #{x | s(v, x) ∈ W} = 2 * a) : HasCycles (W ∪ G) (a + b) := by
  obtain ⟨W', -, -, hrest⟩ := HasCycles.exists_rest (c := 0) (P := ∅) hn hreg (by simp)
    (by simp) (by simpa using hw)
  simpa using hrest G b (by simpa using hd) (hg.mono (F' := W' ∪ G) subset_union_right)

private theorem card_board_compl (hr : R ⊆ completeBoard n) (v : Fin n) :
    #{x | s(v, x) ∈ completeBoard n \ R} + #{x | s(v, x) ∈ R} + 1 = n := by
  rw [card_nbr_sdiff hr]
  have h : ({x | s(v, x) ∈ completeBoard n} : Finset (Fin n)) = univ.erase v := by
    ext x; simp [mem_completeBoard, ne_comm]
  rw [h, card_erase_add_one (mem_univ _), card_univ, Fintype.card_fin]

/-- A graph `G` containing `R` with all degrees within `l ^ 203` of `l ^ 400`, whose complement
is `2 a`-regular and contains `a` edge-disjoint Hamilton cycles. -/
structure Prepared (R G : Finset (Sym2 (Fin n))) (a : ℕ) (l : ℝ) : Prop where
  sub : R ⊆ G
  board : G ⊆ completeBoard n
  pack : HasCycles (completeBoard n \ G) a
  reg : ∀ v, #{x | s(v, x) ∈ completeBoard n \ G} = 2 * a
  near : ∀ v, |(#{x | s(v, x) ∈ G} : ℝ) - l ^ 400| ≤ l ^ 203

/-- For `n ≥ 3` and `l ≥ 10`, a board subset `R` with optimally packed complement and degrees
within `l ^ 202` of `l ^ 400` admits a prepared residual graph. -/
theorem prepare (hn : 3 ≤ n) (hl : 10 ≤ l) (hr : R ⊆ completeBoard n)
    (ho : Optimal (completeBoard n \ R))
    (hdeg : ∀ v, |(#{x | s(v, x) ∈ R} : ℝ) - l ^ 400| ≤ l ^ 202) :
    ∃ G a, Prepared R G a l := by
  obtain ⟨v, -, τ, h1, h2, h3⟩ := ho
  let a := #{x | s(v, x) ∈ completeBoard n \ R} / 2
  let W := usedPairs τ a
  have hw : W ⊆ completeBoard n \ R := by
    intro e he
    obtain ⟨i, hi, x, rfl⟩ := mem_usedPairs.mp he
    exact h2 i hi x
  have hw' := hw.trans sdiff_subset
  have hcy : HasCycles W a := ⟨τ, h1, fun i hi x => mem_usedPairs.mpr ⟨i, hi, x, rfl⟩, h3⟩
  let G := completeBoard n \ W
  have hG : completeBoard n \ G = W := Finset.sdiff_sdiff_eq_self hw'
  have hd : ∀ u, #{x | s(u, x) ∈ W} = 2 * a := card_usedPairs hn h1 h3
  refine ⟨G, a, fun e he => mem_sdiff.mpr ⟨hr he, fun h => (mem_sdiff.mp (hw h)).2 he⟩,
    sdiff_subset, by rwa [hG], by rwa [hG], fun u => ?_⟩
  have hv := card_board_compl hr v
  have hu := card_board_compl hw' u
  rw [hd] at hu
  have h4 : #{x | s(v, x) ∈ R} ≤ #{x | s(u, x) ∈ G} ∧
      #{x | s(u, x) ∈ G} ≤ #{x | s(v, x) ∈ R} + 1 := by
    unfold G a at *; omega
  have h5 : (#{x | s(v, x) ∈ R} : ℝ) ≤ #{x | s(u, x) ∈ G} := by exact_mod_cast h4.1
  have h6 : (#{x | s(u, x) ∈ G} : ℝ) ≤ #{x | s(v, x) ∈ R} + 1 := by exact_mod_cast h4.2
  have h7 : l ^ 202 + 1 ≤ l ^ 203 := by
    have h8 := one_le_pow₀ (by linarith : 1 ≤ l) (n := 202)
    rw [pow_succ]; nlinarith
  rw [abs_le]; constructor <;> linarith [abs_le.mp (hdeg v)]

/-- Numerical margins at the two ends of the sparse remainder. -/
structure EndMargin (l p : ℝ) (n : ℕ) : Prop where
  l0 : 10 ≤ l
  high : l ^ 400 + l ^ 203 ≤ l ^ 402
  low : l ^ 400 - l ^ 203 - l ^ 71 - 1 ≥ 0
  diff : l ^ 71 + 1 ≤ l ^ 72
  near : |p * n - l ^ 400| + l ^ 203 + l ^ 71 + 1 ≤ p * n / 10 ^ 4

/-- On at least three vertices, a prepared graph gives optimal packing outside `H ⊆ R` under
`EndMargin`, `GapOff`, adaptability of `R` minus `H` and the degree bound `l ^ 71` on `H`. -/
theorem Prepared.optimal (hn : 3 ≤ n) (h : Prepared R G a l) (hH : H ⊆ R)
    (hm : EndMargin l p n) (hg : GapOff G H l) (had : Adaptable (R \ H) l p)
    (hmax : ∀ v, (#{x | s(v, x) ∈ H} : ℝ) ≤ l ^ 71) : Optimal (completeBoard n \ H) := by
  classical
  let W := completeBoard n \ G
  let S := G \ H
  let T := completeBoard n \ H
  have hHG := hH.trans h.sub
  have ht : W ∪ S = T := by
    ext e
    have h1 : e ∈ H → e ∈ G := fun he => hHG he
    have h2 : e ∈ G → e ∈ completeBoard n := fun he => h.board he
    simp only [W, S, T, mem_union, mem_sdiff]; tauto
  have hdis : Disjoint W S := disjoint_left.mpr fun _ he he' =>
    (mem_sdiff.mp he).2 (mem_sdiff.mp he').1
  have hwt (v) : #{x | s(v, x) ∈ T} = 2 * a + #{x | s(v, x) ∈ S} := by
    rw [← ht, card_nbr_union hdis, h.reg]
  have hsg (v) : (#{x | s(v, x) ∈ S} : ℝ) + #{x | s(v, x) ∈ H} = #{x | s(v, x) ∈ G} := by
    exact_mod_cast card_nbr_sdiff hHG v
  have hreg (v w) : (#{x | s(v, x) ∈ G} : ℝ) = #{x | s(w, x) ∈ G} := by
    have h1 := card_board_compl h.board v
    have h2 := card_board_compl h.board w
    rw [h.reg] at h1 h2
    congr 1; omega
  obtain ⟨v, -, hv⟩ := exists_min_image univ (fun v => #{x | s(v, x) ∈ S})
    ⟨⟨0, by omega⟩, mem_univ _⟩
  let b := #{x | s(v, x) ∈ S} / 2
  have hb (w) : 2 * b ≤ #{x | s(w, x) ∈ S} :=
    (Nat.mul_div_le _ _).trans (hv w (mem_univ w))
  have hb1 (w) : 2 * (b : ℝ) ≤ #{x | s(w, x) ∈ S} := by exact_mod_cast hb w
  have hb2 : (#{x | s(v, x) ∈ S} : ℝ) ≤ 2 * b + 1 := by
    exact_mod_cast (show #{x | s(v, x) ∈ S} ≤ 2 * b + 1 by unfold b; omega)
  have hbn : |2 * (b : ℝ) - p * n| ≤ p * n / 10 ^ 4 := by
    rw [abs_le]
    have h1 := abs_le.mp (h.near v)
    have h2 := abs_le.mp (show |p * n - l ^ 400| ≤ |p * n - l ^ 400| from le_rfl)
    constructor <;> linarith [hsg v, hb1 v, hmax v, hm.near,
      Nat.cast_nonneg (α := ℝ) #{x | s(v, x) ∈ H}]
  obtain ⟨X, hap, hx, y, hy⟩ := hg
  have hpack : HasCycles S b := by
    refine had S (sdiff_subset_sdiff h.sub Subset.rfl) (sdiff_subset.trans h.board) (fun w => ?_)
      X hx ?_ b hbn hb (fun w hw => ?_) (fun w => ?_)
    · linarith [hsg w, (abs_le.mp (h.near w)).2, hm.high,
        Nat.cast_nonneg (α := ℝ) #{x | s(w, x) ∈ H}]
    · refine ⟨fun x hx y hy he => hap.adj x hx y hy (mem_sdiff.mp he).1, fun w => ?_, fun w => ?_⟩
      · exact (card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
          (mem_sdiff.mp (mem_filter.mp hx).2).1⟩).trans (hap.one w)
      · refine (card_le_card ?_).trans (hap.two w)
        intro x hx
        obtain ⟨hx, p, h1, h2⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx, p, (mem_sdiff.mp h1).1, (mem_sdiff.mp h2).1⟩
    · linarith [hb1 y, hy w hw, hsg w, hsg y, hreg w y]
    · linarith [hsg w, hsg v, hreg w v, hmax v, hm.diff,
        Nat.cast_nonneg (α := ℝ) #{x | s(w, x) ∈ H}]
  refine ⟨v, fun w => ?_, ?_⟩
  · rw [hwt, hwt]; exact Nat.add_le_add_left (hv w (mem_univ _)) _
  · rw [hwt, show (2 * a + #{x | s(v, x) ∈ S}) / 2 = a + b by unfold b; omega]
    change HasCycles T (a + b)
    rw [← ht]
    exact h.pack.plus hn hpack hdis h.reg

end MathlibExt.GraphTheory.HamiltonCyclePacking
