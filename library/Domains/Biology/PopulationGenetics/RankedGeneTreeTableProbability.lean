/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.RankedGeneTreeRankedProbabilityRoot
public import Domains.Biology.PopulationGenetics.RankedGeneTreeBoundaryMassPosIff
public import Domains.Biology.PopulationGenetics.RankedGeneTreeIntervalMassEqSpectral

/-!
# The spectral forward table computes ranked history probabilities

For a dated species tree and a ranked gene history on the same $n \ge 2$ leaves, the boundary
masses after successive finite epochs satisfy a conditioning recursion over how many lineages
enter each epoch, and the spectral forward table of the algorithm agrees with them at and above
the lineage cutoff. Summed against the numbers of ranked histories above the root, the final
table therefore gives the probability of the ranked history.

## Main results

* `boundaryMass_condition`: the boundary mass after one more finite epoch is the sum, over the
  lineage counts at the start of that epoch, of the epoch's ordered interval weight times the
  earlier boundary mass.
* `tableProbability_correct`: the forward-table expression equals the probability of the ranked
  history.

## Implementation notes

The recursion comes from splitting the allocation sum at the last epoch, by how many lineages
enter it; counts below the earlier cutoff carry zero boundary mass. The table agrees
with the boundary masses by induction on the number of epochs, using the equality of the ordered
interval integral with its spectral sum on feasible epochs. A short private argument shows that a
prefix of a fitting prefix of the gene history fits too; the existing versions of that fact are
private to their modules.

## References

* [T. Stadler and J. H. Degnan, *A polynomial time algorithm for calculating the probability of a
  ranked gene tree given a species tree* (Theorems 1–3, p. 4; "An algorithm",
  p. 7) (not read; unverified)][stadler2012polynomial]
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.RankedGeneTree

open MathlibExt.Biology.PopulationGenetics.Coalescent Finset

variable {n : ℕ}

-- One merger keeps every block inside a block of the next partition.
private theorem blocksAfter_subset_succ (h : RankedHistory n) {t : ℕ} (ht : t + 1 < n)
    (B : Finset (Fin n)) (hB : B ∈ blocksAfter h t) :
    ∃ B' ∈ blocksAfter h (t + 1), B ⊆ B' := by
  obtain ⟨X, -, Y, -, -, heq⟩ := partitionsOf_getD_succ h ht
  rw [partitionsOf_getD h (by omega : t < n), partitionsOf_getD h ht] at heq
  have hBt : B ∈ (blocksAfter h t).toFinset := List.mem_toFinset.mpr hB
  by_cases hBX : B = X
  · refine ⟨X ∪ Y, List.mem_toFinset.mp ?_, hBX ▸ Finset.subset_union_left⟩
    rw [heq]
    exact Finset.mem_insert_self _ _
  by_cases hBY : B = Y
  · refine ⟨X ∪ Y, List.mem_toFinset.mp ?_, hBY ▸ Finset.subset_union_right⟩
    rw [heq]
    exact Finset.mem_insert_self _ _
  refine ⟨B, List.mem_toFinset.mp ?_, Finset.Subset.rfl⟩
  rw [heq]
  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hBY, Finset.mem_erase.mpr ⟨hBX, hBt⟩⟩)

-- Every block lies inside a block of each later partition.
private theorem blocksAfter_subset_of_le (h : RankedHistory n) {q Q : ℕ} (hle : q ≤ Q)
    (hlt : Q < n) (B : Finset (Fin n)) (hB : B ∈ blocksAfter h q) :
    ∃ B' ∈ blocksAfter h Q, B ⊆ B' := by
  induction Q, hle using Nat.le_induction with
  | base => exact ⟨B, hB, Finset.Subset.rfl⟩
  | succ Q _ ih =>
    obtain ⟨B', hB', hBB'⟩ := ih (by omega)
    obtain ⟨B'', hB'', hB'B''⟩ := blocksAfter_subset_succ h hlt B' hB'
    exact ⟨B'', hB'', hBB'.trans hB'B''⟩

-- A prefix of a fitting prefix fits too, since its blocks are smaller.
private theorem fits_of_le (P : List (Finset (Fin n))) (G : RankedHistory n) {q Q : ℕ}
    (hle : q ≤ Q) (hlt : Q < n) (hf : fits P G Q = true) : fits P G q = true := by
  simp only [fits, List.all_eq_true, List.any_eq_true, decide_eq_true_eq] at hf ⊢
  intro B hB
  obtain ⟨B', hB', hBB'⟩ := blocksAfter_subset_of_le G hle hlt B hB
  obtain ⟨z, hz, hB'z⟩ := hf B' hB'
  exact ⟨z, hz, hBB'.trans hB'z⟩

-- The empty prefix fits the populations after any number `r < n` of species mergers.
private theorem fits_blocksAfter_zero' (S G : RankedHistory n) {r : ℕ} (hr : r < n) :
    fits (blocksAfter S r) G 0 = true := by
  simp only [fits, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
  intro B hB
  have hB0 : B ∈ blocksAfter S 0 := by simpa [blocksAfter] using hB
  exact blocksAfter_subset_of_le S (Nat.zero_le r) hr B hB0

-- At or above the cutoff, the prefix leaving `ℓ` lineages fits the populations.
private theorem fits_sub_of_minimumLineages_le (S : DatedTree n) (G : RankedHistory n)
    {r ℓ : ℕ} (hr : r < n) (hℓ : minimumLineages S G r ≤ ℓ) (hℓn : ℓ ≤ n) :
    fits (blocksAfter S.history r) G (n - ℓ) = true := by
  set F := (range n).filter fun q => fits (blocksAfter S.history r) G q with hF
  have h0 : 0 ∈ F := mem_filter.mpr ⟨mem_range.mpr (by omega), fits_blocksAfter_zero' _ _ hr⟩
  obtain ⟨q, hq, hsup⟩ := Finset.exists_mem_eq_sup F ⟨0, h0⟩ id
  obtain ⟨hqn, hqf⟩ := mem_filter.mp hq
  have hm : minimumLineages S G r = n - q := by
    simp only [minimumLineages]
    rw [← hF, hsup]
    rfl
  exact fits_of_le _ G (by omega) (mem_range.mp hqn) hqf

-- The cutoff is at least one, since at most `n - 1` mergers can fit.
private theorem one_le_minimumLineages' (S : DatedTree n) (G : RankedHistory n) (r : ℕ)
    (hn : 1 ≤ n) : 1 ≤ minimumLineages S G r := by
  have hsup : ((range n).filter fun q => fits (blocksAfter S.history r) G q).sup id ≤ n - 1 :=
    Finset.sup_le fun q hq => by
      have := mem_range.mp (mem_filter.mp hq).1
      change q ≤ n - 1
      omega
  simp only [minimumLineages]
  omega

-- Finite epochs have nonnegative durations.
private theorem epoch_duration_nonneg (S : DatedTree n) (j : Fin (n - 2)) :
    0 ≤ (epoch S j).2 :=
  sub_nonneg.mpr (S.increasing.monotone (show (⟨j.val, by omega⟩ : Fin (n - 1)) ≤
    ⟨j.val + 1, by omega⟩ from by simp [Fin.le_def]))

-- Boundary masses are nonnegative.
private theorem boundaryMass_nonneg' (S : DatedTree n) (G : RankedHistory n) (r ℓ : ℕ) :
    0 ≤ boundaryMass S G r ℓ :=
  pathSum_nonneg G (fun a => by split <;> norm_num) _ (fun x hx => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take hx)
    exact epoch_duration_nonneg S j) 0

/-- For a finite epoch $0\le e<n-2$ with populations $P$ and
duration $t$, suppose $g_{e+1}\le\ell\le n$. Theorem 2 gives the conditioning identity
for the ordered boundary masses:

$$B_{e+1}(\ell)=\sum_{k=\max(\ell,g_e)}^n I_P(n-k,k-\ell,t) B_e(k).$$

The younger boundary has $k$ lineages, the incoming prefix has $n-k$ mergers, and the
interval integral $I_P$ prescribes the next $k-\ell$ mergers. -/
theorem boundaryMass_condition (S : DatedTree n) (G : RankedHistory n)
    (e : Fin (n - 2)) {ℓ : ℕ} (hℓ : ℓ ∈ Icc (minimumLineages S G (e.val + 1)) n) :
    boundaryMass S G (e.val + 1) ℓ = ∑ k ∈ Icc (max ℓ (minimumLineages S G e.val)) n,
      intervalMass (epoch S e).1 G (n - k) (k - ℓ) (epoch S e).2 * boundaryMass S G e.val k := by
  have hn : 3 ≤ n := by have := e.isLt; omega
  obtain ⟨hgℓ, hℓn⟩ := mem_Icc.mp hℓ
  have hℓ1 : 1 ≤ ℓ := (one_le_minimumLineages' S G _ (by omega)).trans hgℓ
  have htake : ((List.finRange (n - 2)).map (epoch S)).take (e.val + 1) =
      ((List.finRange (n - 2)).map (epoch S)).take e.val ++ [epoch S e] := by
    rw [List.take_succ_eq_append_getElem (by simp), List.getElem_map, List.getElem_finRange]
    rfl
  rw [boundaryMass, htake, pathSum_append_epoch, pathSum_split _ _ _ 0 (by omega)]
  have hterm : ∀ k ∈ Icc 1 n,
      pathSum G (fun a => if n - a = k then (1 : ℝ) else 0)
          (((List.finRange (n - 2)).map (epoch S)).take e.val) 0 *
        (∑ m ∈ range (n - (n - k)), intervalMass (epoch S e).1 G (n - k) m (epoch S e).2 *
          (if n - (n - k + m) = ℓ then (1 : ℝ) else 0)) =
      if ℓ ≤ k then intervalMass (epoch S e).1 G (n - k) (k - ℓ) (epoch S e).2 *
        boundaryMass S G e.val k else 0 := by
    intro k hk
    obtain ⟨hk1, hkn⟩ := mem_Icc.mp hk
    rw [show n - (n - k) = k by omega]
    split_ifs with hlk
    · rw [Finset.sum_eq_single (k - ℓ)]
      · rw [ite_eq_left (by omega), mul_one, mul_comm]
        rfl
      · intro m hm hne
        rw [ite_eq_right (by have := mem_range.mp hm; omega), mul_zero]
      · intro h
        exact absurd (mem_range.mpr (by omega)) h
    · rw [Finset.sum_eq_zero, mul_zero]
      intro m hm
      rw [ite_eq_right (by have := mem_range.mp hm; omega), mul_zero]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilter : (Icc 1 n).filter (fun k => ℓ ≤ k) = Icc ℓ n := by
    ext k
    simp only [mem_filter, mem_Icc]
    omega
  rw [hfilter]
  symm
  apply Finset.sum_subset (Icc_subset_Icc (le_max_left _ _) le_rfl)
  intro k hk hk'
  obtain ⟨hlk, hkn⟩ := mem_Icc.mp hk
  have hlt : k < minimumLineages S G e.val := by
    by_contra hge
    exact hk' (mem_Icc.mpr ⟨max_le hlk (not_lt.mp hge), hkn⟩)
  have h0 : boundaryMass S G e.val k = 0 := by
    refine le_antisymm (not_lt.mp fun hpos => ?_) (boundaryMass_nonneg' S G _ _)
    have := (boundaryMass_pos_iff S G (by omega) (by omega)).mp hpos
    exact absurd (mem_Icc.mp this).1 (not_le.mpr hlt)
  rw [h0, mul_zero]

-- The spectral forward table before any epoch.
private theorem forwardRow_zero (S : DatedTree n) (G : RankedHistory n) (ℓ : ℕ) :
    forwardRow S G 0 ℓ = if ℓ = n then 1 else 0 := by
  simp [forwardRow]

-- One more finite epoch updates the spectral forward table by its spectral weights.
private theorem forwardRow_succ (S : DatedTree n) (G : RankedHistory n) (e : Fin (n - 2))
    (ℓ : ℕ) :
    forwardRow S G (e.val + 1) ℓ = if minimumLineages S G (e.val + 1) ≤ ℓ then
      ∑ k ∈ Icc (max ℓ (minimumLineages S G e.val)) n,
        forwardRow S G e.val k * spectral (epoch S e).1 G (n - k) (k - ℓ) (epoch S e).2
    else 0 := by
  have htake : (List.finRange (n - 2)).take (e.val + 1) =
      (List.finRange (n - 2)).take e.val ++ [e] := by
    rw [List.take_succ_eq_append_getElem (by simp), List.getElem_finRange]
    rfl
  simp only [forwardRow, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]

-- At or above the cutoff, the spectral forward table equals the boundary mass.
private theorem forwardRow_eq_boundaryMass (S : DatedTree n) (G : RankedHistory n)
    (hn : 2 ≤ n) : ∀ r ≤ n - 2, ∀ ℓ ∈ Icc (minimumLineages S G r) n,
      forwardRow S G r ℓ = boundaryMass S G r ℓ := by
  intro r
  induction r with
  | zero =>
    intro _ ℓ _
    rw [forwardRow_zero, boundaryMass_initial]
    split_ifs <;> first | rfl | omega
  | succ r ih =>
    intro hr ℓ hℓ
    let e : Fin (n - 2) := ⟨r, by omega⟩
    obtain ⟨hg, hℓn⟩ := mem_Icc.mp hℓ
    have hℓ1 : 1 ≤ ℓ := (one_le_minimumLineages' S G _ (by omega)).trans hg
    rw [show r + 1 = e.val + 1 from rfl, forwardRow_succ, ite_eq_left hg,
      boundaryMass_condition S G e hℓ]
    apply sum_congr rfl
    intro k hk
    obtain ⟨hk1, hkn⟩ := mem_Icc.mp hk
    have hkr : k ∈ Icc (minimumLineages S G r) n := mem_Icc.mpr ⟨le_of_max_le_right hk1, hkn⟩
    have hℓk : ℓ ≤ k := le_of_max_le_left hk1
    rw [ih (by omega) k hkr, mul_comm]
    congr 1
    symm
    apply intervalMass_eq_spectral S G e (n - k) (k - ℓ) (by omega)
    rw [show n - k + (k - ℓ) = n - ℓ by omega]
    exact fits_sub_of_minimumLineages_le S G (by omega) hg hℓn

/-- For a dated tree and prescribed history on the same $n\ge2$
leaves, the sum of the final spectral-table entries divided by their root history counts equals
$P(G\mid S)$, independently defined by the ordered waiting-time integrals. -/
theorem tableProbability_correct (S : DatedTree n) (G : RankedHistory n) (hn : 2 ≤ n) :
    tableProbability S G = rankedProbability S G := by
  rw [rankedProbability_root S G hn, tableProbability]
  exact sum_congr rfl fun ℓ hℓ => by
    rw [forwardRow_eq_boundaryMass S G hn (n - 2) le_rfl ℓ hℓ]

end Domains.Biology.PopulationGenetics.RankedGeneTree
