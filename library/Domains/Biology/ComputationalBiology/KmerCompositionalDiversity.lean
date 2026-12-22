/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.FiniteEntropy
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
public import Mathlib.Data.Finset.Max
import MathlibExt.Combinatorics.Words.DeBruijnExtension
import MathlibExt.InformationTheory.EntropyReduction

/-!
# Relative k-mer compositional diversity of a sequence

Following Derr et al. (2012), we define `Hₖ` as the Shannon entropy of the empirical `k`-mer
distribution and `Cₖ` as its ratio to the maximum for the same alphabet and sequence length.
At `k = 1`, `H₁` equals the base-composition entropy; `C₁` is its normalized value.

Here we prove that `Hₖ` is at most the base-two logarithm of the smaller of the number of
window positions and the number of possible words. When there are no more positions than words,
a prefix of a periodic de Bruijn sequence attains the bound.

## References

* [J. Derr et al., *Prebiotically plausible mechanisms increase compositional diversity of
  nucleic acid sequences*][derr2012diversity]
-/

namespace WantedExt.Biology.KmerCompositionalDiversityWanted

open InformationTheory

@[expose] public section

/-- The `k`-mer window of `s` starting at position `i`: the map `j ↦ s (i + j)`
on `Fin k`. There are `L - k + 1` overlapping windows. -/
def kmerWindow {a L k : ℕ} (hk : k ≤ L) (s : Fin L → Fin a)
    (i : Fin (L - k + 1)) : Fin k → Fin a :=
  fun j => s ⟨i.val + j.val, Nat.lt_of_lt_of_le
    (Nat.add_lt_add_of_le_of_lt (Nat.le_of_lt_succ i.isLt) j.isLt) (Nat.sub_add_cancel hk).le⟩

/-- The empirical `k`-mer distribution of `s`: the image of the uniform law on
window positions under `kmerWindow`, so the mass of `w` is the fraction of the
`L - k + 1` windows equal to `w`. -/
noncomputable def kmerPMF {a L k : ℕ} (hk : k ≤ L)
    (s : Fin L → Fin a) : PMF (Fin k → Fin a) := by
  haveI : Nonempty (Fin (L - k + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
  exact PMF.map (kmerWindow hk s) (PMF.uniformFintype (Fin (L - k + 1)))

/-- The `k`-mer entropy `H_k(s)`: the Shannon entropy in bits of the empirical
`k`-mer distribution of `s`. -/
noncomputable def kmerEntropy {a L k : ℕ} (hk : k ≤ L)
    (s : Fin L → Fin a) : ℝ :=
  shannonEntropy (kmerPMF hk s)

/-- The largest `k`-mer entropy `H_k^max(L)` over sequences of length `L` on an
alphabet of size `a`. The alphabet has at least two letters, so a sequence exists. -/
noncomputable def maxKmerEntropy (a L k : ℕ) (hk : k ≤ L) (ha : 2 ≤ a) : ℝ := by
  classical
  haveI : Nonempty (Fin L → Fin a) := ⟨fun _ => ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_two ha⟩⟩
  exact (Finset.univ.image (fun s : Fin L → Fin a => kmerEntropy hk s)).max'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- The relative compositional diversity `C_k(s) = H_k(s) / H_k^max(L)`.
For $k = L$ or $k = 0$ the maximum $H_k^{\max}(L)$ is $0$, and the quotient is then taken as $0$. -/
noncomputable def relativeDiversity (a L k : ℕ) (hk : k ≤ L) (ha : 2 ≤ a)
    (s : Fin L → Fin a) : ℝ :=
  kmerEntropy hk s / maxKmerEntropy a L k hk ha

/-- The base composition of `s`: the image of the uniform law on positions under
`s` itself, so the mass of a letter is its fraction among the `L` positions. -/
noncomputable def baseCompPMF {a L : ℕ} (hL : 0 < L)
    (s : Fin L → Fin a) : PMF (Fin a) := by
  haveI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  exact PMF.map s (PMF.uniformFintype (Fin L))

/-- The pool entropy `D`: the Shannon entropy in bits of the distribution of
unique sequences in a pool of molecules. -/
noncomputable def poolEntropy {N : ℕ} (p : PMF (Fin N)) : ℝ :=
  shannonEntropy p

end

open MetaMathlibExt.DeBruijnExtension

-- Start from the one-letter cycle and extend its alphabet one letter at a time.
private theorem exists_cycle {k : ℕ} (hk : 0 < k) (a : ℕ) (ha : 1 ≤ a) :
    ∃ (α : Type) (_ : Fintype α), Fintype.card α = a ∧ ∃ w : List α, IsDeBruijn k w := by
  induction a, ha using Nat.le_induction with
  | base =>
    refine ⟨Fin 1, inferInstance, Fintype.card_fin _, [0], by simp, fun u hu => ?_⟩
    refine ⟨0, ⟨by simp, List.ext_getElem ((length_cyclicWindow (by decide) 0 k).trans hu.symm)
      (fun _ _ _ => Subsingleton.elim ..)⟩, ?_⟩
    rintro i ⟨hi, -⟩
    simpa using hi
  | succ n hn ih =>
    obtain ⟨α, inst, hcard, v, hv⟩ := ih
    have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨w, hw, -⟩ := hv.exists_option_extension hk
    exact ⟨Option α, inferInstance, by simp [hcard], w, hw⟩

-- Read the cycle periodically, so even the last linear window may cross the cyclic seam.
private theorem exists_injective_windows {a L k : ℕ} (ha : 1 ≤ a) (hk : 0 < k) (hkL : k ≤ L)
    (hfit : L - k + 1 ≤ a ^ k) : ∃ s : Fin L → Fin a, Function.Injective (kmerWindow hkL s) := by
  obtain ⟨α, inst, hcard, w, hw⟩ := exists_cycle hk a ha
  have hlen : w.length = a ^ k := hw.1.trans (by rw [hcard])
  have hpos : 0 < w.length := by omega
  let e := Fintype.equivFinOfCardEq hcard
  let letter (t : ℕ) := w[t % w.length]'(Nat.mod_lt _ hpos)
  let s : Fin L → Fin a := fun t => e (letter t)
  refine ⟨s, fun i j hij => Fin.ext ?_⟩
  apply (hw.2 (cyclicWindow w j k) (length_cyclicWindow (List.length_pos_iff.mp hpos) j k)).unique
    (y₁ := i.val) (y₂ := j.val) ?_ ⟨by omega, rfl⟩
  refine ⟨by omega, List.filterMap_congr fun t ht => ?_⟩
  rw [List.getElem?_eq_getElem (Nat.mod_lt _ hpos), List.getElem?_eq_getElem (Nat.mod_lt _ hpos)]
  exact congrArg some (e.injective (congrFun hij ⟨t, List.mem_range.mp ht⟩))

-- A uniform sample visits every position, so its window law is a point mass exactly
-- when all positions yield the same word.
private theorem entropy_zero_iff_windows {a L k : ℕ} (hk : k ≤ L) (s : Fin L → Fin a) :
    kmerEntropy hk s = 0 ↔ ∀ i j, kmerWindow hk s i = kmerWindow hk s j := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := (shannonEntropy_eq_zero_iff (kmerPMF hk s)).mp h
    have same (i : Fin (L - k + 1)) : kmerWindow hk s i = w := by
      apply (PMF.mem_support_pure_iff _ _).mp
      rw [← hw]
      exact (PMF.mem_support_map_iff ..).mpr ⟨i, (PMF.mem_support_iff ..).mpr (by simp), rfl⟩
    exact fun i j => (same i).trans (same j).symm
  · intro h
    have hc : kmerWindow hk s = Function.const _ (kmerWindow hk s 0) := funext fun i => h i 0
    rw [kmerEntropy, kmerPMF, hc]
    exact shannonEntropy_map_const ..

private theorem entropy_le_max {a L k : ℕ} (ha : 2 ≤ a) (hk : k ≤ L) (s : Fin L → Fin a) :
    kmerEntropy hk s ≤ maxKmerEntropy a L k hk ha := by
  apply Finset.le_max'
  exact Finset.mem_image_of_mem _ (Finset.mem_univ s)

-- Mark only the first letter. The first two windows then differ in their first coordinate.
private theorem max_entropy_pos {a L k : ℕ} (ha : 2 ≤ a) (hk : 0 < k) (hkL : k < L) :
    0 < maxKmerEntropy a L k hkL.le ha := by
  let s : Fin L → Fin a := fun t => if t.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  apply lt_of_lt_of_le _ (entropy_le_max ha hkL.le s)
  apply lt_of_le_of_ne (shannonEntropy_nonneg _) (Ne.symm ?_)
  intro h
  have hw := (entropy_zero_iff_windows hkL.le s).mp h 0 ⟨1, by omega⟩
  have := congrArg Fin.val (congrFun hw ⟨0, hk⟩)
  simp [kmerWindow, s] at this

-- A one-letter word is just its letter with a singleton index.
private theorem entropy_one {a L : ℕ} (hL : 0 < L) (s : Fin L → Fin a) :
    kmerEntropy (k := 1) hL s = shannonEntropy (baseCompPMF hL s) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  let word (x : Fin a) := fun _ : Fin 1 => x
  have hinj : Function.Injective word := fun _ _ h => congrFun h 0
  rw [← shannonEntropy_map_of_injective _ word hinj, baseCompPMF, PMF.map_comp, kmerEntropy,
    kmerPMF]
  congr 2
  funext i j
  rw [Subsingleton.elim j 0]
  rfl

private theorem max_entropy_bound {a L k : ℕ} (ha : 2 ≤ a) (hk : k ≤ L) :
    maxKmerEntropy a L k hk ha ≤ Real.logb 2 ((min (a ^ k) (L - k + 1) : ℕ) : ℝ) := by
  classical
  unfold maxKmerEntropy
  apply Finset.max'_le
  rintro _ hx
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hx
  rcases le_total (a ^ k) (L - k + 1) with h | h
  · simpa only [kmerEntropy, min_eq_left h, Fintype.card_fun, Fintype.card_fin] using
      shannonEntropy_le_logb_card (kmerPMF hk s)
  · let p := PMF.uniformFintype (Fin (L - k + 1))
    simpa only [kmerEntropy, kmerPMF, p, min_eq_right h, Fintype.card_fin] using
      (shannonEntropy_map_le p (kmerWindow hk s)).trans (shannonEntropy_le_logb_card p)

/-- Relative `k`-mer compositional diversity of a sequence, and pool entropy.

Let `s` range over sequences of length `L` on an alphabet of size `a`, with
`1 ≤ k < L`. Then the maximum `H_k^max(L)` is positive; every sequence has
relative diversity in `[0, 1]`, zero exactly when all its `k`-mer windows are
identical; and `H_1` is the Shannon entropy of the base composition. The
maximum is at most `log₂ min (a ^ k) (L - k + 1)`, with equality to
`log₂ (L - k + 1)` when `L - k + 1 ≤ a ^ k`, attained by a sequence with
pairwise distinct windows. For a pool of `N` unique sequences, the pool entropy
is zero exactly when all molecules are identical, is at most `log₂ N`, and
equals `log₂ N` when the `N` sequences are equally abundant.

The alphabet is `Fin a` with `2 ≤ a` (binary and nucleic-acid models); windows
are functions `Fin k → Fin a`, and `C_1` is identified with base composition
through evaluation at `0 : Fin 1`.

Source: J. Derr, M. L. Manapat, S. Rajamani, K. Leu, R. Xulvi-Brunet,
I. Joseph, M. A. Nowak and I. A. Chen, "Prebiotically plausible mechanisms
increase compositional diversity of nucleic acid sequences", Nucleic Acids
Research 40 (2012), 4711–4722, "Definitions and model",
https://doi.org/10.1093/nar/gks065. -/
public theorem kmer_compositional_diversity (a L k : ℕ)
    (ha : 2 ≤ a) (hk1 : 1 ≤ k) (hkL : k < L) :
    (0 < maxKmerEntropy a L k hkL.le ha) ∧
    (∀ s : Fin L → Fin a,
      0 ≤ relativeDiversity a L k hkL.le ha s ∧
      relativeDiversity a L k hkL.le ha s ≤ 1 ∧
      (relativeDiversity a L k hkL.le ha s = 0 ↔
        ∀ i j : Fin (L - k + 1), kmerWindow hkL.le s i = kmerWindow hkL.le s j)) ∧
    (∀ s : Fin L → Fin a,
      kmerEntropy (k := 1) (Nat.le_trans hk1 hkL.le : 1 ≤ L) s =
        shannonEntropy (baseCompPMF (Nat.zero_lt_of_lt hkL : 0 < L) s)) ∧
    (maxKmerEntropy a L k hkL.le ha ≤
      Real.logb 2 ((min (a ^ k) (L - k + 1) : ℕ) : ℝ)) ∧
    (L - k + 1 ≤ a ^ k →
      maxKmerEntropy a L k hkL.le ha = Real.logb 2 ((L - k + 1 : ℕ) : ℝ) ∧
      ∃ s : Fin L → Fin a, Function.Injective (kmerWindow hkL.le s) ∧
        kmerEntropy hkL.le s = maxKmerEntropy a L k hkL.le ha) ∧
    ∀ (N : ℕ) (p : PMF (Fin N)),
      (poolEntropy p = 0 ↔ ∃ i : Fin N, p = PMF.pure i) ∧
      poolEntropy p ≤ Real.logb 2 N ∧
      ∀ [Nonempty (Fin N)],
        p = PMF.uniformFintype (Fin N) → poolEntropy p = Real.logb 2 N := by
  have hpos := max_entropy_pos ha hk1 hkL
  have hbound := max_entropy_bound ha hkL.le
  refine ⟨hpos, fun s => ⟨div_nonneg (shannonEntropy_nonneg _) hpos.le,
    (div_le_one hpos).mpr (entropy_le_max ha hkL.le s), ?_⟩, entropy_one _, hbound, ?_, ?_⟩
  · simp only [relativeDiversity, div_eq_zero_iff, hpos.ne', or_false, entropy_zero_iff_windows]
  · intro hfit
    obtain ⟨s, hs⟩ := exists_injective_windows (by omega : 1 ≤ a) hk1 hkL.le hfit
    have he : kmerEntropy hkL.le s = Real.logb 2 ((L - k + 1 : ℕ) : ℝ) := by
      rw [kmerEntropy, kmerPMF, shannonEntropy_map_of_injective _ _ hs]
      simpa only [Fintype.card_fin] using
        (shannonEntropy_eq_logb_card_iff (PMF.uniformFintype (Fin (L - k + 1)))).2 rfl
    rw [min_eq_right hfit] at hbound
    have hm := hbound.antisymm (he ▸ entropy_le_max ha hkL.le s)
    exact ⟨hm, s, hs, he.trans hm.symm⟩
  · intro N p
    refine ⟨shannonEntropy_eq_zero_iff p, ?_, fun hp => ?_⟩
    · simpa only [poolEntropy, Fintype.card_fin] using shannonEntropy_le_logb_card p
    · simpa only [poolEntropy, Fintype.card_fin] using (shannonEntropy_eq_logb_card_iff p).2 hp

end WantedExt.Biology.KmerCompositionalDiversityWanted
