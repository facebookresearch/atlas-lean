/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.WeightedDavenport
import Mathlib.Data.ZMod.Basic

/-!
# Half-interval weights for the weighted Davenport constant

For `n ≥ 2`, a progression of `⌈n/2⌉` consecutive weights modulo `n` that avoids zero has weighted
Davenport constant two on `ZMod n`. An entry of proper additive order admits an annihilating weight.
For two entries of full order, the weighted residues of the first entry and the negatives of the
weighted residues of the second must intersect: they have at least `n` elements in total, counted
with multiplicity, among only `n - 1` nonzero residues. This works for both parities of `n`.

## References

* Md Ibrahim Molla, *New Families of Weight Sets Yielding Prescribed Weighted Zero-Sum Constants*,
  INTEGERS 26 (2026), Article A89, pp. 1–14, Theorem 1.
  https://math.colgate.edu/~integers/aa89/aa89.pdf
* Xingwu Xia, *Two Generalized Constants Related to Zero-Sum Problems for Two Special Sets*,
  INTEGERS 7 (2007), Article A52, pp. 1–5, Theorem 2(1). Molla's formulation also permits the
  interval to begin at the residue `1` and includes the smallest moduli.
  https://math.colgate.edu/~integers/h52/h52.pdf
-/

namespace MetaMathlibExt

private theorem exists_weighted_zero_of_order_lt {n a k : ℕ} (hnk : n ≤ 2 * k) {x : ZMod n}
    (hx : addOrderOf x < n) : ∃ i < k, (a + i) • x = 0 := by
  let d := addOrderOf x
  have hdvd : d ∣ n := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by simp [nsmul_eq_mul])
  obtain ⟨q, hq⟩ := hdvd
  have hq₂ : 2 ≤ q := by
    by_contra! h
    have : q = 0 ∨ q = 1 := by omega
    rcases this with rfl | rfl <;> simp_all [d]
  have hdk : d ≤ k := by
    have := Nat.mul_le_mul_left d hq₂
    omega
  have hd : 0 < d := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hq
    omega
  have : NeZero d := ⟨hd.ne'⟩
  -- The representative of `-a` modulo `d` is an offset to a multiple of `d`.
  refine ⟨(-(a : ZMod d)).val, (ZMod.val_lt _).trans_le hdk,
    addOrderOf_dvd_iff_nsmul_eq_zero.mp ?_⟩
  change d ∣ a + (-(a : ZMod d)).val
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_add, ZMod.natCast_zmod_val, add_neg_cancel]

/-- **Xia's theorem on arithmetic progressions of weights.** Let $n \ge 2$ and $a$ be natural
numbers, and let $A = \{(a + i) \bmod n : 0 \le i < \lceil n/2 \rceil\}$ be the set of remainders
modulo $n$ of the $\lceil n/2 \rceil$ consecutive integers
$a, a + 1, \dots, a + \lceil n/2 \rceil - 1$. If $0 \notin A$, then the $A$-weighted Davenport
constant of $\mathbb{Z}/n\mathbb{Z}$ is $D_A(\mathbb{Z}/n\mathbb{Z}) = 2$.

Source: Md Ibrahim Molla, *New Families of Weight Sets Yielding Prescribed Weighted Zero-Sum
Constants*, INTEGERS 26 (2026), Article A89, Theorem 1 (`integers-2026-A89-thm-1`). -/
public theorem weightedDavenport_zmod_arithmeticProgression (n a : ℕ) (hn : 2 ≤ n)
    (hzero : 0 ∉ (Finset.range (n ⌈/⌉ 2)).image (fun i => (a + i) % n)) :
    weightedDavenport ((Finset.range (n ⌈/⌉ 2)).image (fun i => (a + i) % n)) (ZMod n) =
      ((2 : ℕ) : ℕ∞) := by
  let k := n ⌈/⌉ 2
  let A := (Finset.range k).image (fun i => (a + i) % n)
  have : NeZero n := ⟨by omega⟩
  have hnk : n ≤ 2 * k := (ceilDiv_le_iff_le_mul (by decide : 0 < (2 : ℕ))).mp le_rfl
  have hkn : k ≤ n := (ceilDiv_le_iff_le_mul (by decide : 0 < (2 : ℕ))).mpr (by omega)
  have hweight (i : ℕ) (hi : i < k) : (a + i) % n ∈ A :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
  have hsmul (i : ℕ) (x : ZMod n) : ((a + i) % n) • x = (a + i) • x := by
    simp only [nsmul_eq_mul, ZMod.natCast_mod]
  change weightedDavenport A (ZMod n) = ((2 : ℕ) : ℕ∞)
  apply le_antisymm
  · apply weightedDavenport_le
    intro s hs hfree
    let u : Fin s.length := ⟨0, by omega⟩
    let v : Fin s.length := ⟨1, by omega⟩
    have huv : u ≠ v := by intro h; exact Nat.zero_ne_one (congrArg Fin.val h)
    have hne (j : Fin s.length) (i : ℕ) (hi : i < k) : (a + i) • s.get j ≠ 0 := by
      have h := hfree {j} (Finset.singleton_nonempty _) (fun _ => (a + i) % n)
        (fun _ _ => hweight i hi)
      simpa only [Finset.sum_singleton, hsmul] using h
    have horder (j : Fin s.length) : addOrderOf (s.get j) = n := by
      have hdvd : addOrderOf (s.get j) ∣ n :=
        addOrderOf_dvd_iff_nsmul_eq_zero.mpr (by simp [nsmul_eq_mul])
      refine (Nat.le_of_dvd (by omega) hdvd).antisymm (le_of_not_gt fun h => ?_)
      obtain ⟨i, hi, hz⟩ := exists_weighted_zero_of_order_lt hnk h
      exact hne j i hi hz
    have hinj (j : Fin s.length) :
        Set.InjOn (fun i : ℕ => (a + i) • s.get j) (Finset.range k : Set ℕ) := by
      intro i hi l hl h
      have hi' : i < addOrderOf (s.get j) := by
        rw [horder]; exact (Finset.mem_range.mp hi).trans_le hkn
      have hl' : l < addOrderOf (s.get j) := by
        rw [horder]; exact (Finset.mem_range.mp hl).trans_le hkn
      simp only [add_nsmul] at h
      exact nsmul_injOn_Iio_addOrderOf hi' hl' (add_left_cancel h)
    -- Count in the nonzero residues, so the same pigeonhole argument handles even and odd n.
    let B := (Finset.range k).image (fun i => (a + i) • s.get u)
    let C := (Finset.range k).image (fun i => -((a + i) • s.get v))
    let D : Finset (ZMod n) := Finset.univ.erase 0
    have hB : B ⊆ D := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_erase.mpr ⟨hne u i (Finset.mem_range.mp hi), Finset.mem_univ _⟩
    have hC : C ⊆ D := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_erase.mpr
        ⟨fun h => hne v i (Finset.mem_range.mp hi) (neg_eq_zero.mp h), Finset.mem_univ _⟩
    have hcardB : B.card = k := (Finset.card_image_of_injOn (hinj u)).trans (Finset.card_range k)
    have hcardC : C.card = k := (Finset.card_image_of_injOn fun _ hi _ hj h =>
      hinj v hi hj (neg_injective h)).trans (Finset.card_range k)
    have hcardD : D.card = n - 1 := by simp [D, ZMod.card]
    obtain ⟨z, hz⟩ := Finset.inter_nonempty_of_card_lt_card_add_card hB hC
      (by rw [hcardB, hcardC, hcardD]; omega)
    obtain ⟨i, hi, hzi⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).1
    obtain ⟨l, hl, hzl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hz).2
    let w : Fin s.length → ℕ := fun j => if j = u then (a + i) % n else (a + l) % n
    apply hfree {u, v} (by simp) w
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa [w] using hweight i (Finset.mem_range.mp hi)
      · rw [Finset.mem_singleton.mp hj]
        simpa [w, Ne.symm huv] using hweight l (Finset.mem_range.mp hl)
    · rw [Finset.sum_pair huv]
      simpa only [w, ite_eq_left rfl, ite_eq_right (Ne.symm huv), hsmul] using
        eq_neg_iff_add_eq_zero.mp (hzi.trans hzl.symm)
  · have hfree : IsWeightedZeroSumFree A [(1 : ZMod n)] := by
      intro I hI w hw hz
      obtain ⟨j, hj⟩ := hI
      have hI' : I = {j} := Finset.Subset.antisymm (fun i _ =>
        Finset.mem_singleton.mpr (Subsingleton.elim (α := Fin 1) i j))
        (Finset.singleton_subset_iff.mpr hj)
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hw j hj)
      have hcast : (w j : ZMod n) = 0 := by
        simpa [hI', nsmul_eq_mul] using hz
      have hlt : w j < n := hi ▸ Nat.mod_lt (a + i) (by omega)
      have hwzero := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).mp hcast) hlt
      exact hzero (hwzero ▸ hw j hj)
    exact_mod_cast ENat.natCast_add_one_le_iff.mpr (lt_weightedDavenport hfree)

end MetaMathlibExt
