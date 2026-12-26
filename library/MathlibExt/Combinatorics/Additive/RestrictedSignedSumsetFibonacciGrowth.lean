/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumset
import Mathlib.Tactic.Ring

/-!
# Restricted signed sumsets with Fibonacci-type growth

At each induction step, translate the old signed sumset by the new largest term and count
signed omissions strictly below that translate. At the growth equality, the last omission
in the published list meets the translate's minimum; we do not count that omission.

## References

* Mohan, Raj Kumar Mistri, and Ram Krishna Pandey, *Some Direct and Inverse Problems for the
  Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81,
  Theorem 7 and its proof, pp. 10–11. https://math.colgate.edu/~integers/y81/y81.pdf
* Jagannath Bhanja, Takao Komatsu, and Ram Krishna Pandey, *Direct and inverse problems for
  restricted signed sumsets in integers*, Contributions to Discrete Mathematics 16(1) (2021),
  28–46, proof of Theorem 2.5, pp. 36–39, cited by Theorem 7 for the four-term case.
  Our direct four-term proof uses the signed-pair chain and collision argument from the
  three-element case in the proof of Theorem 2.2, pp. 32–33, of the same paper.
  https://cdm.ucalgary.ca/article/download/69407/54763
-/

open Finset

namespace MetaMathlibExt

private theorem signedSupport {h : ℕ} {A : Finset ℤ} {x : ℤ} :
    x ∈ restrictedSignedSumset h A ↔
      ∃ B ⊆ A, B.card = h ∧ ∃ N ⊆ B, (∑ y ∈ B, y) - 2 * ∑ y ∈ N, y = x := by
  simp only [restrictedSignedSumset, mem_image, mem_sigma, mem_powersetCard, mem_powerset]
  constructor
  · rintro ⟨⟨B, N⟩, ⟨⟨hBA, hB⟩, hNB⟩, he⟩
    exact ⟨B, hBA, hB, N, hNB, he⟩
  · rintro ⟨B, hBA, hB, N, hNB, he⟩
    exact ⟨⟨B, N⟩, ⟨⟨hBA, hB⟩, hNB⟩, he⟩

private theorem signedWithPositives {h : ℕ} {A B P : Finset ℤ}
    (hBA : B ⊆ A) (hB : B.card = h) (hP : P ⊆ B) :
    2 * (∑ y ∈ P, y) - (∑ y ∈ B, y) ∈ restrictedSignedSumset h A := by
  refine signedSupport.mpr ⟨B, hBA, hB, B \ P, sdiff_subset, ?_⟩
  have hs := sum_sdiff (f := id) hP
  change (∑ y ∈ B \ P, y) + (∑ y ∈ P, y) = ∑ y ∈ B, y at hs
  omega

private theorem card_of_nonneg_signed {h : ℕ} {A W : Finset ℤ}
    (hW : W ⊆ restrictedSignedSumset h A) (hnonneg : ∀ x ∈ W, 0 ≤ x) :
    2 * W.card ≤ (restrictedSignedSumset h A).card + 1 := by
  let R := (W.image (-·)).erase 0
  have hR : R ⊆ restrictedSignedSumset h A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_of_mem_erase hx)
    exact signed_neg (hW hy)
  have hdisj : Disjoint W R := disjoint_left.mpr fun x hx hxR => by
    have hx0 := hnonneg x hx
    have hxne := (mem_erase.mp hxR).1
    obtain ⟨y, hy, rfl⟩ := mem_image.mp (mem_of_mem_erase hxR)
    have hy0 := hnonneg y hy
    omega
  have hcard : (W.image (-·)).card = W.card := card_image_of_injective W neg_injective
  have herase : W.card ≤ R.card + 1 := by
    by_cases hz : (0 : ℤ) ∈ W.image (-·)
    · rw [← hcard, ← card_erase_add_one hz]
    · change W.card ≤ ((W.image (-·)).erase 0).card + 1
      rw [erase_eq_of_notMem hz, hcard]
      omega
  have hcount := card_le_card (union_subset hW hR)
  rw [card_union_of_disjoint hdisj] at hcount
  omega

-- All four sign choices for the other two elements, with `p` positive.
private theorem signedTriple {A : Finset ℤ} {p q r : ℤ}
    (hp : p ∈ A) (hq : q ∈ A) (hr : r ∈ A) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    p + q + r ∈ restrictedSignedSumset 3 A ∧ p + q - r ∈ restrictedSignedSumset 3 A ∧
    p - q + r ∈ restrictedSignedSumset 3 A ∧ p - q - r ∈ restrictedSignedSumset 3 A := by
  let B : Finset ℤ := {p, q, r}
  have hBA : B ⊆ A := by simp [B, insert_subset_iff, hp, hq, hr]
  have hpB : p ∈ B := by simp [B]
  have hqB : q ∈ B := by simp [B]
  have hrB : r ∈ B := by simp [B]
  have hpnot : p ∉ ({q, r} : Finset ℤ) := by simp [hpq, hpr]
  have hB : B.card = 3 := by simp [B, card_insert_of_notMem, hpnot, hqr]
  have hsum : (∑ y ∈ B, y) = p + (q + r) := by simp [B, sum_insert, hpnot, hqr]
  refine ⟨signedSupport.mpr ⟨B, hBA, hB, ∅, empty_subset _, ?_⟩,
    signedSupport.mpr ⟨B, hBA, hB, {r}, singleton_subset_iff.mpr hrB, ?_⟩,
    signedSupport.mpr ⟨B, hBA, hB, {q}, singleton_subset_iff.mpr hqB, ?_⟩,
    signedSupport.mpr ⟨B, hBA, hB, {q, r}, by simp [insert_subset_iff, hqB, hrB], ?_⟩⟩ <;>
    simp [hsum, sum_insert, hqr] <;> ring

private def fibonacciBaseSet (x y z w : ℤ) : Finset ℤ :=
  {w - y - z, w - x - z, w - x - y, w + x - y, w - x + y,
    w + x + y, w + x + z, w + y + z}

private theorem fibonacciBaseSet_card {x y z w : ℤ} (hx : 0 < x) (hxy : x < y)
    (hyz : y < z) : (fibonacciBaseSet x y z w).card = 8 := by
  simp (disch := simp only [mem_insert, mem_singleton]; omega) only
    [fibonacciBaseSet, card_insert_of_notMem, card_singleton]

private theorem fibonacciBaseSet_mem (A : Finset ℤ) {x y z w : ℤ}
    (hxA : x ∈ A) (hyA : y ∈ A) (hzA : z ∈ A) (hwA : w ∈ A)
    (hxy : x < y) (hyz : y < z) (hzw : z < w) :
    fibonacciBaseSet x y z w ⊆ restrictedSignedSumset 3 A := by
  have hWxy := signedTriple hwA hxA hyA ((hxy.trans (hyz.trans hzw)).ne')
    ((hyz.trans hzw).ne') hxy.ne
  have hWxz := signedTriple hwA hxA hzA ((hxy.trans (hyz.trans hzw)).ne')
    hzw.ne' (hxy.trans hyz).ne
  have hWyz := signedTriple hwA hyA hzA ((hyz.trans hzw).ne') hzw.ne' hyz.ne
  intro t ht
  simp only [fibonacciBaseSet, mem_insert, mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hWyz.2.2.2
  · exact hWxz.2.2.2
  · exact hWxy.2.2.2
  · exact hWxy.2.1
  · exact hWxy.2.2.1
  · exact hWxy.1
  · exact hWxz.1
  · exact hWyz.1

private theorem fibonacciBaseExtra_mem (A : Finset ℤ) {x y z w t : ℤ}
    (hxA : x ∈ A) (hyA : y ∈ A) (hzA : z ∈ A) (hwA : w ∈ A)
    (hxy : x < y) (hyz : y < z) (hzw : z < w)
    (ht : t = w + x - z ∨ t = w - y + z ∨ t = z + x + y ∨ t = z - x - y) :
    t ∈ restrictedSignedSumset 3 A := by
  rcases ht with rfl | rfl | rfl | rfl
  · exact (signedTriple hwA hxA hzA (hxy.trans (hyz.trans hzw)).ne'
      hzw.ne' (hxy.trans hyz).ne).2.1
  · exact (signedTriple hwA hyA hzA (hyz.trans hzw).ne' hzw.ne' hyz.ne).2.2.1
  · exact (signedTriple hzA hxA hyA (hxy.trans hyz).ne' hyz.ne' hxy.ne).1
  · exact (signedTriple hzA hxA hyA (hxy.trans hyz).ne' hyz.ne' hxy.ne).2.2.2

private theorem fibonacciBaseSet_nonneg {x y z w : ℤ} (hx : 0 < x) (hxy : x < y)
    (hyz : y < z) (hwyz : y + z ≤ w) (t : ℤ) (ht : t ∈ fibonacciBaseSet x y z w) : 0 ≤ t := by
  simp only [fibonacciBaseSet, mem_insert, mem_singleton] at ht
  omega

private theorem fibonacciBase_extra (x y z w : ℤ) (hx : 0 < x) (hxy : x < y)
    (hyz : y < z) (hwyz : y + z ≤ w) :
    ∃ t, (t = w + x - z ∨ t = w - y + z ∨ t = z + x + y ∨ t = z - x - y) ∧
      0 ≤ t ∧ t ∉ fibonacciBaseSet x y z w := by
  by_cases hc : w + x - z = w - x - y
  · by_cases hb : w - y + z = w - x + y
    · have hy : y = 3 * x := by omega
      have hz : z = 5 * x := by omega
      by_cases hw : w = 9 * x
      · exact ⟨z + x + y, Or.inr (Or.inr (Or.inl rfl)), by omega, by
          simp only [fibonacciBaseSet, mem_insert, mem_singleton]; omega⟩
      · exact ⟨z - x - y, Or.inr (Or.inr (Or.inr rfl)), by omega, by
          simp only [fibonacciBaseSet, mem_insert, mem_singleton]; omega⟩
    · exact ⟨w - y + z, Or.inr (Or.inl rfl), by omega, by
        simp only [fibonacciBaseSet, mem_insert, mem_singleton]; omega⟩
  · exact ⟨w + x - z, Or.inl rfl, by omega, by
      simp only [fibonacciBaseSet, mem_insert, mem_singleton]; omega⟩

private theorem fibonacciBase (a : Fin 4 → ℤ) (ha : StrictMono a) (hpos : 0 < a 0)
    (hgrowth : a 1 + a 2 ≤ a 3) : 17 ≤ (restrictedSignedSumset 3 (orderedFinset a)).card := by
  let x := a 0
  let y := a 1
  let z := a 2
  let w := a 3
  let A := orderedFinset a
  have hm (i : Fin 4) : a i ∈ A := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have hx : 0 < x := hpos
  have hxy : x < y := ha (by decide)
  have hyz : y < z := ha (by decide)
  have hzw : z < w := ha (by decide)
  have hwyz : y + z ≤ w := hgrowth
  let B := fibonacciBaseSet x y z w
  have hxA : x ∈ A := hm 0
  have hyA : y ∈ A := hm 1
  have hzA : z ∈ A := hm 2
  have hwA : w ∈ A := hm 3
  have hB : B.card = 8 := fibonacciBaseSet_card (w := w) hx hxy hyz
  have hBmem : B ⊆ restrictedSignedSumset 3 A :=
    fibonacciBaseSet_mem A hxA hyA hzA hwA hxy hyz hzw
  have hBnonneg : ∀ t ∈ B, 0 ≤ t := fibonacciBaseSet_nonneg hx hxy hyz hwyz
  -- A new translated pair works unless the three old terms are `x, 3x, 5x`.
  obtain ⟨t, htform, ht0, htB⟩ := fibonacciBase_extra x y z w hx hxy hyz hwyz
  have ht : t ∈ restrictedSignedSumset 3 A :=
    fibonacciBaseExtra_mem A hxA hyA hzA hwA hxy hyz hzw htform
  have hcount := card_of_nonneg_signed (insert_subset_iff.mpr ⟨ht, hBmem⟩)
    (fun q hq => (mem_insert.mp hq).elim (fun he => he ▸ ht0) (hBnonneg q))
  rw [card_insert_of_notMem htB, hB] at hcount
  change 17 ≤ (restrictedSignedSumset 3 A).card
  omega

-- Support has one fewer element than the whole set. The omitted member is at least the minimum,
-- so even with all signs negative the sum is bounded below by minus the sum of the other terms.
private theorem translateSigned {n : ℕ} {A : Finset ℤ} {x w : ℤ}
    (hA : A.card = n + 1) (hx : x ∈ A) (hxmin : ∀ t ∈ A, x ≤ t)
    (hpos : ∀ t ∈ A, 0 ≤ t) (hw : w ∉ A) :
    let T := (restrictedSignedSumset n A).image (w + ·)
    T ⊆ restrictedSignedSumset (n + 1) (insert w A) ∧
      ∀ t ∈ T, w - (∑ y ∈ A.erase x, y) ≤ t := by
  dsimp only
  constructor
  · intro t ht
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    obtain ⟨B, hBA, hB, N, hNB, he⟩ := signedSupport.mp hv
    have hwB : w ∉ B := fun h => hw (hBA h)
    refine signedSupport.mpr ⟨insert w B, insert_subset_insert _ hBA,
      by rw [card_insert_of_notMem hwB, hB], N, hNB.trans (subset_insert _ _), ?_⟩
    rw [sum_insert hwB]
    omega
  · intro t ht
    obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    obtain ⟨B, hBA, hB, N, hNB, he⟩ := signedSupport.mp hv
    have hproper : B ⊂ A := lt_of_le_of_ne hBA (fun heq => by rw [heq, hA] at hB; omega)
    obtain ⟨b, hbA, hbB⟩ := exists_of_ssubset hproper
    have hBe : B ⊆ A.erase b := fun y hy => mem_erase.mpr ⟨fun h => hbB (h ▸ hy), hBA hy⟩
    have hNsum := sum_le_sum_of_subset_of_nonneg hNB (fun y hy _ => hpos y (hBA hy))
    have hBsum := sum_le_sum_of_subset_of_nonneg hBe (fun y hy _ => hpos y (mem_of_mem_erase hy))
    have hbsum := sum_erase_add A id hbA
    have hxsum := sum_erase_add A id hx
    have hxb := hxmin b hbA
    dsimp only [id] at hbsum hxsum
    omega

private theorem signedOmit {h : ℕ} {A P : Finset ℤ} {x : ℤ}
    (hA : A.card = h + 1) (hx : x ∈ A) (hP : P ⊆ A.erase x) :
    2 * (∑ t ∈ P, t) - (∑ t ∈ A.erase x, t) ∈ restrictedSignedSumset h A :=
  signedWithPositives (erase_subset x A) (by rw [card_erase_of_mem hx, hA]; omega) hP

-- Keep the positive terms `P`, and either omit `x`, or omit `y` and give `x` either sign.
private theorem omissionTriplet {h : ℕ} {A P : Finset ℤ} {x y : ℤ}
    (hA : A.card = h + 1) (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y)
    (hP : P ⊆ (A.erase x).erase y) :
    let c := 2 * (∑ t ∈ P, t) - (∑ t ∈ A.erase x, t)
    c ∈ restrictedSignedSumset h A ∧ c + y - x ∈ restrictedSignedSumset h A ∧
      c + y + x ∈ restrictedSignedSumset h A := by
  have hPx : P ⊆ A.erase x := hP.trans (erase_subset _ _)
  have hPy : P ⊆ A.erase y := fun t ht => by
    obtain ⟨hty, htA⟩ := mem_erase.mp (hP ht)
    exact mem_erase.mpr ⟨hty, mem_of_mem_erase htA⟩
  have hxP : x ∉ P := fun h => (mem_erase.mp (hPx h)).1 rfl
  have hiPy : insert x P ⊆ A.erase y := insert_subset_iff.mpr ⟨mem_erase.mpr ⟨hxy, hx⟩, hPy⟩
  have hsx := sum_erase_add A id hx
  have hsy := sum_erase_add A id hy
  dsimp only [id] at hsx hsy
  dsimp only
  refine ⟨signedOmit hA hx hPx, ?_, ?_⟩
  · convert signedOmit hA hy hPy using 1
    omega
  · have hmem := signedOmit hA hy hiPy
    rw [sum_insert hxP] at hmem
    convert hmem using 1
    omega

-- One block of the published witness chain: the three smaller offsets, then one per flip in `V`.
private def omissionBlock (x y c : ℤ) (V : Finset ℤ) : Finset ℤ :=
  {c, c + y - x, c + y + x} ∪ V.image (fun t => c + 2 * t)

private theorem card_omissionBlock {x y c : ℤ} {V : Finset ℤ} (hx : 0 < x) (hxy : x < y)
    (hyV : ∀ t ∈ V, y ≤ t) : (omissionBlock x y c V).card = V.card + 3 := by
  have hdisj : Disjoint ({c, c + y - x, c + y + x} : Finset ℤ) (V.image (fun t => c + 2 * t)) :=
    disjoint_left.mpr fun t ht ht' => by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp ht'
      have h := hyV v hv
      simp only [mem_insert, mem_singleton] at ht
      omega
  have hthree : ({c, c + y - x, c + y + x} : Finset ℤ).card = 3 := by
    simp (disch := simp only [mem_insert, mem_singleton]; omega) only
      [card_insert_of_notMem, card_singleton]
  rw [omissionBlock, card_union_of_disjoint hdisj, hthree, card_image_of_injective]
  · omega
  · intro t u he
    change c + 2 * t = c + 2 * u at he
    omega

private theorem omissionBlock_bounds {x y c u : ℤ} {V : Finset ℤ} (hx : 0 < x) (hxy : x < y)
    (hyu : y < u) (hV : ∀ t ∈ V, y ≤ t ∧ t < u) {t : ℤ}
    (ht : t ∈ omissionBlock x y c V) : c ≤ t ∧ t < c + 2 * u := by
  rcases mem_union.mp ht with ht | ht
  · simp only [mem_insert, mem_singleton] at ht
    omega
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp ht
    obtain ⟨hyv, hvu⟩ := hV v hv
    omega

/-- If `A.card = h + 1`, `x < y` are members of `A`, `P ⊆ A \ {x, y}`, and every `v ∈ V` is
a member of `A` with `y ≤ v` and `v ∉ P`, then the omission block with offset
`2 * ∑ P - ∑ (A.erase x)` lies in the restricted signed sumset `restrictedSignedSumset h A`. -/
private theorem omissionBlock_subset {h : ℕ} {A P V : Finset ℤ} {x y : ℤ}
    (hA : A.card = h + 1) (hx : x ∈ A) (hy : y ∈ A) (hxy : x < y)
    (hP : P ⊆ (A.erase x).erase y) (hV : ∀ v ∈ V, v ∈ A ∧ y ≤ v ∧ v ∉ P) :
    omissionBlock x y (2 * (∑ t ∈ P, t) - (∑ t ∈ A.erase x, t)) V ⊆
      restrictedSignedSumset h A := by
  obtain ⟨h₀, h₁, h₂⟩ := omissionTriplet hA hx hy hxy.ne hP
  rw [omissionBlock]
  refine union_subset ?_ (image_subset_iff.mpr ?_)
  · exact insert_subset h₀ (insert_subset h₁ (singleton_subset_iff.mpr h₂))
  · intro v hv
    obtain ⟨hvA, hyv, hvP⟩ := hV v hv
    have hvAx : v ∈ A.erase x := mem_erase.mpr ⟨(hxy.trans_le hyv).ne', hvA⟩
    have hmem := signedOmit hA hx (insert_subset_iff.mpr ⟨hvAx, hP.trans (erase_subset _ _)⟩)
    rw [sum_insert hvP] at hmem
    convert hmem using 1
    ring

private theorem fibonacciStep {n : ℕ} (a : Fin (n + 5) → ℤ) (ha : StrictMono a)
    (hpos : ∀ i, 0 < a i)
    (hgrowth : a ⟨n + 2, by omega⟩ + a ⟨n + 3, by omega⟩ ≤ a (Fin.last (n + 4))) :
    (restrictedSignedSumset (n + 3) (orderedFinset (a ∘ Fin.castSucc))).card + (2 * (n + 4) + 1) ≤
      (restrictedSignedSumset (n + 4) (orderedFinset a)).card := by
  let j₀ : Fin (n + 5) := ⟨0, by omega⟩
  let j₁ : Fin (n + 5) := ⟨1, by omega⟩
  let j₂ : Fin (n + 5) := ⟨n + 2, by omega⟩
  let j₃ : Fin (n + 5) := ⟨n + 3, by omega⟩
  let x := a j₀
  let y := a j₁
  let b := a j₂
  let m := a j₃
  let w := a (Fin.last (n + 4))
  have hx : 0 < x := hpos _
  have hxy : x < y := ha (show (0 : ℕ) < 1 by decide)
  have hyb : y < b := ha (show j₁ < j₂ from by change (1 : ℕ) < n + 2; omega)
  have hbm : b < m := ha (show j₂ < j₃ from by change n + 2 < n + 3; omega)
  have hwbm : b + m ≤ w := hgrowth
  let A := orderedFinset a
  let P := orderedFinset (a ∘ Fin.castSucc)
  have hmA (i : Fin (n + 5)) : a i ∈ A := mem_image.mpr ⟨i, mem_univ _, rfl⟩
  have hwP : w ∉ P := by
    intro hw
    obtain ⟨i, _, hi⟩ := mem_image.mp hw
    have hlt := ha (Fin.castSucc_lt_last i)
    change a i.castSucc = w at hi
    exact hlt.ne hi
  have hAP : A = insert w P := by
    ext t
    simp only [A, P, orderedFinset, mem_insert, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
    · rintro (rfl | ⟨j, rfl⟩)
      · exact ⟨Fin.last (n + 4), rfl⟩
      · exact ⟨j.castSucc, rfl⟩
  have hPcard : P.card = n + 4 := by
    dsimp only [P]
    rw [orderedFinset, card_image_of_injective _ (ha.injective.comp (Fin.castSucc_injective _))]
    simp
  have hAcard : A.card = n + 4 + 1 := by rw [hAP, card_insert_of_notMem hwP, hPcard]
  have hxP : x ∈ P := mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩
  have hxleast : ∀ t ∈ P, x ≤ t := by
    intro t ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact ha.monotone (show j₀ ≤ i.castSucc from Nat.zero_le _)
  let c := -(∑ t ∈ A.erase x, t)
  have hc : c = -(∑ t ∈ P.erase x, t) - w := by
    dsimp only [c]
    have hxw : x ≠ w := fun he => hwP (he ▸ hxP)
    rw [hAP, erase_insert_of_ne hxw.symm,
      sum_insert (fun hw => hwP (mem_of_mem_erase hw))]
    ring
  let T := (restrictedSignedSumset (n + 3) P).image (w + ·)
  have htranslate : T ⊆ restrictedSignedSumset (n + 4) A ∧ ∀ t ∈ T, c + 2 * w ≤ t := by
    have hs := translateSigned hPcard hxP hxleast (fun t ht => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp ht
      exact (hpos i.castSucc).le) hwP
    refine ⟨by simpa only [hAP] using hs.1, ?_⟩
    intro t ht
    have := hs.2 t ht
    omega
  let mid (r : ℕ) (hr : r ≤ n + 2) : Finset ℤ :=
    (univ : Finset (Fin r)).image (fun i : Fin r => a ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩)
  have midcard (r : ℕ) (hr : r ≤ n + 2) : (mid r hr).card = r := by
    dsimp only [mid]
    rw [card_image_of_injective]
    · simp
    · intro i j he
      have he' := congrArg Fin.val (ha.injective he)
      exact Fin.ext (by dsimp only at he'; omega)
  have midbounds (r : ℕ) (hr : r ≤ n + 2) {t : ℤ} (ht : t ∈ mid r hr) :
      t ∈ A ∧ y ≤ t ∧ t ≤ b ∧ (r < n + 2 → t < b) := by
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    have hi := i.isLt
    exact ⟨hmA _, ha.monotone (show 1 ≤ (i : ℕ) + 1 by omega),
      ha.monotone (show (i : ℕ) + 1 ≤ n + 2 by omega),
      fun h => ha (show (i : ℕ) + 1 < n + 2 by omega)⟩
  let L := omissionBlock x y c (mid (n + 2) le_rfl)
  have hrH : n + 1 ≤ n + 2 := by omega
  let H := omissionBlock x y (c + 2 * m) (mid (n + 1) hrH)
  have hlcard : L.card = (n + 2) + 3 := by
    dsimp only [L]
    rw [card_omissionBlock hx hxy (fun _ ht => (midbounds (n + 2) le_rfl ht).2.1),
      midcard (n + 2) le_rfl]
  have hhcard : H.card = (n + 1) + 3 := by
    dsimp only [H]
    rw [card_omissionBlock hx hxy (fun _ ht => (midbounds (n + 1) hrH ht).2.1),
      midcard (n + 1) hrH]
  have hLbounds {t : ℤ} (ht : t ∈ L) : c ≤ t ∧ t < c + 2 * m :=
    omissionBlock_bounds hx hxy (hyb.trans hbm) (fun _ hv => by
      obtain ⟨_, hyv, hvb, _⟩ := midbounds (n + 2) le_rfl hv
      exact ⟨hyv, hvb.trans_lt hbm⟩) ht
  have hHbounds {t : ℤ} (ht : t ∈ H) : c + 2 * m ≤ t ∧ t < c + 2 * m + 2 * b :=
    omissionBlock_bounds hx hxy hyb (fun _ hv => by
      obtain ⟨_, hyv, _, hvb⟩ := midbounds (n + 1) hrH hv
      exact ⟨hyv, hvb (by omega)⟩) ht
  have hLo : L ⊆ restrictedSignedSumset (n + 4) A := by
    have hs := omissionBlock_subset (P := ∅) hAcard (hmA j₀) (hmA j₁) hxy (empty_subset _)
      (fun v hv => by
        obtain ⟨hvA, hyv, _, _⟩ := midbounds (n + 2) le_rfl hv
        exact ⟨hvA, hyv, notMem_empty v⟩)
    simpa only [sum_empty, mul_zero, zero_sub] using hs
  have hHi : H ⊆ restrictedSignedSumset (n + 4) A := by
    have hmAxy : m ∈ (A.erase x).erase y := mem_erase.mpr ⟨(hyb.trans hbm).ne',
      mem_erase.mpr ⟨(hxy.trans (hyb.trans hbm)).ne', hmA j₃⟩⟩
    have hs := omissionBlock_subset hAcard (hmA j₀) (hmA j₁) hxy
      (singleton_subset_iff.mpr hmAxy) (fun v hv => by
        obtain ⟨hvA, hyv, hvb, _⟩ := midbounds (n + 1) hrH hv
        exact ⟨hvA, hyv, notMem_singleton.mpr (hvb.trans_lt hbm).ne⟩)
    convert hs using 2
    rw [sum_singleton]
    ring
  -- Both blocks lie strictly below the translate, even when `w = b + m`.
  have hLH : Disjoint L H := disjoint_left.mpr fun _ hl hh =>
    (not_lt_of_ge (hHbounds hh).1) (hLbounds hl).2
  have hLHT : Disjoint (L ∪ H) T := disjoint_left.mpr fun t ht hT => by
    have hmin := htranslate.2 t hT
    rcases mem_union.mp ht with hl | hh
    · have := (hLbounds hl).2
      omega
    · have := (hHbounds hh).2
      omega
  have hcard := card_le_card (union_subset (union_subset hLo hHi) htranslate.1)
  rw [card_union_of_disjoint hLHT, card_union_of_disjoint hLH, hlcard, hhcard] at hcard
  dsimp only [T] at hcard
  rw [card_image_of_injective _ (fun _ _ he => add_left_cancel he)] at hcard
  change (restrictedSignedSumset (n + 3) P).card + _ ≤ (restrictedSignedSumset (n + 4) A).card
  omega

private theorem fibonacciCount (n : ℕ) (a : Fin (n + 4) → ℤ) (ha : StrictMono a)
    (hpos : ∀ i, 0 < a i) (hgrowth : ∀ i : Fin (n + 1),
      a ⟨i + 1, by omega⟩ + a ⟨i + 2, by omega⟩ ≤ a ⟨i + 3, by omega⟩) :
    (n + 4)^2 + 1 ≤ (restrictedSignedSumset (n + 3) (orderedFinset a)).card := by
  induction n with
  | zero => exact fibonacciBase a ha (hpos 0) (hgrowth 0)
  | succ n ih =>
    have hold := ih (a ∘ Fin.castSucc) (ha.comp Fin.strictMono_castSucc)
      (fun i => hpos i.castSucc) (fun i => hgrowth i.castSucc)
    have hlast := hgrowth (Fin.last (n + 1))
    have hnew := fibonacciStep a ha hpos hlast
    have hsq : (n + 1 + 4)^2 + 1 = (n + 4)^2 + 1 + (2 * (n + 4) + 1) := by ring
    rw [hsq]
    exact (Nat.add_le_add_right hold _).trans hnew

/-- **Restricted signed sumsets of sets with Fibonacci-type growth.** Let $h \ge 3$ and let
$a_1 < a_2 < \dots < a_{h+1}$ be positive integers such that $a_i \ge a_{i-1} + a_{i-2}$ for
every $i$ with $4 \le i \le h + 1$. Write $h^{\wedge}_{\pm} A$ for the restricted signed
$h$-fold sumset of $A = \{a_1, \dots, a_{h+1}\}$. Then $|h^{\wedge}_{\pm} A| \ge (h+1)^2 + 1$.

Source: Mohan, Raj Kumar Mistri, Ram Krishna Pandey, *Some Direct and Inverse Problems for the
Restricted Signed Sumset in the Set of Integers*, INTEGERS 24 (2024), Article A81, Theorem 7. -/
public theorem card_restrictedSignedSumset_ge_of_fibonacci_growth
    (h : ℕ) (hh : 3 ≤ h) (a : Fin (h + 1) → ℤ) (ha : StrictMono a)
    (hpos : ∀ i, 0 < a i)
    (hgrowth : ∀ i : Fin (h - 2),
      a ⟨i + 3, by omega⟩ ≥ a ⟨i + 2, by omega⟩ + a ⟨i + 1, by omega⟩) :
    ((restrictedSignedSumset h (orderedFinset a)).card : ℤ) ≥
      ((h + 1 : ℕ) : ℤ) ^ 2 + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, h = n + 3 := ⟨h - 3, by omega⟩
  have hcard := fibonacciCount n a ha hpos (fun i => by
    have he : n + 3 - 2 = n + 1 := by omega
    simpa only [ge_iff_le, Fin.val_cast, add_comm] using hgrowth (Fin.cast he.symm i))
  exact_mod_cast hcard

end MetaMathlibExt
