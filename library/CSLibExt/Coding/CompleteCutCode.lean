/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod

/-!
# Weights and minimum distance of the complete directed cut code

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §23.2, proof of Theorem 23.2.2, pp. 437–438, and §23.7, Exercises
23.6 and 23.8(1), p. 447. The reduction uses doubled edge coordinates of the complete graph;
the exercises ask about endpoint reversal and the distance of that code. Here its binary cut
words and finite code parameters are proved, not the hardness reduction.
-/

@[expose] public section

namespace Cslib.CodingTheory.CompleteCut

open LinearCode Finset Module

/-- **Linear encoder for the complete directed cut code.**
For a natural number $k$, label the $k$ vertices by elements of the two-element field. The
coordinate set consists of ordered pairs $(i,j)$ with $i\ne j$. The encoder sends a labelling
$x$ to the word with symbol $x_i+x_j$ at $(i,j)$; its linear image is the cut code.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §23.2, proof of Theorem 23.2.2, pp. 437–438 (code construction).
-/
def cutEncoder (k : ℕ) : (Fin k → ZMod 2) →ₗ[ZMod 2]
    ({p : Fin k × Fin k // p.1 ≠ p.2} → ZMod 2) :=
  LinearMap.pi fun e ↦ LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin k ↦ ZMod 2) e.val.1 +
    LinearMap.proj e.val.2

private abbrev Edge (k : ℕ) := {p : Fin k × Fin k // p.1 ≠ p.2}

private lemma bit_add_iff (a b : ZMod 2) : a + b ≠ 0 ↔ a ≠ b :=
  (show ∀ u v : ZMod 2, u + v ≠ 0 ↔ u ≠ v by decide) a b

private lemma length_code (k : ℕ) : Fintype.card (Edge k) = k * (k - 1) := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype (fun i j : Fin k ↦ i ≠ j)),
    Fintype.card_sigma]
  simp [Fintype.card_subtype, filter_ne]

/-- **Weight and symmetries of an encoded cut.**
For binary labels $x$ on $k$ vertices, encode the ordered pair $(i,j)$ of distinct vertices as
$x_i+x_j$ in the two-element field. If $s$ vertices carry the label one, exactly
$2s\max\{k-s,0\}$ coordinates are nonzero. Complementing all labels leaves the word fixed, and
exchanging the endpoints leaves the symbol fixed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §23.2, proof of Theorem 23.2.2, pp. 437–438, and §23.7, Exercises
23.6 and 23.8(1), p. 447. The book defines the ordered-edge generator and asks for
endpoint-reversal symmetry. Here counting the two orientations gives weight 2s(k−s) for s
one-labeled vertices, and complementing all labels is shown to fix the codeword. -/
theorem cutEncoder_weight {k : ℕ} (x : Fin k → ZMod 2) :
    let s := #{i | x i = 1}
    hammingNorm (cutEncoder k x) = 2 * s * (k - s) ∧ cutEncoder k (x + 1) = cutEncoder k x ∧
      ∀ (i j : Fin k) (h : i ≠ j),
        cutEncoder k x ⟨(i, j), h⟩ = cutEncoder k x ⟨(j, i), h.symm⟩ := by
  intro s
  refine ⟨?_, ?_, fun i j _ ↦ add_comm (x i) (x j)⟩
  · let S := univ.filter (fun i ↦ x i = 1)
    have hset : univ.filter (fun p : Fin k × Fin k ↦ x p.1 ≠ x p.2) =
        (S ×ˢ Sᶜ) ∪ (Sᶜ ×ˢ S) := by
      ext p
      simp only [S, mem_filter, mem_univ, true_and, mem_union, mem_product, mem_compl]
      exact (show ∀ a b : ZMod 2, a ≠ b ↔ (a = 1 ∧ b ≠ 1) ∨ (a ≠ 1 ∧ b = 1) by decide) _ _
    have hdis : Disjoint (S ×ˢ Sᶜ) (Sᶜ ×ˢ S) := disjoint_left.mpr fun p h₁ h₂ ↦
      (mem_compl.mp (mem_product.mp h₂).1) (mem_product.mp h₁).1
    have forget := Equiv.subtypeSubtypeEquivSubtype (p := fun z : Fin k × Fin k ↦ z.1 ≠ z.2)
      (q := fun z ↦ x z.1 ≠ x z.2) (fun h h' ↦ h (congrArg x h'))
    change #{e : Edge k | x e.val.1 + x e.val.2 ≠ 0} = _
    simp_rw [bit_add_iff]
    rw [← Fintype.card_subtype, Fintype.card_congr forget, Fintype.card_subtype, hset,
      card_union_of_disjoint hdis, card_product, card_product, card_compl, Fintype.card_fin]
    change s * (k - s) + (k - s) * s = _
    ring
  · funext e
    change (x e.val.1 + 1) + (x e.val.2 + 1) = _
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]; rfl

private lemma dim_code {k : ℕ} (i₀ : Fin k) : finrank (ZMod 2) (cutEncoder k).range = k - 1 := by
  let const : ZMod 2 →ₗ[ZMod 2] (Fin k → ZMod 2) := LinearMap.pi fun _ ↦ LinearMap.id
  have hker : (cutEncoder k).ker = const.range := by
    ext x
    constructor
    · intro hx
      refine ⟨x i₀, funext fun i ↦ ?_⟩
      by_cases h : i₀ = i
      · simpa [const] using congrArg x h
      · have he := congrFun (LinearMap.mem_ker.mp hx) ⟨(i₀, i), h⟩
        exact of_not_not fun hne ↦ (bit_add_iff _ _).mpr hne he
    · rintro ⟨a, rfl⟩
      exact LinearMap.mem_ker.mpr (funext fun _ ↦ CharTwo.add_self_eq_zero a)
  have hd := LinearMap.finrank_range_add_finrank_ker (cutEncoder k)
  rw [hker, LinearMap.finrank_range_of_inj (f := const) (fun _ _ h ↦ congrFun h i₀),
    finrank_self, finrank_fin_fun] at hd
  omega

/-- **Parameters of the complete directed cut code.**
For $k\ge2$ vertices, encode binary labels by their sums over the two-element field on all
ordered pairs of different vertices. Put $h=\max\{k-1,0\}$. The resulting linear code has $kh$
coordinates, dimension $h$, and minimum Hamming distance $2h$, counting both orientations
separately.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §23.2, proof of Theorem 23.2.2, pp. 437–438, and §23.7, Exercises
23.6 and 23.8(1), p. 447. The proof supplies the generator of length k(k−1), and Exercise
23.8(1) asks for distance 2(k−1). Here the distance and the image dimension k−1 are proved for
k≥2, counting both edge orientations. -/
theorem cutCode_parameters (k : ℕ) (hk : 2 ≤ k) :
    Fintype.card {p : Fin k × Fin k // p.1 ≠ p.2} = k * (k - 1) ∧
      finrank (ZMod 2) (cutEncoder k).range = k - 1 ∧
      minDist (cutEncoder k).range = ((2 * (k - 1) : ℕ) : ℕ∞) := by
  let i₀ : Fin k := ⟨0, by omega⟩
  refine ⟨length_code k, dim_code i₀, ?_⟩
  rw [minDist_eq_minWeight]
  apply le_antisymm
  · let x (i : Fin k) : ZMod 2 := if i = i₀ then 1 else 0
    have hcard : #{i | x i = 1} = 1 := by
      simp [x, ← Fintype.card_subtype]
    have hwt := (cutEncoder_weight x).1
    rw [hcard] at hwt
    simp only [mul_one] at hwt
    have hne : cutEncoder k x ≠ 0 := hammingNorm_pos_iff.mp (by rw [hwt]; omega)
    exact (minWeight_le (C := (cutEncoder k).range) ⟨x, rfl⟩ hne).trans_eq
      (congrArg (fun d : ℕ ↦ (d : ℕ∞)) hwt)
  · rw [le_minWeight_iff]
    rintro _ ⟨x, rfl⟩ hn
    let s := #{i | x i = 1}
    have hwt : hammingNorm (cutEncoder k x) = 2 * s * (k - s) := (cutEncoder_weight x).1
    have hpos := hammingNorm_pos_iff.mpr hn
    change 0 < hammingNorm (cutEncoder k x) at hpos
    rw [hwt] at hpos ⊢
    obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by rintro h; simp [h] at hpos)
    obtain ⟨b, hb⟩ := Nat.exists_eq_succ_of_ne_zero
      (show k - s ≠ 0 by rintro h; simp [h] at hpos)
    exact_mod_cast (show 2 * (k - 1) ≤ 2 * s * (k - s) by
      rw [hb, ha, show k - 1 = a + b + 1 by omega]
      nlinarith [Nat.zero_le (a * b)])

end Cslib.CodingTheory.CompleteCut
