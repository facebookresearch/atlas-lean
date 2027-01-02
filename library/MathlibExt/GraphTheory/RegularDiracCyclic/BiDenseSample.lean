/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.SamplingMoments
public import MathlibExt.GraphTheory.RegularDiracCyclic.RectangleTransfer
import MathlibExt.GraphTheory.RegularDiracCyclic.InducedRectangle
import MathlibExt.GraphTheory.RegularDiracCyclic.Stability
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

/-!
# Hamiltonicity of a good bi-dense sample

Vertex, neighbourhood, and cell tolerances ensure the sampled graph satisfies the large-cut
Hamiltonicity criterion.
-/

open Finset
namespace SimpleGraph

private theorem large_cut {n k e₀ e t a : ℕ} {E : ℝ} (hn : 0 < n) (hl : n * n ≤ k * e₀)
    (hu : (e₀ : ℝ) ≤ 4 * e + 5 * E + 2 * n * (a : ℝ)) (hE : 100 * (k : ℝ) * E ≤ 4 * n ^ 2)
    (ha : 100 * k * a ≤ n) (hk : 100 * k ≤ n) (ht : t ≤ n) : t < e := by
  by_contra! hsmall
  have h₁ := Nat.mul_le_mul hk (hsmall.trans ht)
  have h₂ := Nat.mul_le_mul_right n ha
  have h₃ := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 100 * (k : ℝ))
  have hi : (n : ℝ) * n ≤ k * e₀ := by exact_mod_cast hl
  have he : 100 * (k : ℝ) * e ≤ (n : ℝ) * n := by exact_mod_cast h₁
  have hp : 100 * (k : ℝ) * a * n ≤ (n : ℝ) * n := by exact_mod_cast h₂
  nlinarith only [h₃, hi, he, hp, hE, sq_pos_of_pos (show 0 < (n : ℝ) by exact_mod_cast hn)]

/-- In a regular graph with dense half-set rectangles, a sample that obeys the size,
vertex-degree, and partition-cell tolerances induces a Hamiltonian graph with at least three
vertices. -/
public theorem isHamiltonian_of_biDense_sample {n k h : ℕ} (G : SimpleGraph (Fin (2 * n)))
    [DecidableRel G.Adj] (hreg : ∀ v, G.degree v = n + 1) (hk : 0 < k) (hh : 0 < h)
    (hdense : ∀ A B : Finset (Fin (2 * n)), A.card = n → B.card = n →
      n * n ≤ k * (G.interedges A B).card) (P : Finpartition (univ : Finset (Fin (2 * n))))
    {w : Finset (Fin (2 * n)) → Finset (Fin (2 * n)) → ℝ} (hw : ∀ C D, 0 ≤ w C D)
    {E : ℝ} (hmodel : ∀ A B, |((G.interedges A B).card : ℝ) - P.blockRect w A B| ≤ E)
    (hE : 100 * (k : ℝ) * E ≤ 4 * n ^ 2) (hscale : 100 * k * (P.parts.card + 20) * h ≤ n)
    (S : Finset (Fin (2 * n))) (hS : HalfSizeFits h univ S)
    (hV : ∀ v, HalfSizeFits h (G.neighborFinset v) S)
    (hP : ∀ C ∈ P.parts, HalfSizeFits h C S) :
    3 ≤ S.card ∧ (G.induce (S : Set (Fin (2 * n)))).IsHamiltonian := by
  let d := n / 2 - h
  let t := n / 2 - 5 * h
  have hscale₁ : 100 * h ≤ n := by
    have hmul : 100 ≤ 100 * k * (P.parts.card + 20) := by nlinarith
    exact (Nat.mul_le_mul_right h hmul).trans hscale
  have hscale₂ : 100 * k ≤ n := by
    calc
      _ ≤ 100 * k * (P.parts.card + 20) := Nat.le_mul_of_pos_right _ (by omega)
      _ ≤ _ := (Nat.le_mul_of_pos_right _ hh).trans hscale
  have hm : 2 * n ≤ 2 * S.card + h ∧ 2 * S.card ≤ 2 * n + h := by
    simpa [HalfSizeFits] using hS
  have h₃ : 3 ≤ S.card := by omega
  have hnon : Nonempty ↥(S : Set (Fin (2 * n))) := by
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < S.card by omega)
    exact ⟨⟨v, hv⟩⟩
  let H := G.induce (S : Set (Fin (2 * n)))
  have hcard (I : Fintype ↥(S : Set (Fin (2 * n)))) : @Fintype.card _ I = S.card :=
    @Fintype.card_coe _ S I
  have hdeg (v : (S : Set (Fin (2 * n)))) : d ≤ H.degree v := by
    have hc : H.degree v = (G.neighborFinset v.val ∩ S).card := by
      rw [← H.ncard_neighborSet]
      simpa only [card_map, toFinset_coe, card_neighborFinset_eq_degree, ← ncard_neighborSet]
        using congrArg Finset.card (map_neighborFinset_induce (G := G) (s := (S : Set _)) v)
    have hv := (hV v.val).1
    rw [card_neighborFinset_eq_degree, hreg, inter_comm] at hv
    dsimp [d]
    omega
  refine ⟨h₃, H.isHamiltonian_of_large_cuts (d := d) (t := t) (by dsimp [d]; omega) hdeg
    (by rw [hcard]; dsimp [d]; omega)
    (by rw [hcard]; dsimp [d, t]; omega) (by dsimp [d, t]; omega) ?_⟩
  intro U W hU hW
  let e := Function.Embedding.subtype (fun v : Fin (2 * n) ↦ v ∈ (S : Set (Fin (2 * n))))
  have sub (A : Finset ↥(S : Set (Fin (2 * n)))) : A.map e ⊆ S := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_map.mp hx
    exact y.property
  have ht : 2 * t ≤ n := by dsimp [t]; omega
  obtain ⟨X, Y, hX, hY, hb⟩ := G.exists_half_rectangle_of_sample P hw hmodel
    (show n ≤ Fintype.card (Fin (2 * n)) by simp; omega) ht (fun C hC ↦ (hP C hC).2)
    (sub U) (sub W) (by simpa only [card_map] using hU) (by simpa only [card_map] using hW)
  have hpad : 100 * k * (n - 2 * t + P.parts.card * h) ≤ n := by
    have hnt : n - 2 * t ≤ 11 * h := by dsimp [t]; omega
    have he : n - 2 * t + P.parts.card * h ≤ (P.parts.card + 20) * h := by nlinarith only [hnt, hh]
    exact (Nat.mul_le_mul_left _ he).trans (by rwa [← mul_assoc])
  rw [G.card_interedges_induce_map S U W]
  exact large_cut (by omega) (hdense X Y hX hY) hb hE hpad hscale₂ (by omega)

end SimpleGraph
