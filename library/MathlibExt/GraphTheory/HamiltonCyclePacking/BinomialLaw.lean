/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.HamiltonCyclePacking.ColourSplit
public import MathlibExt.GraphTheory.HamiltonCyclePacking.MinVertexSplit

import MathlibExt.GraphTheory.HamiltonCyclePacking.Balance
import MathlibExt.GraphTheory.HamiltonCyclePacking.Deviation
import Mathlib.Tactic

/-!
# The joint law of two degrees of a random graph
-/

@[expose] public section

namespace MathlibExt.GraphTheory.HamiltonCyclePacking

open Finset MathlibExt.Combinatorics.HamiltonicityGameCriticalBiasOWR1782Problem013Wanted

/-- The weight `m.choose i * p ^ i * (1 - p) ^ (m - i)`, with subtraction in the natural numbers. -/
noncomputable def binW (m : ℕ) (p : ℝ) (i : ℕ) : ℝ := m.choose i * p ^ i * (1 - p) ^ (m - i)

/-- Binomial weights are nonnegative for `0 ≤ p ≤ 1`. -/
theorem binW_nonneg {m : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (i : ℕ) : 0 ≤ binW m p i := by
  have : 0 ≤ 1 - p := by linarith
  unfold binW; positivity

/-- The product-weight expectation of a function of subset size is its sum against the binomial
weights for `#E` trials. -/
theorem ex_card_eq {α : Type*} (E : Finset α) (p : ℝ) (g : ℕ → ℝ) :
    ex E p (fun S => g #S) = ∑ i ∈ range (#E + 1), binW #E p i * g i := by
  unfold ex
  rw [sum_powerset_apply_card (fun i => p ^ i * (1 - p) ^ (#E - i) * g i)]
  refine sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul]
  unfold binW
  ring

/-- The sum of binomial weights through `t`, inclusive. For `p ∈ [0, 1]` this is the probability
of at most `t` successes in `m` independent trials of success probability `p`. -/
noncomputable def binC (m : ℕ) (p : ℝ) (t : ℕ) : ℝ :=
  ∑ i ∈ range (m + 1), if i ≤ t then binW m p i else 0

/-- For a set `S` of pairs on the complete board, the degree of `u` in `S` is the number of pairs
of `S` in the star at `u`. -/
private theorem card_nbrs_eq {n : ℕ} {S : Finset (Sym2 (Fin n))} (hS : S ⊆ completeBoard n)
    (u : Fin n) : #{x | s(u, x) ∈ S} = #(S ∩ starPairs u) := by
  rw [inter_comm, ← filter_mem_eq_inter, starPairs, filter_image,
    card_image_of_injective _ fun a b h => Sym2.congr_right.mp h]
  congr 1
  ext x
  have h : s(u, x) ∈ S → x ≠ u := fun h => (mem_completeBoard.mp (hS h)).symm
  simpa using h

open Classical in
/-- The joint degree weights at distinct vertices of the complete board on `n + 1` vertices are a
mixture of two independent binomial weights with a common zero or one shift. -/
theorem pr_two_degrees {n : ℕ} {u v : Fin (n + 1)} (huv : u ≠ v) (p : ℝ) (Q : ℕ → ℕ → Prop) :
    pr (completeBoard (n + 1)) p (fun S => Q #{x | s(u, x) ∈ S} #{x | s(v, x) ∈ S}) =
      p * (∑ i ∈ range (n - 1 + 1), binW (n - 1) p i * ∑ j ∈ range (n - 1 + 1),
        binW (n - 1) p j * if Q (i + 1) (j + 1) then 1 else 0) +
      (1 - p) * (∑ i ∈ range (n - 1 + 1), binW (n - 1) p i * ∑ j ∈ range (n - 1 + 1),
        binW (n - 1) p j * if Q i j then 1 else 0) := by
  -- the pairs at `u` and at `v` other than `s(u, v)`, and the pairs at neither vertex
  set A := (starPairs u).erase s(u, v)
  set B := (starPairs v).erase s(u, v)
  set R := completeBoard (n + 1) \ (starPairs u ∪ starPairs v)
  have hu : s(u, v) ∈ starPairs u := mem_starPairs.mpr ⟨Sym2.mem_mk_left u v, by simpa using huv⟩
  have hv : s(u, v) ∈ starPairs v := mem_starPairs.mpr ⟨Sym2.mem_mk_right u v, by simpa using huv⟩
  have hcA : #A = n - 1 := by rw [card_erase_of_mem hu, card_starPairs, Nat.add_sub_cancel]
  have hcB : #B = n - 1 := by rw [card_erase_of_mem hv, card_starPairs, Nat.add_sub_cancel]
  have hsub : ∀ w, starPairs w ⊆ completeBoard (n + 1) := fun w e he => by
    induction e with | _ x y
    exact mem_completeBoard.mpr (by simpa using (mem_starPairs.mp he).2)
  have hstar : ∀ e ∈ starPairs u, e ∈ starPairs v → e = s(u, v) := fun e h1 h2 =>
    (Sym2.mem_and_mem_iff huv).mp ⟨(mem_starPairs.mp h1).1, (mem_starPairs.mp h2).1⟩
  have hdA : Disjoint (B ∪ R) (starPairs u) := by rw [disjoint_left]; grind
  have hdB : Disjoint (A ∪ R) (starPairs v) := by rw [disjoint_left]; grind
  have hboard : completeBoard (n + 1) = insert s(u, v) (A ∪ (B ∪ R)) := by
    have := hsub u
    have := hsub v
    grind
  have hnot : s(u, v) ∉ A ∪ (B ∪ R) := by grind
  -- the degrees after the decomposition
  have hdeg : ∀ S₁ ⊆ A, ∀ S₂ ⊆ B, ∀ S₃ ⊆ R, ∀ T,
      (T = insert s(u, v) (S₁ ∪ (S₂ ∪ S₃)) →
        #{x | s(u, x) ∈ T} = #S₁ + 1 ∧ #{x | s(v, x) ∈ T} = #S₂ + 1) ∧
      (T = S₁ ∪ (S₂ ∪ S₃) → #{x | s(u, x) ∈ T} = #S₁ ∧ #{x | s(v, x) ∈ T} = #S₂) := by
    intro S₁ h1 S₂ h2 S₃ h3 T
    have hs : insert s(u, v) (S₁ ∪ (S₂ ∪ S₃)) ⊆ completeBoard (n + 1) :=
      hboard ▸ insert_subset_insert _ (union_subset_union h1 (union_subset_union h2 h3))
    have hi1 : (S₁ ∪ (S₂ ∪ S₃)) ∩ starPairs u = S₁ := by
      rw [union_inter_distrib_right, inter_eq_left.mpr (h1.trans (erase_subset _ _)),
        disjoint_iff_inter_eq_empty.mp (hdA.mono_left (union_subset_union h2 h3)), union_empty]
    have hi2 : (S₁ ∪ (S₂ ∪ S₃)) ∩ starPairs v = S₂ := by
      rw [union_left_comm, union_inter_distrib_right,
        inter_eq_left.mpr (h2.trans (erase_subset _ _)),
        disjoint_iff_inter_eq_empty.mp (hdB.mono_left (union_subset_union h1 h3)), union_empty]
    constructor
    · rintro rfl
      rw [card_nbrs_eq hs, card_nbrs_eq hs, insert_inter_of_mem hu, insert_inter_of_mem hv, hi1,
        hi2]
      exact ⟨card_insert_of_notMem fun h => notMem_erase _ _ (h1 h),
        card_insert_of_notMem fun h => notMem_erase _ _ (h2 h)⟩
    · rintro rfl
      have hs' := (subset_insert _ _).trans hs
      rw [card_nbrs_eq hs', card_nbrs_eq hs', hi1, hi2]
      exact ⟨rfl, rfl⟩
  have hpart : ∀ (Q' : ℕ → ℕ → Prop) (P : Finset (Sym2 (Fin (n + 1))) → Prop),
      (∀ S₁ ⊆ A, ∀ S₂ ⊆ B, ∀ S₃ ⊆ R, (P (S₁ ∪ (S₂ ∪ S₃)) ↔ Q' #S₁ #S₂)) →
      pr (A ∪ (B ∪ R)) p P =
        ∑ i ∈ range (n - 1 + 1), binW (n - 1) p i * ∑ j ∈ range (n - 1 + 1),
          binW (n - 1) p j * if Q' i j then 1 else 0 := by
    intro Q' P hP
    rw [pr_disjoint_union p (hdA.symm.mono_left (erase_subset _ _))]
    have h1 : ∀ S₁ ⊆ A, pr (B ∪ R) p (fun S₂ => P (S₁ ∪ S₂)) =
        ∑ j ∈ range (n - 1 + 1), binW (n - 1) p j * if Q' #S₁ j then 1 else 0 := by
      intro S₁ hS₁
      rw [pr_disjoint_union p (hdB.symm.mono (erase_subset _ _) subset_union_right), ← hcB,
        ← ex_card_eq B p fun j => if Q' #S₁ j then 1 else 0]
      refine ex_congr fun S₂ hS₂ => ?_
      rw [pr_congr (hP S₁ hS₁ S₂ hS₂), pr_eq_ex]
      exact ex_const _
    rw [ex_congr h1]
    have h3 := ex_card_eq A p fun i =>
      ∑ j ∈ range (n - 1 + 1), binW (n - 1) p j * if Q' i j then 1 else 0
    rwa [hcA] at h3
  rw [hboard, pr_insert hnot, hpart fun i j => Q (i + 1) (j + 1), hpart Q]
  · intro S₁ h1 S₂ h2 S₃ h3
    obtain ⟨h4, h5⟩ := (hdeg S₁ h1 S₂ h2 S₃ h3 _).2 rfl
    rw [h4, h5]
  · intro S₁ h1 S₂ h2 S₃ h3
    obtain ⟨h4, h5⟩ := (hdeg S₁ h1 S₂ h2 S₃ h3 _).1 rfl
    rw [h4, h5]

end MathlibExt.GraphTheory.HamiltonCyclePacking
