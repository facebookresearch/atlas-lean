/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.RoundProbabilities
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.TrackerEffects
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Sparsifying a matching

Deleting each edge of a matching `M₀` independently with probability `g` leaves, for every set
`S`, about $|S \setminus V(M_0)| + g\,|S \cap V(M_0)|$ uncovered vertices. This file proves a
deterministic version for a family `F` of large sets (`sparsify`), with deviation $\kappa |S|$,
using the Kim–Vu inequality for linear polynomials and a union bound. It is the last step of the
proof of Corollary 4.3 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of
the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618, where it is described as
deleting each edge of the matching with probability $\gamma$.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Finset
open MathlibExt.Probability.Combinatorics.RandomSubset

namespace MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching

variable {V : Type} [DecidableEq V]

-- **Deleted edges of an outcome.** The edges `e ∈ M₀` whose coin is `true`.
def deletedOf (M₀ : Finset (Finset V)) (ω : {e // e ∈ M₀} → Bool) : Finset (Finset V) :=
  M₀.filter fun e => ∃ h : e ∈ M₀, ω ⟨e, h⟩ = true

theorem deletedOf_subset (M₀ : Finset (Finset V)) (ω : {e // e ∈ M₀} → Bool) :
    deletedOf M₀ ω ⊆ M₀ :=
  filter_subset _ _

theorem sum_deletedOf (M₀ : Finset (Finset V)) (ω : {e // e ∈ M₀} → Bool) (w : Finset V → ℝ) :
    ∑ e ∈ deletedOf M₀ ω, w e = ∑ e ∈ M₀.attach, w e.1 * bitR ω e := by
  rw [deletedOf, sum_filter, ← sum_attach M₀]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : ω e = true
  · have hex : ∃ h' : e.1 ∈ M₀, ω ⟨e.1, h'⟩ = true := ⟨e.2, h⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hex)]
    simp [bitR, h]
  · have hex : ¬ ∃ h' : e.1 ∈ M₀, ω ⟨e.1, h'⟩ = true := fun ⟨_, h'⟩ => h h'
    rw [ite_eq_right_of_eq_false _ _ (eq_false hex)]
    simp [bitR, h]

variable {C : ℝ}

-- **Sparsifying a matching.** Let `C` be a Kim–Vu constant, `M₀` a matching whose edges have at
-- most `r ≥ 1` vertices, $0 \le g \le 1$, $\kappa > 0$, `λ > 1`, and `F` a family of vertex sets
-- with $256 \sqrt{r/\kappa}\,\lambda^2 \le \sqrt{\kappa |S|}$ and $256 r \lambda^2 \le \kappa |S|$
-- for every `S ∈ F`. If $|F| \cdot C \exp(-\lambda + \log |M_0|) < 1$, then some `M ⊆ M₀` satisfies
-- $\bigl| |S \setminus V(M)| - |S \setminus V(M_0)| - g |S \cap V(M_0)| \bigr| \le \kappa |S|$ for
-- every `S ∈ F`.
theorem sparsify (hC : KimVuBound C) {M₀ : Finset (Finset V)}
    (hpd : (M₀ : Set (Finset V)).PairwiseDisjoint id) {r : ℕ} (hr1 : 1 ≤ r)
    (hM₀r : ∀ e ∈ M₀, e.card ≤ r)
    {g κ lam : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hκ : 0 < κ) (hlam : 1 < lam)
    (F : Finset (Finset V))
    (hl₁ : ∀ S ∈ F, 256 * Real.sqrt (1 / κ * r) * lam ^ 2 ≤ Real.sqrt (κ * S.card))
    (hl₂ : ∀ S ∈ F, 256 * r * lam ^ 2 ≤ κ * S.card)
    (hcount : F.card * (C * Real.exp (-lam + Real.log M₀.card)) < 1) :
    ∃ M ⊆ M₀, ∀ S ∈ F, |((S \ M.biUnion id).card : ℝ) - (S \ M₀.biUnion id).card -
      g * (S ∩ M₀.biUnion id).card| ≤ κ * S.card := by
  classical
  set p : {e // e ∈ M₀} → I := fun _ => ⟨g, hg0, hg1⟩ with hp
  set μ := randomSubsetLaw p
  let J : Finset V → Finset {e // e ∈ M₀} := fun S =>
    M₀.attach.filter fun e => (S ∩ e.1).Nonempty
  let w : Finset V → {e // e ∈ M₀} → ℝ := fun S e => ((S ∩ e.1).card : ℝ)
  have hmean : ∀ S, ieffect p (J S) (fun e => {e}) (w S) ∅ =
      g * ((S ∩ M₀.biUnion id).card : ℝ) := by
    intro S
    unfold ieffect
    rw [filter_true_of_mem fun j _ => empty_subset _, card_inter_biUnion_eq_sum S hpd,
      Nat.cast_sum, mul_sum, sum_filter_of_ne, ← sum_attach M₀]
    · refine sum_congr rfl fun e _ => ?_
      rw [sdiff_empty, prod_singleton]
      simp only [w, hp]
      ring
    · intro e _ hne
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      simp [w, h] at hne
  have hlink : ∀ S (ω : {e // e ∈ M₀} → Bool),
      ipoly (J S) (fun e => {e}) (w S) ω = ∑ e ∈ deletedOf M₀ ω, ((S ∩ e).card : ℝ) := by
    intro S ω
    rw [sum_deletedOf, ipoly, sum_filter_of_ne]
    · exact sum_congr rfl fun e _ => by rw [prod_singleton]
    · intro e _ hne
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      simp [w, h] at hne
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hS : ∀ S ∈ F, μ.real {ω | κ * S.card <
      |ipoly (J S) (fun e => {e}) (w S) ω - ieffect p (J S) (fun e => {e}) (w S) ∅|} ≤
      C * Real.exp (-lam + Real.log M₀.card) := by
    intro S hSF
    have ht : 0 < κ * S.card := lt_of_lt_of_le (by positivity) (hl₂ S hSF)
    have hcardS : ((S ∩ M₀.biUnion id).card : ℝ) ≤ S.card := by
      exact_mod_cast card_le_card inter_subset_left
    have key := kimVu_tail hC p (J S) (fun e => {e}) (w S)
      (fun e he => by
        simp only [w]
        exact_mod_cast card_pos.2 (mem_filter.1 he).2)
      (fun e _ => by rw [card_singleton]; omega) (t := κ * S.card) (a := 1 / κ) (b := r) ht
      (by positivity) hr0
      (by
        rw [hmean]
        have h1 : 1 / κ * (κ * S.card) = (S.card : ℝ) := by field_simp
        rw [h1]
        nlinarith [Nat.cast_nonneg (α := ℝ) (S ∩ M₀.biUnion id).card])
      (fun A hA => ieffect_singleton_le p (J S) (fun e => e) (w S)
        (fun _ _ => Nat.cast_nonneg _)
        (fun x => sum_filter_eq_le _ _ _ (fun _ _ _ _ h => h) hr0.le (fun e _ => by
          simp only [w]
          exact_mod_cast (card_le_card inter_subset_right).trans (hM₀r e.1 e.2)) x) hA)
      hlam (hl₁ S hSF) (hl₂ S hSF)
    rwa [Fintype.card_coe] at key
  obtain ⟨ω, hω⟩ := exists_forall_notMem_of_sum_lt_one μ F
    (fun S => {ω | κ * S.card <
      |ipoly (J S) (fun e => {e}) (w S) ω - ieffect p (J S) (fun e => {e}) (w S) ∅|}) (by
      calc ∑ S ∈ F, μ.real {ω | κ * S.card <
            |ipoly (J S) (fun e => {e}) (w S) ω - ieffect p (J S) (fun e => {e}) (w S) ∅|}
          ≤ ∑ _S ∈ F, C * Real.exp (-lam + Real.log M₀.card) := sum_le_sum hS
        _ = F.card * (C * Real.exp (-lam + Real.log M₀.card)) := by
            rw [sum_const, nsmul_eq_mul]
        _ < 1 := hcount)
  refine ⟨M₀ \ deletedOf M₀ ω, sdiff_subset, fun S hSF => ?_⟩
  have h1 := hω S hSF
  simp only [Set.mem_ofPred_eq, not_lt] at h1
  rw [hlink, hmean] at h1
  rw [card_sdiff_biUnion_of_subset S sdiff_subset hpd,
    Finset.sdiff_sdiff_eq_self (deletedOf_subset M₀ ω), Nat.cast_add, Nat.cast_sum]
  convert h1 using 2
  ring

end MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching
