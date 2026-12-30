/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.RecombinationLoad
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rare recombination does not lower the proportion of the fittest genotype

One generation of a deterministic population model on genotypes with `L` loci over a finite
allele alphabet `A`. Selection multiplies the number of individuals of every genotype `g` by
`c * w g`, for a constant `c > 0` and a positive fitness `w`. Recombination is the
deterministic step of `nonoptimal_count_after_recombination_le`: exactly a proportion `r` of
every genotype class recombines, the recombining individuals are paired, each pair is replaced
by two offspring that inherit every allele from one of their parents, and all other individuals
are unchanged.

If a genotype `g_max` is present, every other genotype has fitness at most `w'`, and
`r < (w g_max - w') / (w g_max + w')`, then the proportion of `g_max` does not decrease over the
generation, and it increases strictly when some individual carries another genotype.

## Main results

* `proportion_optimal_le_next`: after selection and recombination the proportion of `g_max` is
  at least its proportion before, and strictly larger when another genotype is present.

## References

* [K. Crona, *Recombination and peak jumping* (Theorem 1)][crona2018recombination]
  (not read; unverified)
-/

public section

namespace Domains.Biology.PopulationGenetics.RecombinationPeakJumping

open WantedExt.Biology.RecombinationLoadWanted (nonoptimal_count_after_recombination_le)

/-- The elements satisfying `q` split by whether they also satisfy `p`. -/
private theorem card_eq_card_and_add_card_not_and {α : Type*} [Finite α] (p q : α → Prop) :
    Nat.card {i // q i} = Nat.card {i // p i ∧ q i} + Nat.card {i // ¬p i ∧ q i} := by
  classical
  have e : ∀ P : α → Prop, {x : {i // q i} // P x.val} ≃ {i // P i ∧ q i} := fun P =>
    (Equiv.subtypeSubtypeEquivSubtypeInter q P).trans (Equiv.subtypeEquivRight fun _ => and_comm)
  calc Nat.card {i // q i}
      = Nat.card ({x : {i // q i} // p x.val} ⊕ {x : {i // q i} // ¬p x.val}) :=
        Nat.card_congr (Equiv.sumCompl fun x : {i // q i} => p x.val).symm
    _ = Nat.card {i // p i ∧ q i} + Nat.card {i // ¬p i ∧ q i} := by
        rw [Nat.card_sum, Nat.card_congr (e p), Nat.card_congr (e fun i => ¬p i)]

set_option linter.unusedFintypeInType false in
/-- **Rare recombination does not lower the proportion of the fittest genotype.** Let genotypes
be the words $g \in A^L$ of length $L$ over a finite alphabet $A$, let $w$ be a positive fitness,
let $g_{\max}$ be a genotype, and let $w'$ bound the fitness of every genotype other than
$g_{\max}$, for instance the second-highest fitness. Let the recombination rate satisfy
$0 \le r \le 1$ and $r < (w(g_{\max}) - w') / (w(g_{\max}) + w')$. A population of $N$
individuals in which $g_{\max}$ is present undergoes selection and then recombination. Selection
gives $M$ individuals, with $c\,w(g)$ times as many individuals of each genotype $g$ as before,
for a constant $c > 0$. In recombination exactly a proportion $r$ of every genotype class
participates, the participants are grouped into pairs, each participant is replaced by an
offspring that takes the allele at each locus from one of the two members of its pair, and the
other individuals are unchanged. Then the proportion of $g_{\max}$ after recombination is at
least its proportion before selection, and strictly larger when some individual of the initial
population carries another genotype.

The deterministic reading of selection by exact proportional class counts is introduced here.

Source: Derived here from the repository page
[Rare recombination lets the global-peak genotype increase](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-genetics/selection-migration-and-transmission/fitness-landscapes/recombination-and-peak-jumping/rare-recombination-threshold-for-global-peak-increase.md),
which credits [K. Crona, *Recombination and peak jumping* (Theorem 1)][crona2018recombination]
(not read; unverified). -/
theorem proportion_optimal_le_next {A : Type*} [Fintype A] (L N M K : ℕ)
    (w : (Fin L → A) → ℝ) (hw : ∀ g, 0 < w g) (g_max : Fin L → A) (w' : ℝ)
    (hw' : ∀ g, g ≠ g_max → w g ≤ w')
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr : r < (w g_max - w') / (w g_max + w'))
    (pop : Fin N → Fin L → A) (hpresent : ∃ i, pop i = g_max)
    (c : ℝ) (hc : 0 < c) (sel : Fin M → Fin L → A)
    (hsel : ∀ g : Fin L → A, (Nat.card {i : Fin M // sel i = g} : ℝ) =
      c * w g * (Nat.card {i : Fin N // pop i = g} : ℝ))
    (next : Fin M → Fin L → A) (participates : Fin M → Prop)
    (hparticipation : ∀ g : Fin L → A,
      (Nat.card {i : Fin M // participates i ∧ sel i = g} : ℝ) =
        r * (Nat.card {i : Fin M // sel i = g} : ℝ))
    (pairing : (Fin K × Bool) ≃ {i : Fin M // participates i})
    (hinheritance : ∀ (p : Fin K) (b : Bool) (l : Fin L),
      next (pairing (p, b)).val l = sel (pairing (p, false)).val l ∨
        next (pairing (p, b)).val l = sel (pairing (p, true)).val l)
    (hunchanged : ∀ i : Fin M, ¬participates i → next i = sel i) :
    (Nat.card {i : Fin N // pop i = g_max} : ℝ) / N ≤
        (Nat.card {i : Fin M // next i = g_max} : ℝ) / M ∧
      ((∃ i, pop i ≠ g_max) →
        (Nat.card {i : Fin N // pop i = g_max} : ℝ) / N <
          (Nat.card {i : Fin M // next i = g_max} : ℝ) / M) := by
  classical
  -- The threshold on `r` forces `w' < w g_max` and gives the key inequality.
  have hwmax := hw g_max
  have hden : 0 < w g_max + w' := by
    by_contra h
    have h' : w g_max + w' ≤ 0 := not_lt.mp h
    have hq : (w g_max - w') / (w g_max + w') ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (by linarith) h'
    linarith
  have hr' := (lt_div_iff₀ hden).mp hr
  have hlt : w' < w g_max := by nlinarith
  have hkey : (1 + r) * w' < (1 - r) * w g_max := by nlinarith
  have hmax : ∀ g, w g ≤ w g_max := fun g => by
    by_cases h : g = g_max
    · rw [h]
    · linarith [hw' g h]
  -- Counts before selection, after selection and after recombination.
  set n₁ : ℝ := (Nat.card {i : Fin N // pop i = g_max} : ℝ) with hn₁
  set n₂ : ℝ := (Nat.card {i : Fin N // pop i ≠ g_max} : ℝ) with hn₂
  set s₁ : ℝ := (Nat.card {i : Fin M // sel i = g_max} : ℝ) with hs₁
  set s₂ : ℝ := (Nat.card {i : Fin M // sel i ≠ g_max} : ℝ) with hs₂
  set G : ℝ := (Nat.card {i : Fin M // next i = g_max} : ℝ) with hG
  set B : ℝ := (Nat.card {i : Fin M // next i ≠ g_max} : ℝ) with hB
  have hN : (N : ℝ) = n₁ + n₂ := by
    have h : Nat.card (Fin N) =
        Nat.card {i // pop i = g_max} + Nat.card {i // pop i ≠ g_max} := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl fun i => pop i = g_max).symm
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    rw [hn₁, hn₂]
    exact_mod_cast h
  have hM : (M : ℝ) = G + B := by
    have h : Nat.card (Fin M) =
        Nat.card {i // next i = g_max} + Nat.card {i // next i ≠ g_max} := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl fun i => next i = g_max).symm
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    rw [hG, hB]
    exact_mod_cast h
  have hMsel : (M : ℝ) = s₁ + s₂ := by
    have h : Nat.card (Fin M) =
        Nat.card {i // sel i = g_max} + Nat.card {i // sel i ≠ g_max} := by
      rw [← Nat.card_sum]
      exact Nat.card_congr (Equiv.sumCompl fun i => sel i = g_max).symm
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    rw [hs₁, hs₂]
    exact_mod_cast h
  have hn₁0 : 0 ≤ n₁ := Nat.cast_nonneg _
  have hn₂0 : 0 ≤ n₂ := Nat.cast_nonneg _
  have hs₂0 : 0 ≤ s₂ := Nat.cast_nonneg _
  have hn₁pos : 0 < n₁ := by
    obtain ⟨i₀, hi₀⟩ := hpresent
    have : Nonempty {i : Fin N // pop i = g_max} := ⟨⟨i₀, hi₀⟩⟩
    have h : 0 < Nat.card {i : Fin N // pop i = g_max} := Nat.card_pos
    rw [hn₁]
    exact_mod_cast h
  -- Selection: `s₁ = c * w g_max * n₁` and `s₂ ≤ c * w' * n₂`.
  have hs₁eq : s₁ = c * w g_max * n₁ := hsel g_max
  have hs₂le : s₂ ≤ c * w' * n₂ := by
    rw [hs₂, hn₂, ← Nat.card_congr (Equiv.sigmaSubtypeFiberEquivSubtype sel
      (q := fun g => g ≠ g_max) fun _ => Iff.rfl), Nat.card_sigma, ← Nat.card_congr
      (Equiv.sigmaSubtypeFiberEquivSubtype pop (q := fun g => g ≠ g_max) fun _ => Iff.rfl),
      Nat.card_sigma]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun g _ => ?_
    rw [hsel g.val]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hw' g.val g.property) hc.le) (Nat.cast_nonneg _)
  -- Recombination: the nonparticipating copies of `g_max` survive, so `(1 - r) * s₁ ≤ G`.
  have hGge : (1 - r) * s₁ ≤ G := by
    have hsplit := card_eq_card_and_add_card_not_and participates (fun i => sel i = g_max)
    have hsplitR : s₁ = (Nat.card {i : Fin M // participates i ∧ sel i = g_max} : ℝ) +
        (Nat.card {i : Fin M // ¬participates i ∧ sel i = g_max} : ℝ) := by
      rw [hs₁]
      exact_mod_cast hsplit
    have hinj : Nat.card {i : Fin M // ¬participates i ∧ sel i = g_max} ≤
        Nat.card {i : Fin M // next i = g_max} :=
      Nat.card_le_card_of_injective
        (fun x => ⟨x.val, (hunchanged x.val x.property.1).trans x.property.2⟩)
        (fun x y h => Subtype.ext (congrArg (fun z : {i : Fin M // next i = g_max} => z.val) h))
    have hinjR : (Nat.card {i : Fin M // ¬participates i ∧ sel i = g_max} : ℝ) ≤ G := by
      rw [hG]
      exact_mod_cast hinj
    have hpart := hparticipation g_max
    rw [← hs₁] at hpart
    linarith
  -- Recombination: the nonoptimal count grows by at most the factor `1 + r`.
  have hBle : B ≤ (1 + r) * s₂ :=
    nonoptimal_count_after_recombination_le L M K w g_max hmax r hr0 hr1 sel next participates
      hparticipation pairing hinheritance hunchanged
  have hGnn : 0 ≤ G := Nat.cast_nonneg _
  have hNpos : 0 < (N : ℝ) := by rw [hN]; linarith
  have hMpos : 0 < (M : ℝ) := by
    rw [hMsel, hs₁eq]
    have : 0 < c * w g_max * n₁ := by positivity
    linarith
  -- The core comparison `n₁ * B ≤ G * n₂`, strict when `n₂ > 0`.
  have hchain : n₁ * B ≤ c * n₁ * n₂ * ((1 + r) * w') := by
    calc n₁ * B ≤ n₁ * ((1 + r) * s₂) := mul_le_mul_of_nonneg_left hBle hn₁0
      _ ≤ n₁ * ((1 + r) * (c * w' * n₂)) := by
          apply mul_le_mul_of_nonneg_left _ hn₁0
          exact mul_le_mul_of_nonneg_left hs₂le (by linarith)
      _ = c * n₁ * n₂ * ((1 + r) * w') := by ring
  have hGside : c * n₁ * n₂ * ((1 - r) * w g_max) ≤ G * n₂ := by
    have : (1 - r) * s₁ * n₂ ≤ G * n₂ := mul_le_mul_of_nonneg_right hGge hn₂0
    rw [hs₁eq] at this
    linarith
  have hcore : n₁ * B ≤ G * n₂ := by
    have hmid : c * n₁ * n₂ * ((1 + r) * w') ≤ c * n₁ * n₂ * ((1 - r) * w g_max) :=
      mul_le_mul_of_nonneg_left hkey.le (by positivity)
    linarith
  refine ⟨?_, fun ⟨i₁, hi₁⟩ => ?_⟩
  · rw [div_le_div_iff₀ hNpos hMpos, hN, hM]
    nlinarith
  · have hn₂pos : 0 < n₂ := by
      have : Nonempty {i : Fin N // pop i ≠ g_max} := ⟨⟨i₁, hi₁⟩⟩
      have h : 0 < Nat.card {i : Fin N // pop i ≠ g_max} := Nat.card_pos
      rw [hn₂]
      exact_mod_cast h
    have hmid : c * n₁ * n₂ * ((1 + r) * w') < c * n₁ * n₂ * ((1 - r) * w g_max) :=
      mul_lt_mul_of_pos_left hkey (by positivity)
    have hcore' : n₁ * B < G * n₂ := by linarith
    rw [div_lt_div_iff₀ hNpos hMpos, hN, hM]
    nlinarith

end Domains.Biology.PopulationGenetics.RecombinationPeakJumping
