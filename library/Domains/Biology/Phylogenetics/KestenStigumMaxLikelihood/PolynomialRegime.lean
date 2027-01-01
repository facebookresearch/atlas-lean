/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.PolynomialBranch
public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.CherryGood

/-!
# The polynomial regime of the sequence-length requirement of maximum likelihood

Two regular phylogenies with different split sets are told apart by a quartet that the first
resolves as `ab|cd` with `d(a, b), d(c, d) ≤ 3 g (log₂ n + 1)` and the second resolves
differently. Hence `n^K` sites suffice for maximum likelihood on `𝕐_{f,g}[Δ]` for some `K`,
whatever `g ≥ f`.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

/-- **Short distinguishing quartets exist** for regular phylogenies with `0 < f ≤ g`, with
`W = 3 g ⌊log₂ n⌋ + 3 g`. Derived here. -/
theorem shortDistinguishing_regPhylo {f g Δ : ℝ} (hf : 0 < f) (hfg : f ≤ g) (n : ℕ) :
    ShortDistinguishing f g Δ n (3 * g * Nat.log 2 n + 3 * g) := by
  intro T₀ h₀ T₁ h₁ hne
  have hg : 0 ≤ g := hf.le.trans hfg
  have hlen₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w := fun w hw => hf.le.trans (h₀.2 w hw).1
  have hle₀ : ∀ w ∈ utreeEdgeLengths T₀, w ≤ g := fun w hw => (h₀.2 w hw).2.1
  have hnd₀ := h₀.1.1
  have hnd₁ := h₁.1.1
  have hn₀ : T₀.labels.length = n := labels_length_eq h₀.1
  set D := g * (Nat.log 2 n + 1) with hD
  have hD0 : 0 ≤ D := by positivity
  have hDU : DU T₀ ≤ D := by
    have h := DU_le_log hg hle₀
    rwa [hn₀] at h
  have hG := cherryGood_of_DU hD0 T₀ hnd₀ hlen₀ hDU
  have hW : 3 * g * Nat.log 2 n + 3 * g = 3 * D := by rw [hD]; ring
  rw [hW]
  have hL : labelSet T₁ = labelSet T₀ := by rw [labelSet_eq_univ h₁.1, labelSet_eq_univ h₀.1]
  have hside : sideSet T₁ ≠ sideSet T₀ := by
    rwa [← utreeSplitSet_eq_sideSet h₀.1, ← utreeSplitSet_eq_sideSet h₁.1]
  by_contra hcon
  apply hside
  refine sideSet_eq_of_cherryGood hG hnd₀ hnd₁ hL ?_
  intro a b c d ha hb hc hd hD₀ hab hcd
  by_contra hD₁
  apply hcon
  obtain ⟨S, hS, hsep⟩ := hD₀
  have hLa : ∀ y : Fin n, y ∈ labelSet T₀ := fun y => by rw [labelSet_eq_univ h₀.1]; simp
  obtain ⟨e₀, he₀, hS'⟩ := mem_sideSet.mp hS
  have hsep₀ : SepQuartet e₀.1 a b c d := by
    rcases hS' with rfl | rfl
    · exact hsep
    · exact (sepQuartet_sdiff_iff (hLa a) (hLa b) (hLa c) (hLa d)).mp hsep
  obtain ⟨hab', hcd', hac'⟩ := hsep
  have hac : a ≠ c := fun h => hac' (by rw [h])
  have had : a ≠ d := fun h => hac' (by rw [h]; exact hcd'.symm)
  have hbc : b ≠ c := fun h => hac' (by rw [hab', h])
  have hbd : b ≠ d := fun h => hac' (by rw [hab', h]; exact hcd'.symm)
  have hab₂ : a ≠ b := by
    rintro rfl
    apply hD₁
    refine ⟨{a}, singleton_mem_sideSet hnd₁ (by rw [hL]; exact ha), ?_⟩
    refine ⟨Iff.rfl, ?_, ?_⟩
    · simp [hac.symm, had.symm]
    · simp [hac.symm]
  have hcd₂ : c ≠ d := by
    rintro rfl
    apply hD₁
    refine ⟨{c}, singleton_mem_sideSet hnd₁ (by rw [hL]; exact hc), ?_⟩
    refine ⟨?_, Iff.rfl, ?_⟩
    · simp [hac, hbc]
    · simp [hac]
  have hLb : ∀ y : Fin n, y ∈ T₁.labels := fun y => h₁.1.2 y
  obtain ⟨e₁, he₁, hsep₁⟩ := exists_sepQuartet hnd₁ (hLb a) (hLb b) (hLb c) (hLb d) hab₂ hac had
    hbc hbd hcd₂
  refine ⟨a, b, c, d, ⟨e₀, he₀, hsep₀⟩, hab, hcd, e₁, he₁, ?_⟩
  rcases hsep₁ with h | h | h
  · exact absurd ⟨e₁.1, mem_sideSet.mpr ⟨e₁, he₁, Or.inl rfl⟩, h⟩ hD₁
  · exact Or.inl h
  · exact Or.inr h

/-- **The polynomial regime.** For a maximum-likelihood estimator over `𝕐_{f,g}[Δ]` with
`0 < Δ < f ≤ g` and `0 < δ`, some `K` has `n^K` sites solve the reconstruction problem at every
`n ≥ 2`. The argument is the source's polynomial bound; derived here are its test, a quartet test
on a short distinguishing quartet in place of the reconstruction algorithm the source cites, and
the existence of such a quartet.

Source: [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based
phylogeny inference* (§2.3)][roch2017phase]. -/
theorem solvesWith_pow {f g Δ δ : ℝ} (hΔ : 0 < Δ) (hf : Δ < f) (hfg : f ≤ g) (hδ : 0 < δ)
    {ΨML : ReconMethod} (hML : IsMaxLikelihood ΨML f g Δ) :
    ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n → SolvesWith ΨML f g Δ δ n (n ^ K) :=
  solvesWith_pow_of_shortDistinguishing (hΔ.trans hf) hΔ hδ hML
    (fun n _ => shortDistinguishing_regPhylo (hΔ.trans hf) hfg n)

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
