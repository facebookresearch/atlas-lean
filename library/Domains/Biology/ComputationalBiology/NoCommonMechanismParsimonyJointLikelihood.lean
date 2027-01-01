/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbUnrooted
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Joint likelihood under no common mechanism

For $k$ characters with $r \ge 2$ states on an unrooted phylogenetic tree $T$, the maximum joint
likelihood under no common mechanism is $r^{-(l(X, T) + k)}$, obtained by maximizing each site
independently via the unrooted single-character bound.

## References

* [C. Tuffley and M. Steel, *Links between maximum likelihood and maximum parsimony under a simple
  model of site substitution* (pp. 581–607)][tuffleySteel1997] (not read; unverified).
* [M. Fischer and B. Thatte, *Revisiting an equivalence between maximum parsimony and maximum
  likelihood methods in phylogenetics* (Theorem 3.1, pp. 5–6)][fischerThatte2009v2] states the
  joint maximum and attributes it to Tuffley and Steel.
-/

namespace WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

@[expose] public section

variable {X S : Type} [Fintype S]

open Classical in
/-- The set of joint likelihoods of `k` characters on `T` under no common mechanism: one
parameter vector per character, each in the box. -/
def ncmLikelihoods {k : ℕ} (T : UnrootedPhyloTree X) (χ : Fin k → X → S) : Set ℝ :=
  {L | ∃ p : Fin k → Sym2 T.V → ℝ, (∀ i, InBox (S := S) T.G (p i)) ∧
    L = ∏ i, charProb T.G T.label (p i) (χ i)}

open Classical in
/-- The total length (parsimony score) `l(X, T) = ∑ᵢ l(χᵢ, T)`. -/
noncomputable def totalLength {k : ℕ} (T : UnrootedPhyloTree X) (χ : Fin k → X → S) : ℕ :=
  ∑ i, charLength T.G T.label (χ i)

end

variable {X S : Type} [Fintype S]

-- Every extension contributes a nonnegative term, since both edge probabilities are nonnegative.
private theorem charProb_nonneg {V : Type} [Fintype V] (hS : 2 ≤ Fintype.card S)
    (G : SimpleGraph V) (ℓ : X → V) {p : Sym2 V → ℝ} (hp : InBox (S := S) G p) (χ : X → S) :
    0 ≤ charProb G ℓ p χ := by
  classical
  have hr : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast (by omega : 1 ≤ Fintype.card S)
  have hbox : ((Fintype.card S : ℝ) - 1) / Fintype.card S ≤ 1 :=
    div_le_one_of_le₀ (sub_le_self _ zero_le_one) (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro σ _
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.prod_nonneg ?_)
  intro e he
  obtain ⟨h₀, h₁⟩ := hp e (SimpleGraph.mem_edgeFinset.mp he)
  split_ifs
  · exact div_nonneg h₀ (sub_nonneg.mpr hr)
  · exact sub_nonneg.mpr (h₁.trans hbox)

/-- **The joint maximum under no common mechanism** (Tuffley and Steel 1997): for
`k` characters on an unrooted phylogenetic tree `T`, the largest joint likelihood with one
parameter vector per character is `r ^ (-(l(X, T) + k))`.

Source: Tuffley and Steel (1997). -/
public theorem isGreatest_ncmLikelihoods (hS : 2 ≤ Fintype.card S) {k : ℕ}
    (T : UnrootedPhyloTree X) (χ : Fin k → X → S) :
    IsGreatest (ncmLikelihoods T χ) (((Fintype.card S : ℝ) ^ (totalLength T χ + k))⁻¹) := by
  classical
  let m (i : Fin k) := ((Fintype.card S : ℝ) ^ (charLength T.G T.label (χ i) + 1))⁻¹
  have hsite (i : Fin k) : IsGreatest
      {P | ∃ p, InBox (S := S) T.G p ∧ P = charProb T.G T.label p (χ i)} (m i) :=
    isGreatest_charProb_unrooted hS T (χ i)
  have hprod : ∏ i, m i = ((Fintype.card S : ℝ) ^ (totalLength T χ + k))⁻¹ := by
    simp [m, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, totalLength]
  rw [← hprod]
  constructor
  · choose p hp hm using fun i => (hsite i).1
    exact ⟨p, hp, Finset.prod_congr rfl fun i _ => hm i⟩
  · rintro L ⟨p, hp, rfl⟩
    exact Finset.prod_le_prod₀ (fun i _ => charProb_nonneg hS T.G T.label (hp i) (χ i))
      fun i _ => (hsite i).2 ⟨p i, hp i, rfl⟩

end WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted
