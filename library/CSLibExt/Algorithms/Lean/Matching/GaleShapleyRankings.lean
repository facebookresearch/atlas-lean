/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Matching.GaleShapleyMechanism
public import MathlibExt.Combinatorics.Enumerative.StableMatchingSequences

/-!
# Rankings, preference orders and the Gale–Shapley matching

Three developments present strict preferences on `Fin n` by rankings: `toOrder` of this library
(with `mprefs` and `wprefs`), the rank-function orders `rankOrder` of
`MathlibExt.GameTheory.Matching.StableMechanism`, and the preference profiles of
`MathlibExt.Combinatorics.Enumerative.StableMatchingSequences` (`manPrefs`, `womanPrefs`). They
give the same orders, so the Gale–Shapley matching `gsMatching` serves all three vocabularies.

Main results:

* `rankingEquiv`: rankings of $\{0, \dots, n-1\}$ and strict total orders on it correspond one to
  one (`toOrder_injective`, with `exists_toOrder_eq`).
* `rankOrder_eq_toOrder`, `manPrefs_eq_mprefs`, `womanPrefs_eq_wprefs`: the other two encodings
  are `toOrder`.
* `isManOptimalStable_iff_eq_gsMatching`: the Gale–Shapley matching is the man-optimal stable
  matching (`IsManOptimalStable`) of the preferences it is run on.
* `isStableMatching_gsMatching`: it is a stable matching of the preference profile it is run on.
* `isStable_gsMatching_symm`: the receiver-proposing run, read from the proposers' side, is a
  stable matching of the same market.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.Matching.GaleShapley

open MathlibExt.Combinatorics.Matching.GaleShapley (PerfectMatching IsStable)
open MathlibExt.GameTheory.Matching.StableMechanism (rankOrder IsManOptimalStable)
open MetaMathlibExt.StableMatchingSequences (PreferenceProfile manPrefs womanPrefs
  IsStableMatching)

variable {n : ℕ}

private theorem card_filter_lt_perm {n : ℕ} (f : Equiv.Perm (Fin n)) (a : Fin n) :
    (Finset.univ.filter fun b => f b < f a).card = (f a).val := by
  have h : (Finset.univ.filter (fun b : Fin n => f b < f a)).card =
      (Finset.range (f a).val).card :=
    Finset.card_bij (fun b _ => (f b).val)
      (fun b hb => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        show (f b).val ∈ Finset.range (f a).val
        exact Finset.mem_range.2 (Fin.lt_def.1 hb))
      (fun b₁ _ b₂ _ h => f.injective (Fin.ext h))
      (fun k hk => by
        simp only [Finset.mem_range] at hk
        refine ⟨f.symm ⟨k, lt_trans hk (f a).isLt⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Equiv.apply_symm_apply]
          exact Fin.lt_def.2 hk
        · show (f (f.symm ⟨k, lt_trans hk (f a).isLt⟩)).val = k
          rw [Equiv.apply_symm_apply])
  rwa [Finset.card_range] at h

/-- **A ranking is determined by its preference order.** Two permutations $\sigma$ and $\tau$ of
$\{0, \dots, n-1\}$, read as rankings, that give the same preference order (`toOrder`) are equal. -/
theorem toOrder_injective : Function.Injective (toOrder (n := n)) := by
  intro σ τ h
  have hlt : ∀ a b : Fin n, (σ.symm a < σ.symm b) ↔ (τ.symm a < τ.symm b) := by
    intro a b
    have h2 : (toOrder σ).lt a b ↔ (toOrder τ).lt a b := by rw [h]
    exact h2
  have hsymm : σ.symm = τ.symm := by
    ext a
    have e : Finset.univ.filter (fun b : Fin n => σ.symm b < σ.symm a)
        = Finset.univ.filter fun b => τ.symm b < τ.symm a := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hlt b a
    have c1 := card_filter_lt_perm σ.symm a
    have c2 := card_filter_lt_perm τ.symm a
    have hval : (σ.symm a).val = (τ.symm a).val := by
      rw [← c1, e]
      exact c2
    exact hval
  calc σ = (σ.symm).symm := (Equiv.symm_symm σ).symm
    _ = (τ.symm).symm := by rw [hsymm]
    _ = τ := Equiv.symm_symm τ

/-- **Rankings and preference orders correspond one to one.** Reading a permutation $\sigma$ of
$\{0, \dots, n-1\}$ as a ranking ($\sigma(k)$ is the choice of rank $k$) and taking its preference
order (`toOrder`) is a bijection from the permutations of $\{0, \dots, n-1\}$ onto the strict total
orders on $\{0, \dots, n-1\}$. -/
noncomputable def rankingEquiv (n : ℕ) :
    Equiv.Perm (Fin n) ≃ MathlibExt.Order.StrictTotalOrder (Fin n) :=
  Equiv.ofBijective toOrder ⟨toOrder_injective, exists_toOrder_eq⟩

/-- **The correspondence sends a ranking to its preference order.** -/
@[simp]
theorem rankingEquiv_apply (σ : Equiv.Perm (Fin n)) : rankingEquiv n σ = toOrder σ := by
  rfl

/-- **Rank-function orders are ranking orders.** For a permutation $\sigma$ of
$\{0, \dots, n-1\}$, read as a ranking, the order `rankOrder` given by the rank function
$a \mapsto \sigma^{-1}(a)$ is the preference order `toOrder σ`. -/
theorem rankOrder_eq_toOrder (σ : Equiv.Perm (Fin n)) :
    rankOrder (fun a => (σ.symm a : ℕ)) (Fin.val_injective.comp σ.symm.injective) =
      toOrder σ := by
  apply MathlibExt.Order.StrictTotalOrder.ext
  funext a b
  apply propext
  exact Fin.lt_def.symm

/-- **The men's preferences of a profile are the proposers' preferences of its rankings.** -/
theorem manPrefs_eq_mprefs (P : PreferenceProfile n) : manPrefs P = mprefs P.1 := by
  funext i
  apply MathlibExt.Order.StrictTotalOrder.ext
  funext a b
  apply propext
  exact Fin.lt_def.symm

/-- **The women's preferences of a profile are the receivers' preferences of its rankings.** -/
theorem womanPrefs_eq_wprefs (P : PreferenceProfile n) : womanPrefs P = wprefs P.2 := by
  funext j
  apply MathlibExt.Order.StrictTotalOrder.ext
  funext a b
  apply propext
  exact Fin.lt_def.symm

/-- **The Gale–Shapley matching is a stable matching of its profile.** For a preference profile
$P$ of $n$ men and $n$ women, the men-proposing Gale–Shapley matching computed from the men's and
the women's rankings of $P$ is a stable matching of $P$. -/
theorem isStableMatching_gsMatching (P : PreferenceProfile n) :
    IsStableMatching P (gsMatching P.1 P.2) := by
  change IsStable (manPrefs P) (womanPrefs P) (gsMatching P.1 P.2)
  rw [manPrefs_eq_mprefs, womanPrefs_eq_wprefs]
  exact isStable_gsMatching P.1 P.2

/-- **The Gale–Shapley matching is man-optimal stable.** For rankings of $n$ proposers and $n$
receivers, the Gale–Shapley matching is stable and no proposer prefers his partner in another
stable matching to his Gale–Shapley partner (`IsManOptimalStable`). -/
theorem isManOptimalStable_gsMatching (mp wp : Fin n → Equiv.Perm (Fin n)) :
    IsManOptimalStable (mprefs mp) (wprefs wp) (gsMatching mp wp) := by
  exact ⟨isStable_gsMatching mp wp, fun ν hν m => gsMatching_proposer_optimal mp wp hν m⟩

/-- **The man-optimal stable matching is the Gale–Shapley matching.** For rankings of $n$
proposers and $n$ receivers, a perfect matching is man-optimal stable for the preferences of the
rankings if and only if it is the Gale–Shapley matching (Gale and Shapley 1962, Theorem 2). -/
theorem isManOptimalStable_iff_eq_gsMatching (mp wp : Fin n → Equiv.Perm (Fin n))
    (μ : PerfectMatching (Fin n) (Fin n)) :
    IsManOptimalStable (mprefs mp) (wprefs wp) μ ↔ μ = gsMatching mp wp := by
  constructor
  · intro hμ
    exact IsManOptimalStable.eq hμ (isManOptimalStable_gsMatching mp wp)
  · intro h
    rw [h]
    exact isManOptimalStable_gsMatching mp wp

/-- **Receiver-proposing deferred acceptance is stable.** For rankings of $n$ proposers and $n$
receivers, running deferred acceptance with the receivers proposing and reading the outcome from
the proposers' side gives a stable matching of the same market (Gale and Shapley 1962,
Theorem 2, the receiver-optimal outcome). -/
theorem isStable_gsMatching_symm (mp wp : Fin n → Equiv.Perm (Fin n)) :
    IsStable (mprefs mp) (wprefs wp) (gsMatching wp mp).symm := by
  intro m w hcon
  obtain ⟨h1, h2⟩ := hcon
  exact isStable_gsMatching wp mp w m ⟨h2, h1⟩

end Cslib.Algorithms.Lean.Matching.GaleShapley
