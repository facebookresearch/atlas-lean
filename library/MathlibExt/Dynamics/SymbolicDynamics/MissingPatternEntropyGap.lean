/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.SymbolicDynamics.FolnerPatternEntropy
public import MathlibExt.GroupTheory.InteriorTilesPositiveDensity
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card

/-!
# A missing pattern on every tile forces an entropy gap

Let `G` be a countable group with a right Følner sequence `(Fₙ)`, let `A` be a finite alphabet
with at least two letters, and let `X` be a nonempty set of configurations `G → A`. If `T` is an
`E`-tiling and the patterns of `X` on every tile `tE`, `t ∈ T`, miss at least one pattern of
`A ^ tE`, then the pattern entropy of `X` along `(Fₙ)` is less than `log |A|`.

## Implementation notes

The proof follows the source. The tiles `tE ⊆ Fₙ` with `t ∈ T` are pairwise disjoint, so a pattern
of `X` on `Fₙ` is determined by its restrictions to these tiles, each one of at most
`|A| ^ |E| - 1` patterns, and by its letters at the remaining points of `Fₙ`. This gives
`log |X_{Fₙ}| ≤ |Fₙ| log |A| - c |Tₙ|` with `c = log (|A| ^ |E|) - log (|A| ^ |E| - 1) > 0`, where
`Tₙ` is the set of interior tiling centers. The positive density of interior tiles
(`MathlibExt.GroupTheory.InteriorTilesPositiveDensityWanted.interiorTilesPositiveDensity_holds`)
bounds `|Tₙ| / |Fₙ|` below by some `α > 0` for large `n`, so the normalized logarithms are
eventually at most `log |A| - c α`.

## Main results

* `MathlibExt.Dynamics.SymbolicDynamics.patternEntropy_lt_log_card_of_missing_pattern`: the entropy
  gap.

## References

* [T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*
  (Proposition 5.16 and its proof)][ceccherini2017garden]
-/

@[expose] public section

namespace MathlibExt.Dynamics.SymbolicDynamics

open Cslib.FolnerPatternEntropyWanted MathlibExt.GroupTheory.InteriorTilesPositiveDensityWanted
open scoped Pointwise

variable {G A : Type*}

/-- The patterns of `X` on a finite set `D` are determined by their restrictions to pairwise
disjoint tiles `tE ⊆ D`, `t ∈ S`, and by their letters at the other points of `D`. -/
private theorem natCard_patternSet_le [Group G] [DecidableEq G] [Fintype A] (X : Set (G → A))
    (E D S : Finset G) (hsub : ∀ t ∈ S, t • E ⊆ D)
    (hdisj : (S : Set G).PairwiseDisjoint fun t => t • E) :
    Nat.card (patternSet X D) ≤
      (∏ t ∈ S, Nat.card (patternSet X (t • E))) *
        Fintype.card A ^ (D.card - S.card * E.card) := by
  classical
  have hUD : (S.biUnion fun t => t • E) ⊆ D := Finset.biUnion_subset.mpr hsub
  have hRcard : (D \ S.biUnion fun t => t • E).card = D.card - S.card * E.card := by
    rw [Finset.card_sdiff_of_subset hUD, Finset.card_biUnion hdisj]
    simp [Finset.card_smul_finset]
  let φ : patternSet X D →
      ((t : S) → patternSet X ((t : G) • E)) × ((D \ S.biUnion fun t => t • E : Finset G) → A) :=
    fun p =>
      (fun t => ⟨fun e => p.1 ⟨e.1, hsub t.1 t.2 e.2⟩, by
          obtain ⟨x, hx, hxp⟩ := p.2
          exact ⟨x, hx, funext fun e => (congrFun hxp ⟨e.1, hsub t.1 t.2 e.2⟩)⟩⟩,
        fun r => p.1 ⟨r.1, (Finset.mem_sdiff.mp r.2).1⟩)
  have hφ : Function.Injective φ := by
    rintro ⟨p, hp⟩ ⟨p', hp'⟩ h
    apply Subtype.ext
    funext d
    by_cases hd : d.1 ∈ S.biUnion fun t => t • E
    · obtain ⟨t, ht, hdt⟩ := Finset.mem_biUnion.mp hd
      exact congrArg (fun q => (q.1 ⟨t, ht⟩).1 ⟨d.1, hdt⟩) h
    · exact congrFun (congrArg Prod.snd h) ⟨d.1, Finset.mem_sdiff.mpr ⟨d.2, hd⟩⟩
  calc Nat.card (patternSet X D)
      ≤ Nat.card (((t : S) → patternSet X ((t : G) • E)) ×
          ((D \ S.biUnion fun t => t • E : Finset G) → A)) :=
        Nat.card_le_card_of_injective φ hφ
    _ = (∏ t ∈ S, Nat.card (patternSet X (t • E))) *
          Fintype.card A ^ (D.card - S.card * E.card) := by
        rw [Nat.card_prod, Nat.card_pi, Nat.card_fun, ← hRcard,
          Finset.prod_coe_sort S fun t => Nat.card (patternSet X (t • E))]
        simp only [Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **An entropy gap from a missing pattern on every tile.** Let $G$ be a countable group with a
right Følner sequence $\mathcal F = (F_n)$, let $A$ be a finite alphabet with $|A| \ge 2$, and let
$X \subseteq A^G$ be a nonempty set of configurations. For a finite set $\Omega \subseteq G$, write
$X_\Omega = \{x|_\Omega : x \in X\}$ for the set of patterns of $X$ on $\Omega$. Let $E \subseteq G$
be finite and let $T \subseteq G$ be an $E$-tiling: $E$ is nonempty, the left translates $tE$ for
$t \in T$ are pairwise disjoint, and $G = \bigcup_{t \in T} tE'$ for some finite $E' \subseteq G$.
If $X_{tE} \subsetneq A^{tE}$ for every $t \in T$, then the pattern entropy of $X$ along
$\mathcal F$, the limsup of $\log |X_{F_n}| / |F_n|$ as $n \to \infty$ with the natural logarithm,
satisfies $h_{\mathcal F}(X) < \log |A|$. No shift invariance of $X$ is assumed.

Source: [T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*
(Proposition 5.16)][ceccherini2017garden], which is stated there for an arbitrary subset $X$ of
$A^G$ and an arbitrary finite set $A$. -/
public theorem patternEntropy_lt_log_card_of_missing_pattern [Group G] [Countable G]
    [DecidableEq G] [Fintype A] (hA : 2 ≤ Fintype.card A) (F : ℕ → Finset G)
    (hF : RightFolner.IsRightFolnerSequence F) (X : Set (G → A)) (hX : X.Nonempty)
    (E : Finset G) (T : Set G) (hT : MetaMathlibExt.IsETiling E T)
    (hmiss : ∀ t ∈ T, patternSet X (t • E) ⊂ Set.univ) :
    patternEntropy F X < Real.log (Fintype.card A) := by
  classical
  obtain ⟨α, hα, n₀, hn₀⟩ := interiorTilesPositiveDensity_holds G F hF E T hT
  obtain ⟨x₀, hx₀⟩ := hX
  have hk : 1 ≤ E.card := Finset.card_pos.mpr hT.1
  -- The constants: `q = |A|`, `b = |A| ^ |E| - 1` and the gap `c = log (q ^ |E|) - log b`.
  have hq : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hA
  have hqk : (2 : ℝ) ≤ (Fintype.card A : ℝ) ^ E.card :=
    hq.trans (le_self_pow₀ (by linarith) (by omega))
  have hcpos : 0 < E.card * Real.log (Fintype.card A) -
      Real.log ((Fintype.card A : ℝ) ^ E.card - 1) := by
    have h := Real.log_lt_log (by linarith : (0 : ℝ) < (Fintype.card A : ℝ) ^ E.card - 1)
      (by linarith : (Fintype.card A : ℝ) ^ E.card - 1 < (Fintype.card A : ℝ) ^ E.card)
    rw [Real.log_pow] at h
    linarith
  set c := E.card * Real.log (Fintype.card A) - Real.log ((Fintype.card A : ℝ) ^ E.card - 1)
    with hc
  -- Eventually, every normalized logarithm is at most `log |A| - c α`.
  have hterm : ∀ᶠ n in Filter.atTop,
      Real.log ((Nat.card ↥(patternSet X (F n)) : ℕ) : ℝ) / ((F n).card : ℝ) ≤
        Real.log (Fintype.card A) - c * α := by
    filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
    have hdens := hn₀ n hn
    have hN : (0 : ℝ) < (F n).card := by exact_mod_cast Finset.card_pos.mpr (hF.1 n)
    have hpos : 0 < (interiorTiles T E (F n)).ncard := by
      have h : (0 : ℝ) < (interiorTiles T E (F n)).ncard :=
        (mul_pos hα hN).trans_le hdens
      exact_mod_cast h
    have hfin := Set.finite_of_ncard_pos hpos
    have hmemS : ∀ t ∈ hfin.toFinset, t ∈ T ∧ t • E ⊆ F n := by
      intro t ht
      obtain ⟨htT, htF⟩ := hfin.mem_toFinset.mp ht
      refine ⟨htT, ?_⟩
      rw [← Finset.coe_subset, Finset.coe_smul_finset]
      exact htF
    have hdisj : (hfin.toFinset : Set G).PairwiseDisjoint fun t => t • E := by
      intro t₁ h₁ t₂ h₂ hne
      change Disjoint (t₁ • E) (t₂ • E)
      rw [← Finset.disjoint_coe, Finset.coe_smul_finset, Finset.coe_smul_finset]
      exact hT.2.1 (hmemS t₁ h₁).1 (hmemS t₂ h₂).1 hne
    have hm : hfin.toFinset.card = (interiorTiles T E (F n)).ncard :=
      (Set.ncard_eq_toFinset_card _ hfin).symm
    -- Counting: `|X_{Fₙ}| ≤ (|A| ^ |E| - 1) ^ |Tₙ| * |A| ^ (|Fₙ| - |Tₙ| |E|)`.
    have hmk : hfin.toFinset.card * E.card ≤ (F n).card := by
      have h := Finset.card_le_card (Finset.biUnion_subset.mpr fun t ht => (hmemS t ht).2)
      rw [Finset.card_biUnion hdisj] at h
      simpa [Finset.card_smul_finset] using h
    have htile : ∀ t ∈ hfin.toFinset,
        Nat.card (patternSet X (t • E)) ≤ Fintype.card A ^ E.card - 1 := by
      intro t ht
      have hlt := Set.ncard_lt_ncard (hmiss t (hmemS t ht).1)
      rw [Set.ncard_univ, Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Fintype.card_coe, Finset.card_smul_finset] at hlt
      rw [Nat.card_coe_set_eq]
      omega
    have hcount : Nat.card (patternSet X (F n)) ≤
        (Fintype.card A ^ E.card - 1) ^ hfin.toFinset.card *
          Fintype.card A ^ ((F n).card - hfin.toFinset.card * E.card) :=
      (natCard_patternSet_le X E (F n) _ (fun t ht => (hmemS t ht).2) hdisj).trans
        (Nat.mul_le_mul_right _ (Finset.prod_le_pow_card _ _ _ htile))
    have hcard : 0 < Nat.card (patternSet X (F n)) :=
      Nat.card_pos_iff.mpr ⟨⟨⟨fun e => x₀ e, x₀, hx₀, rfl⟩⟩, inferInstance⟩
    -- Taking logarithms.
    have hpow : 1 ≤ Fintype.card A ^ E.card := Nat.one_le_pow _ _ (by omega)
    have hcountR : (Nat.card (patternSet X (F n)) : ℝ) ≤
        ((Fintype.card A : ℝ) ^ E.card - 1) ^ hfin.toFinset.card *
          (Fintype.card A : ℝ) ^ ((F n).card - hfin.toFinset.card * E.card) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hcount
      push_cast [Nat.cast_sub hpow] at h
      exact h
    have hlog : Real.log (Nat.card (patternSet X (F n)) : ℝ) ≤
        hfin.toFinset.card * Real.log ((Fintype.card A : ℝ) ^ E.card - 1) +
          ((F n).card - hfin.toFinset.card * E.card : ℕ) * Real.log (Fintype.card A) := by
      have hb : (0 : ℝ) < (Fintype.card A : ℝ) ^ E.card - 1 := by linarith
      have hA0 : (0 : ℝ) < Fintype.card A := by linarith
      calc Real.log (Nat.card (patternSet X (F n)) : ℝ)
          ≤ Real.log (((Fintype.card A : ℝ) ^ E.card - 1) ^ hfin.toFinset.card *
              (Fintype.card A : ℝ) ^ ((F n).card - hfin.toFinset.card * E.card)) :=
            Real.log_le_log (by exact_mod_cast hcard) hcountR
        _ = _ := by
            rw [Real.log_mul (pow_pos hb _).ne' (pow_pos hA0 _).ne', Real.log_pow, Real.log_pow]
    rw [Nat.cast_sub hmk, Nat.cast_mul] at hlog
    rw [div_le_iff₀ hN]
    have hcm : c * (α * (F n).card) ≤ c * hfin.toFinset.card := by
      rw [hm]
      exact mul_le_mul_of_nonneg_left hdens hcpos.le
    nlinarith
  calc patternEntropy F X ≤ Real.log (Fintype.card A) - c * α :=
        Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le _ fun n =>
          div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)) hterm
    _ < Real.log (Fintype.card A) := by nlinarith

end MathlibExt.Dynamics.SymbolicDynamics
