/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Batteries.Data.List.Basic
public import MathlibExt.GameTheory.Matching.RuralHospitals

@[expose] public section

namespace MathlibExt.GameTheory.MyopicFarsightedStableSetWanted

open MathlibExt.GameTheory.Matching.RuralHospitals

def IsDivorce {M W : Type*} (μ : M ≃. W) (m : M) (w : W) (ν : M ≃. W) : Prop :=
  μ m = some w ∧ ν m = none ∧ ν.symm w = none ∧
    (∀ m', m' ≠ m → ν m' = μ m') ∧ (∀ w', w' ≠ w → ν.symm w' = μ.symm w')

def IsMarry {M W : Type*} (μ : M ≃. W) (m : M) (w : W) (ν : M ≃. W) : Prop :=
  μ m ≠ some w ∧ ν m = some w ∧
    (∀ w₀, μ m = some w₀ → ν.symm w₀ = none) ∧
    (∀ m₀, μ.symm w = some m₀ → ν m₀ = none) ∧
    (∀ m', m' ≠ m → μ.symm w ≠ some m' → ν m' = μ m') ∧
    (∀ w', w' ≠ w → μ m ≠ some w' → ν.symm w' = μ.symm w')

def ManImproves {M W : Type*} (mp : MPrefsSingle M W) (F : Set (M ⊕ W))
    (μcur μnext μfinal : M ≃. W) (m : M) : Prop :=
  (Sum.inl m ∉ F ∧ (mp m).lt (μnext m) (μcur m)) ∨
    (Sum.inl m ∈ F ∧ (mp m).lt (μfinal m) (μcur m))

def WomanImproves {M W : Type*} (wp : WPrefsSingle M W) (F : Set (M ⊕ W))
    (μcur μnext μfinal : M ≃. W) (w : W) : Prop :=
  (Sum.inr w ∉ F ∧ (wp w).lt (μnext.symm w) (μcur.symm w)) ∨
    (Sum.inr w ∈ F ∧ (wp w).lt (μfinal.symm w) (μcur.symm w))

def IsStep {M W : Type*} (mp : MPrefsSingle M W) (wp : WPrefsSingle M W)
    (F : Set (M ⊕ W)) (μcur μnext μfinal : M ≃. W) : Prop :=
  (∃ m w, IsDivorce μcur m w μnext ∧
    (ManImproves mp F μcur μnext μfinal m ∨
      WomanImproves wp F μcur μnext μfinal w)) ∨
    (∃ m w, IsMarry μcur m w μnext ∧
      ManImproves mp F μcur μnext μfinal m ∧
      WomanImproves wp F μcur μnext μfinal w)

def Reaches {M W : Type*} (mp : MPrefsSingle M W) (wp : WPrefsSingle M W)
    (F : Set (M ⊕ W)) (μ μ' : M ≃. W) : Prop :=
  μ ≠ μ' ∧ ∃ L : List (M ≃. W),
    L.head? = some μ ∧ L.getLast? = some μ' ∧
      List.IsChain (fun a b => IsStep mp wp F a b μ') L

/-- **Myopic-farsighted stable sets in matching markets.** For finite nonempty
sides `M` and `W` with strict preferences `mp` and `wp` over partners and
remaining single, and farsighted agents `F ⊆ M ⊕ W` (the rest myopic), a set `V`
of matchings is a myopic-farsighted stable set exactly when it is internally
stable (no `μ → μ'` with both in `V`) and externally stable (every `μ ∉ V`
reaches some `μ' ∈ V`). Here `μ → μ'` (`Reaches`) means `μ ≠ μ'` and there is a
finite improving path from `μ` to `μ'`, which starts at `μ` and ends at `μ'`:
each step either divorces a matched pair, with one of the two strictly improving
(myopic agents comparing the next matching, farsighted agents the final one), or
marries an unmatched pair, with both doing so while their previous partners turn
single. A divorce or a marriage changes only the pair and their former partners,
and every other agent keeps their partner. Agents are `M ⊕ W`, so the sides are
disjoint; single is `none`; matchings are partial bijections `M ≃. W` and strict
preferences strict total orders, reusing the `RuralHospitals` model, in which
stable matchings in the background sense are `IsStableSingle`.

Source: Battal Doğan and Lars Ehlers, "Existence of myopic-farsighted stable
sets in matching markets", Econometrica (2026), Section 2 (model, improving
paths, internal and external stability), read in the authors' accepted
manuscript, https://doi.org/10.3982/ECTA24060. -/
public def_wanted myopicFarsightedStableSet (M W : Type*)
    [Fintype M] [Fintype W] [Nonempty M] [Nonempty W] (mp : MPrefsSingle M W)
    (wp : WPrefsSingle M W) (F : Set (M ⊕ W)) :
    { IsStableSet : Set (M ≃. W) → Prop //
      ∀ V, IsStableSet V ↔
        (∀ μ μ', μ ∈ V → μ' ∈ V → ¬ Reaches mp wp F μ μ') ∧
        (∀ μ, μ ∉ V → ∃ μ', μ' ∈ V ∧ Reaches mp wp F μ μ') }

end MathlibExt.GameTheory.MyopicFarsightedStableSetWanted
