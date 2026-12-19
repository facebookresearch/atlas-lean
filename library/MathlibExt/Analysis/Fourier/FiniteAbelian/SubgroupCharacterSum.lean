/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Portions of this file are adapted from:

`AxQM/ToMathlib/Analysis/Fourier/FiniteAbelian/SubgroupCharacterSum.lean` (Axiomatic-AI/AxQM,
branch `independent`, commit 2ccf167efca86eb5164f1df8cedb72b84626b479):
Copyright (c) 2026 Axiomatic_AI. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Winston Yin, Frank Koppens

The adapted portions are the statement of `sum_pi_subgroup_zmod_eq_natCard_iff` and its
docstring, which AxQM states, without proof, as `AddChar.sum_pi_subgroup_zmod_eq_natCard_iff`, and
the `DecidablePred` instance on `AddSubgroup.pi` that the statement needs, which AxQM declares as
`AddChar.instDecidablePredMemPiUniv`. Changes made: the theorem and the instance are renamed from
namespace `AddChar`, which is opened instead, into this file's namespace; the instance is declared
file-locally, with AxQM's section variables written as its binders; the docstring now states the
setting, writes the factor subgroups as `Kᵢ` rather than `K_{pᵢ}`, adds the exercise's own setting
and ends with a `Source:` paragraph; the proof is new. The attribution notices of AxQM's NOTICE file
that pertain to this statement are reproduced in `WantedExt/Sources/AxQM.md`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Character sums over product subgroups of `∏ᵢ ℤ_{nᵢ}`

For a finite family of positive moduli `nᵢ`, subgroups `Kᵢ ≤ ℤ_{nᵢ}` and `ℓ ∈ ∏ᵢ ℤ_{nᵢ}`, the sum
of `h ↦ ∏ᵢ e^{2πi ℓᵢ hᵢ / nᵢ}` over the product subgroup `K = ∏ᵢ Kᵢ` is `|K|` if and only if, for
every `i`, the sum of `h ↦ e^{2πi ℓᵢ h / nᵢ}` over `Kᵢ` is `|Kᵢ|`. This is the factorwise form of
the condition (5.77) that Exercise 5.26 of Nielsen and Chuang (*Quantum Computation and Quantum
Information*, Cambridge University Press, 2000) asks to re-express, as Axiomatic AI's formalization
states it. The exercise decomposes `G` into a product of cyclic groups of prime power order and
says that this also decomposes `K`; as a subgroup of a product need not be a product of subgroups
of the factors, the theorem assumes that `K` is one.

The sum over `K` is the product over `i` of the sums over the `Kᵢ`, as an element of `K` is a
family of elements of the `Kᵢ`. Each factor sums the additive character `h ↦ e^{2πi ℓᵢ h / nᵢ}`
of `ℤ_{nᵢ}` over the finite group `Kᵢ`, so it is `|Kᵢ|` when that character is trivial on `Kᵢ`
and `0` otherwise (`AddChar.sum_eq_ite` for the restricted character). As `|K| = ∏ᵢ |Kᵢ|` and no
`|Kᵢ|` vanishes, the product is `|K|` exactly when no factor is `0`, that is, when every factor is
`|Kᵢ|`.

## Main results

* `sum_pi_subgroup_zmod_eq_natCard_iff`: the character sum over `∏ᵢ Kᵢ` is `|∏ᵢ Kᵢ|` if and only
  if, for every `i`, the character sum over `Kᵢ` is `|Kᵢ|`.
-/

@[expose] public section

namespace MathlibExt.Analysis.Fourier.FiniteAbelian.SubgroupCharacterSum

/-- The decidability instance on `AddSubgroup.pi univ K` declared in AxQM's
`SubgroupCharacterSum.lean`, needed to state the character-sum identity below. -/
local instance instDecidablePredMemPiUniv {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (K : ∀ i, AddSubgroup (A i)) [∀ i, DecidablePred (· ∈ K i)] :
    DecidablePred (· ∈ AddSubgroup.pi (Set.univ : Set ι) K) := fun f =>
  decidable_of_iff (∀ i, f i ∈ K i) (by simp [AddSubgroup.mem_pi])

-- The sum of an additive character over a finite subgroup is the order of the subgroup or `0`:
-- `AddChar.sum_eq_ite` for the character restricted to the subgroup.
private lemma sum_subgroup_eq_card_or_eq_zero {A R : Type*} [AddGroup A] [CommSemiring R]
    [IsDomain R] (ψ : AddChar A R) (K : AddSubgroup A) [Fintype K] :
    ∑ h : K, ψ h = Fintype.card K ∨ ∑ h : K, ψ h = 0 := by
  classical
  have h := AddChar.sum_eq_ite (ψ.compAddMonoidHom K.subtype)
  simp only [AddChar.compAddMonoidHom_apply, AddSubgroup.coe_subtype] at h
  rw [h]
  split_ifs <;> simp

section
open scoped BigOperators
open AddChar
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} [∀ i, NeZero (n i)]
/-- **The (5.77) condition over `G = ∏ᵢ ℤ_{nᵢ}` holds iff it holds factorwise** (Nielsen & Chuang,
Exercise 5.26). Let `nᵢ` be positive moduli indexed by a finite set, `Kᵢ ≤ ℤ_{nᵢ}` subgroups and
`ℓ = (ℓᵢ)ᵢ ∈ ∏ᵢ ℤ_{nᵢ}`. With the standard characters
`ZMod.stdAddChar (ℓᵢ · hᵢ) = e^{2πi ℓᵢ hᵢ / nᵢ}`, the character sum over the hidden subgroup
`K = ∏ᵢ Kᵢ`, a product of subgroups of the factors, attains its maximum `|K|`, that is
`∑_{h ∈ K} ∏ᵢ e^{2πi ℓᵢ hᵢ / nᵢ} = |K|`, **iff each per-factor sum attains `|Kᵢ|`**, that is
`∑_{h ∈ Kᵢ} e^{2πi ℓᵢ h / nᵢ} = |Kᵢ|` for every `i`.

Nielsen and Chuang's exercise decomposes `G` into a product of cyclic groups of prime power order
and says that this also decomposes `K`. A subgroup of a product need not be a product of subgroups
of the factors, so here `K = ∏ᵢ Kᵢ` is a hypothesis, and the moduli `nᵢ` need not be prime powers.

Source: M. A. Nielsen and I. L. Chuang, *Quantum Computation and Quantum Information*, Cambridge
University Press, 2000, Exercise 5.26; formalized by Axiomatic AI as
`AddChar.sum_pi_subgroup_zmod_eq_natCard_iff` in
`AxQM/ToMathlib/Analysis/Fourier/FiniteAbelian/SubgroupCharacterSum.lean` (Axiomatic-AI/AxQM,
branch `independent`, 2ccf167), whose index places the exercise on p. 242.
-/
theorem sum_pi_subgroup_zmod_eq_natCard_iff (K : ∀ i, AddSubgroup (ZMod (n i)))
    [∀ i, DecidablePred (· ∈ K i)] (ℓ : ∀ i, ZMod (n i)) :
    (∑ h : ↥(AddSubgroup.pi (Set.univ) K),
          ∏ i, ZMod.stdAddChar (ℓ i * (h : ∀ i, ZMod (n i)) i)
        = Fintype.card ↥(AddSubgroup.pi (Set.univ) K))
      ↔ ∀ i, ∑ h : ↥(K i), ZMod.stdAddChar (ℓ i * (h : ZMod (n i)))
          = Fintype.card ↥(K i) := by
  -- An element of `∏ᵢ Kᵢ` is a family of elements of the `Kᵢ`.
  let e : ↥(AddSubgroup.pi Set.univ K) ≃ ∀ i, ↥(K i) :=
    (Equiv.subtypeEquivRight fun _ => by simp [AddSubgroup.mem_pi]).trans Equiv.subtypePiEquivPi
  -- So the sum over `∏ᵢ Kᵢ` is the product of the sums over the `Kᵢ`, and `|∏ᵢ Kᵢ| = ∏ᵢ |Kᵢ|`.
  have hsum : ∑ h : ↥(AddSubgroup.pi Set.univ K),
        ∏ i, ZMod.stdAddChar (ℓ i * (h : ∀ i, ZMod (n i)) i)
      = ∏ i, ∑ h : ↥(K i), ZMod.stdAddChar (ℓ i * (h : ZMod (n i))) := by
    rw [Fintype.prod_sum]
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  rw [hsum, Fintype.card_congr e, Fintype.card_pi, Nat.cast_prod]
  refine ⟨fun h i => ?_, fun h => Finset.prod_congr rfl fun i _ => h i⟩
  -- Each factor is `|Kᵢ|` or `0`; it is not `0`, since then the product would be `0`, while no
  -- `|Kⱼ|` is `0`.
  refine (sum_subgroup_eq_card_or_eq_zero (ZMod.stdAddChar.mulShift (ℓ i)) (K i)).resolve_right
    fun h0 => ?_
  have hprod : ∏ j, ∑ x : ↥(K j), ZMod.stdAddChar (ℓ j * (x : ZMod (n j))) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using h0)
  rw [hprod] at h
  exact Finset.prod_ne_zero_iff.mpr (fun j _ => Nat.cast_ne_zero.mpr Fintype.card_ne_zero) h.symm
end

end MathlibExt.Analysis.Fourier.FiniteAbelian.SubgroupCharacterSum
