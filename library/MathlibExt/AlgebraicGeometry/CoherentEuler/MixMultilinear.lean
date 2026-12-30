/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentEuler.Mix
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn

/-!
# Symmetry and multilinearity of the mixed difference

Let `f : X ⟶ Spec K` be a scheme over a field, `L₁, …, L_d` and `F` sheaves of modules on `X`. The
mixed difference `mix f d L F` of Euler characteristics is the intersection number `(L₁ ⋯ L_d · F)`
if `X` is proper, the `L_i` are line bundles and `F` is coherent with support of dimension at most
`d`.

* `mix_comp_perm`: the mixed difference is symmetric in `L₁, …, L_d`.
* `mix_update_tensor`: the intersection number is additive in each of the line bundles, for the
  tensor product.

The first statement holds for all sheaves of modules, since `A ⊗ (B ⊗ F)` and `B ⊗ (A ⊗ F)` are
isomorphic. For the second one, the difference of the two sides is a mixed difference with `d + 1`
line bundles, and these vanish on supports of dimension at most `d` (`mix_eq_zero`).

## References

* [The Stacks project authors, *The Stacks Project* (Tag 0BER)][stacks-project]
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

namespace MathlibExt.AlgebraicGeometry.ModulesCohomology

universe u

variable {X : Scheme.{u}} {K : Type u} [Field K] (f : X ⟶ Spec (.of K))

/-! ### Symmetry -/

-- The iterated difference along a list of sheaves.
private noncomputable def listMix : List X.Modules → X.Modules → ℤ
  | [], F => chi f F
  | A :: L, F => listMix L (A ⊗ F) - listMix L F

private theorem listMix_congr (L : List X.Modules) {F G : X.Modules} (e : F ≅ G) :
    listMix f L F = listMix f L G := by
  induction L generalizing F G with
  | nil => exact chi_congr e
  | cons A L ih => rw [listMix, listMix, ih e, ih (whiskerLeftIso A e)]

private theorem listMix_perm {L M : List X.Modules} (h : L.Perm M) (F : X.Modules) :
    listMix f L F = listMix f M F := by
  induction h generalizing F with
  | nil => rfl
  | cons _ _ ih => rw [listMix, listMix, ih, ih]
  | swap A B L =>
    have e : A ⊗ (B ⊗ F) ≅ B ⊗ (A ⊗ F) :=
      (α_ A B F).symm ≪≫ whiskerRightIso (β_ A B) F ≪≫ α_ B A F
    simp only [listMix, listMix_congr f L e]
    abel
  | trans _ _ h₁ h₂ => exact (h₁ F).trans (h₂ F)

private theorem listMix_ofFn (d : ℕ) (L : Fin d → X.Modules) (F : X.Modules) :
    listMix f (List.ofFn L).reverse F = mix f d L F := by
  induction d generalizing F with
  | zero => simp [listMix, mix_zero]
  | succ d ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
      List.singleton_append, listMix, ih, ih, mix_succ]
    rfl

/-- **The mixed difference is symmetric.** Let `X` be a scheme over a field, and `L₁, …, L_d` and
`F` sheaves of modules on `X`. The mixed difference of Euler characteristics (`mix`) in
`L₁, …, L_d` of `F` does not change when `L₁, …, L_d` are permuted. In particular the intersection
number `(L₁ ⋯ L_d · F)` of line bundles is symmetric. -/
theorem mix_comp_perm {d : ℕ} (L : Fin d → X.Modules) (σ : Equiv.Perm (Fin d)) (F : X.Modules) :
    mix f d (L ∘ σ) F = mix f d L F := by
  rw [← listMix_ofFn, ← listMix_ofFn]
  exact listMix_perm f ((List.reverse_perm _).trans
    ((σ.ofFn_comp_perm L).trans (List.reverse_perm _).symm)) F

/-! ### Additivity in each variable -/

/- The mixed difference as a difference in the variable `i`. The sheaves `M` are the `L j` for
`j ≠ i`, in some order. -/
theorem Internal.exists_mix_update {d : ℕ} (L : Fin (d + 1) → X.Modules) (i : Fin (d + 1)) :
    ∃ M : Fin d → X.Modules, (∀ j, ∃ k, M j = L k) ∧ ∀ C F : X.Modules,
      mix f (d + 1) (Function.update L i C) F = mix f d M (C ⊗ F) - mix f d M F := by
  let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap i (Fin.last d)
  have hi : i = σ (Fin.last d) := (Equiv.swap_apply_right _ _).symm
  refine ⟨Fin.init (L ∘ σ), fun j ↦ ⟨_, rfl⟩, fun C F ↦ ?_⟩
  rw [← mix_comp_perm f _ σ, hi, Function.update_comp_eq_of_injective _ σ.injective, mix_succ,
    Fin.init_update_last, Function.update_self]

/-- **Intersection numbers are additive in each line bundle.** Let `X` be a proper scheme over a
field, `L₁, …, L_d`, `A` and `B` line bundles on `X`, and `F` a coherent sheaf on `X` whose support
is contained in a closed subset of dimension at most `d`. If `L_i` is replaced by `A ⊗ B`, then the
intersection number `(L₁ ⋯ L_d · F)`, that is, the mixed difference of Euler characteristics
(`mix`), is the sum of the ones in which `L_i` is replaced by `A` and by `B`.

Source: [The Stacks project authors, *The Stacks Project* (Tag 0BER)][stacks-project]. -/
theorem mix_update_tensor [IsProper f] {d : ℕ} (L : Fin d → X.Modules)
    (hL : ∀ j, IsLineBundle (L j)) (i : Fin d) {A B : X.Modules} (hA : IsLineBundle A)
    (hB : IsLineBundle B) {F : X.Modules} (hF : IsCoh F) {T : Set X} (hT : IsClosed T)
    (hFT : SuppIn F T) (hdim : topologicalKrullDim T ≤ d) :
    mix f d (Function.update L i (A ⊗ B)) F =
      mix f d (Function.update L i A) F + mix f d (Function.update L i B) F := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  obtain ⟨M, hM, h⟩ := Internal.exists_mix_update f L i
  have h₀ : mix f (n + 1 + 1)
      (Fin.snoc (α := fun _ ↦ X.Modules) (Fin.snoc (α := fun _ ↦ X.Modules) M A) B) F = 0 := by
    refine mix_eq_zero f _ _ (Fin.lastCases ?_ (Fin.lastCases ?_ fun j ↦ ?_)) hF hT hFT
      (hdim.trans_lt (by exact_mod_cast Nat.lt_succ_self (n + 1)))
    · rwa [Fin.snoc_last]
    · rwa [Fin.snoc_castSucc, Fin.snoc_last]
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      obtain ⟨k, hk⟩ := hM j
      exact hk ▸ hL k
  rw [mix_succ, mix_succ, mix_succ, Fin.init_snoc, Fin.snoc_last, Fin.init_snoc,
    Fin.snoc_last] at h₀
  rw [h, h, h, mix_congr f n M (α_ A B F)]
  linarith

end MathlibExt.AlgebraicGeometry.ModulesCohomology
