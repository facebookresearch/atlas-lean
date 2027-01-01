/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Beth definability for first-order logic
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.FirstOrder.Symbols
public import Mathlib.ModelTheory.Semantics

@[expose] public section

namespace Cslib.Logic.FOLBethWanted

open FirstOrder FirstOrder.Language Cslib.Logic.FOL

universe u v w

/-- **Beth's definability theorem.** Let `L` be a first-order language with equality, `T` a set
of `L`-sentences and `R` an `n`-ary relation symbol of `L`. Suppose `T` implicitly defines `R`:
whenever `M` and `N` are models of `T` with nonempty carriers, a bijection `e : M ≃ N` that
commutes with every function symbol and preserves and reflects every relation symbol other than
`R` also preserves and reflects `R`. Then `T` explicitly defines `R`: there is one formula `θ` in
the variables `x₁, …, xₙ` that does not contain the symbol `R` and such that, in every model of
`T` with nonempty carrier, `R` holds of a tuple exactly when `θ` does. The formula `θ` is the same
for all models.

The function symbols of `L` lie in a universe `u` and its relation symbols in a universe `v`. The
hypothesis is needed only for carriers in the universe `max u v`, so it follows from the same
hypothesis on models in all universes, while the conclusion holds for carriers in any universe
`w`.

The usual proof applies Craig interpolation, after a compactness argument, to `T` together with a
second copy of `T` in which `R` is renamed.

Source: E. Beth, "On Padoa's method in the theory of definition", Indagationes
Mathematicae 15 (1953), 330-339; see also H. Enderton, A Mathematical Introduction to
Logic, 2nd ed., Academic Press, 2001, §2.6. -/
public theorem_wanted fol_beth_definability {L : FirstOrder.Language.{u, v}} {n : ℕ}
    (R : L.Relations n) (T : L.Theory)
    (himpl : ∀ (M : Type (max u v)) [L.Structure M] [M ⊨ T] [Nonempty M]
      (N : Type (max u v)) [L.Structure N] [N ⊨ T] [Nonempty N] (e : M ≃ N),
      (∀ {l : ℕ} (f : L.Functions l) (xs : Fin l → M),
        e (@Structure.funMap L M _ _ f xs) = @Structure.funMap L N _ _ f (fun i => e (xs i))) →
      (∀ {l : ℕ} (S : L.Relations l), (∀ h : l = n, S ≠ h.symm ▸ R) → ∀ xs : Fin l → M,
        @Structure.RelMap L M _ _ S xs ↔ @Structure.RelMap L N _ _ S (fun i => e (xs i))) →
      ∀ xs : Fin n → M,
          @Structure.RelMap L M _ _ R xs ↔ @Structure.RelMap L N _ _ R (fun i => e (xs i))) :
    ∃ θ : L.BoundedFormula Empty n,
      Sum.inr ⟨n, R⟩ ∉ formulaSymbols θ ∧
        ∀ (M : Type w) [L.Structure M] [M ⊨ T] [Nonempty M] (xs : Fin n → M),
          @Structure.RelMap L M _ _ R xs ↔ θ.Realize (fun x => x.elim) xs

end Cslib.Logic.FOLBethWanted
