/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Init
public import Mathlib.Order.Defs.Unbundled

public section

/-- **Ordered families of equivalences.** For an arbitrary carrier `T`, a family of relations
indexed by natural numbers is an OFE exactly when each relation is an equivalence relation,
relatedness at index `n` implies relatedness at every `m ≤ n`, and equality is equivalent to
relatedness at all indices. The discrete OFE uses equality at every index.

Source: R. Jung, R. Krebbers, J.-H. Jourdan, A. Bizjak, L. Birkedal and D. Dreyer,
*Iris from the ground up: a modular foundation for higher-order concurrent separation logic*,
Journal of Functional Programming 28, e20 (2018), §4.2, Figures 7–8,
https://doi.org/10.1017/S0956796818000151. -/
def_wanted orderedFamilyOfEquivalences (T : Type*) :
    { ofe : (ℕ → T → T → Prop) → Prop //
      (∀ dist, ofe dist ↔
        (∀ n, IsEquiv T (dist n)) ∧
        (∀ (n m : ℕ), m ≤ n → ∀ (x y : T), dist n x y → dist m x y) ∧
        (∀ x y : T, x = y ↔ ∀ n : ℕ, dist n x y)) ∧
      ofe (fun _ x y => x = y) }
