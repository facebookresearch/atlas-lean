/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.SeparationLogic.ResourceAlgebra
public import Mathlib.Data.Set.Insert

public section

namespace Cslib.ResourceAlgebra

/-- Compose a resource with an optional frame; the adjoined `1` represents no frame. -/
def mulFrame {M : Type*} [Mul M] (a : M) (c : WithOne M) : M :=
  WithOne.recOneCoe a (fun c => a * c) c

/-- **Frame-preserving updates.** The first relation describes updates from a resource `a`
to a set `B`: for every optional frame whose composition with `a` is valid, some `b ∈ B`
has a valid composition with the same frame. The witness may depend on the frame, including
the absent frame. The second relation abbreviates an update to the singleton set `{b}`.

Source: Ralf Jung, Robbert Krebbers, Jacques-Henri Jourdan, Aleš Bizjak, Lars Birkedal,
and Derek Dreyer, *Iris from the ground up: a modular foundation for higher-order concurrent
separation logic*, Journal of Functional Programming 28, e20 (2018), §2.1, Figure 3 and
the discussion of frame-preserving updates. <https://doi.org/10.1017/S0956796818000151> -/
def_wanted framePreservingUpdates (M : Type*) [ResourceAlgebra M] :
    { updates : (M → Set M → Prop) × (M → M → Prop) //
      (∀ (a : M) (B : Set M), updates.1 a B ↔
        ∀ c : WithOne M, Valid (mulFrame a c) →
          ∃ b ∈ B, Valid (mulFrame b c)) ∧
      (∀ a b : M, updates.2 a b ↔ updates.1 a {b}) }

end Cslib.ResourceAlgebra
