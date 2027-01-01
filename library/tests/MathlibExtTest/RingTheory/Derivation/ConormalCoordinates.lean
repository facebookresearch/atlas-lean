/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.Derivation.ConormalCoordinates

/-!
# One coordinate on a square-zero kernel

For successive surjections from a Noetherian local algebra to a nonzero
algebra, both formally smooth over a characteristic-zero field, test weak
regularity for one lift pairing to one with a coordinate on the square-zero
kernel of the second map.
-/

open Function

variable {k A B D : Type*} [Field k] [CharZero k] [CommRing A] [CommRing B] [CommRing D]
  [Algebra k A] [Algebra k B] [Algebra k D] [IsNoetherianRing A] [IsLocalRing A]
  [Nontrivial B] [Algebra.FormallySmooth k A] [Algebra.FormallySmooth k B]

example (f : A →ₐ[k] D) (g : D →ₐ[k] B)
    (hf : Surjective f) (hg : Surjective g) (hn : RingHom.ker g ^ 2 = ⊥)
    (a : A) (ha : g (f a) = 0)
    (c : RingHom.ker g →+ B) (hc : ∀ (d : D) z, c (d • z) = g d * c z)
    (hd : c ⟨f a, ha⟩ = 1) :
    RingTheory.Sequence.IsWeaklyRegular A [a] := by
  simpa [List.ofFn_succ] using Derivation.isWeaklyRegular_of_coordinates
    f g (fun _ : Fin 1 => a) hf hg ⟨2, hn⟩ (fun _ => ha) (fun _ => c)
    (fun _ => hc) (fun i j => by rw [ite_eq_left (Subsingleton.elim i j)]; exact hd)
    id injective_id
