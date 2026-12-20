/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Framework.AccessibleEntropy

/-!
# Tests for collision finders and accessible average max-entropy

Copying the input is a collision finder for every family, and the fibers themselves witness
that the accessible average max-entropy is at most the real entropy: for an efficient encoding
the definition is satisfiable for every function family on nonempty finite domains.
-/

namespace Cslib.Crypto.Framework.AccessibleEntropyTests

open Cslib.Crypto.Framework

/-- Copying the input coordinate is a collision finder, whatever the coin budget. -/
example {D β : ℕ → Type*} (F : ∀ n, D n → β n) (enc : ∀ n, D n ↪ List Bool)
    (q : Polynomial ℕ) : IsCollisionFinder F enc q fun p => p.2.1 :=
  fun _ x _ => ⟨x, rfl, rfl⟩

/-- For an efficient encoding, the accessible average max-entropy is at most the real entropy:
every collision finder lands in the fiber of its input, so the fibers serve as the sets, with
`ε = 0`. -/
example {D β : ℕ → Type*} [∀ n, Fintype (D n)] [∀ n, Nonempty (D n)] (F : ∀ n, D n → β n)
    (enc : ∀ n, D n ↪ List Bool) (henc : IsEfficientEncoding enc) :
    HasAccessibleAverageMaxEntropyAtMost F enc fun n =>
      (∑ x, realSampleEntropy (F n) x) / Fintype.card (D n) := by
  classical
  refine ⟨henc, fun q A _ hA => ?_⟩
  refine ⟨fun n x => Finset.univ.filter fun y => F n y = F n x, fun n x => by simp,
    fun _ => 0, fun c => ⟨0, fun n _ => by positivity⟩, Filter.Eventually.of_forall fun n => ?_⟩
  refine ⟨le_of_eq ?_, ?_⟩
  · congr 1
    exact Finset.sum_congr rfl fun x _ =>
      (realSampleEntropy_eq_logb_card_of_mem_iff (F n) x _ fun y => by simp).symm
  · have hall : (Finset.univ.filter fun p : D n × (Fin (q.eval n) → Bool) =>
        A (List.replicate n true, enc n p.1, List.ofFn p.2) ∈
          (Finset.univ.filter fun y => F n y = F n p.1).map (enc n)) = Finset.univ := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Finset.mem_map]
      obtain ⟨x', hx', hF⟩ := hA n p.1 p.2
      exact ⟨x', hF, hx'⟩
    rw [hall, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    have hD : (0 : ℝ) < Fintype.card (D n) := by exact_mod_cast Fintype.card_pos
    push_cast
    rw [div_self (by positivity)]
    simp

end Cslib.Crypto.Framework.AccessibleEntropyTests
