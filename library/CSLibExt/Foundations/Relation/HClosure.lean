/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Relation.HWellFounded
public import Mathlib.Basic.Finite.Defs
import Mathlib.Order.Fin.Tuple
import MathlibExt.Combinatorics.InfiniteRamsey

/-!
# H-closure for finite families of relations

This is the classical argument using infinite Ramsey for pairs.
-/

namespace Cslib

/-- **H-closure theorem.** The union of any finite family of H-well-founded relations on
the same type is H-well-founded. This includes the empty family and requires no transitivity.

Source: S. Berardi, P. Oliva and S. Steila, "Proving termination of programs having transition
invariants of height ω", *Proceedings of the 15th Italian Conference on Theoretical Computer
Science (ICTCS 2014)*, CEUR Workshop Proceedings 1231, 2014, pp. 237–240,
<https://ceur-ws.org/Vol-1231/short1.pdf>, Section 3 (not read; unverified). -/
public theorem hWellFounded_iUnion {α ι : Type*} [Finite ι] (R : ι → α → α → Prop)
    (hR : ∀ c, HWellFounded (R c)) :
    HWellFounded (fun x y => ∃ c, R c x y) := by
  apply hWellFounded_iff_no_infinite_chain.mpr
  rintro ⟨f, hf⟩
  -- An alleged chain supplies a color for tuples outside the increasing domain.
  obtain ⟨fallback, _⟩ := hf 0 1 Nat.zero_lt_one
  let color (t : Fin 2 → ℕ) :=
    if h : t 0 < t 1 then Classical.choose (hf _ _ h) else fallback
  obtain ⟨g, hg, _, hmono⟩ := Set.infinite_univ.exists_strictMono_homogeneous
    (ι := Unit) (α := fun _ => ι) (fun _ => 2) (fun _ => color)
  obtain ⟨c, hc⟩ := hmono ()
  apply hWellFounded_iff_no_infinite_chain.mp (hR c)
  refine ⟨f ∘ g, ?_⟩
  intro i j hij
  have heq : color (g ∘ ![i, j]) = c := hc ![i, j] (strictMono_vecEmpty.vecCons hij)
  have hlt : (g ∘ ![i, j]) 0 < (g ∘ ![i, j]) 1 := hg hij
  unfold color at heq
  rw [dite_eq_left hlt] at heq
  rw [← heq]
  exact Classical.choose_spec (hf _ _ hlt)

end Cslib
