/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SurfaceWord.Commutators

/-!
# Images of marked surface boundary words

A homomorphism out of the free group of handles amounts to a choice of two elements
per handle. The distinction between a free boundary word and its image is essential:
identifying generators can shorten the image all the way to the empty word.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §3.3, Exercises 11–12, printed p. 258.
-/

public noncomputable section

open scoped commutatorElement
open MathlibExt.GroupTheory.CommutatorWidthRatioKourovka16Problem8Wanted (IsProductOfCommutators)

namespace AlgebraicTopology.SurfaceWord

variable {G H : Type*} [Group G] [Group H]

private lemma map_bounded (f : G →* H) {m : ℕ} {x : G} (h : IsProductOfCommutators m x) :
    IsProductOfCommutators m (f x) := by
  obtain ⟨l, hl, rfl⟩ := h
  refine ⟨l.map (fun p => (f p.1, f p.2)), by simpa using hl, ?_⟩
  simp [map_list_prod, List.map_map, Function.comp_def]

/-- **The values of a surface boundary word are exactly the bounded commutator products.**
In any group $G$, an element is the image of the standard free boundary word of genus
$g$ under a homomorphism to $G$ if and only if it is a product of at most $g$
commutators. No surjectivity is required of the homomorphism.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.3, Exercise 12, p. 258, for the length of the free surface word. The characterization
of its values in arbitrary groups is derived here. -/
theorem exists_boundary_image_iff (g : ℕ) (x : G) :
    (∃ f : FreeGroup (Labels g) →* G, f (boundary g) = x) ↔ IsProductOfCommutators g x := by
  constructor
  · rintro ⟨f, rfl⟩; exact map_bounded f ((boundary_iff g g).2 le_rfl)
  · rintro ⟨l, le, prod⟩
    let pad := l ++ List.replicate (g - l.length) ((1, 1) : G × G)
    have len : pad.length = g := by simp [pad]; omega
    let pair (i : Fin g) := pad.get (i.cast len.symm)
    have enum : List.ofFn pair = pad :=
      (List.ofFn_congr len pad.get).symm.trans (List.ofFn_get _)
    let e : Labels g → G := fun ⟨i, b⟩ => if b then (pair i).2 else (pair i).1
    refine ⟨FreeGroup.lift e, ?_⟩
    rw [boundary_eq, map_list_prod, List.map_ofFn]
    have eq : (FreeGroup.lift e) ∘ (fun i : Fin g =>
        ⁅FreeGroup.of (i, false), FreeGroup.of (i, true)⁆) =
        (fun p : G × G => ⁅p.1, p.2⁆) ∘ pair := by
      funext i; simp [e, map_commutatorElement]
    rw [eq, ← List.map_ofFn, enum]; simpa [pad, commutatorElement_def] using prod

/-- **Marked boundary words map to one another exactly when genus does not increase.**
For the free groups of the source and target handles, a homomorphism sends the genus-$g$
boundary word exactly to the genus-$h$ boundary word if and only if $h\le g$.
This is a statement about marked words, before imposing either word as a relation.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.3, Exercise 12, p. 258, for the commutator-length obstruction. The equivalence for
boundary-preserving free-group homomorphisms is derived here. -/
theorem boundary_map_iff (g h : ℕ) :
    (∃ f : FreeGroup (Labels g) →* FreeGroup (Labels h), f (boundary g) = boundary h) ↔ h ≤ g :=
  (exists_boundary_image_iff g _).trans (boundary_iff h g)

/-- **Distinct generator labels preserve the exact commutator length of a surface word.**
In a free group on any alphabet containing $2g$ distinct designated letters, the
product of their $g$ consecutive paired commutators has length $g$, even when the
commutator factors may involve letters outside the designated set.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.3, Exercise 12, p. 258, for a basis consisting of the marked letters. The extension
to an alphabet with additional letters is derived here. -/
theorem relabel_iff {α : Type*} (g m : ℕ) (e : Labels g ↪ α) :
    IsProductOfCommutators m (FreeGroup.map e (boundary g)) ↔ g ≤ m := by
  classical
  let r := FreeGroup.lift (Function.extend e FreeGroup.of (fun _ : α => (1 : FreeGroup (Labels g))))
  have sec : r.comp (FreeGroup.map e) = MonoidHom.id _ := by
    ext a; simp [r, Function.Injective.extend_apply e.injective]
  constructor
  · intro h; have k := map_bounded r h
    rw [← MonoidHom.comp_apply, sec] at k; exact (boundary_iff g m).1 k
  · intro h; exact map_bounded _ ((boundary_iff g m).2 h)

end AlgebraicTopology.SurfaceWord
