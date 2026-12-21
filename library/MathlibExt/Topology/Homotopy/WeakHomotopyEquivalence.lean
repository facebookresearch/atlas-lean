/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
public import MathlibExt.Topology.Category.TopCat.ZerothHomotopy
public import MathlibExt.Topology.Homotopy.HomotopyGroupTrivial

/-!
# Cubical criteria for weak homotopy equivalences

The weak homotopy equivalence predicate on maps of spaces is stated using paths and loop
representatives. It is equivalent to bijectivity on path components together with bijectivity
of the induced homomorphisms in positive degree. For a nonempty source one can instead test
the cubical maps in all degrees at every basepoint. An empty source needs a separate test.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.1, p. 340
  (the degree-zero cube), p. 342 (induced maps), and “CW Approximation”, p. 352 (weak homotopy
  equivalences). Page numbers here are those of that edition.
-/

public section

open Topology HomotopyGroup

universe u
variable {X Y : TopCat.{u}}

namespace MathlibExt.AlgebraicGeometry.SimplicialDerivedModels

/-- **Quotient-set criterion for a weak homotopy equivalence.** A continuous map $f:X\to Y$
is a weak homotopy equivalence if and only if it induces a bijection on path components and,
for each $x\in X$ and $n\ge1$, a bijective homomorphism $\pi_n(X,x)\to\pi_n(Y,f(x))$.
The condition on components applies even when $X$ has no basepoint.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 340 and 352 (path components and weak homotopy equivalences). -/
theorem isWeakHomotopyEquivalence_iff_bijective (f : X ⟶ Y) :
    IsWeakHomotopyEquivalence f ↔ Function.Bijective (TopCat.zerothHomotopyMap f) ∧
      ∀ (x : X) (n : ℕ), Function.Bijective (mapOfEqMonoidHom (N := Fin (n + 1)) f.hom
        (x := x) rfl) := by
  constructor
  · rintro ⟨hs, hi, hg⟩
    constructor
    · constructor
      · intro a b he
        obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
        obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective b
        have h : ZerothHomotopy.mk (f x) = .mk (f z) := he
        exact Quotient.sound (hi x z (Quotient.exact h))
      · intro b
        obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective b
        obtain ⟨x, hx⟩ := hs y
        exact ⟨.mk x, Quotient.sound hx⟩
    · intro x n
      obtain ⟨hs', hi'⟩ := hg (n + 1) (Nat.succ_pos _) x
      constructor
      · rintro ⟨a⟩ ⟨b⟩ h
        exact hi' a b h
      · rintro ⟨b⟩
        obtain ⟨a, ha⟩ := hs' b
        exact ⟨loopClass _ x a, ha⟩
  · rintro ⟨h₀, hn⟩
    refine ⟨?_, ?_, ?_⟩
    · intro y
      obtain ⟨a, ha⟩ := h₀.surjective (.mk y)
      obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
      exact ⟨x, Quotient.exact (show ZerothHomotopy.mk (f x) = .mk y from ha)⟩
    · intro x x' h
      apply Quotient.exact (h₀.injective (a₁ := .mk x) (a₂ := .mk x') _)
      exact Quotient.sound h
    · rintro (_ | n) h x
      · exact (Nat.lt_irrefl _ h).elim
      constructor
      · intro a
        obtain ⟨q, hq⟩ := (hn x n).surjective (loopClass _ (f x) a)
        obtain ⟨p, rfl⟩ := Quotient.exists_rep q
        exact ⟨p, hq⟩
      · intro a b he
        exact (hn x n).injective (a₁ := loopClass _ x a) (a₂ := loopClass _ x b) he

/-- **Naturality in degree zero.** Via the identification of zero-dimensional cubical classes
with path components, postcomposition by $f:X\to Y$ takes the component of $x$ to the component
of $f(x)$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 340 (degree zero) and p. 342 (postcomposition). -/
theorem pi0EquivZerothHomotopy_mapOfEq (f : X ⟶ Y) (x : X) (a : π_ 0 X x) :
    pi0EquivZerothHomotopy (mapOfEq f.hom rfl a) =
      TopCat.zerothHomotopyMap f (pi0EquivZerothHomotopy a) := by
  induction a using Quotient.inductionOn with | h p => rfl

private theorem pi0_bijective_iff (f : X ⟶ Y) (x : X) :
    Function.Bijective (mapOfEq (N := Fin 0) f.hom (x := x) rfl) ↔
      Function.Bijective (TopCat.zerothHomotopyMap f) := by
  let e : π_ 0 X x ≃ ZerothHomotopy X := pi0EquivZerothHomotopy
  let d : π_ 0 Y (f x) ≃ ZerothHomotopy Y := pi0EquivZerothHomotopy
  have h : d ∘ mapOfEq f.hom rfl = TopCat.zerothHomotopyMap f ∘ e :=
    funext (pi0EquivZerothHomotopy_mapOfEq f x)
  rw [← Function.Bijective.of_comp_iff' d.bijective, h,
    Function.Bijective.of_comp_iff _ e.bijective]

/-- **Testing in all cubical degrees.** For a nonempty source, $f:X\to Y$ is a weak homotopy
equivalence if and only if, at every $x\in X$, it induces a bijection on based cubical homotopy
classes in each degree $n\ge0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 340 and 352. -/
theorem isWeakHomotopyEquivalence_iff_forall_pi [Nonempty X] (f : X ⟶ Y) :
    IsWeakHomotopyEquivalence f ↔ ∀ (x : X) (n : ℕ),
      Function.Bijective (mapOfEq (N := Fin n) f.hom (x := x) rfl) := by
  rw [isWeakHomotopyEquivalence_iff_bijective]
  constructor
  · rintro ⟨h₀, h⟩ x (_ | n)
    · exact (pi0_bijective_iff f x).mpr h₀
    · exact h x n
  · intro h
    exact ⟨(pi0_bijective_iff f (Classical.arbitrary X)).mp (h _ 0), fun x n ↦ h x (n + 1)⟩

/-- **Weak homotopy equivalence out of the empty space.** For an empty space $X$, a map
$f:X\to Y$ is a weak homotopy equivalence if and only if $Y$ is empty.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 340 and 352, for the path-component criterion used here. -/
theorem isWeakHomotopyEquivalence_iff_isEmpty [IsEmpty X] (f : X ⟶ Y) :
    IsWeakHomotopyEquivalence f ↔ IsEmpty Y := by
  constructor
  · intro h
    exact ⟨fun y ↦ by obtain ⟨x, _⟩ := h.1 y; exact isEmptyElim x⟩
  · intro hy
    exact ⟨fun y ↦ isEmptyElim y, fun x ↦ isEmptyElim x, fun _ _ x ↦ isEmptyElim x⟩

end MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
