/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.Adjoin.FG

/-!
# Linear groups over commutative Noetherian rings are equationally Noetherian

A group `G` is equationally Noetherian if every system of equations over `G` in finitely many
unknowns has the same solutions in `G` as one of its finite subsystems. An equation in the unknowns
`X` is an element `w` of the free product `Monoid.Coprod G (FreeGroup X)`, so its coefficients lie
in `G`. Its value `w(x)` at `x : X → G` is its image under
`Monoid.Coprod.lift (MonoidHom.id G) (FreeGroup.lift x)`, and `x` is a solution if `w(x) = 1`.

## Main result

* `equationallyNoetherian_of_injective_generalLinearGroup`: a group with an injective homomorphism
  to `GL ι R`, where `R` is a commutative Noetherian ring and `ι` is finite, is equationally
  Noetherian.

## References

* G. Baumslag, A. Myasnikov and V. Remeslennikov, *Algebraic geometry over groups I. Algebraic sets
  and ideal theory*, J. Algebra, 1999, Theorem B1 (not read; unverified)
-/

public section

namespace MathlibExt.GroupTheory

open Monoid (Coprod)

variable {G R ι X : Type*} [Group G] [CommRing R] [Fintype ι] [DecidableEq ι]

/-- The entry `(i, j)` of the matrix of `w(x)`, as a function of the assignment `x`. -/
private def entry (φ : G →* GL ι R) (w : Coprod G (FreeGroup X)) (i j : ι) : (X → G) → R :=
  fun x => (φ (Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) w) : Matrix ι ι R) i j

/-- The functions of the assignment `x` that are polynomials over `R` in the entries of the
matrices of the `x t` and of their inverses. -/
private def polynomialFunctions (φ : G →* GL ι R) (X : Type*) : Subalgebra R ((X → G) → R) :=
  Algebra.adjoin R (Set.range fun p : (X × Bool) × ι × ι =>
    entry φ (Coprod.inr (FreeGroup.mk [p.1])) p.2.1 p.2.2)

private theorem entry_mem (φ : G →* GL ι R) (w : Coprod G (FreeGroup X)) (i j : ι) :
    entry φ w i j ∈ polynomialFunctions φ X := by
  have mul (v w : Coprod G (FreeGroup X)) (hv : ∀ i j, entry φ v i j ∈ polynomialFunctions φ X)
      (hw : ∀ i j, entry φ w i j ∈ polynomialFunctions φ X) (i j : ι) :
      entry φ (v * w) i j ∈ polynomialFunctions φ X := by
    have h : entry φ (v * w) i j = ∑ k, entry φ v i k * entry φ w k j := by
      ext x
      simp [entry, Matrix.mul_apply]
    exact h ▸ Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (hv i k) (hw k j)
  have const (g : G) (i j : ι) :
      entry φ (Coprod.inl g : Coprod G (FreeGroup X)) i j ∈ polynomialFunctions φ X := by
    have h : entry φ (Coprod.inl g : Coprod G (FreeGroup X)) i j =
        algebraMap R _ ((φ g : Matrix ι ι R) i j) := by
      ext x
      simp [entry]
    exact h ▸ Subalgebra.algebraMap_mem _ _
  induction w using Coprod.induction_on generalizing i j with
  | inl g => exact const g i j
  | inr u =>
    induction u generalizing i j with
    | one => simpa using const 1 i j
    | of t => exact Algebra.subset_adjoin ⟨((t, true), i, j), rfl⟩
    | inv_of t _ => exact Algebra.subset_adjoin ⟨((t, false), i, j), rfl⟩
    | mul u v hu hv => exact map_mul (Coprod.inr (M := G)) u v ▸ mul _ _ hu hv i j
  | mul v w hv hw => exact mul v w hv hw i j

/-- **Linear groups over commutative Noetherian rings are equationally Noetherian.** Let $G$ be a
group with an injective homomorphism to $\mathrm{GL}_\iota(R)$, where $\iota$ is a finite set and
$R$ is a commutative Noetherian ring; for example, $G$ may be a subgroup of $\mathrm{GL}_m(R)$ or of
$\mathrm{SL}_m(R)$. Let $X$ be a finite set of unknowns. An equation over $G$ in these unknowns is
an element $w$ of the free product $G * F(X)$ of $G$ with the free group on $X$. A family
$x = (x_t)_{t \in X}$ of elements of $G$ is a solution of $w$ if the homomorphism $G * F(X) \to G$
that is the identity on $G$ and sends each unknown $t$ to $x_t$ maps $w$ to $1$. Then every set $S$
of equations over $G$ in the unknowns $X$, finite or infinite, has a finite subset $S_0$ such that
the common solutions of the equations in $S_0$ are exactly the common solutions of the equations in
$S$. Groups with this property for every finite $X$ are called equationally Noetherian.

Source: G. Baumslag, A. Myasnikov and V. Remeslennikov, *Algebraic geometry over groups I. Algebraic
sets and ideal theory*, J. Algebra, 1999, Theorem B1 (not read; unverified). -/
theorem equationallyNoetherian_of_injective_generalLinearGroup [IsNoetherianRing R] [Finite X]
    (φ : G →* GL ι R) (hφ : Function.Injective φ) (S : Set (Coprod G (FreeGroup X))) :
    ∃ S₀ ⊆ S, S₀.Finite ∧
      {x : X → G | ∀ w ∈ S₀, Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) w = 1} =
        {x : X → G | ∀ w ∈ S, Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) w = 1} := by
  classical
  have : IsNoetherianRing (polynomialFunctions φ X) :=
    isNoetherianRing_of_fg (Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, rfl⟩)
  -- the entries of `w(x) - 1`, which all vanish exactly when `x` is a solution of `w`
  let e (p : Coprod G (FreeGroup X) × ι × ι) : polynomialFunctions φ X :=
    ⟨entry φ p.1 p.2.1 p.2.2, entry_mem φ _ _ _⟩ -
      algebraMap R _ ((1 : Matrix ι ι R) p.2.1 p.2.2)
  have he (p : Coprod G (FreeGroup X) × ι × ι) (x : X → G) : (e p : (X → G) → R) x =
      (φ (Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) p.1) : Matrix ι ι R) p.2.1 p.2.2 -
        (1 : Matrix ι ι R) p.2.1 p.2.2 := rfl
  -- finitely many of them, coming from finitely many equations, generate the same ideal
  obtain ⟨T, hTS, hT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset
    (R := polynomialFunctions φ X) (e '' (S ×ˢ Set.univ))).mp (IsNoetherian.noetherian _)
  obtain ⟨P, hPS, rfl⟩ := Finset.subset_set_image_iff.mp hTS
  have hPS' : Prod.fst '' (P : Set (Coprod G (FreeGroup X) × ι × ι)) ⊆ S := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hPS hp).1
  refine ⟨_, hPS', P.finite_toSet.image _, Set.Subset.antisymm (fun x hx w hw => ?_)
    fun x hx w hw => hx w (hPS' hw)⟩
  -- the ideal is contained in the kernel of the evaluation at `x`
  have hker : Submodule.span (polynomialFunctions φ X) (e '' (S ×ˢ Set.univ)) ≤
      RingHom.ker ((Pi.evalRingHom (fun _ => R) x).comp (polynomialFunctions φ X).subtype) := by
    rw [hT, Submodule.span_le, Finset.coe_image]
    rintro _ ⟨p, hp, rfl⟩
    have h1 : Coprod.lift (MonoidHom.id G) (FreeGroup.lift x) p.1 = 1 := hx _ ⟨p, hp, rfl⟩
    exact (he p x).trans (by rw [h1, map_one, Units.val_one, sub_self])
  refine hφ (Units.ext (Matrix.ext fun i j => ?_))
  rw [map_one]
  exact sub_eq_zero.mp (hker (Submodule.subset_span ⟨(w, i, j), ⟨hw, trivial⟩, rfl⟩))

end MathlibExt.GroupTheory
