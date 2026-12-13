/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.IntervalTensor.Assembly
import Mathlib.Tactic

/-!
# The correspondence between interval-tensor maps and homotopies
-/

@[expose] public noncomputable section
open CategoryTheory HomologicalComplex
namespace ChainComplex.IntervalTensor
universe u
variable {R : Type u} [CommRing R] {C D : ChainComplex (ModuleCat.{u} R) ℕ}

private lemma endpoint_assemble {f₀ f₁ : C ⟶ D} (h : Homotopy f₁ f₀) (v : Bool) :
    endpoint C v ≫ assemble h = if v then f₁ else f₀ := by
  apply HomologicalComplex.hom_ext; intro n
  rw [HomologicalComplex.comp_f, endpoint_f, vertex_assemble]; cases v <;> rfl

private def ends (g : tensor R C ⟶ D) := (endpoint C false ≫ g, endpoint C true ≫ g)

private def extract (g : tensor R C ⟶ D) {p : (C ⟶ D) × (C ⟶ D)} (hg : ends g = p) :
    Homotopy p.2 p.1 where
  hom i j := (track C).hom i j ≫ g.f j
  zero i j e := by rw [(track C).zero i j e, Limits.zero_comp]
  comm i := by
    subst p
    exact ((track C).compRight g).comm i

/-- **Maps from the interval tensor with prescribed endpoints are equivalent to homotopies.**
Fix two chain maps $f_0,f_1:C\to D$ of nonnegative complexes of modules over a commutative ring.
Chain maps $I\otimes C\to D$ restricting to these two maps correspond bijectively to the
individual chain homotopies with $dH+Hd=f_1-f_0$. This is a bijection of data, not a criterion
for the existence of some homotopy.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 2, printed p. 280, for integral chain complexes. The fixed-endpoint form over a
commutative ring is derived here. -/
@[no_expose] def fixedEquiv (p : (C ⟶ D) × (C ⟶ D)) :
    {g : tensor R C ⟶ D // (endpoint C false ≫ g, endpoint C true ≫ g) = p} ≃ Homotopy p.2 p.1 where
  toFun g := extract g.val g.property
  invFun h := ⟨assemble h, Prod.ext (endpoint_assemble h false) (endpoint_assemble h true)⟩
  left_inv := by
    intro ⟨g, eq⟩; subst p; apply Subtype.ext; apply HomologicalComplex.hom_ext; intro n
    change (assemble (extract g (p := ends g) rfl)).f n = g.f n
    apply degree_ext C
    · intro v; rw [vertex_assemble]; cases v <;> rfl
    · intro j e; cases e; rw [eqToHom_refl, Category.id_comp, Category.id_comp, edge_assemble]
      change (track C).hom j (j + 1) ≫ g.f (j + 1) = _; rw [track_succ]
  right_inv h := by
    apply Homotopy.ext; funext i j
    by_cases e : i + 1 = j
    · subst e; change (track C).hom i (i + 1) ≫ (assemble h).f (i + 1) = _
      rw [track_succ, edge_assemble]
    · change (track C).hom i j ≫ (assemble h).f j = h.hom i j
      rw [(track C).zero i j e, h.zero i j e, Limits.zero_comp]

/-- **A chain map from the interval tensor is precisely two endpoint maps and a homotopy.**
For nonnegative chain complexes of modules over a commutative ring, a map $g:I\otimes C\to D$
records the restrictions $f_i(c)=g(v_i\otimes c)$ and the homotopy $H(c)=g(e\otimes c)$.
Conversely these data specify $g$ uniquely. The integral statement takes the coefficient ring
to be $\mathbb Z$.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 2, printed p. 280. The coefficient-ring version is derived here. -/
@[no_expose] def correspondence : (tensor R C ⟶ D) ≃ Σ p : (C ⟶ D) × (C ⟶ D), Homotopy p.2 p.1 :=
  (Equiv.sigmaFiberEquiv ends).symm.trans (Equiv.sigmaCongrRight fixedEquiv)

lemma correspondence_ends (g : tensor R C ⟶ D) :
    (correspondence g).1 = (endpoint C false ≫ g, endpoint C true ≫ g) := by rfl

lemma correspondence_edge (g : tensor R C ⟶ D) (n : ℕ) :
    (correspondence g).2.hom n (n + 1) = edge C n ≫ g.f (n + 1) := by
  change (track C).hom n (n + 1) ≫ g.f (n + 1) = _; rw [track_succ]

lemma correspondence_symm {f₀ f₁ : C ⟶ D} (h : Homotopy f₁ f₀) :
    correspondence.symm ⟨(f₀, f₁), h⟩ = assemble h := by rfl

end ChainComplex.IntervalTensor
