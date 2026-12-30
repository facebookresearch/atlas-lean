/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Internal.MotivicCentres
public import MathlibExt.AlgebraicGeometry.Internal.MotivicChartResidue
public import MathlibExt.AlgebraicGeometry.Internal.MotivicSeparation

/-!
# Coordinates on a ruled centre

For a prime centre ideal `P`, its affine coordinates and the ruling coordinate generate
`RuledField P`. To test independence, specialise the centre coordinates over algebraically closed
extensions.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic

namespace Centre

open MvPolynomial IntermediateField

variable {k τ : Type} [Field k]

/-- The polynomial ring of a centre with one distinguished parameter. -/
abbrev RingOf (k τ : Type) [Field k] := CoordRing k (Option τ)

variable (P : Ideal (RingOf k τ))

private def lineMap : Polynomial (RingOf k τ ⧸ P) →ₐ[k] RuledField P :=
  IsScalarTower.toAlgHom k (Polynomial (RingOf k τ ⧸ P)) (RuledField P)

private theorem lineMap_injective : Function.Injective (lineMap P) :=
  IsFractionRing.injective (Polynomial (RingOf k τ ⧸ P)) (RuledField P)

/-- The homomorphism taking a polynomial to its value on the ruled centre. -/
def coordMap : RingOf k τ →ₐ[k] RuledField P :=
  (IsScalarTower.toAlgHom k (RingOf k τ ⧸ P) (RuledField P)).comp (Ideal.Quotient.mkₐ k P)

/-- The distinguished parameter. -/
def param : RuledField P := coordMap P (X (.inr none))

/-- The ruling coordinate, followed by the remaining fixed coordinates. -/
def extra : Option τ → RuledField P
  | none => IsScalarTower.toAlgHom k (Polynomial (RingOf k τ ⧸ P)) (RuledField P) Polynomial.X
  | some j => coordMap P (X (.inr (some j)))

private theorem coord_eq (f : RingOf k τ) :
    coordMap P f = lineMap P (Polynomial.C (Ideal.Quotient.mk P f)) :=
  IsScalarTower.algebraMap_apply (RingOf k τ ⧸ P) (Polynomial (RingOf k τ ⧸ P))
    (RuledField P) (Ideal.Quotient.mk P f)

/-- The kernel is the ideal defining the centre. -/
theorem coord_zero (f : RingOf k τ) : coordMap P f = 0 ↔ f ∈ P := by
  rw [coord_eq, map_eq_zero_iff _ (lineMap_injective P), Polynomial.C_eq_zero,
    Ideal.Quotient.eq_zero_iff_mem]

variable [P.IsPrime]

/-- For prime `P`, an intermediate field containing all the centre coordinates and the ruling
coordinate is `RuledField P`. -/
theorem generate (L : IntermediateField k (RuledField P))
    (h₀ : coordMap P (X (.inl 0)) ∈ L) (h₁ : coordMap P (X (.inl 1)) ∈ L)
    (h₂ : coordMap P (X (.inl 2)) ∈ L) (ht : param P ∈ L) (hz : ∀ j, extra P j ∈ L) : L = ⊤ := by
  let A := RingOf k τ ⧸ P
  let i := lineMap P
  have hx (j : Vars (Option τ)) : coordMap P (X j) ∈ L := by
    rcases j with j | (_ | j)
    · fin_cases j; exacts [h₀, h₁, h₂]
    · exact ht
    · exact hz (some j)
  have hr (p : RingOf k τ) : coordMap P p ∈ L := by
    induction p using MvPolynomial.induction_on with
    | C c => rw [show coordMap P (C c) = _ from (coordMap P).commutes c]; exact L.algebraMap_mem _
    | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
    | mul_X p j hp => rw [map_mul]; exact L.mul_mem hp (hx _)
  have hc (a : A) : i (Polynomial.C a) ∈ L := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (coord_eq P p) ▸ hr p
  have hp (p : Polynomial A) : i p ∈ L := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact L.mul_mem (hc c) (pow_mem (show i Polynomial.X ∈ L from hz none) n)
  apply top_unique
  intro x _
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (Polynomial A) x
  exact L.div_mem (hp p) (hp q)

/-- A test allowing every individually transcendental first coordinate and parameter, and arbitrary
remaining coordinates, over every algebraically closed extension. -/
def Test (P : Ideal (RingOf k τ)) (p : RingOf k τ) : Prop :=
  ∀ (L : Type) [_f : Field L] [_a : Algebra k L] [_c : IsAlgClosed L] (x t : L) (z : τ → L),
    Transcendental k x → Transcendental k t → ∃ j : RingOf k τ →ₐ[k] L,
      P ≤ RingHom.ker j ∧ j p = x ∧ j (X (.inr none)) = t ∧ ∀ l, j (X (.inr (some l))) = z l

/-- Independence follows by lifting a generic tuple through the chart. -/
theorem independent {p : RingOf k τ} (h : Test P p) :
    AlgebraicIndependent k (parameters (coordMap P p) (param P) (extra P)) := by
  let ι := Option (Option (Option τ))
  let A := RingOf k τ ⧸ P
  let V := MvPolynomial ι k
  let F := FractionRing V
  let L := AlgebraicClosure F
  let i := IsScalarTower.toAlgHom k V F
  let j := IsScalarTower.toAlgHom k F L
  let v := j ∘ i ∘ X
  have hv : AlgebraicIndependent k v := ((algebraicIndependent_X ι k).map' (f := i)
    (IsFractionRing.injective V F)).map' (f := j) j.injective
  obtain ⟨g, hg, hx, ht, hz⟩ := h L (v none) (v (some none))
    (fun l => v (some (some (some l)))) (hv.transcendental _) (hv.transcendental _)
  let G : A →ₐ[k] L := Ideal.Quotient.liftₐ P g hg
  let H : Polynomial A →ₐ[k] L := Polynomial.aevalTower G (v (some (some none)))
  let f := lineMap P
  let q (p : RingOf k τ) : Polynomial A := Polynomial.C (Ideal.Quotient.mk P p)
  have hq (p : RingOf k τ) : H (q p) = g p := Polynomial.aevalTower_C ..
  have hq' (p : RingOf k τ) : f (q p) = coordMap P p := (coord_eq P p).symm
  let Z : Option τ → Polynomial A := fun l => l.elim Polynomial.X (fun b => q (X (.inr (some b))))
  let w := parameters (q p) (q (X (.inr none))) Z
  have hw : H ∘ w = v := by
    funext a
    rcases a with _ | (_ | (_ | l))
    · exact (hq p).trans hx
    · exact (hq _).trans ht
    · exact Polynomial.aevalTower_X ..
    · exact (hq _).trans (hz l)
  have hw' : f ∘ w = parameters (coordMap P p) (param P) (extra P) := by
    funext a
    rcases a with _ | (_ | (_ | l))
    · exact hq' p
    · exact hq' (X (.inr none))
    · rfl
    · exact hq' (X (.inr (some l)))
  rw [← hw']
  have hf : Function.Injective f := lineMap_injective P
  refine independent_at_generic (g := H) ?_ w (by rwa [hw])
  rw [(RingHom.injective_iff_ker_eq_bot f).mp hf]
  exact bot_le

end Centre

end MathlibExt.AlgebraicGeometry.MotivicInvariantsWanted.MotivicInvariants.Internal.Quintic
