/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.ParallelMaps.Matrix
import Mathlib.Tactic

/-!
# The homotopy-coequalizer exact sequence in singular homology
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology TopPair
namespace HomotopyCoequalizer
universe u
variable {X Y : TopCat.{u}} (f g : X ⟶ Y) (R : AddCommGrpCat.{u}) (n : ℤ)

private abbrev chartW := (overlapIso f g R n).addCommGroupIsoToAddEquiv
private abbrev chartP := (pieceIso f g R n).addCommGroupIsoToAddEquiv
private abbrev k := (mvB f g R n).hom.comp (chartP f g R n).toAddMonoidHom
private abbrev d := (chartW f g R (n - 1)).symm.toAddMonoidHom.comp (mvD f g R n).hom

/-- **The connecting map reads the first end of the Mayer–Vietoris boundary.** For the
cylinder with its two ends attached, take a singular homology class in degree $n$, apply
the boundary of the collar cover, split the overlap into its two copies of the source, and
read the time-zero component. This gives the map to $H_{n-1}(X)$, with the time-zero minus
time-one convention and arbitrary abelian coefficients.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.48, printed p. 151, for the connecting map and
signed end convention. The collar readout is derived here. -/
@[no_expose] def boundary : AZ f g R n →+ A X R (n - 1) :=
  Cancellation.cut (d f g R n)

-- Pointwise form of exactness transport along an additive isomorphism of diagrams.
lemma transport {A B C A₀ B₀ C₀ : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup A₀] [AddCommGroup B₀] [AddCommGroup C₀]
    {s : A →+ B} {t : B →+ C} {s₀ : A₀ →+ B₀} {t₀ : B₀ →+ C₀}
    (i : A ≃+ A₀) (j : B ≃+ B₀) (k : C ≃+ C₀)
    (hs : ∀ x, s₀ (i x) = j (s x)) (ht : ∀ y, t₀ (j y) = k (t y))
    (ex : Function.Exact s₀ t₀) : Function.Exact s t :=
  (AddMonoidHom.exact_iff_of_surjective_of_bijective_of_injective s t s₀ t₀
    i.toAddMonoidHom j.toAddMonoidHom k.toAddMonoidHom (AddMonoidHom.ext hs)
    (AddMonoidHom.ext ht) i.surjective j.bijective k.injective).mpr ex

private lemma signed_rows :
    Function.Exact (Cancellation.sides (induced f R n) (induced g R n)) (k f g R n) ∧
    Function.Exact (k f g R n) (d f g R n) ∧
    Function.Exact (d f g R n)
      (Cancellation.sides (induced f R (n - 1)) (induced g R (n - 1))) := by
  have mv := HomologyTheoryData.IsExact.exact_mayerVietorisSequence (theory R) n (cover f g)
  have e₀ : Function.Exact (mvA f g R n) (mvB f g R n) :=
    (ShortComplex.ab_exact_iff_function_exact _).mp (mv.exact 0)
  have e₁ : Function.Exact (mvB f g R n) (mvD f g R n) :=
    (ShortComplex.ab_exact_iff_function_exact _).mp (mv.exact 1)
  have e₂ : Function.Exact (mvD f g R n) (mvA f g R (n - 1)) :=
    (ShortComplex.ab_exact_iff_function_exact _).mp (mv.exact 2)
  have mc (m : ℤ) (x : A X R m × A X R m) := matrix_read f g R m x.1 x.2
  have bd (z : AZ f g R n) : mvD f g R n z = chartW f g R (n - 1) (d f g R n z) :=
    ((chartW f g R (n - 1)).apply_symm_apply _).symm
  exact ⟨transport (chartW f g R n) (chartP f g R n) (AddEquiv.refl _) (mc n) (fun _ => rfl) e₀,
    transport (chartP f g R n) (AddEquiv.refl _) (chartW f g R (n - 1)) (fun _ => rfl) bd e₁,
    transport (AddEquiv.refl _) (chartW f g R (n - 1)) (chartP f g R (n - 1)) bd (mc _) e₂⟩

/-- **The two overlap coordinates of a connecting class have opposite signs.** In the
collar cover of the glued cylinder, the Mayer–Vietoris boundary of $z$ has coordinates
$(v,-v)$, where $v$ is the time-zero readout used in the homotopy-coequalizer sequence.
This fixes which component is recorded and does not identify two different boundary
conventions without a comparison map.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.48, printed p. 151, for the signed pair of end
classes. The marked open-cover readout is derived here. -/
lemma boundary_pair (z : AZ f g R n) : (overlapIso f g R (n - 1)).inv (mvD f g R n z) =
    (boundary f g R n z, -boundary f g R n z) := by
  let v := d f g R n z
  have hz := (signed_rows f g R n).2.2.apply_apply_eq_zero z
  have h : -(v.1 + v.2) = 0 := congrArg Prod.snd hz
  have e : v.2 = -v.1 := eq_neg_of_add_eq_zero_right (neg_eq_zero.mp h)
  exact Prod.ext rfl e

/-- **Long exact homology sequence of the homotopy coequalizer.** Let $Z$ be formed by
attaching the ends of the cylinder on $X$ to $Y$ using $f$ at time zero and $g$ at time one.
For every abelian coefficient group and every integer $n$, the sequence
$H_n(X)\to H_n(Y)\to H_n(Z)\to H_{n-1}(X)\to H_{n-1}(Y)$ is exact at its three interior
terms. The outer maps are $f_*-g_*$, and the map out of $H_n(Y)$ is induced by the target
inclusion. Negative-degree singular homology is zero. No connectedness or CW structure is needed.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.48, printed pp. 151–152, for the integral sequence.
The arbitrary-coefficient form using the ordered collar cover is derived here. -/
theorem exact_sequence :
    Function.Exact (induced f R n - induced g R n) ((H R n).map (j f g)) ∧
    Function.Exact ((H R n).map (j f g)) (boundary f g R n) ∧
    Function.Exact (boundary f g R n) (induced f R (n - 1) - induced g R (n - 1)) := by
  obtain ⟨ha,hb,hc⟩ := signed_rows f g R n
  have h : Cancellation.inc (k f g R n) = ((H R n).map (j f g)).hom :=
    AddMonoidHom.ext (target_read f g R n)
  have e₀ := Cancellation.exact_at_target _ _ _ ha
  have e₁ := Cancellation.exact_at_union _ _ _ _ _ _ ha hb hc
  rw [h] at e₀ e₁; exact ⟨e₀,e₁,Cancellation.exact_at_source _ _ _ hc⟩

end HomotopyCoequalizer
