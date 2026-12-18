/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Topology.ClopenBox
public import Mathlib.Topology.Instances.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.Tactic

/-!
# Continuous and abstract characters of a binary product

A continuous binary character is determined by its clopen kernel. In contrast, prescribing
arbitrary values on the coordinate unit vectors always extends to an abstract character.

## References

* Brian Conrad, Math 249B, *Profinite group cohomology*, Examples 2.5 and 3.5, pp. 3 and 6,
  <https://math.stanford.edu/~conrad/249BW09Page/handouts/profcohom.pdf>.
-/

namespace MathlibExt.NumberTheory

open TopologicalSpace

/-- **Continuous binary product characters are countable, abstract ones uncountable.**
Give the countable product of copies of the two-element field its product topology and the
coefficient field its discrete topology. The continuous additive characters are countably
infinite, whereas the abstract additive characters into the same field are uncountable.

Source: Brian Conrad, Math 249B, *Profinite group cohomology*, Example 2.5, p. 3
(with the trivial-action cohomological interpretation in Example 3.5, p. 6),
<https://math.stanford.edu/~conrad/249BW09Page/handouts/profcohom.pdf>. The source states
countability of the continuous characters; their infinitude is derived here. -/
public theorem binary_product_characters :
    let G := ℕ → ZMod 2
    let C := {f : G →+ ZMod 2 // Continuous f}
    Countable C ∧ Infinite C ∧ ¬ Countable (G →+ ZMod 2) := by
  classical
  intro G C
  let := Clopens.countable_iff_secondCountable (X := G) |>.mpr inferInstance
  let ker (f : C) : Clopens G := ⟨f.1 ⁻¹' {0}, (isClopen_discrete _).preimage f.2⟩
  have inj : Function.Injective ker := by
    intro f g e; apply Subtype.ext; ext x
    have h : (f.val x = 0) ↔ (g.val x = 0) := SetLike.ext_iff.mp e x
    have bin : ∀ z : ZMod 2, z=0 ∨ z=1 := by decide
    rcases bin (f.val x) with H|H <;> rcases bin (g.val x) with J|J <;> grind
  let pr (n : ℕ) : C := ⟨Pi.evalAddMonoidHom _ n,continuous_apply n⟩
  have pi : Function.Injective pr := by
    intro i j e; by_contra h
    have E := congrArg (fun f : C ↦ f.val (Pi.single i 1)) e
    change (Pi.single i 1 : G) i = (Pi.single i 1 : G) j at E; simp [Ne.symm h] at E
  refine ⟨inj.countable,Infinite.of_injective _ pi,fun hc ↦ ?_⟩
  let ι : (ℕ →₀ ZMod 2) →ₗ[ZMod 2] G := Finsupp.lcoeFun
  obtain ⟨r,hr⟩ := ι.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (fun _ _ h ↦ Finsupp.ext (congrFun h)))
  let extend (u : ℕ → ZMod 2) : G →+ ZMod 2 :=
    ((Finsupp.linearCombination _ u).comp r).toAddMonoidHom
  have mono : Function.Injective extend := by
    intro u v e; funext i
    have h := DFunLike.congr_fun e (ι (Finsupp.single i 1))
    change Finsupp.linearCombination _ u (r (ι _)) = Finsupp.linearCombination _ v (r (ι _)) at h
    have E := LinearMap.congr_fun hr (Finsupp.single i 1); change r (ι _)=_ at E
    simpa [E] using h
  have := mono.countable
  obtain ⟨f,hf⟩ := exists_surjective_nat (ℕ → ZMod 2)
  obtain ⟨i,hi⟩ := hf (fun n ↦ f n n + 1)
  have e := congrFun hi i; exact one_ne_zero (α := ZMod 2) (by simpa using e.symm)

end MathlibExt.NumberTheory
