/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.Cofibration
public import Mathlib.Topology.Homotopy.Equiv

/-!
# Homotopy inverses relative to a common subspace

Homotopy extension allows the inverse and the two inverse homotopies of a homotopy equivalence to
be chosen relative to an identified subspace. In particular, a cofibration which is a homotopy
equivalence admits a deformation retraction.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), Chapter 0,
  Proposition 0.19 and Corollary 0.20, p. 16; proof of Proposition 0.19, p. 17.
  Page numbers here are those of that edition.
-/

@[expose] public section

open Set ContinuousMap
open scoped unitInterval

universe u

namespace Set.HasHomotopyExtensionProperty

variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {A : Set X} {B : Set Y}

-- The time coordinate of a path followed backwards and then forwards.
private def foldTime (t : I) : I := ⟨|2 * (t : ℝ) - 1|,
  abs_nonneg _, abs_le.mpr ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩

private theorem foldTime_zero : foldTime 0 = 1 := Subtype.ext (by norm_num [foldTime])
private theorem foldTime_one : foldTime 1 = 1 := Subtype.ext (by norm_num [foldTime])

-- On A the given homotopy retraces one path. Shrink that backtrack to its endpoint and use HEP
-- with target C(I, Z) to extend the resulting square. The other three edges now fix A.
private theorem straighten_backtrack (hA : A.HasHomotopyExtensionProperty.{u, u})
    {f g : C(X, Z)} (K : f.Homotopy g) (L : C(I × A, Z))
    (hK : ∀ t (a : A), K (t, a.val) = L (foldTime t, a)) : f.HomotopicRel g A := by
  let k : C(X, C(I, Z)) := (K.toContinuousMap.comp ⟨Prod.swap, continuous_swap⟩).curry
  let square : C(I × A, C(I, Z)) := (⟨fun p : (I × A) × I ↦ L (max p.1.1 (foldTime p.2), p.1.2),
    by unfold foldTime; fun_prop⟩ : C((I × A) × I, Z)).curry
  obtain ⟨E, e₀, eA⟩ := hA _ k square (by
    intro a; ext t
    change L (max 0 (foldTime t), a) = K (t, a.val)
    rw [max_eq_right (show (0 : I) ≤ foldTime t from bot_le)]; exact (hK t a).symm)
  have e_start (t : I) (x : X) : E (0, x) t = K (t, x) := congrArg (fun p : C(I, Z) ↦ p t) (e₀ x)
  have e_side (v t : I) (a : A) : E (v, a.val) t = L (max v (foldTime t), a) :=
    congrArg (fun p : C(I, Z) ↦ p t) (eA v a)
  have e_left (v : I) (a : A) : E (v, a.val) 0 = f a := by
    rw [e_side, foldTime_zero, max_eq_right (show v ≤ 1 from le_top)]
    simpa only [foldTime_zero] using (hK 0 a).symm.trans (K.apply_zero a)
  have e_right (v : I) (a : A) : E (v, a.val) 1 = g a := by
    rw [e_side, foldTime_one, max_eq_right (show v ≤ 1 from le_top)]
    simpa only [foldTime_one] using (hK 1 a).symm.trans (K.apply_one a)
  let edge (t : I) : C(X, Z) := ⟨fun x ↦ E (1, x) t, by fun_prop⟩
  let left : f.HomotopyRel (edge 0) A :=
    { toFun := fun p ↦ E p 0
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ (e_start 0 x).trans (K.apply_zero x)
      map_one_left := fun _ ↦ rfl
      prop' := fun v x hx ↦ e_left v ⟨x, hx⟩ }
  let right : g.HomotopyRel (edge 1) A :=
    { toFun := fun p ↦ E p 1
      continuous_toFun := by fun_prop
      map_zero_left := fun x ↦ (e_start 1 x).trans (K.apply_one x)
      map_one_left := fun _ ↦ rfl
      prop' := fun v x hx ↦ e_right v ⟨x, hx⟩ }
  let top : (edge 0).HomotopyRel (edge 1) A :=
    { toFun := fun p ↦ E (1, p.2) p.1
      continuous_toFun := by fun_prop
      map_zero_left := fun _ ↦ rfl
      map_one_left := fun _ ↦ rfl
      prop' := by
        intro t x hx; change E (1, x) t = E (1, x) 0
        rw [e_side 1 t ⟨x, hx⟩, e_side 1 0 ⟨x, hx⟩]
        simp only [max_eq_left (show foldTime t ≤ 1 from le_top), foldTime_zero, max_self] }
  exact ⟨(left.trans top).trans right.symm⟩

-- Correct a left homotopy inverse, first on the identified subspace and then on the composite.
private theorem improve_left (hA : A.HasHomotopyExtensionProperty.{u, u})
    (hB : B.HasHomotopyExtensionProperty.{u, u}) (e : A ≃ₜ B) (f : C(X, Y)) (g : C(Y, X))
    (hf : ∀ a : A, f a = (e a).val) (H : (g.comp f).Homotopy (ContinuousMap.id X)) :
    ∃ g' : C(Y, X), (∀ b : B, g' b = (e.symm b).val) ∧ g.Homotopic g' ∧
      (g'.comp f).HomotopicRel (ContinuousMap.id X) A := by
  let h : C(I × B, X) := ⟨fun p ↦ H (p.1, (e.symm p.2).val), by fun_prop⟩
  obtain ⟨G, G₀, GB⟩ := hB _ g h (by
    intro b; change H (0, (e.symm b).val) = g b
    rw [H.apply_zero, comp_apply, hf]; simp)
  let g' : C(Y, X) := G.comp ⟨fun y ↦ (1, y), continuous_const.prodMk continuous_id⟩
  let J : g.Homotopy g' :=
    { toContinuousMap := G, map_zero_left := G₀, map_one_left := fun _ ↦ rfl }
  have htrace (t : I) (a : A) : G (t, f a.val) = H (t, a.val) := by
    rw [hf, GB t (e a)]; simp [h]
  refine ⟨g', fun b ↦ (GB 1 b).trans (H.apply_one _), ⟨J⟩, ?_⟩
  let K := (J.symm.compContinuousMap f).trans H
  let L : C(I × A, X) := ⟨fun p ↦ H (p.1, p.2.val), by fun_prop⟩
  apply straighten_backtrack hA K L
  intro t a
  rw [show K = (J.symm.compContinuousMap f).trans H from rfl, Homotopy.trans_apply]
  split_ifs with ht
  · change G (_, f a.val) = H (foldTime t, a.val)
    rw [htrace]; apply congrArg (fun r : I ↦ H (r, a.val)); apply Subtype.ext
    change 1 - 2 * (t : ℝ) = |2 * (t : ℝ) - 1|
    rw [abs_of_nonpos (by linarith : 2 * (t : ℝ) - 1 ≤ 0)]; ring
  · change H (_, a.val) = H (foldTime t, a.val)
    apply congrArg (fun r : I ↦ H (r, a.val)); apply Subtype.ext
    change 2 * (t : ℝ) - 1 = |2 * (t : ℝ) - 1|
    rw [abs_of_nonneg (by linarith : 0 ≤ 2 * (t : ℝ) - 1)]

private theorem precomp_rel {p q : C(Y, Z)} (h : p.HomotopicRel q B) (f : C(X, Y))
    (hf : MapsTo f A B) : (p.comp f).HomotopicRel (q.comp f) A :=
  h.map fun H ↦ ⟨H.toHomotopy.compContinuousMap f, fun t _ hx ↦ H.eq_fst t (hf hx)⟩

/-- **Homotopy inverse fixing a common subspace.** Suppose both pairs $(X, A)$ and $(Y, B)$ have
the homotopy extension property and $e:A\to B$ is a homeomorphism. If a homotopy equivalence
$f:X\to Y$ restricts to $e$, then it admits an inverse $g:Y\to X$ up to homotopy that restricts
to $e^{-1}$. The composites $gf$ and $fg$ are homotopic to the identities through homotopies
fixed pointwise on $A$ and $B$, respectively.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Proposition 0.19, p. 16, proof p. 17 (with the two copies of the subspace
identified). -/
theorem exists_homotopyInverse_rel (hA : A.HasHomotopyExtensionProperty.{u, u})
    (hB : B.HasHomotopyExtensionProperty.{u, u}) (e : A ≃ₜ B) (F : HomotopyEquiv X Y)
    (hf : ∀ a : A, F a = (e a).val) :
    ∃ g : C(Y, X), (∀ b : B, g b = (e.symm b).val) ∧
      (g.comp F.toFun).HomotopicRel (ContinuousMap.id X) A ∧
      (F.toFun.comp g).HomotopicRel (ContinuousMap.id Y) B := by
  obtain ⟨g, hg, hgg, hgf⟩ := improve_left hA hB e F.toFun F.invFun hf F.left_inv.some
  have hfg := ((Homotopic.refl F.toFun).comp hgg.symm).trans F.right_inv
  obtain ⟨f', _, _, hf'g⟩ := improve_left hB hA e.symm g F.toFun hg hfg.some
  have hm : MapsTo F.toFun A B := fun a ha ↦ (hf ⟨a, ha⟩) ▸ (e ⟨a, ha⟩).2
  have hn : MapsTo g B A := fun b hb ↦ (hg ⟨b, hb⟩) ▸ (e.symm ⟨b, hb⟩).2
  have hft : f'.HomotopicRel F.toFun A :=
    (hgf.comp_continuousMap f').symm.trans (precomp_rel hf'g F.toFun hm)
  exact ⟨g, hg, hgf, (precomp_rel hft.symm g hn).trans hf'g⟩

/-- **A cofibration which is a homotopy equivalence admits a deformation retraction.** Let
$A\subseteq X$ have the homotopy extension property in $X$. If the inclusion $i:A\to X$ is a
homotopy equivalence, there is a continuous $r:X\to A$ satisfying $r(a)=a$ on $A$ and a homotopy
from $\mathrm{id}_X$ to $i\circ r$ fixing $A$ at every time.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Corollary 0.20, p. 16. -/
theorem exists_deformationRetraction (hA : A.HasHomotopyExtensionProperty.{u, u})
    (F : HomotopyEquiv A X) (hF : F.toFun = subtypeVal A) :
    ∃ r : C(X, A), Function.LeftInverse r Subtype.val ∧
      (ContinuousMap.id X).HomotopicRel ((subtypeVal A).comp r) A := by
  have hu : (univ : Set A).HasHomotopyExtensionProperty.{u, u} := by
    intro Z _ f h h₀
    let k : C(I × A, Z) := ⟨fun p ↦ h (p.1, ⟨p.2, mem_univ _⟩), by fun_prop⟩
    exact ⟨k, fun a ↦ h₀ ⟨a, mem_univ _⟩, fun _ _ ↦ rfl⟩
  obtain ⟨g, hg, _, h⟩ := hu.exists_homotopyInverse_rel hA (Homeomorph.Set.univ A) F
    (fun a ↦ congrArg (fun k : C(A, X) ↦ k a.val) hF)
  refine ⟨g, fun a ↦ hg a, ?_⟩
  rw [← hF]; exact h.symm

end Set.HasHomotopyExtensionProperty
