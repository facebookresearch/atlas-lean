/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroup.CommutatorTower
public import MathlibExt.AlgebraicTopology.FundamentalGroupoid.DirectedUnion
public import MathlibExt.Topology.Hurewicz

/-!
# Fundamental groups of binary-commutator exhaustions

This computes the invariant from compatible marked stage groups. The geometric construction
and verification of the markings for the particular horned sphere are separate from
this calculation.

## References

* Allen Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.B,
  Example 2B.2, pp. 170–172; §2.A, Theorem 2A.1, p. 166. Page numbers refer to that edition.
-/

public noncomputable section

open Set FundamentalGroup.DirectedUnion FreeGroup.CommutatorTower
open MathlibExt.Topology.HurewiczWanted.Topology.Hurewicz

namespace FundamentalGroup.BinaryExhaustion

variable {X : Type*} [TopologicalSpace X] (U : ℕ → Set X) (hU : Monotone U)
  (x : X) (hx : ∀ i, x ∈ U i) (e : ∀ i, FreeGroup (Labels i) ≃* At U x hx i)
  (he : ∀ i (a : Labels i), step U hU x hx i (i + 1) (Nat.le_succ i) (e i (.of a)) =
    e (i + 1) (split (FreeGroup.of a)))

include he in
private lemma compat_succ (i : ℕ) (w : FreeGroup (Labels i)) :
    step U hU x hx i (i + 1) (Nat.le_succ i) (e i w) = e (i + 1) (split w) := by
  apply DFunLike.congr_fun (f := (step U hU x hx _ _ (Nat.le_succ i)).comp (e i).toMonoidHom)
    (g := (e (i + 1)).toMonoidHom.comp split) _ w
  exact FreeGroup.ext_hom _ _ (he i)

include he in
private lemma compatible {i j : ℕ} (h : i ≤ j) (w : FreeGroup (Labels i)) :
    step U hU x hx i j h (e i w) = e j (transition i j h w) := by
  induction j, h using Nat.le_induction with
  | base => rw [transition_self]; exact DirectedSystem.map_self (f := (step U hU x hx · · ·)) _
  | succ j hj ih =>
    rw [transition_trans hj (Nat.le_succ j), transition_succ, ← compat_succ U hU x hx e he, ← ih]
    exact (DirectedSystem.map_map' (step U hU x hx) hj (Nat.le_succ _) _).symm

private def stageIso : Limit ≃* DirectLimit (At U x hx) (step U hU x hx) where
  toFun := DirectLimit.map transition (step U hU x hx) (fun i => e i)
    (fun _ _ h w => compatible U hU x hx e he h w)
  invFun := DirectLimit.map (step U hU x hx) transition (fun i => (e i).symm) (by
    intro i j h w
    apply (e j).injective
    rw [← compatible U hU x hx e he h, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply])
  left_inv := DirectLimit.induction transition (fun i w => by
    simp only [DirectLimit.map_def, MulEquiv.symm_apply_apply])
  right_inv := DirectLimit.induction (step U hU x hx) (fun i w => by
    simp only [DirectLimit.map_def, MulEquiv.apply_symm_apply])
  map_mul' := DirectLimit.induction₂ transition (fun i a b => by
    rw [DirectLimit.mul_def, DirectLimit.map_def, DirectLimit.map_def, DirectLimit.map_def,
      DirectLimit.mul_def, map_mul])

/-- **The fundamental group of a binary-commutator exhaustion.** Suppose an increasing
open exhaustion of $X$ has a common basepoint. At stage $i$ choose an isomorphism from
the free group on the binary words of length $i$ to the stage fundamental group. Suppose
each inclusion takes each marked generator to the commutator of its two marked children.
Then the direct limit of the binary commutator tower is isomorphic to the fundamental
group of $X$, by sending each word at each stage to its actual inclusion-induced image.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Example 2B.2, pp. 171–172, gives this calculation for the complement
exhaustion. The result for any space with supplied compatible stage markings is derived here. -/
def markedIso (ho : ∀ i, IsOpen (U i)) (hu : ⋃ i, U i = univ) : Limit ≃* FundamentalGroup X x :=
  (stageIso U hU x hx e he).trans (openLimitIso U hU x hx ho hu)

lemma markedIso_leg (ho hu) (i : ℕ) (a : FreeGroup (Labels i)) :
    markedIso U hU x hx e he ho hu (leg i a) = ambient U x hx i (e i a) := by
  change openLimitIso U hU x hx ho hu ⟦⟨i, e i a⟩⟧ = _
  exact openLimitIso_apply ..

include he in
/-- **Each stage embeds on fundamental groups in a marked binary exhaustion.** Let the
increasing open sets $U_n$ cover $X$ and contain the basepoint $x$. For each $n$, choose a
free basis of $\pi_1(U_n,x)$ with one generator $g_w$ for each binary word $w$ of length $n$.
Suppose inclusion $U_n\hookrightarrow U_{n+1}$ sends each $g_w$ to $[g_{w0},g_{w1}]$,
where $w0$ and $w1$ append the indicated bits and $[a,b]=aba^{-1}b^{-1}$.
Then each inclusion $U_n\hookrightarrow X$ induces an injection on fundamental groups at $x$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Example 2B.2, pp. 171–172, for the nested complement groups.
The statement from supplied stage markings is derived here. -/
theorem ambient_injective (ho : ∀ i, IsOpen (U i)) (hu : ⋃ i, U i = univ) (i : ℕ) :
    Function.Injective (ambient U x hx i) := by
  intro a b hab
  obtain ⟨a, rfl⟩ := (e i).surjective a
  obtain ⟨b, rfl⟩ := (e i).surjective b
  rw [← markedIso_leg U hU x hx e he ho hu, ← markedIso_leg U hU x hx e he ho hu] at hab
  exact congrArg (e i) (leg_injective i ((markedIso U hU x hx e he ho hu).injective hab))

/-- **Vanishing first homology with a surviving root meridian.** Let $X$ be path connected
and covered by increasing open sets $U_n$ that all contain $x$. For each $n$, choose a free
basis of $\pi_1(U_n,x)$ indexed by the binary words of length $n$. Suppose inclusion into
$U_{n+1}$ sends the generator $g_w$ to the commutator $[g_{w0},g_{w1}]$ of its two children,
in that order. Then the generator indexed by the empty word at stage zero has nonidentity
image in $\pi_1(X,x)$, while the first integral singular homology satisfies $H_1(X;\mathbb Z)=0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.B, Example 2B.2, pp. 171–172, for nontrivial fundamental group and trivial
abelianization of the complement; §2.A, Theorem 2A.1, p. 166, for the homology identification.
The formulation with supplied stage markings is derived here. -/
theorem survives_with_zero_H1 {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (U : ℕ → Set X) (hU : Monotone U) (x : X) (hx : ∀ i, x ∈ U i)
    (e : ∀ i, FreeGroup (Labels i) ≃* At U x hx i)
    (he : ∀ i (a : Labels i), step U hU x hx i (i + 1) (Nat.le_succ i) (e i (.of a)) =
    e (i + 1) (split (FreeGroup.of a)))
    (ho : ∀ i, IsOpen (U i)) (hu : ⋃ i, U i = univ) :
    ambient U x hx 0 (e 0 (FreeGroup.of ())) ≠ 1 ∧ Subsingleton (IntegralHomology 1 X) := by
  let E := markedIso U hU x hx e he ho hu
  have hp : Group.IsPerfect (FundamentalGroup X x) :=
    Group.IsPerfect.ofSurjective (f := E.toMonoidHom) E.surjective
  have := Group.subsingleton_abelianization_iff_isPerfect.mpr hp
  obtain ⟨h⟩ := hurewicz_h1_abelianization X x
  refine ⟨?_, h.symm.injective.subsingleton⟩
  rw [← markedIso_leg U hU x hx e he ho hu]
  exact fun hz => root_survives_perfect.1 (E.injective (hz.trans E.map_one.symm))

end FundamentalGroup.BinaryExhaustion
