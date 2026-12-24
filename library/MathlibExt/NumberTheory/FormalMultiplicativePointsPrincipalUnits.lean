/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.LocalRing.PrincipalUnits
public import Mathlib.Topology.Algebra.IsOpenUnits
import Mathlib.Tactic

/-!
# Multiplicative formal points in the maximal ideal

In the coordinate $x=u-1$, multiplication of units becomes $x+y+xy$. The adic topology
makes the unit group an open subspace of the ring, so these coordinates and their inverse
are continuous. The recurrence for signed integer multiplication becomes the recurrence
for powers in the unit group.
-/

namespace MathlibExt.NumberTheory
open IsLocalRing

/-- **Multiplicative formal points identify topologically with the principal units.**
Let $R$ be a local ring with the $\mathfrak m$-adic topology for its maximal ideal $\mathfrak m$,
and give $\mathfrak m$ the multiplicative formal law $x\ast y=x+y+xy$. Then $e(x)=1+x$ is a
homeomorphism from $\mathfrak m$ onto the kernel of reduction from $R^\times$ to the units of the
residue field, its inverse is $u\mapsto u-1$, and $e(x\ast y)=e(x)e(y)$. Moreover, for every
$x\in\mathfrak m$ some $f:\mathbb Z\to\mathfrak m$ satisfies $f(0)=0$ and $f(n+1)=f(n)\ast x$ for
all $n$, and every such $f$ satisfies $e(f(n))=e(x)^n$ for all $n\in\mathbb Z$: multiplication by
an integer on formal points is the power map. The recurrence is imposed on all of $\mathbb Z$;
since $\ast$ is a group law, this agrees with defining $[-n]$ as the inverse of $[n]$.

Source: Andrew V. Sutherland, MIT 18.786 *Number Theory II*, Spring 2018, Lecture 32,
Example 32.10, p. 6, <https://math.mit.edu/classes/18.786/2018/LectureNotes32.pdf>.
Only the multiplicative case is treated; it holds for any local ring with its maximal-ideal-adic
topology, and this generality is derived here. -/
public theorem formal_multiplicative_points_principal_units (R : Type*) [CommRing R]
    [IsLocalRing R] [TopologicalSpace R] [IsTopologicalRing R] (had : IsAdic (maximalIdeal R)) :
    let U := (Units.map (residue R : R →* ResidueField R)).ker
    let op (x y : maximalIdeal R) : maximalIdeal R :=
      ⟨x.val + y.val + x.val*y.val,(maximalIdeal R).add_mem ((maximalIdeal R).add_mem x.prop y.prop)
        ((maximalIdeal R).mul_mem_left _ y.prop)⟩
    ∃ e : maximalIdeal R ≃ₜ U, (∀ x, ((e x).val : R) = 1 + x.val) ∧
      (∀ u, (e.symm u).val = (u.val : R) - 1) ∧ (∀ x y, e (op x y) = e x * e y) ∧
      ∀ x, (∃ f : ℤ → maximalIdeal R, f 0 = 0 ∧ ∀ n, f (n + 1) = op (f n) x) ∧
        ∀ f : ℤ → maximalIdeal R, f 0 = 0 → (∀ n, f (n + 1) = op (f n) x) →
          ∀ n, e (f n) = e x ^ n := by
  classical
  intro U op
  have openU := IsOpenUnits.of_isAdic had (by
    rw [← Ideal.jacobson_bot,IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top])
  let emb := openU.isOpenEmbedding_unitsVal.isEmbedding
  have sur (x : maximalIdeal R) : ∃ u : U, (u.val : R)=1+x.val := by
    obtain ⟨v,hv,eq⟩ := exists_mem_principalUnits_coe_sub_one_eq (R := R) (k := 1) le_rfl
      (show x.val ∈ maximalIdeal R ^ 1 by simp)
    refine ⟨⟨v,by change v∈(Units.map _).ker; rwa [← principalUnits_one_eq_ker_map_residue]⟩,?_⟩
    linear_combination eq
  choose f hf using sur
  let g (u : U) : maximalIdeal R := ⟨(u.val:R)-1,by
    have h : u.val∈principalUnits R 1 := by rw [principalUnits_one_eq_ker_map_residue]; exact u.prop
    simpa [mem_principalUnits_iff] using h⟩
  let e : maximalIdeal R ≃ₜ U :=
    { toFun := f, invFun := g
      left_inv := fun x ↦ Subtype.ext (by change ((f x).val:R)-1=x.val; rw [hf]; ring)
      right_inv := fun u ↦ Subtype.ext (Units.ext (by rw [hf]; dsimp [g]; ring))
      continuous_toFun := by
        apply continuous_induced_rng.mpr; apply emb.continuous_iff.mpr
        change Continuous (fun x ↦ ((f x).val:R)); simp_rw [hf]; fun_prop
      continuous_invFun := by dsimp [g]; fun_prop }
  have law (x y) : e (op x y)=e x*e y := by
    apply Subtype.ext; apply Units.ext; change ((f (op x y)).val:R)=((f x).val:R)*((f y).val:R)
    rw [hf,hf,hf]; dsimp [op]; ring
  have e0 : e 0 = 1 := by
    apply Subtype.ext; apply Units.ext; change ((f 0).val : R) = 1; rw [hf]; simp
  refine ⟨e, hf, fun _ ↦ rfl, law, fun x ↦ ⟨?_, ?_⟩⟩
  · let f' (n : ℤ) := e.symm (e x ^ n)
    refine ⟨f', ?_, ?_⟩
    · apply e.injective; rw [show e (f' 0) = e x ^ (0 : ℤ) from e.apply_symm_apply _, zpow_zero,
        e0]
    · intro n; apply e.injective; simp [f', law, zpow_add_one]
  · intro y h0 hs n
    induction n using Int.induction_on with
    | zero => rw [h0, e0, zpow_zero]
    | succ n ih => rw [hs, law, ih, zpow_add_one]
    | pred n ih =>
      have h := congrArg e (hs (-(n : ℤ) - 1))
      rw [sub_add_cancel, law, ih] at h
      rw [zpow_sub_one, h, mul_inv_cancel_right]

end MathlibExt.NumberTheory
