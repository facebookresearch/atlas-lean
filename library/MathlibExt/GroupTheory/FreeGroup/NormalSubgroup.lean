/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import MathlibExt.GroupTheory.FreeGroup.FreeFactor

/-!
# Normal subgroups and finite index in free groups

A finitely generated subgroup `H` of a free group `F` has finite index if it contains a nontrivial
normal subgroup `N` of `F`. In particular, a nontrivial normal subgroup of infinite index is not
finitely generated. The rank of `F` may be infinite; then the subgroups of finite index are not
finitely generated, so the first result says that there are no such `H` and `N`.

For the proof, `H` is a free factor of a subgroup `K` of finite index
(`IsFreeGroup.exists_finiteIndex_bijective_lift`), so there is a homomorphism `r` from `K` to `H`
that fixes the elements of `H`. Let `x` be an element of `K` with `r x = 1`, and let `g ≠ 1` be an
element of `N`. Then `r` fixes `x * g * x⁻¹`, which lies in `N`, and it also maps this element to
`g`. So `x` commutes with `g`, and there are an element `c` and integers `m` and `n` with
`x = c ^ m` and `g = c ^ n`. Now `x ^ n = g ^ m`, and `r` maps this equation to `1 = g ^ m`. Free
groups are torsion-free, so `m = 0` and `x = 1`. Hence `r` is injective. For every `x` in `K`, it
maps `x` and the element `r x` of `H` to the same element, so `x = r x`. Therefore `H = K`.
-/

variable {F : Type*} [Group F] [IsFreeGroup F] {H N : Subgroup F}

/-- **A finitely generated subgroup of a free group has finite index if it contains a nontrivial
normal subgroup of the whole group.**
Let $F$ be a free group, let $H$ be a finitely generated subgroup of $F$, and let $N$ be a normal
subgroup of $F$ that is not trivial and is contained in $H$. Then $H$ has finite index in $F$. The
rank of $F$ may be infinite, but then there are no such $H$ and $N$, because the subgroups of
finite index are not finitely generated.

See also A. Karrass and D. Solitar, Note on a theorem of Schreier, Proc. Amer. Math. Soc. 8 (1957)
(not read; unverified). This formalization makes no claim of independence or priority. -/
public theorem IsFreeGroup.finiteIndex_of_normal_le [N.Normal] (hN : N ≠ ⊥) (hNH : N ≤ H)
    (hH : H.FG) : H.FiniteIndex := by
  obtain ⟨K, L, hK, hHK, hLK, h⟩ := IsFreeGroup.exists_finiteIndex_bijective_lift hH
  -- Killing the complement gives a retraction `r` of `K` onto `H`.
  let e := MulEquiv.ofBijective _ h
  let r : K →* H := Monoid.Coprod.fst.comp e.symm.toMonoidHom
  have hr (x : H) : r (Subgroup.inclusion hHK x) = x := by
    have hx : e.symm (Subgroup.inclusion hHK x) = Monoid.Coprod.inl x := e.injective (by simp [e])
    simp [r, hx]
  obtain ⟨g, hg⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN
  let u : H := ⟨g, hNH g.property⟩
  have hi : Function.Injective r := (injective_iff_map_eq_one r).mpr fun x hx => by
    -- The retraction fixes the conjugate of `g` by `x`, which lies in `N`, and it maps it to `g`.
    have hc : x.val * g * x.val⁻¹ = g := by
      have h := hr ⟨_, hNH (‹N.Normal›.conj_mem g g.property x)⟩
      have h' : r (x * Subgroup.inclusion hHK u * x⁻¹) = u := by
        rw [map_mul, map_mul, map_inv, hx, hr, one_mul, inv_one, mul_one]
      exact congrArg Subtype.val (h.symm.trans h')
    -- So `x` and `g` are powers of one element, and a power of `x` is a power of `g`.
    obtain ⟨c, m, n, hm, hn⟩ := IsFreeGroup.commute_iff_exists_zpow.mp (mul_inv_eq_iff_eq_mul.mp hc)
    have hp : x ^ n = Subgroup.inclusion hHK u ^ m := Subtype.ext <| by
      change x.val ^ n = g.val ^ m
      rw [hm, hn, ← zpow_mul, ← zpow_mul, mul_comm]
    have h := congrArg r hp
    rw [map_zpow, map_zpow, hx, one_zpow, hr] at h
    have : HasUniqueRoots F := Function.Injective.hasUniqueRoots
      (IsFreeGroup.toFreeGroup F).toMonoidHom (IsFreeGroup.toFreeGroup F).injective
    have h0 : m = 0 := by
      by_contra h0
      exact hg (Subtype.ext ((IsMulTorsionFree.zpow_eq_one_iff_left h0).mp
        (congrArg Subtype.val h).symm))
    exact Subtype.ext (by rw [hm, h0, zpow_zero]; rfl)
  refine Subgroup.finiteIndex_of_le (H := K) fun x hx => ?_
  have h : (r ⟨x, hx⟩).val = x := congrArg Subtype.val (hi (hr (r ⟨x, hx⟩)))
  exact h ▸ (r ⟨x, hx⟩).property

/-- **A nontrivial normal subgroup of infinite index in a free group is not finitely generated.**
Let $F$ be a free group and let $N$ be a normal subgroup of $F$ that is not trivial and has
infinite index. Then $N$ is not finitely generated. A special case is that of a free group $F$ with
a finite basis, but the rank of $F$ may also be infinite.

First proof: O. Schreier, Die Untergruppen der freien Gruppen, Abh. Math. Sem. Univ. Hamburg 5
(1927) (not read; unverified). This formalization makes no claim of independence or priority. -/
public theorem IsFreeGroup.not_fg_of_normal [N.Normal] (hN : N ≠ ⊥) (hi : ¬ N.FiniteIndex) :
    ¬ N.FG :=
  fun h => hi (finiteIndex_of_normal_le hN le_rfl h)
