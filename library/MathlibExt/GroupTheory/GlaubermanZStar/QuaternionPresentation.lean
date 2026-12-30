/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Recognition from quaternion normal forms

An inverting element outside a cyclic subgroup, with square the half-turn, realizes the
second coset in the usual dicyclic presentation. The two normal forms give an explicit
multiplicative equivalence, not just an equality of group orders.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open Subgroup QuaternionGroup

/-- **Recognition from the dicyclic relations.** Let $a,b\in G$ satisfy $bab^{-1}=a^{-1}$,
$b^2=a^n$ and $b\notin\langle a\rangle$. Suppose $G=\langle a\rangle\cup b\langle a\rangle$.
For $n\ge1$, if $a$ has order $2n$, then $G$ is isomorphic to the dicyclic group of order
$4n$. For $n=0$, the order hypothesis means that $a$ has infinite order; in this case $b^2=1$
and the target is infinite dihedral. The proof constructs the isomorphism using the normal
forms $a^i$ and $ba^i$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§6, (6.1); §15, proof of Lemma 15.4)][dade1971blocknotes]. -/
public theorem equiv_quaternion_of_cosets {G : Type*} [Group G] {a b : G} {n : ℕ}
    (ha : orderOf a = 2 * n) (hb : b ∉ zpowers a) (hc : MulAut.conj b a = a⁻¹)
    (hs : b ^ 2 = a ^ n) (hcos : ∀ x : G, x ∈ zpowers a ∨ b⁻¹ * x ∈ zpowers a) :
    Nonempty (G ≃* QuaternionGroup n) := by
  let A := zpowers a
  let a₀ : A := ⟨a, mem_zpowers a⟩
  have hgen (x : A) : x ∈ zpowers a₀ := by
    obtain ⟨i, hi⟩ := x.property
    exact ⟨i, Subtype.ext hi⟩
  let e := zmodMulEquivOfGenerator hgen ((Nat.card_zpowers a).trans ha)
  let f (i : ZMod (2 * n)) : G := (e (Multiplicative.ofAdd i)).val
  have hmem (i : ZMod (2 * n)) : f i ∈ A := (e (Multiplicative.ofAdd i)).property
  have hplus (i j : ZMod (2 * n)) : f (i + j) = f i * f j :=
    congrArg Subtype.val (e.map_mul (Multiplicative.ofAdd i) (Multiplicative.ofAdd j))
  have hneg (i : ZMod (2 * n)) : f (-i) = (f i)⁻¹ :=
    congrArg Subtype.val (e.map_inv (Multiplicative.ofAdd i))
  have hsub (i j : ZMod (2 * n)) : f (i - j) = f i * (f j)⁻¹ := by rw [sub_eq_add_neg, hplus, hneg]
  have hcomm (i j : ZMod (2 * n)) : Commute (f i) (f j) :=
    (hplus i j).symm.trans ((congrArg f (add_comm i j)).trans (hplus j i))
  have hmove (i : ZMod (2 * n)) : f i * b = b * (f i)⁻¹ := by
    obtain ⟨u, hu⟩ := mem_zpowers_iff.mp (hmem i)
    have hm : MulAut.conj b (a ^ (-u)) = a ^ u := by rw [map_zpow, hc, inv_zpow, zpow_neg, inv_inv]
    rw [← hu, ← zpow_neg]
    exact (mul_inv_eq_iff_eq_mul.mp hm).symm
  have hn : f n = a ^ n := by
    have hi := zmodMulEquivOfGenerator_apply_ofAdd_intCast hgen
      ((Nat.card_zpowers a).trans ha) (n : ℤ)
    exact congrArg Subtype.val (by simpa only [Int.cast_natCast, zpow_natCast] using hi)
  have hcross (i j : ZMod (2 * n)) : f i * (b * f j) = b * f (j - i) := by
    rw [← mul_assoc (f i) b, hmove, mul_assoc, hsub, (hcomm j i).inv_right.eq]
  let F : QuaternionGroup n → G
    | .a i => f i
    | .xa i => b * f i
  have hmul (x y : QuaternionGroup n) : F (x * y) = F x * F y := by
    rcases x with i | i <;> rcases y with j | j
    · exact hplus ..
    · exact (hcross i j).symm
    · change b * f (i + j) = b * f i * f j
      rw [hplus, mul_assoc]
    · change f (n + j - i) = b * f i * (b * f j)
      rw [mul_assoc b (f i), hcross, ← mul_assoc, ← sq, hs, ← hn, ← hplus, add_sub_assoc]
  have hinj : Function.Injective f := fun i j h ↦
    Multiplicative.ofAdd.injective (e.injective (Subtype.ext h))
  have hdis (i j : ZMod (2 * n)) : f i ≠ b * f j := fun h ↦
    hb ((A.mul_mem_cancel_right (hmem j)).mp (h ▸ hmem i))
  have hFi : Function.Injective F := by
    rintro (i | i) (j | j) h
    · exact congrArg QuaternionGroup.a (hinj h)
    · exact (hdis i j h).elim
    · exact (hdis j i h.symm).elim
    · exact congrArg QuaternionGroup.xa (hinj (mul_left_cancel h))
  have hFs : Function.Surjective F := by
    intro x
    rcases hcos x with h | h
    · obtain ⟨r, hr⟩ := e.surjective ⟨x, h⟩
      exact ⟨.a r.toAdd, congrArg Subtype.val hr⟩
    · obtain ⟨r, hr⟩ := e.surjective ⟨b⁻¹ * x, h⟩
      refine ⟨.xa r.toAdd, ?_⟩
      change b * f r.toAdd = x
      rw [show f r.toAdd = b⁻¹ * x from congrArg Subtype.val hr, mul_inv_cancel_left]
  exact ⟨(MulEquiv.ofBijective (MonoidHom.mk' F hmul) ⟨hFi, hFs⟩).symm⟩

end MathlibExt.GroupTheory.GlaubermanZStar
