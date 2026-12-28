/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.OddSum
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.FixedRestriction
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Characters
import MathlibExt.GroupTheory.BurnsidePaqb.ClassSum

/-!
# The central scalar of the odd-order set

Adding the integral class scalars of the odd-order classes gives the eigenvalue of the
odd-order sum. It vanishes off the principal two-block and is a unit at the chosen prime on it.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

open BurnsidePaqb

open Classical in
private noncomputable def oddClasses (G : Type) [Group G] [Fintype G] : Finset (ConjClasses G) :=
  (Finset.univ.filter fun x : G ↦ Odd (orderOf x)).image ConjClasses.mk

private theorem partition_odd {G A : Type} [Group G] [Fintype G] [AddCommMonoid A] (f : G → A) :
    (∑ x : G with Odd (orderOf x), f x) =
      ∑ l ∈ oddClasses G, ∑ x ∈ conjClass (classRep l), f x := by
  classical
  let U := Finset.univ.filter fun x : G ↦ Odd (orderOf x)
  change ∑ x ∈ U, f x = _
  rw [← Finset.sum_fiberwise_of_maps_to (t := oddClasses G) (g := ConjClasses.mk)
    (fun x hx ↦ Finset.mem_image_of_mem _ hx) f]
  apply Finset.sum_congr rfl
  intro l hl
  apply congrArg (fun C : Finset G ↦ ∑ x ∈ C, f x)
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hl
  ext x
  rw [Finset.mem_filter, mem_conjClass_iff, ← ConjClasses.mk_eq_mk_iff_isConj, classRep_spec]
  refine ⟨And.right, fun hx ↦ ⟨?_, hx⟩⟩
  obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hx).symm
  have he : orderOf x = orderOf a := by rw [← hg, ← MulAut.conj_apply, MulEquiv.orderOf_eq]
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ (Finset.mem_filter.mp ha).2⟩

/-- **The ordinary central scalar on the odd-order set.** For a finite group $G$ and an
ordinary irreducible character $\chi$, add $|C|\chi(c)/\chi(1)$ over its odd-order classes $C$,
where $c\in C$. The class of the identity is included. The result is an algebraic integer.

Source: [T. Breuer, *Blocks of Character Tables* (§3.2-1, class scalars)][breuerCTBlocks]. -/
public noncomputable def oddClassScalar {G : Type} [Group G] [Fintype G] (c : Irr G) :
    integralClosure ℤ ℂ := ∑ l ∈ oddClasses G, integralClassWeight (classRep l) c

/-- **Action of the odd-order sum.** Let $G$ be finite, $\chi$ an ordinary irreducible character,
and $g\in G$. Summing $\chi(xg)$ over all odd-order $x$ gives $\lambda_\chi\chi(g)$, where
$\lambda_\chi$ is the sum of the integral scalars of the odd-order classes. This includes $g=1$.

Source: [T. Breuer, *Blocks of Character Tables* (§3.2-1, central characters)][breuerCTBlocks]. -/
public theorem odd_translate {G : Type} [Group G] [Fintype G] (c : Irr G) (g : G) :
    ∑ x : G with Odd (orderOf x), Irr.charFun G c (x * g) =
      (oddClassScalar c : ℂ) * Irr.charFun G c g := by
  classical
  rw [partition_odd]
  simp_rw [sum_charFun_translate]
  let f := (integralClosure ℤ ℂ).val
  change _ = f (∑ l ∈ oddClasses G, integralClassWeight (classRep l) c) * _
  rw [map_sum, Finset.sum_mul]
  rfl

/-- **Vanishing of the odd-order scalar outside the principal block.** Let $I$ be a maximal ideal
above two in the complex algebraic integers. If the ordinary irreducible character $\chi$ of a
finite group is not in the block of the trivial character, the odd-order sum has scalar zero
on $\chi$ in characteristic zero, not only after reduction.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§12, block orthogonality, Theorem 12.13)][dade1971simple]. -/
public theorem oddClassScalar_eq_zero_of_notMem {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] [I.LiesOver (Ideal.span ({2} : Set ℤ))]
    {c : Irr G} (hc : c ∉ principalCongruenceClass G I) : oddClassScalar c = 0 := by
  have he := odd_translate c 1
  simp only [mul_one, odd_character_sum_eq_zero_of_notMem I hc] at he
  apply Subtype.ext
  apply (mul_eq_zero.mp he.symm).resolve_right
  let V := (Irr.repBundle G c).val
  have hs : CategoryTheory.Simple V := (Irr.repBundle G c).property
  let ρ : Representation ℂ G V := V.ρ
  have hr : ρ.IsIrreducible := irreducible_of_simple_fdrep_aux G V ρ rfl
  have hV : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  rw [Irr.charFun_one]
  exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := V)).ne'

private theorem odd_scalar_congruence {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) {c : Irr G} (hc : c ∈ principalCongruenceClass G I) :
    oddClassScalar c - ((Finset.univ.filter fun g : G ↦ Odd (orderOf g)).card :
      integralClosure ℤ ℂ) ∈ I := by
  classical
  let O := integralClosure ℤ ℂ
  have hcard : ((Finset.univ.filter fun g : G ↦ Odd (orderOf g)).card : O) =
      ∑ l ∈ oddClasses G, ((conjClass (classRep l)).card : O) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using partition_odd (fun _ : G ↦ (1 : O))
  rw [hcard, oddClassScalar, ← Finset.sum_sub_distrib]
  apply I.sum_mem fun l _ ↦ ?_
  obtain ⟨z, hz, he⟩ := (Finset.mem_filter.mp hc).2 (classRep l)
  have hz' : z = integralClassWeight (classRep l) c - ((conjClass (classRep l)).card : O) := by
    apply Subtype.ext
    simpa [integralClassWeight, O] using he
  exact hz' ▸ hz

/-- **Unit odd-order scalar in the principal block.** Let $I$ lie over two in the algebraic
integers of $\mathbb C$. For an ordinary irreducible character in the principal congruence
class of a finite group, its odd-order scalar lies outside $I$: it is congruent to the number of
odd-order elements, which is odd. In particular it becomes a unit in the localization at $I$
when $I$ is prime.

Source: [T. Breuer, *Blocks of Character Tables* (§3.2-1, central congruence)][breuerCTBlocks]. -/
public theorem oddClassScalar_notMem {G : Type} [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.LiesOver (Ideal.span ({2} : Set ℤ))]
    {c : Irr G} (hc : c ∈ principalCongruenceClass G I) : oddClassScalar c ∉ I := by
  let n := (Finset.univ.filter fun g : G ↦ Odd (orderOf g)).card
  intro h
  have hmem : (n : integralClosure ℤ ℂ) ∈ I := by
    simpa only [sub_sub_cancel] using I.sub_mem h (odd_scalar_congruence I hc)
  have hd : (2 : ℤ) ∣ n := Ideal.mem_span_singleton.mp
    ((Ideal.mem_of_liesOver I (Ideal.span ({2} : Set ℤ)) _).mpr (by simpa using hmem))
  exact (Nat.not_even_iff_odd.mpr (odd_card_odd_elements (G := G)))
    (even_iff_two_dvd.mpr (by exact_mod_cast hd))

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
