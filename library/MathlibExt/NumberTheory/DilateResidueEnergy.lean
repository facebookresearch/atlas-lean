/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Tactic.Linarith

/-!
# Dilates and the residue fibers of an integer sumset

## References

* B. Green, *Additive Combinatorics*, Oxford C3.10 (2025), §7.1.
-/

namespace Finset
open scoped Pointwise

/-- **Residue-class decomposition for the energy of a sum with a dilate.**
For finite integer sets $A,B$ with $B$ nonempty and an integer $m>0$, write $D=m\cdot B$
for the set of multiples $mb$, not an iterated sumset. Let $R$ be the set of residues of $A$
modulo $m$ and $A_r$ the fiber above $r$. The mixed additive energy, counting ordered
quadruples with $a+d=a'+d'$, satisfies $E(A,D)=\sum_{r\in R}E(A_r,D)$, and
$|A+D|\ge|A|+|R|(|B|-1)$.

Source: B. Green, [*Additive Combinatorics*](https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf), Oxford C3.10 (2025), §7.1, remark after Lemma 7.3, pp. 36–37, for the vanishing of a dilate under residue projection. The energy identity and integer cardinality bound are derived here. -/
public theorem residue_fiber_energy_of_dilate (A B : Finset ℤ) (m : ℤ) (hm : 0 < m)
    (hB : B.Nonempty) :
    let D := B.image (m * ·)
    let R := A.image (· % m)
    let C := fun r => A.filter fun x => x % m = r
    A.addEnergy D = ∑ r ∈ R, (C r).addEnergy D ∧
      A.card + R.card * (B.card - 1) ≤ (A+D).card := by
  intro D R C
  have resid {x d : ℤ} (hd : d ∈ D) : (x+d)%m = x%m := by
    obtain ⟨y,-,rfl⟩ := mem_image.mp hd; simp
  have occ {x : ℤ} (hx : x ∈ A) : x%m ∈ R := mem_image_of_mem _ hx
  have cardD : D.card = B.card := card_image_of_injective _ (mul_right_injective₀ hm.ne')
  constructor
  · let T := ((A ×ˢ A) ×ˢ D ×ˢ D).filter fun q => q.1.1+q.2.1=q.1.2+q.2.2
    have maps : (T : Set _).MapsTo (fun q : (ℤ × ℤ) × (ℤ × ℤ) => q.1.1%m) R := by
      intro q hq; exact occ (mem_product.mp (mem_product.mp (mem_filter.mp hq).1).1).1
    change T.card = _; rw [card_eq_sum_card_fiberwise maps]
    apply sum_congr rfl; intro r _; unfold addEnergy; congr 1; ext q
    simp only [T,C,mem_filter,mem_product]; constructor
    · rintro ⟨⟨⟨hab,hdd⟩,eqn⟩,hr⟩
      have h := congrArg (· % m) eqn
      rw [resid hdd.1,resid hdd.2] at h; grind
    · grind
  · have hmap : ((A+D : Finset ℤ) : Set _).MapsTo (· % m) R := by
      intro x hx; obtain ⟨a,ha,d,hd,rfl⟩ := mem_add.mp hx
      change (a+d)%m ∈ R; rw [resid hd]; exact occ ha
    have fiber (r : ℤ) : (A+D).filter (fun z => z%m=r) = C r + D := by
      ext x; constructor
      · intro hx; obtain ⟨h,hr⟩ := mem_filter.mp hx; obtain ⟨a,ha,d,hd,rfl⟩ := mem_add.mp h
        exact add_mem_add (mem_filter.mpr ⟨ha,(resid hd).symm.trans hr⟩) hd
      · intro hx; obtain ⟨a,ha,d,hd,rfl⟩ := mem_add.mp hx
        exact mem_filter.mpr ⟨add_mem_add (mem_filter.mp ha).1 hd,
          (resid hd).trans (mem_filter.mp ha).2⟩
    have hc : A.card = ∑ r ∈ R, (C r).card := card_eq_sum_card_image _ A
    rw [card_eq_sum_card_fiberwise hmap]
    simp_rw [fiber]
    have hcst : R.card * (B.card-1) = ∑ _ ∈ R, (B.card-1) := by simp
    rw [hc,hcst,← sum_add_distrib]
    apply sum_le_sum; intro r hr
    obtain ⟨a,ha,hr⟩ := mem_image.mp hr
    have hn : (C r).Nonempty := ⟨a,mem_filter.mpr ⟨ha,hr⟩⟩
    have H := cauchy_davenport_add_of_linearOrder_isCancelAdd hn (hB.image (m * ·))
    change (C r).card + D.card - 1 ≤ (C r + D).card at H
    rw [cardD] at H; have := hB.card_pos; omega

end Finset
