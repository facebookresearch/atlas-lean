/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace InformationTheory

open Finset

/-- **Global packing growth forces a dense local packing.**
Fix a finite nonempty family $A$ in a pseudometric space and a positive scale $e$. A packing
at scale $s$ separates every two distinct chosen points by distance at least $s$. Write
$M(s)$ for the largest packing size in $A$, and $L(e)$ for the largest size of an
$e/2$-packing of points of $A$ inside any closed $e$-ball centered in $A$. Then
$M(e/2)\le M(e)L(e)$, while $L(e)\le M(e/2)$. Thus a large increase in global packing size
between these two scales has a witness inside one coarse ball.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §32.2.4, Lemma 32.13, p. 618. The lemma gives a ratio lower bound for local
packing numbers of a statistical model in Hellinger distance, and the source notes that it holds
for any metric. Its proof partitions one maximal packing into cells around the points of the other,
notes that each cell lies in a closed $e$-ball around a point of the family, and takes the largest
cell; that argument gives the lower bound and the witnessing center here, and it applies unchanged
to a finite family in a pseudometric space. The upper bound $L(e)\le M(e/2)$ is at half scale and
is not attributed to the printed upper bound $M_{\mathrm{loc}}(\epsilon)\le M(\epsilon)$. Unlike
the source's Definition 27.1, both global packing numbers here use non-strict separation ($\ge$).
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem local_packing_ratio {X : Type*} [PseudoMetricSpace X] [DecidableEq X]
    (A : Finset X) (an : A.Nonempty) (e : ℝ) (ep : 0 < e) :
    let packed := fun (r : ℝ) (s : Finset X) => ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y
    let M := fun r (s : Finset X) => (s.powerset.filter (packed r)).sup Finset.card
    let localSize := fun x => M (e / 2) (A.filter fun y => dist x y ≤ e)
    M (e / 2) A ≤ M e A * A.sup localSize ∧
      (∃ x ∈ A, M (e / 2) A ≤ M e A * localSize x) ∧ A.sup localSize ≤ M (e / 2) A := by
  classical
  intro packed M L
  have choosePack r s : ∃ S, S ⊆ s ∧ packed r S ∧ M r s=S.card := by
    have ne : (s.powerset.filter (packed r)).Nonempty := ⟨∅,by simp [packed]⟩
    obtain ⟨S,hS,eq⟩ := exists_mem_eq_sup _ ne card
    exact ⟨S,mem_powerset.mp (mem_filter.mp hS).1,(mem_filter.mp hS).2,eq⟩
  have bound r s S (h : S ⊆ s) (ok : packed r S) : S.card ≤ M r s :=
    le_sup (f := card) (mem_filter.mpr ⟨mem_powerset.mpr h,ok⟩)
  obtain ⟨C,ca,cp,cc⟩ := choosePack e A
  obtain ⟨F,fa,fp,fc⟩ := choosePack (e/2) A
  have covers y (hy : y ∈ A) : ∃ x ∈ C, dist x y ≤ e := by
    by_contra! miss
    have yc : y ∉ C := fun h => (not_lt_of_ge ep.le) (by simpa using miss y h)
    have ok : packed e (insert y C) := by
      intro a ha b hb ne
      by_cases ax : a=y
      · subst a; have bc := mem_of_mem_insert_of_ne hb (Ne.symm ne)
        simpa [dist_comm] using (miss _ bc).le
      · have ac := mem_of_mem_insert_of_ne ha ax
        by_cases bx : b=y
        · subst b; exact (miss _ ac).le
        · exact cp _ ac _ (mem_of_mem_insert_of_ne hb bx) ne
    have card := bound e A _ (insert_subset hy ca) ok
    rw [cc,card_insert_of_notMem yc] at card
    omega
  let box := fun x => F.filter (fun y => dist x y ≤ e)
  have sub : F ⊆ C.biUnion box := by
    intro y hy
    obtain ⟨x,hx,h⟩ := covers y (fa hy)
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hy,h⟩⟩
  have small x : (box x).card ≤ L x := bound _ _ _
    (fun y h => mem_filter.mpr ⟨fa (mem_filter.mp h).1,(mem_filter.mp h).2⟩)
    (fun y hy z hz ne => fp _ (mem_filter.mp hy).1 _ (mem_filter.mp hz).1 ne)
  let m := A.sup L
  have main : M (e/2) A ≤ M e A*m := calc
    _ = F.card := fc
    _ ≤ (C.biUnion box).card := card_le_card sub
    _ ≤ ∑ x ∈ C,(box x).card := card_biUnion_le
    _ ≤ ∑ _ ∈ C,m := sum_le_sum fun x hx => (small x).trans (le_sup (ca hx))
    _ = _ := by simp [cc]
  obtain ⟨x,hx,he⟩ := exists_mem_eq_sup A an L
  refine ⟨main,⟨x,hx,he ▸ main⟩,Finset.sup_le (fun y _ => ?_)⟩
  obtain ⟨P,ps,pp,pc⟩ := choosePack (e/2) (A.filter fun z => dist y z ≤ e)
  change M _ _ ≤ _; rw [pc]; exact bound _ _ _ (ps.trans (filter_subset _ _)) pp

end InformationTheory
