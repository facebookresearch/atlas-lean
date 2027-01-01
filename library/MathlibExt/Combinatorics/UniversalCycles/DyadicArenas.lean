/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.DyadicBlocks
public import MathlibExt.Combinatorics.UniversalCycles.CompactCut

/-!
# Physical regions for the four grandchild cohorts at each binary cut
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Physical cones of a cohort on a block.** For $i$ in a finite owner set $P$, cone
every $r$-set of $U$ at its tag $x_i$. No tags are added for owners outside $P$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link regions of a
cut)][glockJoosKuhnOsthus2020]. -/
@[expose] public def cohortCones {I V : Type*} [DecidableEq V] (r : ℕ) (x : I → V)
    (P : Finset I) (U : Finset V) := P.biUnion fun i ↦ (U.powersetCard r).image (insert (x i))

/-- **Restricting a cohort and its block.** Any $r$-cone on the restricted block at a
retained tag is also a cone on the larger block in the larger cohort.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: vertex links; monotonicity
of cone regions)][glockJoosKuhnOsthus2020]. -/
public theorem cohort_cones_mono {I V : Type*} [DecidableEq V] (r : ℕ) (x : I → V) {P T : Finset I}
    {U B : Finset V} (a : P ⊆ T) (b : U ⊆ B) : cohortCones r x P U ⊆ cohortCones r x T B := by
  intro e he; obtain ⟨i,hi,hit⟩ := Finset.mem_biUnion.mp he
  obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hit; obtain ⟨sub,rank⟩ := Finset.mem_powersetCard.mp hf
  exact Finset.mem_biUnion.mpr ⟨i,a hi,Finset.mem_image_of_mem _
    (Finset.mem_powersetCard.mpr ⟨sub.trans b,rank⟩)⟩

private theorem separate {I V : Type*} [DecidableEq V] (r : ℕ) (x : I ↪ V) (P T : Finset I)
    (A B : Finset V) (out : ∀ i ∈ P, x i ∉ B) (sep : Disjoint P T) :
    Disjoint (cohortCones r x P A) (cohortCones r x T B) := by
  apply Finset.disjoint_left.mpr; intro e he he'
  obtain ⟨i,hi,hit⟩ := Finset.mem_biUnion.mp he; obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hit
  obtain ⟨j,hj,mem⟩ := Finset.mem_biUnion.mp he'; obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp mem
  have ij := (Finset.mem_insert.mp (eq.symm ▸ Finset.mem_insert_self (x i) f)).resolve_right
    (fun h ↦ out i hi ((Finset.mem_powersetCard.mp hu).1 h))
  exact Finset.disjoint_left.mp sep hi (x.injective ij ▸ hj)

/-- **Forgetting finer residue bits in a dyadic block.** If $j\le l$, membership in
fine block $h$ implies membership in block $h\bmod 2^j$ at depth $j$. This also holds
for invalid fine indices, whose blocks are empty.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: nested sets; dyadic coordinates)][glockKuhnLoOsthus2023]. -/
public theorem dyadic_ancestor {V : Type*} (S : Finset V) (num : V → ℕ) {j l : ℕ} (jl : j ≤ l)
    (h : ℕ) : dyadicBlock S num l h ⊆ dyadicBlock S num j (h % (2^j)) := by
  intro v hv; obtain ⟨vs,eq⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨vs,(Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 jl)).symm.trans
    (congrArg (· % (2^j)) eq)⟩

/-- **Guard geometry for binary grandchild cohorts.** Give the owners distinct tags, with every
tag represented by $P$ outside $Y$. At depth $j<L$, batch $b<2^{j+2}$ uses the owners of that
residue and its truncated vertex residues at depths $j,j+1,j+2$. Full cone regions are disjoint
within a stage; each next region is inside its parent's child. A region two depths later is
either disjoint from an earlier region or contained in its protected grandchild. No equitability
or nonempty-cohort assumption is needed.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: vortices; four-cohort geometry)][glockKuhnLoOsthus2023]. -/
public theorem dyadic_cohort_geometry {I V : Type*} [DecidableEq V] (r L : ℕ) (Y : Finset V)
    (num : V → ℕ) (P : Finset I) (key : I → ℕ) (x : I ↪ V) (out : ∀ i ∈ P, x i ∉ Y) :
    let stage := fun j ↦ if j < L then (Finset.range (2^(j+2))).image (Prod.mk j) else ∅
    let A := fun (i : ℕ × ℕ) ↦ dyadicBlock P key (i.1+2) i.2
    let B := fun (i : ℕ × ℕ) z ↦ dyadicBlock Y num (i.1+z) (i.2 % (2^(i.1+z)))
    let region := fun i z ↦ cohortCones r x (A i) (B i z)
    (∀ j, (↑(stage j) : Set (ℕ × ℕ)).PairwiseDisjoint (fun i ↦ region i 0)) ∧
    (∀ j, ∀ i ∈ stage (j+1), let p := (j,i.2 % (2^(j+2)))
      p ∈ stage j ∧ region i 0 ⊆ region p 1) ∧ ∀ j, ∀ i ∈ stage j, ∀ p ∈ stage (j+2),
      Disjoint (region i 0) (region p 0) ∨ region p 0 ⊆ region i 2 := by
  classical
  intro stage A B region
  have read {j i} (hi : i ∈ stage j) : j < L ∧ i.1 = j ∧ i.2 < 2^(j+2) := by
    by_cases lt : j < L
    · obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp (show i ∈ (Finset.range (2^(j+2))).image (Prod.mk j)
          by simpa only [stage,ite_eq_left lt] using hi)
      subst i; exact ⟨lt,rfl,Finset.mem_range.mp hb⟩
    · simp [stage,lt] at hi
  have orth {i p : ℕ × ℕ} (dis : Disjoint (A i) (A p)) : Disjoint (region i 0) (region p 0) :=
    separate r x _ _ _ _ (fun k hk h ↦ out k (Finset.mem_filter.mp hk).1
      (Finset.mem_filter.mp h).1) dis
  refine ⟨fun j i hi p hp ne ↦ ?_,fun j i hi ↦ ?_,fun j i hi p hp ↦ ?_⟩
  · have ij := (read hi).2.1; have pj := (read hp).2.1
    apply orth; apply Finset.disjoint_left.mpr; intro v a b
    have eq₁ := (Finset.mem_filter.mp a).2; have eq₂ := (Finset.mem_filter.mp b).2
    change key v % (2^(i.1+2)) = i.2 at eq₁; change key v % (2^(p.1+2)) = p.2 at eq₂
    rw [ij] at eq₁; rw [pj] at eq₂; exact ne (Prod.ext (ij.trans pj.symm) (eq₁.symm.trans eq₂))
  · obtain ⟨lt,ij,sz⟩ := read hi
    let h := i.2 % (2^(j+2))
    have pos : 0 < 2^(j+2) := Nat.pow_pos (by decide)
    refine ⟨?_,cohort_cones_mono r x ?_ ?_⟩
    · dsimp only [stage]; rw [ite_eq_left (by omega : j < L)]
      exact Finset.mem_image_of_mem (Prod.mk j) (Finset.mem_range.mpr (Nat.mod_lt _ pos))
    · change dyadicBlock P key (i.1+2) i.2 ⊆ dyadicBlock P key (j+2) h
      exact dyadic_ancestor P key (by omega) i.2
    · change dyadicBlock Y num (i.1+0) _ ⊆ dyadicBlock Y num (j+1) (h % (2^(j+1)))
      rw [ij,Nat.add_zero,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : j+1 ≤ j+2))]
  · obtain ⟨_,ij,sz⟩ := read hi; obtain ⟨_,pj,_⟩ := read hp
    let h := p.2 % (2^(j+2))
    have sub : A p ⊆ dyadicBlock P key (j+2) h := by
      change dyadicBlock P key (p.1+2) p.2 ⊆ _; exact dyadic_ancestor P key (by omega) _
    by_cases eq : h = i.2
    · right; apply cohort_cones_mono r x
      · change _ ⊆ dyadicBlock P key (i.1+2) i.2; rw [ij,← eq]; exact sub
      · change dyadicBlock Y num (p.1+0) _ ⊆ dyadicBlock Y num (i.1+2) _
        rw [pj,ij,Nat.add_zero,Nat.mod_eq_of_lt sz]; exact eq ▸ Finset.Subset.rfl
    · left; apply orth; apply Finset.disjoint_left.mpr; intro w wi wp
      have a := (Finset.mem_filter.mp wi).2; change key w % (2^(i.1+2)) = i.2 at a
      rw [ij] at a; exact eq ((Finset.mem_filter.mp (sub wp)).2.symm.trans a)

end MathlibExt.Combinatorics.UniversalCycles
