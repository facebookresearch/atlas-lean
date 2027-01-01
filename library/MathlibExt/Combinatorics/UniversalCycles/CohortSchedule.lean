/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.ScheduledCuts
public import MathlibExt.Combinatorics.UniversalCycles.DyadicArenas

/-!
# Running a hierarchy specified by its physical vertex and owner sets
-/

namespace MathlibExt.Combinatorics.UniversalCycles

/-- **Tag map restricted to a finite cohort.** The owner label is the original label
in $P$ and its physical tag is unchanged. In particular different restricted owners
still have distinct physical tags.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link
indexing)][glockJoosKuhnOsthus2020]. -/
@[expose] public def cohortTag {I W : Type*} (x : I ↪ W) (P : Finset I) : ↥P ↪ W :=
  (Function.Embedding.subtype _).trans x

/-- **Reading charted cones on an actual cohort.** Under a block injection $g$, the
cones of the $r$-faces on a coordinate subset $S$ are exactly the physical cones of
that cohort on $g(S)$, with the original tags.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: link families; restriction
to a cohort)][glockJoosKuhnOsthus2020]. -/
public theorem cohort_chart_cones {I A W : Type*} [DecidableEq W] (r : ℕ) (x : I ↪ W) (P : Finset I)
    (g : A ↪ W) (S : Finset A) : sheetCones g (cohortTag x P) (fun _ ↦ S.powersetCard r) =
      cohortCones r x P (S.image g) := by
  classical
  ext e; constructor
  · intro he; obtain ⟨i,f,hf,rfl⟩ := mem_sheetCones.mp he
    obtain ⟨sub,rank⟩ := Finset.mem_powersetCard.mp hf
    exact Finset.mem_biUnion.mpr ⟨i.val,i.property,Finset.mem_image_of_mem (insert (x i.val))
      (Finset.mem_powersetCard.mpr ⟨Finset.image_mono g sub,
        (Finset.card_image_of_injective _ g.injective).trans rank⟩)⟩
  · intro he; obtain ⟨i,hi,hit⟩ := Finset.mem_biUnion.mp he
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hit; obtain ⟨sub,rank⟩ := Finset.mem_powersetCard.mp hf
    obtain ⟨s,ss,eq⟩ := Finset.subset_image_iff.mp sub
    exact mem_sheetCones.mpr ⟨⟨i,hi⟩,s,Finset.mem_powersetCard.mpr ⟨ss,
      (Finset.card_image_of_injective _ g.injective).symm.trans
        ((congrArg Finset.card eq).trans rank)⟩,
      congrArg (insert (x i)) eq⟩

private theorem chart {W : Type*} [DecidableEq W] (U S Q : Finset W) (su : S ⊆ U) (qs : Q ⊆ S) :
    ∃ (g : Fin U.card ↪ W) (s q : Finset (Fin U.card)), Finset.univ.image g = U ∧ s.image g = S ∧
      q.image g = Q ∧ q ⊆ s := by
  classical
  let e := U.equivFin.symm
  let g := e.toEmbedding.trans (Function.Embedding.subtype _)
  have full : Finset.univ.image g = U := by
    ext v; constructor
    · intro hv; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv; exact (e i).property
    · intro hv; exact Finset.mem_image.mpr ⟨e.symm ⟨v,hv⟩,Finset.mem_univ _,
        congrArg Subtype.val (e.apply_symm_apply ⟨v,hv⟩)⟩
  obtain ⟨s,_,eq⟩ := Finset.subset_image_iff.mp (full.symm ▸ su)
  obtain ⟨q,sub,eq'⟩ := Finset.subset_image_iff.mp (eq.symm ▸ qs)
  exact ⟨g,s,q,full,eq,eq',sub⟩

/-- **A run with witnessed charts, hosts and expenditures.** For each batch $i$ there must exist
a chart on $|U_i|$ coordinates with image $U_i$ and a coordinate subset with image $S_i$. The
charts and these subsets are witnesses, not inputs. There must also exist states, local paired
bulks and owned physical rows. The initial state is the original host. At each executed depth
$j<L$ every active batch has a completed pass from its actual live restriction to its tagged
child constraint, with pool $Y_i$ and cap $\lfloor |U_i|/u\rfloor$ (zero if $u=0$). The next
state subtracts exactly the union of those expenditures. Disjointness between different batches
is not itself stipulated by this predicate.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: cover-down; recording a physical hierarchy)][glockKuhnLoOsthus2023]. -/
@[expose] public def CohortCutRun {Z I W : Type*} [DecidableEq W] (r u L : ℕ)
    (stage : ℕ → Finset Z) (U S Y : Z → Finset W) (P : Z → Finset I) (x : I ↪ W)
    (orig : Finset (Finset W)) : Prop :=
  let full := fun i ↦ cohortCones r x (P i) (U i)
  let child := fun i ↦ cohortCones r x (P i) (S i)
  ∃ (g : ∀ i, Fin (U i).card ↪ W) (s : ∀ i, Finset (Fin (U i).card))
        (H : ℕ → Finset (Finset W)) (B : ℕ → ∀ i, ↥(P i) → Finset (Finset (Fin (U i).card)))
        (R : ℕ → ∀ i, Finset (CutRow r ↥(P i) W)), (∀ i, Finset.univ.image (g i) = U i ∧
          (s i).image (g i) = S i) ∧ H 0 = orig ∧ ∀ j < L,
          H (j+1) = H j \ (stage j).biUnion (fun i ↦ cutUsed r (g i) (cohortTag x (P i))
            (B j i) (R j i)) ∧ ∀ i ∈ stage j, TaggedCutPass r ((U i).card/u) (g i)
              (cohortTag x (P i)) (s i) (Y i) (full i ∩ H j) (child i) (B j i) (R j i)

/-- **Physical cut schedules from blocks and owner cohorts.** Fix $r,c,a>0$ and natural $b,v$.
Some $d>0$ works before every $t>0$, for which there are $u\ge t$ and $N>0$. Write $m_i=|U_i|$
and take $Q_i\subseteq S_i\subseteq U_i$. In each active batch assume $m_i\ge N$, $|P_i|\le b
m_i$, distinct represented tags outside $U_i$, $Y_i\subseteq S_i\setminus Q_i$, $m_i\le a|Y_i|$,
$m_i\le c|S_i|$ and $m_i\le c|U_i\setminus S_i|$. Full cone regions at a stage are disjoint. Each
next region fits in its parent's child with $m_p\le v m_i$; a region two steps later either
misses the earlier region or fits in its protected grandchild. In each active region at most
$\lfloor m_i/(2d)\rfloor$ original holes contain any $r$-set. There is a run through all $L$
levels, choosing local charts, paired bulks and physical rows on the actual remaining host with
caps $\lfloor m_i/u\rfloor$ and subtracting exactly their recorded expenditures.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: vortices; running physical cohorts from the original holes)][glockKuhnLoOsthus2023]. -/
public theorem run_cohort_cuts (r c b a v : ℕ) (hr : 0 < r) (hc : 0 < c) (ha : 0 < a) :
    ∃ d : ℕ, 0 < d ∧ ∀ t > 0, ∃ u N : ℕ, t ≤ u ∧ 0 < N ∧ ∀ (Z I W : Type) [DecidableEq W]
      (L : ℕ) (stage : ℕ → Finset Z) (U S Q Y : Z → Finset W) (P : Z → Finset I) (x : I ↪ W)
      (orig : Finset (Finset W)), let full := fun i ↦ cohortCones r x (P i) (U i)
      let child := fun i ↦ cohortCones r x (P i) (S i)
      let deep := fun i ↦ cohortCones r x (P i) (Q i)
      (∀ i, Q i ⊆ S i ∧ S i ⊆ U i) → (∀ j, (↑(stage j) : Set Z).PairwiseDisjoint full) →
      (∀ j, ∀ i ∈ stage (j + 1), ∃ p ∈ stage j, full i ⊆ child p ∧ (U p).card ≤ v*(U i).card) →
      (∀ j, ∀ i ∈ stage j, ∀ p ∈ stage (j + 2), Disjoint (full i) (full p) ∨ full p ⊆ deep i) →
      (∀ j, ∀ i ∈ stage j, N ≤ (U i).card ∧ (P i).card ≤ b*(U i).card ∧
        (∀ z ∈ P i, x z ∉ U i) ∧ Y i ⊆ S i ∧ (U i).card ≤ a*(Y i).card ∧
        (U i).card ≤ c*(S i).card ∧ (U i).card ≤ c*(U i \ S i).card ∧ Disjoint (Q i) (Y i)) →
      (∀ j, ∀ i ∈ stage j, ∀ s : Finset W, s.card = r → ((full i \ orig).filter (s ⊆ ·)).card ≤
        (U i).card/(2*d)) → CohortCutRun r u L stage U S Y P x orig := by
  classical
  obtain ⟨d,dp,next⟩ := scheduled_block_cuts r c b a v hr hc ha
  refine ⟨d,dp,fun t ht ↦ ?_⟩
  obtain ⟨u,N,tu,np,go⟩ := next t ht; refine ⟨u,N,tu,np,?_⟩
  intro Z I W dw L stage U S Q Y P x orig full child deep nest sep parent guard localData holes
  choose g s q block target protectedSet qs using fun i ↦
    chart (U i) (S i) (Q i) (nest i).2 (nest i).1
  have F (i : Z) : sheetCones (g i) (cohortTag x (P i)) (fun _ ↦ Finset.univ.powersetCard r) =
      full i := (cohort_chart_cones r x (P i) (g i) Finset.univ).trans (congrArg _ (block i))
  have C (i : Z) : sheetCones (g i) (cohortTag x (P i)) (fun _ ↦ (s i).powersetCard r) =
      child i := (cohort_chart_cones r x (P i) (g i) (s i)).trans (congrArg _ (target i))
  have D (i : Z) : sheetCones (g i) (cohortTag x (P i)) (fun _ ↦ (q i).powersetCard r) =
      deep i := (cohort_chart_cones r x (P i) (g i) (q i)).trans (congrArg _ (protectedSet i))
  have result := go Z W L stage (fun i ↦ (U i).card) (fun i ↦ ↥(P i)) g
    (fun i ↦ cohortTag x (P i)) s q Y orig
  simp only [F,C,D] at result
  obtain ⟨H,B,R,first,run⟩ := result sep parent guard (fun j i hi ↦ by
    obtain ⟨large,num,out,ys,price,left,right,keep⟩ := localData j i hi
    have sc := (Finset.card_image_of_injective (s i) (g i).injective).symm.trans
      (congrArg Finset.card (target i))
    refine ⟨large,by simpa using num,fun z hz ↦ out z.val z.property (block i ▸ hz),
      fun v hv ↦ (target i).symm ▸ ys hv,price,sc.symm ▸ left,?_,qs i,?_⟩
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,sc]
      rwa [Finset.card_sdiff_of_subset (nest i).2] at right
    · rwa [protectedSet i]) holes
  exact ⟨g,s,H,B,R,fun i ↦ ⟨block i,target i⟩,first,run⟩

end MathlibExt.Combinatorics.UniversalCycles
