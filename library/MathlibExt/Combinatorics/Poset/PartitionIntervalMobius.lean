/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Poset.PartitionLatticeMobius

/-!
# The Möbius function on intervals of the partition lattice

Label each fine block by its containing coarse block and a number within that block.
An intermediate partition groups the numbers independently in each coarse block.
This identifies the interval with a finite product, on which the defining sums for the
Möbius function factor by coordinates.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge Studies in Advanced
  Mathematics 49, Cambridge University Press, 2012, Chapter 3.
* G.-C. Rota, *On the foundations of combinatorial theory I. Theory of Möbius functions*,
  Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete 2 (1964), 340–368.
-/

open Finset IncidenceAlgebra

namespace Finpartition

-- Compare the two Möbius sums over each principal ideal of the product. This treats
-- dependent products, including the empty one, without choosing an order on the factors.
private lemma mu_of_interval_pi {A ι : Type*} {β : ι → Type*} [PartialOrder A]
    [LocallyFiniteOrder A] [DecidableEq A] [Fintype ι] [∀ i, PartialOrder (β i)]
    [∀ i, OrderBot (β i)] [∀ i, OrderTop (β i)] [∀ i, LocallyFiniteOrder (β i)]
    [∀ i, DecidableEq (β i)] [∀ i, Finite (β i)] {a b : A} (hab : a ≤ b)
    (e : Set.Icc a b ≃o ∀ i, β i) :
    mu ℤ a b = ∏ i, mu ℤ (⊥ : β i) ⊤ := by
  classical
  let : Fact (a ≤ b) := ⟨hab⟩
  let v (x : ∀ i, β i) := (e.symm x).val
  have hv : Function.Injective v := Subtype.val_injective.comp e.symm.injective
  have hle (x y) : v x ≤ v y ↔ x ≤ y := e.symm.le_iff_le
  have hbot : v ⊥ = a := by simp [v]
  suffices ∀ x, mu ℤ a (v x) = ∏ i, mu ℤ ⊥ (x i) by
    simpa only [v, OrderIso.map_top, Set.Icc.coe_top, Pi.top_apply] using this ⊤
  intro x
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    let D := Fintype.piFinset fun i => Icc ⊥ (x i)
    have mem (y) : y ∈ D ↔ y ≤ x := by simp [D, Fintype.mem_piFinset, Pi.le_def]
    have lhs : ∑ y ∈ D, mu ℤ a (v y) = if a = v x then 1 else 0 := by
      rw [← sum_Icc_mu_right]
      refine sum_bij (fun y _ => v y) (fun y hy => mem_Icc.mpr
        ⟨(e.symm y).property.1, (hle y x).mpr ((mem y).mp hy)⟩)
        (fun _ _ _ _ h => hv h) ?_ (fun _ _ => rfl)
      intro z hz
      obtain ⟨haz, hzx⟩ := mem_Icc.mp hz
      let t : Set.Icc a b := ⟨z, haz, hzx.trans (e.symm x).property.2⟩
      have ht : v (e t) = z := by simp [v, t]
      exact ⟨e t, (mem _).mpr ((hle _ _).mp (ht.symm ▸ hzx)), ht⟩
    have rhs : ∑ y ∈ D, ∏ i, mu ℤ ⊥ (y i) = if a = v x then 1 else 0 := by
      rw [← prod_univ_sum (fun i => Icc ⊥ (x i)) (fun i y => mu ℤ ⊥ y)]
      simp_rw [sum_Icc_mu_right]
      rw [prod_boole]
      have he : a = v x ↔ ∀ i, (⊥ : β i) = x i := by
        rw [← hbot, hv.eq_iff, funext_iff]
        rfl
      simp only [mem_univ, forall_true_left, he]
    have hzero := sub_eq_zero.mpr (lhs.trans rhs.symm)
    rw [← sum_sub_distrib, sum_eq_single_of_mem x ((mem x).mpr le_rfl)] at hzero
    · exact sub_eq_zero.mp hzero
    · exact fun y hy hne => sub_eq_zero.mpr (ih y (lt_of_le_of_ne ((mem y).mp hy) hne))

variable {α : Type*} [DecidableEq α] {s : Finset α} {P Q : Finpartition s}

private lemma refines_iff_same_part : P ≤ Q ↔
    ∀ x y : s, P.part x = P.part y → Q.part x = Q.part y := by
  constructor
  · intro h x y he
    obtain ⟨B, hB, hsub⟩ := h (P.part_mem.mpr x.property)
    exact (Q.part_eq_of_mem hB (hsub (P.mem_part x.property))).trans
      (Q.part_eq_of_mem hB (hsub (he.symm ▸ P.mem_part y.property))).symm
  · intro h A hA
    obtain ⟨a, ha⟩ := P.nonempty_of_mem_parts hA
    have ha' := P.subset hA ha
    refine ⟨Q.part a, Q.part_mem.mpr ha', fun b hb => ?_⟩
    exact (Q.mem_part_iff_part_eq_part (P.subset hA hb) ha').mpr
      (h ⟨b, P.subset hA hb⟩ ⟨a, ha'⟩ ((P.part_eq_of_mem hA hb).trans
        (P.part_eq_of_mem hA ha).symm))

-- The full label distinguishes fine blocks; its first coordinate distinguishes coarse ones.
private lemma block_labels (h : P ≤ Q) :
    ∃ f : s → Σ B : Q.parts, Fin #{A ∈ P.parts | A ⊆ B.val}, Function.Surjective f ∧
      (∀ x y : s, P.part x = P.part y ↔ f x = f y) ∧
      (∀ x y : s, Q.part x = Q.part y ↔ (f x).1 = (f y).1) := by
  let D (B : Q.parts) := {A ∈ P.parts | A ⊆ B.val}
  let coarse (x : s) : Q.parts := ⟨Q.part x, Q.part_mem.mpr x.property⟩
  have hD (x : s) : P.part x ∈ D (coarse x) := by
    refine mem_filter.mpr ⟨P.part_mem.mpr x.property, ?_⟩
    obtain ⟨B, hB, hsub⟩ := h (P.part_mem.mpr x.property)
    change P.part x ⊆ Q.part x
    rwa [Q.part_eq_of_mem hB (hsub (P.mem_part x.property))]
  let f (x : s) : Σ B : Q.parts, Fin #(D B) :=
    ⟨coarse x, (D (coarse x)).equivFin ⟨P.part x, hD x⟩⟩
  let block (z : Σ B : Q.parts, Fin #(D B)) := ((D z.1).equivFin.symm z.2).val
  have recover (x : s) : block (f x) = P.part x := by simp [block, f]
  have label (x : s) (B : Q.parts) (j : Fin #(D B)) (hx : P.part x = block ⟨B, j⟩) :
      f x = ⟨B, j⟩ := by
    have sub := (mem_filter.mp ((D B).equivFin.symm j).property).2
    have hx' : x.val ∈ block ⟨B, j⟩ := hx ▸ P.mem_part x.property
    have hxB : coarse x = B := Subtype.ext (Q.part_eq_of_mem B.property (sub hx'))
    subst B
    exact congrArg (Sigma.mk (coarse x)) ((D (coarse x)).equivFin.eq_symm_apply.mp
      (Subtype.ext hx))
  refine ⟨f, ?_, ?_, fun x y => ?_⟩
  · rintro ⟨B, j⟩
    obtain ⟨a, ha, he⟩ := P.part_surjOn (mem_filter.mp ((D B).equivFin.symm j).property).1
    exact ⟨⟨a, ha⟩, label _ B j he⟩
  · intro x y
    refine ⟨fun he => label x (f y).1 (f y).2 (he.trans (recover y).symm), ?_⟩
    exact fun he => (recover x).symm.trans ((congrArg block he).trans (recover y))
  · rw [Subtype.ext_iff]

private abbrev Partitions (n : ℕ) := Finpartition (univ : Finset (Fin n))

-- The i-th partition records which representatives in coarse block i lie together.
private lemma interval_iso_of_labels {ι : Type*} {n : ι → ℕ} (f : s → Σ i, Fin (n i))
    (hf : Function.Surjective f) (hP : ∀ x y : s, P.part x = P.part y ↔ f x = f y)
    (hQ : ∀ x y : s, Q.part x = Q.part y ↔ (f x).1 = (f y).1) :
    Nonempty (Set.Icc P Q ≃o ∀ i, Partitions (n i)) := by
  classical
  obtain ⟨r, hr⟩ := hf.hasRightInverse
  let rep (R : Set.Icc P Q) (u : Σ i, Fin (n i)) := R.val.part (r u)
  let split (R : Set.Icc P Q) (i : ι) : Partitions (n i) :=
    ofSetoid (Setoid.ker fun j => rep R ⟨i, j⟩)
  have key (R : Set.Icc P Q) (i : ι) (j k : Fin (n i)) :
      (split R i).part j = (split R i).part k ↔ rep R ⟨i, j⟩ = rep R ⟨i, k⟩ := by
    rw [← (split R i).mem_part_iff_part_eq_part (mem_univ _) (mem_univ _),
      eq_comm (a := rep R _)]
    exact mem_part_ofSetoid_iff_rel
  have lift (R : Set.Icc P Q) (x : s) : rep R (f x) = R.val.part x :=
    refines_iff_same_part.mp R.property.1 _ _ ((hP _ _).mpr (hr (f x)))
  have order (R S : Set.Icc P Q) : split R ≤ split S ↔ R ≤ S := by
    constructor
    · intro h
      have aux (u v : Σ i, Fin (n i)) (huv : u.1 = v.1) :
          rep R u = rep R v → rep S u = rep S v := by
        obtain ⟨i, j⟩ := u
        obtain ⟨l, k⟩ := v
        change i = l at huv
        subst l
        rw [← key, ← key]
        exact refines_iff_same_part.mp (h i) ⟨j, mem_univ _⟩ ⟨k, mem_univ _⟩
      apply refines_iff_same_part.mpr
      intro x y he
      have hc := (hQ x y).mp (refines_iff_same_part.mp R.property.2 x y he)
      simpa only [lift] using aux (f x) (f y) hc (by simpa only [lift] using he)
    · intro h i
      apply refines_iff_same_part.mpr
      intro x y
      rw [key, key]
      exact refines_iff_same_part.mp h _ _
  refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff split order) ?_⟩
  intro F
  -- A pair of points receives the same tag precisely when its coarse blocks agree
  -- and the local partition there identifies its two fine blocks.
  let tag (u : Σ i, Fin (n i)) : Σ i, Finset (Fin (n i)) := ⟨u.1, (F u.1).part u.2⟩
  let g (a : α) := if ha : a ∈ s then some (tag (f ⟨a, ha⟩)) else none
  let T := ofSetSetoid (Setoid.ker g) s
  have rel (x y : s) : T.part x = T.part y ↔ tag (f x) = tag (f y) := by
    rw [eq_comm (a := T.part x), ← T.mem_part_iff_part_eq_part y.property x.property,
      mem_part_ofSetSetoid_iff_rel]
    simp [Setoid.ker_def, g, x.property, y.property]
  have hT : T ∈ Set.Icc P Q := by
    refine ⟨refines_iff_same_part.mpr ?_, refines_iff_same_part.mpr ?_⟩
    · exact fun x y h => (rel x y).mpr (congrArg tag ((hP x y).mp h))
    · intro x y h
      have he := congrArg Sigma.fst ((rel x y).mp h)
      exact (hQ x y).mpr he
  let R : Set.Icc P Q := ⟨T, hT⟩
  refine ⟨R, ?_⟩
  change split R = F
  funext i
  have agree (j k : Fin (n i)) : (split R i).part j = (split R i).part k ↔
      (F i).part j = (F i).part k := by
    rw [key]
    change T.part _ = T.part _ ↔ _
    rw [rel, hr _, hr _]
    simp [tag]
  exact le_antisymm (refines_iff_same_part.mpr fun _ _ => (agree _ _).mp)
    (refines_iff_same_part.mpr fun _ _ => (agree _ _).mpr)

attribute [local instance] Fintype.toLocallyFiniteOrder

open Classical in
/-- **Möbius function on intervals of the partition lattice.** Let $\pi$ and $\sigma$ be
partitions of a finite set, ordered by refinement, with $\pi \le \sigma$. For each block
$B$ of $\sigma$, let $k_B$ be the number of blocks of $\pi$ contained in $B$. Then

$$
\mu(\pi,\sigma)=\prod_{B\in\sigma}(-1)^{k_B-1}(k_B-1)!.
$$

For the empty set the product is empty and equals $1$.

Source: R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed., Cambridge Studies in
Advanced Mathematics 49, Cambridge University Press, 2012 (Chapter 3); G.-C. Rota,
*On the foundations of combinatorial theory I. Theory of Möbius functions*, Zeitschrift für
Wahrscheinlichkeitstheorie und verwandte Gebiete 2 (1964), 340–368. -/
public theorem mu_eq_prod_of_le (h : P ≤ Q) :
    mu ℤ P Q = ∏ B ∈ Q.parts, let k := #{A ∈ P.parts | A ⊆ B}
      (-1 : ℤ) ^ (k - 1) * (k - 1).factorial := by
  obtain ⟨f, hf, hP, hQ⟩ := block_labels h
  obtain ⟨e⟩ := interval_iso_of_labels f hf hP hQ
  rw [mu_of_interval_pi h e, ← prod_coe_sort Q.parts]
  refine prod_congr rfl fun B _ => ?_
  apply mu_bot_top_univ
  apply card_pos.mpr
  obtain ⟨A, hA, hsub⟩ := exists_le_of_le h B.property
  exact ⟨A, mem_filter.mpr ⟨hA, hsub⟩⟩

end Finpartition
