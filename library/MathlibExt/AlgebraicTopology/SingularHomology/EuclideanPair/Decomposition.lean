/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.EuclideanPair.Basic
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomologyCoproducts
public import MathlibExt.AlgebraicTopology.SingularHomology.Excision.Excision
public import Mathlib.Data.Set.Lattice.Disjoint
public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Local homology at finitely many points

For finitely many points `z` of `ℝˢ` with pairwise disjoint balls `B(z, δ)`, every class in
`H_s(ℝˢ, ℝˢ ∖ Z)` is a sum of classes carried by the pairs `(B(z, δ), B(z, δ) ∖ {z})`. This comes
from excision to the union of the balls and the additivity of homology over the disjoint union.

## References

* [A. Hatcher, *Algebraic Topology* (§2.1, Theorem 2.20, p. 119)][hatcher2022online]
* [A. Hatcher, *Algebraic Topology* (§2.2, proof of Proposition 2.30, p. 136)][hatcher2022online],
  which splits the local homology at
  finitely many points over small disjoint balls in the same way.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology AlgebraicTopology Metric

namespace MathlibExt.AlgebraicTopology.EuclideanPair

/- Morphisms of abelian groups, as additive maps, depend additively on the morphism. -/
private def homAddHom (G H : AddCommGrpCat.{0}) : (G ⟶ H) →+ (G →+ H) where
  toFun f := f.hom
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem sum_hom_apply {J : Type} (S : Finset J) {G H : AddCommGrpCat.{0}} (g : J → (G ⟶ H))
    (x : G) : (∑ j ∈ S, g j) x = ∑ j ∈ S, g j x := by
  change (homAddHom G H (∑ j ∈ S, g j)) x = _
  rw [map_sum]
  induction S using Finset.cons_induction with
  | empty => rfl
  | cons a S ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, AddMonoidHom.add_apply, ih]
    rfl

/- **Elements of a finite coproduct of abelian groups.** Every element of `∐ f` is a sum of
images of elements of the summands. -/
private theorem exists_eq_sum_sigma_ι {J : Type} [Fintype J] (f : J → AddCommGrpCat.{0})
    (x : ((∐ f : AddCommGrpCat.{0}) : Type)) :
    ∃ y : (j : J) → f j, x = ∑ j, Sigma.ι f j (y j) := by
  classical
  let e := biproduct.isoCoproduct f
  refine ⟨fun j => biproduct.π f j (e.inv x), ?_⟩
  have h1 : e.inv x = ∑ j, biproduct.ι f j (biproduct.π f j (e.inv x)) := by
    have := congrArg (fun g : ⨁ f ⟶ ⨁ f => g (e.inv x)) (biproduct.total (f := f))
    simp only [sum_hom_apply] at this
    simpa using this.symm
  calc x = e.hom (e.inv x) := by simp
    _ = e.hom (∑ j, biproduct.ι f j (biproduct.π f j (e.inv x))) := congrArg _ h1
    _ = ∑ j, e.hom (biproduct.ι f j (biproduct.π f j (e.inv x))) := map_sum _ _ _
    _ = ∑ j, Sigma.ι f j (biproduct.π f j (e.inv x)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      change (biproduct.ι f j ≫ e.hom) _ = _
      rw [show e.hom = biproduct.desc (Sigma.ι f) from biproduct.isoCoproduct_hom,
        biproduct.ι_desc]

variable {s : ℕ}

/-- **Separation of a finite set.** For a finite set `Z ⊆ ℝˢ` and `δ : ℝ`, `Separated Z δ` says
that any two distinct points of `Z` are at distance at least `2δ`.

Source: introduced here. -/
def Separated (Z : Finset (EuclideanSpace ℝ (Fin s))) (δ : ℝ) : Prop :=
  ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → 2 * δ ≤ dist z z'

private theorem pairwise_disjoint_balls {Z : Finset (EuclideanSpace ℝ (Fin s))} {δ : ℝ}
    (hZ : Separated Z δ) :
    Pairwise (Function.onFun Disjoint (fun z : Z => ball (z : EuclideanSpace ℝ (Fin s)) δ)) := by
  intro z z' hzz'
  refine ball_disjoint_ball ?_
  have := hZ z z.2 z' z'.2 (fun h => hzz' (Subtype.ext h))
  linarith

/-- **The local pair at a point.** For `δ : ℝ` and `z ∈ ℝˢ`, the pair `(B(z, δ), B(z, δ) ∖ {z})`
of the open ball of radius `δ` about `z` and that ball with `z` removed.

Source: introduced here. -/
abbrev localPair (δ : ℝ) (z : EuclideanSpace ℝ (Fin s)) : TopPair.{0} :=
  excisionSourcePair (TopCat.of (EuclideanSpace ℝ (Fin s))) ({z}ᶜ) (ball z δ)

/-- **The pair of a union of balls.** For a finite set `Z ⊆ ℝˢ` and `δ : ℝ`, the pair `(U, U ∖ Z)`,
where `U` is the union of the open balls `B(z, δ)` over `z ∈ Z`.

Source: introduced here. -/
abbrev unionPair (Z : Finset (EuclideanSpace ℝ (Fin s))) (δ : ℝ) : TopPair.{0} :=
  excisionSourcePair (TopCat.of (EuclideanSpace ℝ (Fin s))) ((Z : Set (EuclideanSpace ℝ (Fin s)))ᶜ)
    (⋃ z : Z, ball (z : EuclideanSpace ℝ (Fin s)) δ)

private theorem iUnion_compl_inter_ball {Z : Finset (EuclideanSpace ℝ (Fin s))} {δ : ℝ}
    (hZ : Separated Z δ) :
    (⋃ z : Z, ({(z : EuclideanSpace ℝ (Fin s))}ᶜ ∩ ball (z : EuclideanSpace ℝ (Fin s)) δ)) =
      (Z : Set (EuclideanSpace ℝ (Fin s)))ᶜ ∩ ⋃ z : Z, ball (z : EuclideanSpace ℝ (Fin s)) δ := by
  ext y
  simp only [mem_iUnion, mem_inter_iff, mem_compl_iff, mem_singleton_iff, Finset.mem_coe]
  constructor
  · rintro ⟨z, hyz, hy⟩
    refine ⟨fun hyZ => ?_, z, hy⟩
    have h1 := hZ y hyZ z z.2 hyz
    have h2 : dist y z < δ := hy
    have h3 : 0 ≤ dist y z := dist_nonneg
    linarith
  · rintro ⟨hyZ, z, hy⟩
    exact ⟨z, fun h => hyZ (h ▸ z.2), hy⟩

variable {Z : Finset (EuclideanSpace ℝ (Fin s))} {δ : ℝ}

/- The point of `Z` whose ball contains a given point of the union of the balls. -/
private def ballIndex (y : EuclideanSpace ℝ (Fin s))
    (hy : y ∈ ⋃ z : Z, ball (z : EuclideanSpace ℝ (Fin s)) δ) : Z :=
  (mem_iUnion.1 hy).choose

private theorem mem_ball_ballIndex (y : EuclideanSpace ℝ (Fin s))
    (hy : y ∈ ⋃ z : Z, ball (z : EuclideanSpace ℝ (Fin s)) δ) :
    y ∈ ball (ballIndex y hy : EuclideanSpace ℝ (Fin s)) δ :=
  (mem_iUnion.1 hy).choose_spec

private theorem ballIndex_eq (hZ : Separated Z δ) {y : EuclideanSpace ℝ (Fin s)}
    (hy : y ∈ ⋃ z : Z, ball (z : EuclideanSpace ℝ (Fin s)) δ) {z : Z}
    (hz : y ∈ ball (z : EuclideanSpace ℝ (Fin s)) δ) : ballIndex y hy = z := by
  by_contra h
  exact Set.disjoint_left.1 (pairwise_disjoint_balls hZ h) (mem_ball_ballIndex y hy) hz

private theorem not_mem_of_mem_local (hZ : Separated Z δ) {z : Z} {y : EuclideanSpace ℝ (Fin s)}
    (hy : y ∈ ({(z : EuclideanSpace ℝ (Fin s))}ᶜ ∩ ball (z : EuclideanSpace ℝ (Fin s)) δ)) :
    y ∉ (Z : Set (EuclideanSpace ℝ (Fin s))) := by
  have := (iUnion_compl_inter_ball hZ).subset (mem_iUnion.2 ⟨z, hy⟩)
  exact this.1

/-- **The inclusion of a local pair into the pair of the union of balls.** For a finite set
`Z ⊆ ℝˢ` with `Separated Z δ` and `z ∈ Z`, the inclusion `(B(z, δ), B(z, δ) ∖ {z}) → (U, U ∖ Z)`,
where `U` is the union of the open balls `B(z', δ)` over `z' ∈ Z`.

Source: introduced here. -/
def localToUnion (hZ : Separated Z δ) (z : Z) :
    localPair δ (z : EuclideanSpace ℝ (Fin s)) ⟶ unionPair Z δ :=
  TopPair.ofHom
    (TopCat.ofHom ⟨fun y => ⟨y.1, mem_iUnion_of_mem z y.2⟩, by fun_prop⟩)
    (TopCat.ofHom ⟨fun y => ⟨y.1, by exact not_mem_of_mem_local hZ y.2, mem_iUnion_of_mem z y.2.2⟩,
      by fun_prop⟩)
    (by ext; rfl)

private theorem inj_fst_congr (t : Cofan (fun z : Z => localPair δ (z : EuclideanSpace ℝ (Fin s))))
    {z₁ z₂ : Z} (h : z₁ = z₂) (y : EuclideanSpace ℝ (Fin s))
    (h₁ : y ∈ ball (z₁ : EuclideanSpace ℝ (Fin s)) δ)
    (h₂ : y ∈ ball (z₂ : EuclideanSpace ℝ (Fin s)) δ) :
    TopPair.Hom.fst (t.inj z₁) ⟨y, h₁⟩ = TopPair.Hom.fst (t.inj z₂) ⟨y, h₂⟩ := by
  subst h; rfl

private theorem inj_snd_congr (t : Cofan (fun z : Z => localPair δ (z : EuclideanSpace ℝ (Fin s))))
    {z₁ z₂ : Z} (h : z₁ = z₂) (y : EuclideanSpace ℝ (Fin s))
    (h₁ : y ∈ ({(z₁ : EuclideanSpace ℝ (Fin s))}ᶜ ∩ ball (z₁ : EuclideanSpace ℝ (Fin s)) δ))
    (h₂ : y ∈ ({(z₂ : EuclideanSpace ℝ (Fin s))}ᶜ ∩ ball (z₂ : EuclideanSpace ℝ (Fin s)) δ)) :
    TopPair.Hom.snd (t.inj z₁) ⟨y, h₁⟩ = TopPair.Hom.snd (t.inj z₂) ⟨y, h₂⟩ := by
  subst h; rfl

private theorem mem_local_of_mem_unionSnd {y : EuclideanSpace ℝ (Fin s)}
    (hy : y ∈ (Z : Set (EuclideanSpace ℝ (Fin s)))ᶜ ∩
      ⋃ z : Z, ball (z : EuclideanSpace ℝ (Fin s)) δ) :
    y ∈ ({(ballIndex y hy.2 : EuclideanSpace ℝ (Fin s))}ᶜ ∩
      ball (ballIndex y hy.2 : EuclideanSpace ℝ (Fin s)) δ) :=
  ⟨fun h => hy.1 (by rw [Set.mem_singleton_iff.1 h]; exact (ballIndex y hy.2).2),
    mem_ball_ballIndex y hy.2⟩

/- The map out of the union pair induced by a cofan. -/
private def unionDesc (hZ : Separated Z δ)
    (t : Cofan (fun z : Z => localPair δ (z : EuclideanSpace ℝ (Fin s)))) :
    unionPair Z δ ⟶ t.pt :=
  TopPair.ofHom
    (TopCat.ofHom
      { toFun := fun u => TopPair.Hom.fst (t.inj (ballIndex u.1 u.2))
          ⟨u.1, mem_ball_ballIndex u.1 u.2⟩
        continuous_toFun := by
          refine continuous_iff_continuousAt.2 fun u => ?_
          set z := ballIndex u.1 u.2
          have hV : IsOpen {v : (⋃ z : Z, ball (z : EuclideanSpace ℝ (Fin s)) δ :
              Set (EuclideanSpace ℝ (Fin s))) | v.1 ∈ ball (z : EuclideanSpace ℝ (Fin s)) δ} :=
            isOpen_ball.preimage continuous_subtype_val
          refine (ContinuousOn.continuousAt ?_ (hV.mem_nhds (mem_ball_ballIndex u.1 u.2)))
          rw [continuousOn_iff_continuous_domRestrict]
          have hc : Continuous fun v : {v : (⋃ z : Z, ball (z : EuclideanSpace ℝ (Fin s)) δ :
              Set (EuclideanSpace ℝ (Fin s))) | v.1 ∈ ball (z : EuclideanSpace ℝ (Fin s)) δ} =>
              TopPair.Hom.fst (t.inj z) ⟨v.1.1, v.2⟩ :=
            (TopPair.Hom.fst (t.inj z)).hom.continuous.comp (by fun_prop)
          refine hc.congr fun v => ?_
          exact inj_fst_congr t (ballIndex_eq hZ v.1.2 v.2).symm _ _ _ })
    (TopCat.ofHom
      { toFun := fun u => TopPair.Hom.snd (t.inj (ballIndex u.1 u.2.2))
          ⟨u.1, mem_local_of_mem_unionSnd u.2⟩
        continuous_toFun := by
          refine continuous_iff_continuousAt.2 fun u => ?_
          set z := ballIndex u.1 u.2.2
          have hV : IsOpen {v : ((Z : Set (EuclideanSpace ℝ (Fin s)))ᶜ ∩
              ⋃ z : Z, ball (z : EuclideanSpace ℝ (Fin s)) δ : Set (EuclideanSpace ℝ (Fin s))) |
              v.1 ∈ ball (z : EuclideanSpace ℝ (Fin s)) δ} :=
            isOpen_ball.preimage continuous_subtype_val
          refine (ContinuousOn.continuousAt ?_ (hV.mem_nhds (mem_ball_ballIndex u.1 u.2.2)))
          rw [continuousOn_iff_continuous_domRestrict]
          have hc : Continuous fun v : {v : ((Z : Set (EuclideanSpace ℝ (Fin s)))ᶜ ∩
              ⋃ z : Z, ball (z : EuclideanSpace ℝ (Fin s)) δ : Set (EuclideanSpace ℝ (Fin s))) |
              v.1 ∈ ball (z : EuclideanSpace ℝ (Fin s)) δ} =>
              TopPair.Hom.snd (t.inj z) ⟨v.1.1, fun h => v.1.2.1 (by
                rw [Set.mem_singleton_iff.1 h]; exact z.2), v.2⟩ :=
            (TopPair.Hom.snd (t.inj z)).hom.continuous.comp (by fun_prop)
          refine hc.congr fun v => ?_
          exact inj_snd_congr t (ballIndex_eq hZ v.1.2.2 v.2).symm _ _ _ })
    (by
      ext u
      exact TopPair.Hom.w_apply (t.inj (ballIndex u.1 u.2.2)) ⟨u.1, mem_local_of_mem_unionSnd u.2⟩)

private theorem topPair_hom_ext {P Q : TopPair.{0}} {f g : P ⟶ Q}
    (h₁ : ∀ x, TopPair.Hom.fst f x = TopPair.Hom.fst g x)
    (h₂ : ∀ x, TopPair.Hom.snd f x = TopPair.Hom.snd g x) : f = g := by
  ext x
  · exact h₂ x
  · exact h₁ x

/- **The union pair is the coproduct of the local pairs.** -/
private def unionPairIsColimit (hZ : Separated Z δ) :
    IsColimit (Cofan.mk (unionPair Z δ) (localToUnion hZ)) :=
  Cofan.IsColimit.mk _ (unionDesc hZ)
    (fun t z => by
      refine topPair_hom_ext (fun y => ?_) (fun y => ?_)
      · change TopPair.Hom.fst (t.inj (ballIndex y.1 (mem_iUnion_of_mem z y.2))) ⟨y.1, _⟩ =
          TopPair.Hom.fst (t.inj z) y
        exact inj_fst_congr t (ballIndex_eq hZ _ y.2) _ _ _
      · change TopPair.Hom.snd (t.inj (ballIndex y.1 (mem_iUnion_of_mem z y.2.2))) ⟨y.1, _⟩ =
          TopPair.Hom.snd (t.inj z) y
        exact inj_snd_congr t (ballIndex_eq hZ _ y.2.2) _ _ _)
    (fun t m hm => by
      refine topPair_hom_ext (fun u => ?_) (fun u => ?_)
      · have h := congrArg (fun f : localPair δ ((ballIndex u.1 u.2 : Z) : EuclideanSpace ℝ (Fin s))
            ⟶ t.pt => TopPair.Hom.fst f ⟨u.1, mem_ball_ballIndex u.1 u.2⟩)
          (hm (ballIndex u.1 u.2))
        exact h
      · have h := congrArg (fun f : localPair δ ((ballIndex u.1 u.2.2 : Z) :
            EuclideanSpace ℝ (Fin s)) ⟶ t.pt =>
            TopPair.Hom.snd f ⟨u.1, mem_local_of_mem_unionSnd u.2⟩)
          (hm (ballIndex u.1 u.2.2))
        exact h)

/-- **The inclusion of a local pair into `(ℝˢ, ℝˢ ∖ Z)`.** For a finite set `Z ⊆ ℝˢ` with
`Separated Z δ` and `z ∈ Z`, the inclusion `(B(z, δ), B(z, δ) ∖ {z}) → (ℝˢ, ℝˢ ∖ Z)`.

Source: introduced here. -/
def localToComplement (hZ : Separated Z δ) (z : Z) :
    localPair δ (z : EuclideanSpace ℝ (Fin s)) ⟶ subPair s (Z : Set (EuclideanSpace ℝ (Fin s)))ᶜ :=
  localToUnion hZ z ≫ excisionTopPairHom (TopCat.of (EuclideanSpace ℝ (Fin s)))
    ((Z : Set (EuclideanSpace ℝ (Fin s)))ᶜ) (⋃ z : Z, ball (z : EuclideanSpace ℝ (Fin s)) δ)

/-- **Local homology at finitely many points splits over small balls.** Let `Z ⊆ ℝˢ` be a finite
set with `Separated Z δ` and `δ > 0`. Every class `a` in `H_s(ℝˢ, ℝˢ ∖ Z; ℤ)` is a sum over `z ∈ Z`
of the images, under the inclusions `(B(z, δ), B(z, δ) ∖ {z}) → (ℝˢ, ℝˢ ∖ Z)`, of classes
`b z` in `H_s(B(z, δ), B(z, δ) ∖ {z}; ℤ)`.

Source: [A. Hatcher, *Algebraic Topology* (§2.2, proof of Proposition 2.30, p.
136)][hatcher2022online], by excision and the additivity of homology. -/
theorem exists_eq_sum_localToComplement (hZ : Separated Z δ) (hδ : 0 < δ)
    (a : (Hs s).obj (subPair s (Z : Set (EuclideanSpace ℝ (Fin s)))ᶜ)) :
    ∃ b : (z : Z) → (Hs s).obj (localPair δ (z : EuclideanSpace ℝ (Fin s))),
      a = ∑ z, (Hs s).map (localToComplement hZ z) (b z) := by
  have hcover : (univ : Set (EuclideanSpace ℝ (Fin s))) ⊆
      interior ((Z : Set (EuclideanSpace ℝ (Fin s)))ᶜ) ∪
        interior (⋃ z : Z, ball (z : EuclideanSpace ℝ (Fin s)) δ) := by
    rw [(Z.finite_toSet.isClosed.isOpen_compl).interior_eq,
      (isOpen_iUnion fun _ => isOpen_ball).interior_eq]
    intro y _
    by_cases hy : y ∈ (Z : Set (EuclideanSpace ℝ (Fin s)))
    · exact Or.inr (mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self hδ⟩)
    · exact Or.inl hy
  let exc : (Hs s).obj (unionPair Z δ) ≅
      (Hs s).obj (subPair s (Z : Set (EuclideanSpace ℝ (Fin s)))ᶜ) :=
    excisionHomologyIso (TopCat.of (EuclideanSpace ℝ (Fin s)))
      ((Z : Set (EuclideanSpace ℝ (Fin s)))ᶜ) (⋃ z : Z, ball (z : EuclideanSpace ℝ (Fin s)) δ)
      (AddCommGrpCat.of ℤ) hcover s
  have hexc : exc.hom = (Hs s).map (excisionTopPairHom (TopCat.of (EuclideanSpace ℝ (Fin s)))
      ((Z : Set (EuclideanSpace ℝ (Fin s)))ᶜ) (⋃ z : Z, ball (z : EuclideanSpace ℝ (Fin s)) δ)) :=
    rfl
  let hc := isColimitCofanMkObjOfIsColimit (Hs s)
    (fun z : Z => localPair δ (z : EuclideanSpace ℝ (Fin s))) _ (unionPairIsColimit hZ)
  let e := (colimit.isColimit _).coconePointUniqueUpToIso hc
  obtain ⟨y, hy⟩ := exists_eq_sum_sigma_ι
    (fun z : Z => (Hs s).obj (localPair δ (z : EuclideanSpace ℝ (Fin s)))) (e.inv (exc.inv a))
  refine ⟨y, ?_⟩
  have he : ∀ z : Z, Sigma.ι (fun z : Z => (Hs s).obj (localPair δ (z : EuclideanSpace ℝ (Fin s))))
      z ≫ e.hom = (Hs s).map (localToUnion hZ z) := fun z =>
    IsColimit.comp_coconePointUniqueUpToIso_hom (colimit.isColimit _) hc ⟨z⟩
  let F := fun z : Z => (Hs s).obj (localPair δ (z : EuclideanSpace ℝ (Fin s)))
  calc a = exc.hom (e.hom (e.inv (exc.inv a))) := by simp
    _ = exc.hom (e.hom (∑ z, Sigma.ι F z (y z))) := by rw [← hy]
    _ = ∑ z, exc.hom (e.hom (Sigma.ι F z (y z))) := by rw [map_sum, map_sum]
    _ = ∑ z, (Hs s).map (localToComplement hZ z) (y z) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Category.assoc, he z,
        hexc, localToComplement]
      exact (ConcreteCategory.congr_hom ((Hs s).map_comp (localToUnion hZ z)
        (excisionTopPairHom (TopCat.of (EuclideanSpace ℝ (Fin s)))
          ((Z : Set (EuclideanSpace ℝ (Fin s)))ᶜ)
          (⋃ z : Z, ball (z : EuclideanSpace ℝ (Fin s)) δ))) (y z)).symm

/-- **The inclusion `(ℝˢ, ℝˢ ∖ A) → (ℝˢ, ℝˢ ∖ B)` for `B ⊆ A`**, given by the identity of `ℝˢ`.

Source: introduced here. -/
def complIncl {A B : Set (EuclideanSpace ℝ (Fin s))} (h : B ⊆ A) : subPair s Aᶜ ⟶ subPair s Bᶜ :=
  pairMap (ContinuousMap.id _) fun _ hy hyB => hy (h hyB)

/- The excision map of the local pair at `z` into `(ℝˢ, ℝˢ ∖ {z})`. -/
private abbrev localExc (δ : ℝ) (z : EuclideanSpace ℝ (Fin s)) :
    localPair δ z ⟶ subPair s ({z} : Set (EuclideanSpace ℝ (Fin s)))ᶜ :=
  excisionTopPairHom (TopCat.of (EuclideanSpace ℝ (Fin s))) ({z}ᶜ) (ball z δ)

private theorem localToComplement_comp_complIncl_self (hZ : Separated Z δ) (z : Z) :
    localToComplement hZ z ≫ complIncl (Set.singleton_subset_iff.2 (Finset.mem_coe.2 z.2)) =
      localExc δ (z : EuclideanSpace ℝ (Fin s)) :=
  topPair_hom_ext (fun _ => rfl) (fun _ => rfl)

private theorem Hs_map_localToComplement_comp_complIncl_of_ne (hZ : Separated Z δ) (hδ : 0 < δ)
    {z z' : Z} (hzz' : z ≠ z') :
    (Hs s).map (localToComplement hZ z ≫
      complIncl (Set.singleton_subset_iff.2 (Finset.mem_coe.2 z'.2))) = 0 := by
  have hnot : (z' : EuclideanSpace ℝ (Fin s)) ∉ ball (z : EuclideanSpace ℝ (Fin s)) δ := by
    intro h
    have h1 := hZ z z.2 z' z'.2 (fun h => hzz' (Subtype.ext h))
    rw [mem_ball, dist_comm] at h
    linarith
  let f₁ : localPair δ (z : EuclideanSpace ℝ (Fin s)) ⟶
      TopPair.diag.obj (TopCat.of (ball (z : EuclideanSpace ℝ (Fin s)) δ)) :=
    TopPair.ofHom (𝟙 _) (TopCat.ofHom ⟨fun y => ⟨y.1, y.2.2⟩, by fun_prop⟩) (by ext; rfl)
  let f₂ : TopPair.diag.obj (TopCat.of (ball (z : EuclideanSpace ℝ (Fin s)) δ)) ⟶
      subPair s ({(z' : EuclideanSpace ℝ (Fin s))} : Set (EuclideanSpace ℝ (Fin s)))ᶜ :=
    TopPair.ofHom (TopCat.ofHom ⟨fun y => y.1, by fun_prop⟩)
      (TopCat.ofHom ⟨fun y => ⟨y.1, fun h => hnot (by
        rw [← Set.mem_singleton_iff.1 h]; exact y.2)⟩, by fun_prop⟩) (by ext; rfl)
  have hfac : localToComplement hZ z ≫
      complIncl (Set.singleton_subset_iff.2 (Finset.mem_coe.2 z'.2)) = f₁ ≫ f₂ :=
    topPair_hom_ext (fun _ => rfl) (fun _ => rfl)
  rw [hfac, Functor.map_comp, (isZero_Hs_diag s _).eq_zero_of_tgt ((Hs s).map f₁),
    Limits.zero_comp]

/-- **Additivity of the induced map over finitely many zeros.** Let `Z ⊆ ℝˢ` be a finite set with
`Separated Z δ` and `δ > 0`. Let `H` be a continuous self-map of `ℝˢ` with no zeros off `Z`, and for
each `z ∈ Z` let `H_z` be a continuous self-map of `ℝˢ` with no zeros off `{z}` that agrees with `H`
on `B(z, δ)`. Then for every class `a` in `H_s(ℝˢ, ℝˢ ∖ Z; ℤ)`, the image of `a` under the map
induced by `H` is the sum over `z ∈ Z` of the images of `a` under the maps induced by the `H_z`,
each precomposed with the inclusion `(ℝˢ, ℝˢ ∖ Z) → (ℝˢ, ℝˢ ∖ {z})`.

Source: [A. Hatcher, *Algebraic Topology* (§2.2, proof of Proposition 2.30, p.
136)][hatcher2022online]. -/
theorem Hs_map_pairMap_eq_sum (hZ : Separated Z δ) (hδ : 0 < δ)
    (H : C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)))
    (hH : MapsTo H (Z : Set (EuclideanSpace ℝ (Fin s)))ᶜ ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ)
    (Hz : Z → C(EuclideanSpace ℝ (Fin s), EuclideanSpace ℝ (Fin s)))
    (hHz : ∀ z, MapsTo (Hz z) ({(z : EuclideanSpace ℝ (Fin s))} : Set _)ᶜ
      ({0} : Set (EuclideanSpace ℝ (Fin s)))ᶜ)
    (hagree : ∀ z : Z, ∀ y ∈ ball (z : EuclideanSpace ℝ (Fin s)) δ, Hz z y = H y)
    (a : (Hs s).obj (subPair s (Z : Set (EuclideanSpace ℝ (Fin s)))ᶜ)) :
    (Hs s).map (pairMap H hH) a = ∑ z : Z, (Hs s).map (pairMap (Hz z) (hHz z))
      ((Hs s).map (complIncl (Set.singleton_subset_iff.2 (Finset.mem_coe.2 z.2))) a) := by
  classical
  obtain ⟨b, rfl⟩ := exists_eq_sum_localToComplement hZ hδ a
  have hloc : ∀ z : Z, localToComplement hZ z ≫ pairMap H hH =
      localExc δ (z : EuclideanSpace ℝ (Fin s)) ≫ pairMap (Hz z) (hHz z) := fun z =>
    topPair_hom_ext (fun y => (hagree z y.1 y.2).symm)
      (fun y => Subtype.ext (hagree z y.1 y.2.2).symm)
  simp only [map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_eq_single z]
  · rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      hloc, ← Category.assoc, localToComplement_comp_complIncl_self]
  · intro z' _ hz'
    have h0 : (Hs s).map (localToComplement hZ z) ≫ ((Hs s).map
        (complIncl (Set.singleton_subset_iff.2 (Finset.mem_coe.2 z'.2))) ≫
          (Hs s).map (pairMap (Hz z') (hHz z'))) = 0 := by
      rw [← Category.assoc, ← Functor.map_comp,
        Hs_map_localToComplement_comp_complIncl_of_ne hZ hδ (Ne.symm hz'), Limits.zero_comp]
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, h0]
    rfl
  · intro h; exact absurd (Finset.mem_univ _) h

end MathlibExt.AlgebraicTopology.EuclideanPair
