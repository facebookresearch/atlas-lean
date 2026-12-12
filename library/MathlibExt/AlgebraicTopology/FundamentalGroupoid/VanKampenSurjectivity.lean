/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.Topology.Sets.OpenCover
import MathlibExt.Topology.Homotopy.PathOpenCoverGrid

/-!
# Surjectivity in the van Kampen theorem

For an indexed open cover with a common basepoint and path-connected pairwise intersections,
loops in the members of the cover generate the fundamental group of the whole space. No
condition on triple intersections is needed for this part of the van Kampen theorem.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022),
  Lemma 1.15, p. 35, and the first assertion of Theorem 1.20, p. 43.
  Page numbers here are those of that edition.
-/

public section

open CategoryTheory Set TopologicalSpace

noncomputable section

namespace FundamentalGroup

variable {X ι : Type*} [TopologicalSpace X] (U : ι → Opens X) {x : X} (hx : ∀ i, x ∈ U i)

namespace VanKampen

private abbrev inclusion (i : ι) : FundamentalGroup (U i) ⟨x, hx i⟩ →* FundamentalGroup X x :=
  map (ContinuousMap.subtypeVal (U i : Set X)) ⟨x, hx i⟩

private abbrev K := (Monoid.CoprodI.lift (inclusion U hx)).range
private abbrev arr {a b : X} (p : Path a b) :
    FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b :=
  Path.Homotopic.Quotient.mk p

private lemma arr_trans {a b c : X} (s : Path a b) (t : Path b c) :
    arr (s.trans t) = arr s ≫ arr t := rfl
private lemma arr_symm {a b : X} (s : Path a b) : arr s.symm = inv (arr s) :=
  Groupoid.inv_eq_inv (arr s)

private lemma small_mem (i : ι) (p : Path x x) (h : range p ⊆ U i) :
    fromArrow (arr p) ∈ K U hx := by
  let q : Path (⟨x, hx i⟩ : U i) ⟨x, hx i⟩ :=
    { toFun t := ⟨p t, h (mem_range_self _)⟩
      continuous_toFun := p.continuous.subtype_mk _
      source' := Subtype.ext p.source
      target' := Subtype.ext p.target }
  refine ⟨Monoid.CoprodI.of (i := i) (fromArrow (arr q)), ?_⟩
  rw [Monoid.CoprodI.lift_of]
  rfl

-- Closing a path class by paths from cover members gives a loop in the image of the free product.
private def ClosesInRange {a b : X}
    (f : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b) : Prop :=
  ∀ (i j : ι) (s : Path x a) (t : Path x b), range s ⊆ U i → range t ⊆ U j →
    fromArrow (arr s ≫ f ≫ inv (arr t)) ∈ K U hx

private lemma closesInRange_of_small (hinter : ∀ i j, IsPathConnected ((U i : Set X) ∩ U j))
    {a b : X} (k : ι) (p : Path a b) (hp : range p ⊆ U k) : ClosesInRange U hx (arr p) := by
  intro i j s t hs ht
  obtain ⟨l, hl⟩ := (hinter i k).joinedIn x ⟨hx i, hx k⟩ a
    ⟨hs s.target_mem_range, hp p.source_mem_range⟩
  obtain ⟨r, hr⟩ := (hinter k j).joinedIn x ⟨hx k, hx j⟩ b
    ⟨hp p.target_mem_range, ht t.target_mem_range⟩
  have h₁ := small_mem U hx i (s.trans l.symm) (by
    rw [Path.trans_range, Path.symm_range]
    exact union_subset hs (range_subset_iff.mpr fun z ↦ (hl z).1))
  have h₂ := small_mem U hx k (l.trans (p.trans r.symm)) (by
    simp only [Path.trans_range, Path.symm_range]
    exact union_subset (range_subset_iff.mpr fun z ↦ (hl z).2)
      (union_subset hp (range_subset_iff.mpr fun z ↦ (hr z).1)))
  have h₃ := small_mem U hx j (r.trans t.symm) (by
    rw [Path.trans_range, Path.symm_range]
    exact union_subset (range_subset_iff.mpr fun z ↦ (hr z).2) ht)
  -- Endomorphism multiplication composes in reverse traversal order.
  have h := (K U hx).mul_mem h₃ ((K U hx).mul_mem h₂ h₁)
  change fromArrow ((arr (s.trans l.symm) ≫ arr (l.trans (p.trans r.symm))) ≫
    arr (r.trans t.symm)) ∈ _ at h
  simpa only [arr_trans, arr_symm, Category.assoc, IsIso.inv_hom_id_assoc] using h

private lemma closesInRange_comp (hcover : IsOpenCover U)
    (hinter : ∀ i j, IsPathConnected ((U i : Set X) ∩ U j)) {a b c : X}
    {f : FundamentalGroupoid.mk a ⟶ FundamentalGroupoid.mk b}
    {g : FundamentalGroupoid.mk b ⟶ FundamentalGroupoid.mk c}
    (hf : ClosesInRange U hx f) (hg : ClosesInRange U hx g) : ClosesInRange U hx (f ≫ g) := by
  intro i j s t hs ht
  obtain ⟨k, hbk⟩ := hcover.exists_mem b
  obtain ⟨r, hr⟩ := (hinter k k).joinedIn x ⟨hx k, hx k⟩ b ⟨hbk, hbk⟩
  have hr' : range r ⊆ U k := range_subset_iff.mpr fun z ↦ (hr z).1
  have h := (K U hx).mul_mem (hg k j r t hr' ht) (hf i k s r hs hr')
  change fromArrow ((arr s ≫ f ≫ inv (arr r)) ≫ arr r ≫ g ≫ inv (arr t)) ∈ _ at h
  simpa only [Category.assoc, IsIso.inv_hom_id_assoc] using h

private lemma closesInRange_of_path (hcover : IsOpenCover U)
    (hinter : ∀ i j, IsPathConnected ((U i : Set X) ∩ U j)) {a b : X} (p : Path a b) :
    ClosesInRange U hx (arr p) := by
  obtain ⟨N, hN, hsub⟩ := exists_uniformGrid_subordinate U hcover p
  let t := unitInterval.uniformGrid N
  have work (k : ℕ) : ClosesInRange U hx (arr (p.subpath (t 0) (t (k + 1)))) := by
    induction k with
    | zero =>
      obtain ⟨i, hi⟩ := hsub 0
      exact closesInRange_of_small U hx hinter i _ hi
    | succ k ih =>
      obtain ⟨i, hi⟩ := hsub (k + 1)
      have h := closesInRange_comp U hx hcover hinter ih (closesInRange_of_small U hx hinter i _ hi)
      change ClosesInRange U hx ((Path.Homotopic.Quotient.mk (p.subpath (t 0) (t (k + 1)))).trans
        (.mk (p.subpath (t (k + 1)) (t (k + 2))))) at h
      rwa [Path.Homotopic.mk_subpath_trans_mk_subpath] at h
  have h := work (N - 1)
  have hend : t (N - 1 + 1) = 1 := unitInterval.uniformGrid_top hN (by omega)
  rw [hend, show t 0 = 0 from unitInterval.uniformGrid_zero _, Path.subpath_zero_one] at h
  have cast_iff {a' b' : X} (ha : a' = a) (hb : b' = b) :
      ClosesInRange U hx (arr (p.cast ha hb)) ↔ ClosesInRange U hx (arr p) := by
    subst a'
    subst b'
    rfl
  exact (cast_iff p.source p.target).mp h

end VanKampen

open VanKampen

/-- **Surjectivity in the van Kampen theorem.** Let $X$ be covered by open sets $U_i$ with a
common point $x$. Suppose $U_i \cap U_j$ is path-connected for every $i,j$, including $i=j$.
The homomorphism from the free product of the groups $\pi_1(U_i,x)$ to $\pi_1(X,x)$ induced by
the inclusions is surjective.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Theorem 1.20, p. 43 (surjectivity), and Lemma 1.15, p. 35. -/
theorem vanKampen_surjective (hcover : IsOpenCover U)
    (hinter : ∀ i j, IsPathConnected ((U i : Set X) ∩ U j)) :
    Function.Surjective (Monoid.CoprodI.lift (M := fun i ↦ FundamentalGroup (U i) ⟨x, hx i⟩)
      (N := FundamentalGroup X x) fun i ↦
      map (ContinuousMap.subtypeVal (U i : Set X)) (⟨x, hx i⟩ : U i)) := by
  intro g
  obtain ⟨p, hp⟩ := Path.Homotopic.Quotient.mk_surjective g.asHom
  obtain ⟨i, hi⟩ := hcover.exists_mem x
  have hh : range (Path.refl x) ⊆ U i := by simpa using hi
  have h := closesInRange_of_path U hx hcover hinter p i i (Path.refl x) (Path.refl x) hh hh
  change fromArrow (𝟙 _ ≫ arr p ≫ inv (𝟙 _)) ∈ K U hx at h
  simpa [arr, hp] using h

/-- **Loop decomposition subordinate to an open cover.** Let $x$ belong to every member of an
open cover $(U_i)$ of $X$. If all intersections $U_i \cap U_j$ are path-connected, including
those with $i=j$, then each loop at $x$ represents a finite product of images of loop classes
from single members of the cover. Each factor is represented by a loop in its own $U_i$ at $x$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, Lemma 1.15, p. 35. -/
theorem exists_prod_loops_of_openCover (hcover : IsOpenCover U)
    (hinter : ∀ i j, IsPathConnected ((U i : Set X) ∩ U j)) (p : Path x x) :
    ∃ w : List (Σ i, Path (⟨x, hx i⟩ : U i) ⟨x, hx i⟩),
      (w.map fun l ↦ map (ContinuousMap.subtypeVal (U l.1 : Set X)) ⟨x, hx l.1⟩
        (fromPath (.mk l.2))).prod = fromPath (.mk p) := by
  obtain ⟨g, hg⟩ := vanKampen_surjective U hx hcover hinter (fromPath (.mk p))
  rw [← hg]
  clear hg
  induction g using Monoid.CoprodI.induction_left with
  | one => exact ⟨[], (map_one _).symm⟩
  | @mul i c g ih =>
    obtain ⟨w, hw⟩ := ih
    obtain ⟨q, hq⟩ := Path.Homotopic.Quotient.mk_surjective c.asHom
    refine ⟨⟨i, q⟩ :: w, ?_⟩
    rw [map_mul]
    refine congrArg₂ (· * ·) ?_ hw
    change inclusion U hx i (fromPath (.mk q)) = Monoid.CoprodI.lift (inclusion U hx) _
    rw [Monoid.CoprodI.lift_of, hq]

end FundamentalGroup
