/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.CategoryTheory.Category.Pointed
public import Mathlib.Order.Cover
public import MathlibExt.Topology.Category.TopCat.HomotopyPullback
public import MathlibExt.Topology.Category.TopCat.ZerothHomotopy

/-!
# Exact sequences of pointed sets

At a term with both an incoming and an outgoing arrow, exactness compares the incoming image
with the fiber of the outgoing map over the distinguished point. For an application, the
projection from the homotopy fiber over a point detects precisely the components sent to the
component of that point.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.1,
  explanation following Theorem 4.3, p. 344. Page numbers here are those of that edition.
* J. P. May, *A Concise Course in Algebraic Topology*, author's revised online edition
  (https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter 8, §4, p. 59
  (exactness of pointed sets), and §6, pp. 61–62 (the based fiber sequence).
-/

@[expose] public section

open CategoryTheory Set
universe u v

namespace Pointed

/-- **Exactness at a pointed set.** Two consecutive point-preserving maps $A\to B\to C$ are
exact at $B$ if the image of the first map is the fiber of the second over the point of $C$.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 8, §4, p. 59. -/
abbrev ExactAt {A B C : Pointed.{u}} (f : A ⟶ B) (g : B ⟶ C) : Prop :=
  @Function.Exact A B C f.toFun g.toFun ⟨C.point⟩

theorem exactAt_iff_range_eq {A B C : Pointed.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    ExactAt f g ↔ range f.toFun = g.toFun ⁻¹' {C.point} := by
  constructor
  · intro h; ext b; exact (h b).symm
  · intro h b; exact (Set.ext_iff.mp h b).symm

/-- **Exact sequence of pointed sets.** Let $A_i$ be pointed sets indexed by a type with a
relation $<$ (any linear order qualifies). For each immediate predecessor $j$ of $i$ (that is,
$j < i$ with nothing strictly between), let $d_{ij}:A_i\to A_j$ preserve basepoints.
The family is exact if, for every successive pair $A_i\to A_j\to A_k$, the image of the first
map is the preimage of the distinguished point of $A_k$ under the second. A term without
both arrows imposes no condition.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, after Theorem 4.3, p. 344, for the exactness condition at a term of a
sequence of pointed sets.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter 8, §4, p. 59,
for two consecutive maps of pointed sets. Indexing by immediate predecessors for an arbitrary
relation `<` is the generalization used here. -/
def IsExactSequence {ι : Type v} [LT ι] (A : ι → Pointed.{u})
    (d : ∀ ⦃i j⦄, j ⋖ i → (A i ⟶ A j)) : Prop :=
  ∀ ⦃i j k⦄ (h : j ⋖ i) (h' : k ⋖ j), ExactAt (d h) (d h')

-- Exactness is unchanged by point-preserving isomorphisms of the three terms.
theorem exactAt_iff_of_iso {A B C A' B' C' : Pointed.{u}} {f : A ⟶ B} {g : B ⟶ C}
    {f' : A' ⟶ B'} {g' : B' ⟶ C'} (a : A ≅ A') (b : B ≅ B') (c : C ≅ C')
    (hf : f ≫ b.hom = a.hom ≫ f') (hg : g ≫ c.hom = b.hom ≫ g') : ExactAt f g ↔ ExactAt f' g' := by
  have transfer {P Q R P' Q' R' : Pointed.{u}} {d : P ⟶ Q} {e : Q ⟶ R} {d' : P' ⟶ Q'}
      {e' : Q' ⟶ R'} (i : P ≅ P') (j : Q ≅ Q') (k : R ≅ R') (hd : d ≫ j.hom = i.hom ≫ d')
      (he : e ≫ k.hom = j.hom ≫ e') (h : ExactAt d e) : ExactAt d' e' := by
    intro q'
    obtain ⟨q, rfl⟩ := (ConcreteCategory.bijective_of_isIso j.hom).surjective q'
    have hpt : e'.toFun (j.hom q) = R'.point ↔ e.toFun q = R.point := by
      change e' (j.hom q) = R'.point ↔ _
      rw [← show k.hom (e q) = e' (j.hom q) from CategoryTheory.congr_fun he q,
        ← k.hom.map_point]
      exact (ConcreteCategory.bijective_of_isIso k.hom).injective.eq_iff
    refine hpt.trans ((h q).trans ⟨?_, ?_⟩)
    · rintro ⟨p, rfl⟩; exact ⟨i.hom p, (CategoryTheory.congr_fun hd p).symm⟩
    · rintro ⟨p', hp'⟩
      obtain ⟨p, rfl⟩ := (ConcreteCategory.bijective_of_isIso i.hom).surjective p'
      exact ⟨p, (ConcreteCategory.bijective_of_isIso j.hom).injective
        ((CategoryTheory.congr_fun hd p).trans hp')⟩
  exact ⟨transfer a b c hf hg, transfer a.symm b.symm c.symm (by
    change f' ≫ b.inv = a.inv ≫ f
    rw [Iso.comp_inv_eq, Category.assoc, hf, Iso.inv_hom_id_assoc]) (by
    change g' ≫ c.inv = b.inv ≫ g
    rw [Iso.comp_inv_eq, Category.assoc, hg, Iso.inv_hom_id_assoc])⟩

end Pointed

namespace TopCat
open Limits
variable {X B : TopCat.{u}}

-- A point of the homotopy fiber over b above x is the same existence condition as a path
-- from f(x) to b. Use the product and pullback universal properties to insert the path.
private theorem mem_range_homotopyFiberToTotal (f : X ⟶ B) (b : B) (x : X) :
    x ∈ range (homotopyFiberToTotal f b) ↔ Joined (f x) b := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨pathEquiv ⟨ofHom (homotopyFiberPath f b a), ?_, ?_⟩⟩
    · exact CategoryTheory.congr_fun (homotopyPullbackPath_evalZero f (const b)) a
    · exact CategoryTheory.congr_fun (homotopyPullbackPath_evalOne f (const b)) a
  · rintro ⟨p⟩
    let U := TopCat.of PUnit.{u + 1}
    let j : U ⟶ X ⨯ U := prod.lift (const x) (𝟙 U)
    let l : U ⟶ pathObject B := const (pathEquiv.symm p).hom.hom
    have h : j ≫ prod.map f (const b : U ⟶ B) = l ≫ pathEndpoints B := by
      apply prod.hom_ext
      · simp only [Category.assoc, prod.map_fst, pathEndpoints, prod.lift_fst]
        rw [← Category.assoc, show j ≫ prod.fst = const x from prod.lift_fst ..]
        ext; exact (pathEquiv.symm p).hom₀.symm
      · simp only [Category.assoc, prod.map_snd, pathEndpoints, prod.lift_snd]
        ext; exact (pathEquiv.symm p).hom₁.symm
    let k := pullback.lift j l h
    refine ⟨k PUnit.unit, ?_⟩
    have hk : k ≫ homotopyFiberToTotal f b = const x := by
      change k ≫ pullback.fst _ _ ≫ prod.fst = _
      rw [← Category.assoc, show k ≫ pullback.fst _ _ = j from pullback.lift_fst ..]
      exact prod.lift_fst ..
    exact CategoryTheory.congr_fun hk PUnit.unit

/-- **Exactness at the components of the source of a map.** Given $f:X\to B$ and $b\in B$,
let $F_b$ be its homotopy fiber with the compact-open path space: a point over $x$ carries a
path from $f(x)$ to $b$. The image of $\pi_0(F_b)\to\pi_0(X)$ is precisely the preimage of
$[b]$ under $\pi_0(f)$, where $\pi_0$ denotes the set of path components.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf),
Chapter 8, §6, pp. 61–62 (fiber-sequence exactness for based maps in compactly generated spaces,
with paths from the basepoint to $f(x)$). -/
theorem range_zerothHomotopyMap_homotopyFiberToTotal (f : X ⟶ B) (b : B) :
    range (zerothHomotopyMap (homotopyFiberToTotal f b)) =
      zerothHomotopyMap f ⁻¹' {ZerothHomotopy.mk b} := by
  ext a
  obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective a
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨v, rfl⟩ := ZerothHomotopy.mk_surjective w
    rw [← hw]
    obtain ⟨p⟩ := (mem_range_homotopyFiberToTotal f b _).mp ⟨v, rfl⟩
    exact ZerothHomotopy.sound p
  · intro h
    have hj : Joined (f x) b := Quotient.exact h
    obtain ⟨v, hv⟩ := (mem_range_homotopyFiberToTotal f b x).mpr hj
    exact ⟨.mk v, congrArg ZerothHomotopy.mk hv⟩

end TopCat
