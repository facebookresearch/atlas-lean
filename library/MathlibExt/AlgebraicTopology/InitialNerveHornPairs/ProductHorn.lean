/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.InitialNerveHornPairs.PairingExtension
public import MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd

/-!
# Relative zero horns with a simplex parameter

For the pairing of a horn times a simplex relative to its parameter
boundary, the missing index is inner or zero. In the latter case the
first edge is the horizontal first edge at one parameter vertex.
-/

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace MathlibExt.AlgebraicTopology.CategoricalCocartesianSections

open QuasicategoricalModels SSet.Subcomplex.PairingCore

variable {X E B : SSet.{u}} {A : X.Subcomplex} {m n : ℕ}

/-- The first edge of a positive-dimensional standard simplex as a 1-simplex. -/
@[expose] public def front (m : ℕ) : (Δ[m + 1] : SSet.{u}) _⦋1⦌ :=
  stdSimplex.objEquiv.symm (edgeInclusion (0 : Fin (m + 2)) 1 (Fin.zero_le _))

/-- In dimension one the first edge is the generating simplex. -/
public lemma front_zero : front.{u} 0 = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
  ext i
  fin_cases i <;> rfl

private def matchesOn (a : A.toSSet ⟶ E) (p : E ⟶ B) (q : X ⟶ B)
    (k : ℕ) (x : X _⦋k⦌) (e : E _⦋k⦌) : Prop :=
  p.app _ e = q.app _ x ∧ ∀ h : x ∈ A.obj _, e = a.app _ ⟨x, h⟩

private lemma cell (a : A.toSSet ⟶ E) (p : E ⟶ B) [InnerFibration p] (q : X ⟶ B)
    {d : ℕ} (i : Fin (d + 1)) (c : Δ[d + 1] ⟶ X)
    (hc : A.preimage c ≤ Λ[d + 1, i.castSucc])
    (he : i = 0 → ∃ h : c.app _ (front d) ∈ A.obj _,
      IsCocartesianEdge p (a.app _ ⟨_, h⟩)) :
    CanFill (matchesOn a p q) i.castSucc c := by
  intro f hf
  have hf' : f ≫ p = Λ[d + 1, i.castSucc].ι ≫ c ≫ q := by
    ext k x
    exact (hf _ x).1
  suffices ∃ g : Δ[d + 1] ⟶ E, Λ[d + 1, i.castSucc].ι ≫ g = f ∧ g ≫ p = c ≫ q by
    obtain ⟨g, hg, hg'⟩ := this
    refine ⟨g, hg, fun k x => ⟨ConcreteCategory.congr_hom (congr_app hg' _) x, fun hx => ?_⟩⟩
    exact (ConcreteCategory.congr_hom (congr_app hg _) ⟨x, hc _ hx⟩).trans
      ((hf k ⟨x, hc _ hx⟩).2 hx)
  by_cases hi : i = 0
  · subst i
    obtain ⟨h, e⟩ := he rfl
    have hm : front.{u} d ∈ Λ[d + 1, 0].obj _ := hc _ h
    cases d with
    | zero =>
      exfalso
      apply objEquiv_symm_notMem_horn_of_isIso.{u} 0 (𝟙 ⦋1⦌)
      exact front_zero ▸ hm
    | succ d =>
      let y : (Λ[d + 2, 0] : SSet.{u}) _⦋1⦌ := ⟨front (d + 1), hm⟩
      let j := SSet.yonedaEquiv.symm y
      refine e d f (c ≫ q) j ?_ ?_ hf'
      · apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, firstEdge, yonedaEquiv_map]
        rfl
      · apply SSet.yonedaEquiv.injective
        erw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact (hf 1 y).2 h
  · have : HasLiftingProperty Λ[d + 1, i.castSucc].ι p :=
      mem_innerFibrations p _ (horn_ι_mem_innerHornInclusions
        (by simpa using Fin.pos_of_ne_zero hi) (Fin.castSucc_lt_last i))
    have l : CommSq f Λ[d + 1, i.castSucc].ι p (c ≫ q) := ⟨hf'⟩
    exact ⟨l.lift, l.fac_left, l.fac_right⟩

/-- If the horizontal first edge is given and cocartesian at every
parameter vertex, an inner fibration fills the relative zero horn over
any specified map on the product. -/
public theorem fill_product_horn (p : E ⟶ B) [InnerFibration p]
    (a : (Subcomplex.unionProd Λ[m + 1, 0] ∂Δ[n]).toSSet ⟶ E)
    (q : Δ[m + 1] ⊗ Δ[n] ⟶ B)
    (ha : a ≫ p = (Subcomplex.unionProd Λ[m + 1, 0] ∂Δ[n]).ι ≫ q)
    (he : ∀ r : Fin (n + 1), ∃ h : (front m, stdSimplex.objEquiv.symm
      (vertexParameter (op ⦋n⦌) r).unop) ∈ (Subcomplex.unionProd Λ[m + 1, 0] ∂Δ[n]).obj _,
        IsCocartesianEdge p (a.app _ ⟨_, h⟩)) :
    ∃ b : Δ[m + 1] ⊗ Δ[n] ⟶ E,
      (Subcomplex.unionProd Λ[m + 1, 0] ∂Δ[n]).ι ≫ b = a ∧ b ≫ p = q := by
  let P := prodStdSimplex.pairingCore.{u} (0 : Fin (m + 1)) n
  suffices ∀ s : P.ι, (Subcomplex.unionProd Λ[m + 1, 0] ∂Δ[n]).preimage
      (SSet.yonedaEquiv.symm (P.simplex s)) ≤ Λ[P.dim s + 1, P.index s] →
      CanFill (matchesOn a p q) (P.index s) (SSet.yonedaEquiv.symm (P.simplex s)) by
    obtain ⟨b, h, hb⟩ := P.extend a (R := matchesOn a p q)
      (fun _ x => ⟨ConcreteCategory.congr_hom (congr_app ha _) x, fun _ => rfl⟩) this
    refine ⟨b, h, ?_⟩
    ext k x
    exact (hb _ x).1
  rintro ⟨x, d, hd, i, hi⟩ hc
  apply cell a p q i _ hc
  rintro rfl
  let z := (x.cast hd).simplex
  have e : (SSet.yonedaEquiv.symm z).app _ (front d) =
      (front m, stdSimplex.objEquiv.symm (vertexParameter (op ⦋n⦌) (z.2 0)).unop) := by
    apply Prod.ext
    · ext j
      fin_cases j
      · exact congrArg Fin.val hi.simplex_fst_castSucc
      · exact congrArg Fin.val hi.simplex_fst_succ
    · ext j
      fin_cases j
      · rfl
      · exact congrArg Fin.val hi.simplex_snd_succ
  change ∃ h : (SSet.yonedaEquiv.symm z).app _ (front d) ∈
    (Subcomplex.unionProd Λ[m + 1, 0] ∂Δ[n]).obj _, IsCocartesianEdge p (a.app _ ⟨_, h⟩)
  rw [e]
  exact he _

end MathlibExt.AlgebraicTopology.CategoricalCocartesianSections
