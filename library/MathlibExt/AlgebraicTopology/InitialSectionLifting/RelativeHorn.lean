/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.InitialSectionLifting.Horizontal

/-!
# The relative zero horn with its horizontal edges

Except for a single edge with a zero-dimensional parameter, every
required first edge occurs on the horn or on the parameter boundary.
For that single edge use a transport over its specified projection.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

universe u v w

namespace MathlibExt.AlgebraicTopology.InitialSectionLifting

open CategoricalCocartesianSections

/-- Existence of cocartesian lifts over one given base edge, for every
source in its initial fibre. -/
@[expose] public def Transports {E B : SSet.{u}} (p : E ⟶ B) (b : B _⦋1⦌) : Prop :=
  ∀ x : E _⦋0⦌, p.app _ x = B.δ 1 b →
    ∃ e : E _⦋1⦌, E.δ 1 e = x ∧ p.app _ e = b ∧ IsCocartesianEdge p e

private lemma front_mem (m : ℕ) : front.{u} (m + 1) ∈ Λ[m + 2, 0].obj _ := by
  rw [mem_horn_iff_notMem_range]
  refine ⟨2, fun h ↦ absurd (show 2 = 0 from congrArg Fin.val h) (by decide), ?_⟩
  rintro ⟨i, hi⟩
  have h := congrArg Fin.val hi
  fin_cases i
  · exact absurd (show 0 = 2 from h) (by decide)
  · exact absurd (show 1 = 2 from h) (by decide)

private lemma horn_point (d : ℕ) (x : (Λ[1, 0] : SSet.{u}) _⦋d⦌) :
    x.val = stdSimplex.const 1 0 _ := by
  obtain ⟨j, hj, h⟩ := (mem_horn_iff_notMem_range _ _).mp x.property
  obtain rfl : j = 1 := by fin_cases j <;> simp_all
  ext i : 2
  have hne : x.val i ≠ 1 := fun he ↦ h ⟨i, he⟩
  exact congrArg Fin.val ((show ∀ k : Fin 2, k ≠ 1 → k = 0 by decide) _ hne)


private lemma at_source {E : SSet.{u}}
    (z : (Λ[1, 0].toSSet ⊗ (Δ[0] : SSet.{u})) _⦋0⦌)
    {a b : Λ[1, 0].toSSet ⊗ (Δ[0] : SSet.{u}) ⟶ E}
    (h : a.app _ z = b.app _ z) : a = b := by
  ext ⟨⟨d⟩⟩ x
  let π := (SimplexCategory.const ⦋d⦌ ⦋0⦌ 0).op
  have hx : (Λ[1, 0].toSSet ⊗ Δ[0]).map π z = x := by
    refine Prod.ext (Subtype.ext ((horn_point _ _).trans (horn_point d x.1).symm)) ?_
    ext i
    exact congrArg Fin.val ((show ∀ a b : Fin 1, a = b by decide) _ _)
  rw [← hx]
  exact (congrArg (fun f ↦ f z) (a.naturality π)).trans
    ((congrArg (E.map π) h).trans (congrArg (fun f ↦ f z) (b.naturality π)).symm)

variable {C : Type u} [Category.{v} C] {E : SSet.{max w v u}}
    (p : E ⟶ SSet.uliftFunctor.{w}.obj (nerve C))


private lemma single_edge (q : Δ[1] ⟶ SSet.uliftFunctor.{w}.obj (nerve C))
    (hl : Transports p (q.app _ (front 0)))
    (a : (Λ[1, 0] : SSet.{max w v u}) ⊗ Δ[0] ⟶ E)
    (ha : a ≫ p = fst _ _ ≫ Λ[1, 0].ι ≫ q) :
    ∃ b : Δ[1] ⊗ Δ[0] ⟶ E, Λ[1, 0].ι ▷ _ ≫ b = a ∧
      b ≫ p = fst _ _ ≫ q ∧
      ∀ r : (Δ[0] : SSet.{max w v u}) _⦋0⦌,
        IsCocartesianEdge p (b.app _ (front 0, (Δ[0] : SSet).σ 0 r)) := by
  let j : (Λ[1, 0] : SSet.{max w v u}) _⦋0⦌ :=
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.δ 1),
      (objEquiv_symm_δ_mem_horn_iff _ _).mpr (by decide)⟩
  let z : (Λ[1, 0].toSSet ⊗ (Δ[0] : SSet.{max w v u})) _⦋0⦌ := (j, stdSimplex.obj₀Equiv.symm 0)
  have eq : p.app _ (a.app _ z) =
      (SSet.uliftFunctor.{w}.obj (nerve C)).δ 1 (q.app _ (front 0)) := by
    rw [← δ_naturality_apply, front_zero]
    exact ConcreteCategory.congr_hom (congr_app ha _) z
  obtain ⟨e, hs, hp, he⟩ := hl _ eq
  let t := SSet.yonedaEquiv.symm e
  have ht : t ≫ p = q := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hp, front_zero]
    rfl
  refine ⟨fst _ _ ≫ t, ?_, by rw [Category.assoc, ht], fun r ↦ ?_⟩
  · have h₀ : t.app _ j.val = a.app _ z := hs
    apply at_source z
    exact h₀
  · change IsCocartesianEdge p (t.app _ (front 0))
    rw [front_zero]
    exact (show t.app _ (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = e from
      SSet.yonedaEquiv.apply_symm_apply e).symm ▸ he

variable {m n : ℕ}

private lemma supplied {T : (Δ[m + 1] : SSet.{max w v u}).Subcomplex}
    (a : (T.unionProd ∂Δ[n]).toSSet ⟶ E)
    (ha : Horizontal p (Subcomplex.unionProd.ι₂ T ∂Δ[n] ≫ a))
    (hb : Horizontal p (Subcomplex.unionProd.ι₁ T ∂Δ[n] ≫ a))
    (h : front m ∈ T.obj _ ∨ 0 < n) (r : (Δ[n] : SSet.{max w v u}) _⦋0⦌) :
    ∃ h : (front m, (Δ[n] : SSet).σ 0 r) ∈ (T.unionProd ∂Δ[n]).obj _,
      IsCocartesianEdge p (a.app _ ⟨_, h⟩) := by
  rcases h with h | h
  · exact ⟨Or.inr ⟨h, trivial⟩, ha r ⟨_, h⟩⟩
  · have hr : r ∈ ∂Δ[n].obj _ := by rw [boundary_obj_eq_univ _ _ h]; trivial
    exact ⟨Or.inl ⟨trivial, ∂Δ[n].map (SimplexCategory.σ 0).op hr⟩, hb ⟨r, hr⟩ _⟩

/-- Fill a relative zero horn over a simplex in a lifted ordinary nerve.
The inner fibration has quasicategorical source. The two boundary maps
agree on their intersection and are cocartesian at parameter vertices.
Only a single edge with a zero-dimensional parameter requires transport. -/
public lemma fill_relative [Quasicategory E] [InnerFibration p]
    (q : Δ[m + 1] ⟶ SSet.uliftFunctor.{w}.obj (nerve C))
    (hl : m = 0 → n = 0 → Transports p (q.app _ (front m)))
    (a : Λ[m + 1, 0].toSSet ⊗ Δ[n] ⟶ E) (b : Δ[m + 1] ⊗ ∂Δ[n].toSSet ⟶ E)
    (ha : a ≫ p = fst _ _ ≫ Λ[m + 1, 0].ι ≫ q) (hb : b ≫ p = fst _ _ ≫ q)
    (hab : Λ[m + 1, 0].ι ▷ _ ≫ b = _ ◁ ∂Δ[n].ι ≫ a)
    (ha' : Horizontal p a) (hb' : Horizontal p b) :
    ∃ c : Δ[m + 1] ⊗ Δ[n] ⟶ E, Λ[m + 1, 0].ι ▷ _ ≫ c = a ∧
      _ ◁ ∂Δ[n].ι ≫ c = b ∧ c ≫ p = fst _ _ ≫ q ∧ Horizontal p c := by
  by_cases h : front m ∈ Λ[m + 1, 0].obj (op ⦋1⦌) ∨ 0 < n
  · let s := Subcomplex.unionProd.isPushout Λ[m + 1, 0] ∂Δ[n]
    let d := s.desc b a hab
    have h₁ : Subcomplex.unionProd.ι₁ _ _ ≫ d = b := s.inl_desc _ _ _
    have h₂ : Subcomplex.unionProd.ι₂ _ _ ≫ d = a := s.inr_desc _ _ _
    have hd : d ≫ p = (Λ[m + 1, 0].unionProd ∂Δ[n]).ι ≫ fst _ _ ≫ q := by
      apply s.hom_ext
      · rw [← Category.assoc, h₁, hb, ← Category.assoc, Subcomplex.unionProd.ι₁_ι,
          whiskerLeft_fst_assoc]
      · rw [← Category.assoc, h₂, ha, Subcomplex.unionProd.ι₂_ι_assoc,
          whiskerRight_fst_assoc]
    have hm := supplied p d (by rw [h₂]; exact ha') (by rw [h₁]; exact hb') h
    obtain ⟨c, hc, hp⟩ := fill_product_horn p d (fst _ _ ≫ q) hd
      (fun r ↦ hm (stdSimplex.obj₀Equiv.symm r))
    have ca : Λ[m + 1, 0].ι ▷ _ ≫ c = a := by
      rw [← Subcomplex.unionProd.ι₂_ι _ ∂Δ[n], Category.assoc, hc, h₂]
    refine ⟨c, ca, ?_, hp, horizontal_of_horn p c (by rw [ca]; exact ha') ?_⟩
    · rw [← Subcomplex.unionProd.ι₁_ι Λ[m + 1, 0], Category.assoc, hc, h₁]
    · intro r
      obtain ⟨hr, he⟩ := hm r
      exact (congrArg (fun f ↦ f ⟨_, hr⟩) (congr_app hc _)).symm ▸ he
  · obtain rfl : m = 0 := by
      cases m with
      | zero => rfl
      | succ m => exact (h (Or.inl (front_mem m))).elim
    obtain rfl : n = 0 := Nat.eq_zero_of_not_pos (fun hn ↦ h (Or.inr hn))
    obtain ⟨c, ca, cp, ce⟩ := single_edge p q (hl rfl rfl) a ha
    refine ⟨c, ca, ?_, cp, horizontal_of_horn p c (by rw [ca]; exact ha') ce⟩
    ext i x
    exact False.elim (boundary_zero.le i x.2.property)

end MathlibExt.AlgebraicTopology.InitialSectionLifting
