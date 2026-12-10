/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnTower

/-!
# The actual product limit of finite negative columns

A compatible cone to the finite-column tower determines its i-th product
coordinate at width i+1. Finite compatibility recovers every other prefix.
The differential commutes with this reconstruction because it commutes with
each finite projection, and those projections jointly detect equality.

This constructs the native limiting cone and the strict cochain isomorphism
from the supplied negative product model to the ordinary limit of its actual
finite truncations. No Milnor sequence or homology-limit isomorphism is
assumed. Coefficient maps agree with the same native limit maps.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open MathlibExt.Algebra.Homology.GradedMixedCochainModels
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic.FiniteColumns
open MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnTower

universe u

namespace MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnLimit

variable {R : Type u} [CommRing R] {G : GradedMixed R} {p : ℤ}
    (M : NegativeCyclicModel G p)

/-- Reconstruct the actual i-th product coordinate from the width-(i+1) component of a cone. -/
def assemble (s : Cone (tower M)) (n : ℤ) :
    s.pt.X n ⟶ GradedMixedCochainModels.term G p n :=
  let π (i : ℕ) : s.pt.X n →ₗ[R] FiniteColumns.Coefficients G p n (i + 1) :=
    ((s.π.app (op (i + 1))).f n).hom
  ModuleCat.ofHom
    { toFun x i := π i x ⟨i, Nat.lt_succ_self i⟩
      map_add' := by
        intro x y
        funext i
        let j : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
        change π i (x + y) j = (π i x + π i y) j
        exact congrArg (fun z : FiniteColumns.Coefficients G p n (i + 1) => z j)
          ((π i).map_add x y)
      map_smul' := by
        intro r x
        funext i
        let j : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
        change π i (r • x) j = (r • π i x) j
        exact congrArg (fun z : FiniteColumns.Coefficients G p n (i + 1) => z j)
          ((π i).map_smul r x) }

/-- Actual cone compatibility recovers every finite prefix of the assembled product. -/
@[reassoc]
theorem assemble_restrict (s : Cone (tower M)) (n : ℤ) (k : ℕ) :
    assemble M s n ≫ restrict G p n k = (s.π.app (op k)).f n := by
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  refine funext fun (i : Fin k) => ?_
  have hi : i.val + 1 ≤ k := Nat.succ_le_of_lt i.isLt
  let a : op k ⟶ op (i.val + 1) := (homOfLE hi).op
  let u : s.pt ⟶ complex M (i.val + 1) := s.π.app (op (i.val + 1))
  let v : s.pt ⟶ complex M k := s.π.app (op k)
  let b : complex M k ⟶ complex M (i.val + 1) := bonding M hi
  have hNat : 𝟙 s.pt ≫ u = v ≫ b := s.π.naturality a
  have hπ : u = v ≫ b := Eq.trans (Category.id_comp u).symm hNat
  have hc : u.f n = v.f n ≫ b.f n :=
    Eq.trans (congrArg (fun q : s.pt ⟶ complex M (i.val + 1) => q.f n) hπ)
      (HomologicalComplex.comp_f v b n)
  let j : Fin (i.val + 1) := ⟨i.val, Nat.lt_succ_self i.val⟩
  have hx := congrArg (fun q : s.pt.X n ⟶ (complex M (i.val + 1)).X n =>
    (q.hom x : FiniteColumns.Coefficients G p n (i.val + 1)) j) hc
  have hcut :
      ((v.f n ≫ b.f n).hom x : FiniteColumns.Coefficients G p n (i.val + 1)) j =
        ((v.f n).hom x : FiniteColumns.Coefficients G p n k) i := rfl
  change ((u.f n).hom x : FiniteColumns.Coefficients G p n (i.val + 1)) j =
    ((v.f n).hom x : FiniteColumns.Coefficients G p n k) i
  exact Eq.trans hx hcut

/-- The compatible product reconstruction is an actual cochain map into the supplied full model. -/
def lift (s : Cone (tower M)) : s.pt ⟶ M.complex :=
  CochainComplex.ofHom (fun n => assemble M s n ≫ (M.termIso n).inv) (fun n => by
    apply (cancel_mono (M.termIso (n + 1)).hom).1
    change (assemble M s n ≫ (M.termIso n).inv) ≫ M.complex.d n (n + 1) ≫
        (M.termIso (n + 1)).hom =
      s.pt.d n (n + 1) ≫ (assemble M s (n + 1) ≫ (M.termIso (n + 1)).inv) ≫
        (M.termIso (n + 1)).hom
    simp only [Category.assoc, M.differential_eq,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    apply restrict_hom_ext G p (n + 1)
    intro k
    rw [Category.assoc, differential_restrict, ← Category.assoc, assemble_restrict,
      Category.assoc, assemble_restrict]
    let q : s.pt ⟶ complex M k := s.π.app (op k)
    have hd : (complex M k).d n (n + 1) = FiniteColumns.differential G p n k := by
      simp only [FiniteColumns.complex, CochainComplex.of_d]
    have hstep : q.f n ≫ FiniteColumns.differential G p n k =
        q.f n ≫ (complex M k).d n (n + 1) :=
      congrArg (fun d : (complex M k).X n ⟶ (complex M k).X (n + 1) => q.f n ≫ d) hd.symm
    exact Eq.trans hstep (q.comm n (n + 1)))

/-- The cochain reconstruction retains every actual finite-column cone map. -/
@[reassoc]
theorem lift_projection (s : Cone (tower M)) (k : ℕ) :
    lift M s ≫ projection M k = s.π.app (op k) := by
  apply HomologicalComplex.hom_ext
  intro n
  let a := assemble M s n
  let e := M.termIso n
  let ρ := restrict G p n k
  let q : s.pt ⟶ complex M k := s.π.app (op k)
  change (a ≫ e.inv) ≫ (e.hom ≫ ρ) = q.f n
  have hcancel : a ≫ (e.inv ≫ e.hom ≫ ρ) = a ≫ ρ :=
    congrArg (fun t : GradedMixedCochainModels.term G p n ⟶ FiniteColumns.term G p n k =>
      a ≫ t) (e.inv_hom_id_assoc ρ)
  exact Eq.trans (Category.assoc a e.inv (e.hom ≫ ρ))
    (Eq.trans hcancel (assemble_restrict M s n k))

/-- The actual full negative product complex is the native limit cone of its finite columns. -/
def isLimit : IsLimit (projectionCone M) where
  lift s := lift M s
  fac s k := lift_projection M s k.unop
  uniq s m hm := by
    apply projection_hom_ext M
    intro k
    exact (hm (op k)).trans (lift_projection M s k).symm

/-- The supplied full product model is isomorphic to the cochain limit of its finite columns. -/
def productLimitIso : M.complex ≅ limit (tower M) :=
  (isLimit M).conePointUniqueUpToIso (limit.isLimit (tower M))

/-- The actual strict limit comparison has the original finite-column projections. -/
@[reassoc (attr := simp)]
theorem productLimitIso_hom_π (k : ℕᵒᵖ) :
    (productLimitIso M).hom ≫ limit.π (tower M) k = projection M k.unop :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ _

/-- The inverse comparison retains the actual limiting finite-coordinate maps. -/
@[reassoc (attr := simp)]
theorem productLimitIso_inv_projection (k : ℕᵒᵖ) :
    (productLimitIso M).inv ≫ projection M k.unop = limit.π (tower M) k :=
  IsLimit.conePointUniqueUpToIso_inv_comp _ _ _

/-- A compatible map to all finite columns is exactly the actual assembled cochain map. -/
theorem lift_unique (s : Cone (tower M)) (g : s.pt ⟶ M.complex)
    (h : ∀ k : ℕ, g ≫ projection M k = s.π.app (op k)) : g = lift M s :=
  (isLimit M).uniq s g (fun k => h k.unop)

/-- Reconstruction of the original full-product projection cone is the identity map. -/
@[simp]
theorem lift_projectionCone : lift M (projectionCone M) = 𝟙 M.complex := by
  apply projection_hom_ext M
  intro k
  exact Eq.trans (lift_projection M (projectionCone M) k)
    (Eq.trans (projectionCone_π M (op k)) (Category.id_comp (projection M k)).symm)

/-- Read the literal i-th closing coordinate from the ordinary cochain limit. -/
def coordinate (n : ℤ) (i : ℕ) :
    (limit (tower M)).X n ⟶ (G.weight (p + (i : ℤ))).X (n - 2 * (i : ℤ)) :=
  let j : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
  (limit.π (tower M) (op (i + 1))).f n ≫
    ModuleCat.ofHom (LinearMap.proj j : FiniteColumns.Coefficients G p n (i + 1) →ₗ[R]
      (G.weight (p + (i : ℤ))).X (n - 2 * (i : ℤ)))

/-- The proved strict limit comparison has the original product value at every closing index. -/
@[reassoc]
theorem productLimitIso_coordinate (n : ℤ) (i : ℕ) :
    (productLimitIso M).hom.f n ≫ coordinate M n i =
      (M.termIso n).hom ≫ ModuleCat.ofHom (LinearMap.proj i) := by
  let q : limit (tower M) ⟶ complex M (i + 1) := limit.π (tower M) (op (i + 1))
  let e := (productLimitIso M).hom
  have h : e.f n ≫ q.f n = (projection M (i + 1)).f n :=
    Eq.trans (HomologicalComplex.comp_f e q n).symm
      (congrArg (fun g : M.complex ⟶ complex M (i + 1) => g.f n)
        (productLimitIso_hom_π M (op (i + 1))))
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  let j : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
  have hx := congrArg (fun g : M.complex.X n ⟶ (complex M (i + 1)).X n =>
    (g.hom x : FiniteColumns.Coefficients G p n (i + 1)) j) h
  have hread :
      (((projection M (i + 1)).f n).hom x : FiniteColumns.Coefficients G p n (i + 1)) j =
        ((M.termIso n).hom.hom x : GradedMixedCochainModels.Coefficients G p n) i := rfl
  change ((q.f n).hom ((e.f n).hom x) : FiniteColumns.Coefficients G p n (i + 1)) j =
    ((M.termIso n).hom.hom x : GradedMixedCochainModels.Coefficients G p n) i
  exact Eq.trans hx hread

variable {H : GradedMixed R} (N : NegativeCyclicModel H p)
    (f : MixedMap G H) (g : M.complex ⟶ N.complex)
    (hg : IsNegativeCyclicMap f p M N g)

/-- The original coefficient tower map induces the native ordinary limit map. -/
def coefficientLimitMap : limit (tower M) ⟶ limit (tower N) :=
  lim.map (ColumnTower.map M N f g hg)

/-- The native coefficient limit map has the actual finite coefficient components. -/
@[reassoc]
theorem coefficientLimitMap_π (k : ℕᵒᵖ) :
    coefficientLimitMap M N f g hg ≫ limit.π (tower N) k =
      limit.π (tower M) k ≫ (ColumnTower.map M N f g hg).app k := by
  exact limMap_π _ _

/-- Native coefficient limit maps retain the original weight-and-degree coordinate maps. -/
@[reassoc]
theorem coefficientLimitMap_coordinate (n : ℤ) (i : ℕ) :
    (coefficientLimitMap M N f g hg).f n ≫ coordinate N n i =
      coordinate M n i ≫ (f.map (p + (i : ℤ))).f (n - 2 * (i : ℤ)) := by
  let qM : limit (tower M) ⟶ complex M (i + 1) := limit.π (tower M) (op (i + 1))
  let qN : limit (tower N) ⟶ complex N (i + 1) := limit.π (tower N) (op (i + 1))
  let a := coefficientLimitMap M N f g hg
  let b : complex M (i + 1) ⟶ complex N (i + 1) :=
    (ColumnTower.map M N f g hg).app (op (i + 1))
  have hπ : a ≫ qN = qM ≫ b := coefficientLimitMap_π M N f g hg (op (i + 1))
  have h : a.f n ≫ qN.f n = qM.f n ≫ b.f n :=
    Eq.trans (HomologicalComplex.comp_f a qN n).symm
      (Eq.trans (congrArg (fun u : limit (tower M) ⟶ complex N (i + 1) => u.f n) hπ)
        (HomologicalComplex.comp_f qM b n))
  apply ModuleCat.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  let j : Fin (i + 1) := ⟨i, Nat.lt_succ_self i⟩
  let v := ((f.map (p + (i : ℤ))).f (n - 2 * (i : ℤ))).hom
  have hx := congrArg (fun u : (limit (tower M)).X n ⟶ (complex N (i + 1)).X n =>
    (u.hom x : FiniteColumns.Coefficients H p n (i + 1)) j) h
  have hread : ((qM.f n ≫ b.f n).hom x : FiniteColumns.Coefficients H p n (i + 1)) j =
      v (((qM.f n).hom x : FiniteColumns.Coefficients G p n (i + 1)) j) := rfl
  change ((qN.f n).hom ((a.f n).hom x) : FiniteColumns.Coefficients H p n (i + 1)) j =
    v (((qM.f n).hom x : FiniteColumns.Coefficients G p n (i + 1)) j)
  exact Eq.trans hx hread

/-- The comparison identifies the original coefficient map with the ordinary limit map. -/
@[reassoc]
theorem productLimitIso_naturality :
    (productLimitIso M).hom ≫ coefficientLimitMap M N f g hg =
      g ≫ (productLimitIso N).hom := by
  apply limit.hom_ext
  intro k
  rw [Category.assoc, coefficientLimitMap_π, ← Category.assoc, productLimitIso_hom_π,
    Category.assoc, productLimitIso_hom_π]
  exact ColumnTower.projection_map M N f g hg k

/-- The inverse strict comparison preserves the same actual coefficient map. -/
@[reassoc]
theorem productLimitIso_inv_naturality :
    coefficientLimitMap M N f g hg ≫ (productLimitIso N).inv =
      (productLimitIso M).inv ≫ g := by
  apply (cancel_epi (productLimitIso M).hom).1
  rw [← Category.assoc, productLimitIso_naturality, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]

end MathlibExt.Algebra.Homology.WeightedNegativeCyclic.ColumnLimit
