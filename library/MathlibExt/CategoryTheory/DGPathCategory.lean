/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGModelContracts
public import MathlibExt.CategoryTheory.DGSource.DGFunctorHomComplex
public import MathlibExt.Algebra.Homology.HomotopyCategory.MappingConeModuleCat

/-!
# Retractions of quasi-equivalences onto cofibrant DG categories

Let `d : A ⟶ B` be a quasi-equivalence of DG categories over an arbitrary commutative ground ring,
with `B` cofibrant, and let `σ : B ⟶ A` be a DG functor with `d ≫ σ = 𝟙 A`. Then `σ` is a chain
homotopy equivalence of complexes of `k`-modules on every Hom complex, not only a
quasi-isomorphism. The statement is derived here.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace MathlibExt.CategoryTheory.DGPathCategory

open _root_.CategoryTheory
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts

universe u
variable {k : Type u} [CommRing k] {A B : DGCat k} (d : A ⟶ B)

/-- An object of the mapping path category of `d : A ⟶ B`: an object `src` of `A`, an object
`tgt` of `B` and a closed homotopy equivalence `tgt ⟶ d src`. -/
structure PathObj where
  /-- The object of the source category. -/
  src : A
  /-- The object of the target category. -/
  tgt : B
  /-- The connecting morphism. -/
  arrow : DGHom k 0 tgt (d.obj src)
  closed : arrow ∈ dgCycles k tgt (d.obj src)
  isIso : IsIso (DGHomotopyCategory.homOf k arrow closed)

variable {d}

/-- Morphisms of degree `n` in the mapping path category. The last coordinate is indexed by a
proof of adjacency, so that its projections need no transport of degrees. -/
abbrev PathTerm (p q : PathObj d) (n : ℤ) :=
  DGHom k n p.src q.src × DGHom k n p.tgt q.tgt ×
    (∀ j : {j : ℤ // j + 1 = n}, DGHom k j.val p.tgt (d.obj q.src))

theorem term_ext {p q : PathObj d} {n l : ℤ} (hl : l + 1 = n) {s t : PathTerm p q n}
    (h₁ : s.1 = t.1) (h₂ : s.2.1 = t.2.1) (h₃ : s.2.2 ⟨l, hl⟩ = t.2.2 ⟨l, hl⟩) : s = t := by
  refine Prod.ext h₁ (Prod.ext h₂ ?_)
  funext ⟨j, hj⟩
  obtain rfl : j = l := by omega
  exact h₃

/-- The differential of the mapping path category. -/
def pathD (p q : PathObj d) (n : ℤ) : PathTerm p q n →ₗ[k] PathTerm p q (n + 1) where
  toFun t := (dgDifferential k n t.1, dgDifferential k n t.2.1, fun j =>
    dgComp k t.2.1 q.arrow (by have := j.2; omega) -
      dgComp k p.arrow (d.dgMap n t.1) (by have := j.2; omega) -
        ((dgHomComplex k p.tgt (d.obj q.src)).d (n - 1) j.val).hom (t.2.2 ⟨n - 1, by omega⟩))
  map_add' s t := by
    refine term_ext (l := n) rfl (map_add _ _ _) (map_add _ _ _) ?_
    dsimp
    simp only [map_add, add_dgComp, dgComp_add]
    abel
  map_smul' r t := by
    refine term_ext (l := n) rfl (map_smul _ _ _) (map_smul _ _ _) ?_
    dsimp
    simp only [map_smul, smul_dgComp, dgComp_smul, smul_sub]

theorem pathD_last {p q : PathObj d} {n l : ℤ} (t : PathTerm p q n) (hl : l + 1 = n) :
    (pathD p q n t).2.2 ⟨n, rfl⟩ = dgComp k t.2.1 q.arrow (add_zero n) -
      dgComp k p.arrow (d.dgMap n t.1) (zero_add n) -
        ((dgHomComplex k p.tgt (d.obj q.src)).d l n).hom (t.2.2 ⟨l, hl⟩) := by
  obtain rfl : l = n - 1 := by omega
  rfl

theorem d_arrow (p : PathObj d) : dgDifferential k 0 p.arrow = 0 := (mem_dgCycles k).1 p.closed

theorem d_d {C : Type*} [DGCategory k C] {x y : C} (i j l : ℤ) (a : DGHom k i x y) :
    ((dgHomComplex k x y).d j l).hom (((dgHomComplex k x y).d i j).hom a) = 0 := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_d]
  rfl

theorem d_dgComp_arrow (q : PathObj d) {x : B} {n n' : ℤ} (h : n + 1 = n') (a : DGHom k n x q.tgt) :
    ((dgHomComplex k x (d.obj q.src)).d n n').hom (dgComp k a q.arrow (add_zero n)) =
      dgComp k (((dgHomComplex k x q.tgt).d n n').hom a) q.arrow (add_zero n') := by
  subst h
  refine (dgDifferential_dgComp k a q.arrow (add_zero n)).trans ?_
  rw [d_arrow, dgComp_zero, smul_zero, add_zero]

theorem d_arrow_dgComp (p : PathObj d) {x : B} {n n' : ℤ} (h : n + 1 = n')
    (a : DGHom k n (d.obj p.src) x) :
    ((dgHomComplex k p.tgt x).d n n').hom (dgComp k p.arrow a (zero_add n)) =
      dgComp k p.arrow (((dgHomComplex k (d.obj p.src) x).d n n').hom a) (zero_add n') := by
  subst h
  refine (dgDifferential_dgComp k p.arrow a (zero_add n)).trans ?_
  rw [d_arrow, zero_dgComp, zero_add, Int.negOnePow_zero, one_smul]

/-- The Hom complex of the mapping path category. -/
def pathComplex (p q : PathObj d) : Cochains k :=
  CochainComplex.of (fun n => ModuleCat.of k (PathTerm p q n))
    (fun n => ModuleCat.ofHom (pathD p q n)) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro t
      change pathD p q (n + 1) (pathD p q n t) = 0
      refine term_ext (l := n + 1) rfl (d_d _ _ _ _) (d_d _ _ _ _) ?_
      rw [pathD_last _ (l := n) rfl, pathD_last _ (l := n - 1) (by omega)]
      change dgComp k (dgDifferential k n t.2.1) q.arrow _ -
        dgComp k p.arrow (d.dgMap (n + 1) (dgDifferential k n t.1)) _ - _ = 0
      rw [map_sub, map_sub, d_d, sub_zero, d.dgMap_dgDifferential, d_dgComp_arrow q rfl,
        d_arrow_dgComp p rfl, sub_self])

theorem path_d (p q : PathObj d) (n : ℤ) : (pathComplex p q).d n (n + 1) =
    ModuleCat.ofHom (pathD p q n) :=
  CochainComplex.of_d (fun j => ModuleCat.of k (PathTerm p q j))
    (fun j => ModuleCat.ofHom (pathD p q j)) n

/-- Composition in the mapping path category. -/
def pathComp {p q r : PathObj d} (n m l : ℤ) (h : n + m = l) :
    PathTerm p q n →ₗ[k] PathTerm q r m →ₗ[k] PathTerm p r l :=
  LinearMap.mk₂ k (fun s t => (dgComp k s.1 t.1 h, dgComp k s.2.1 t.2.1 h, fun j =>
      dgComp k (s.2.2 ⟨n - 1, by omega⟩) (d.dgMap m t.1)
          (show n - 1 + m = j.1 by have := j.2; omega) +
        n.negOnePow • dgComp k s.2.1 (t.2.2 ⟨m - 1, by omega⟩)
          (show n + (m - 1) = j.1 by have := j.2; omega)))
    (fun s s' t => term_ext (l := l - 1) (by omega) (add_dgComp _ _ _ _ _) (add_dgComp _ _ _ _ _)
      (by dsimp; simp only [add_dgComp, smul_add]; abel))
    (fun c s t => term_ext (l := l - 1) (by omega) (smul_dgComp _ _ _ _ _) (smul_dgComp _ _ _ _ _)
      (by dsimp; simp only [smul_dgComp, smul_add, smul_comm c]))
    (fun s t t' => term_ext (l := l - 1) (by omega) (dgComp_add _ _ _ _ _) (dgComp_add _ _ _ _ _)
      (by dsimp; simp only [map_add, dgComp_add, smul_add]; abel))
    (fun c s t => term_ext (l := l - 1) (by omega) (dgComp_smul _ _ _ _ _) (dgComp_smul _ _ _ _ _)
      (by dsimp; simp only [map_smul, dgComp_smul, smul_add, smul_comm c]))

theorem pathComp_last {p q r : PathObj d} {n m l i j t : ℤ} (h : n + m = l) (a : PathTerm p q n)
    (b : PathTerm q r m) (hi : i + 1 = n) (hj : j + 1 = m) (ht : t + 1 = l) :
    (pathComp n m l h a b).2.2 ⟨t, ht⟩ =
      dgComp k (a.2.2 ⟨i, hi⟩) (d.dgMap m b.1) (show i + m = t by omega) +
        n.negOnePow • dgComp k a.2.1 (b.2.2 ⟨j, hj⟩) (show n + j = t by omega) := by
  obtain rfl : i = n - 1 := by omega
  obtain rfl : j = m - 1 := by omega
  rfl

theorem path_leibniz {p q r : PathObj d} {n m l : ℤ} (h : n + m = l) (a : PathTerm p q n)
    (b : PathTerm q r m) : pathD p r l (pathComp n m l h a b) =
      pathComp (n + 1) m (l + 1) (by omega) (pathD p q n a) b +
        n.negOnePow • pathComp n (m + 1) (l + 1) (by omega) a (pathD q r m b) := by
  refine term_ext (l := l) rfl (dgDifferential_dgComp k _ _ h) (dgDifferential_dgComp k _ _ h) ?_
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, l = t + 1 := ⟨l - 1, by omega⟩
  rw [pathD_last _ (l := t) rfl, pathComp_last h a b (i := i) (j := j) (t := t) rfl rfl rfl]
  change _ = (pathComp (i + 1 + 1) (j + 1) (t + 1 + 1) _ (pathD p q (i + 1) a) b).2.2 ⟨t + 1, rfl⟩ +
    (i + 1).negOnePow • (pathComp (i + 1) (j + 1 + 1) (t + 1 + 1) _ a
      (pathD q r (j + 1) b)).2.2 ⟨t + 1, rfl⟩
  rw [pathComp_last _ _ _ (i := i + 1) (j := j) rfl rfl, pathComp_last _ _ _ (i := i) (j := j + 1)
    rfl rfl, pathD_last _ (l := i) rfl, pathD_last _ (l := j) rfl]
  change dgComp k (dgComp k a.2.1 b.2.1 h) r.arrow _ -
    dgComp k p.arrow (d.dgMap (t + 1) (dgComp k a.1 b.1 h)) _ - _ =
    _ + (i + 1 + 1).negOnePow • dgComp k (dgDifferential k (i + 1) a.2.1) _ _ +
      (i + 1).negOnePow • (dgComp k _ (d.dgMap (j + 1 + 1) (dgDifferential k (j + 1) b.1)) _ + _)
  rw [d.dgMap_dgComp, d.dgMap_dgDifferential, map_add, map_zsmul_unit,
    dgHomComplex_d_dgComp k rfl rfl rfl, dgHomComplex_d_dgComp k rfl rfl rfl]
  simp only [sub_eq_add_neg, add_dgComp, dgComp_add, neg_dgComp, dgComp_neg, smul_add, smul_neg,
    smul_smul, Int.units_mul_self, one_smul, neg_add_rev, Int.negOnePow_succ, Units.neg_smul,
    neg_neg, neg_mul]
  rw [dgComp_assoc k a.2.1 b.2.1 r.arrow h (add_zero _) (by omega),
    dgComp_assoc k a.2.1 q.arrow (d.dgMap (j + 1) b.1) (add_zero _) (zero_add _) (by omega),
    dgComp_assoc k p.arrow (d.dgMap (i + 1) a.1) (d.dgMap (j + 1) b.1) (zero_add _) h (by omega)]
  abel

theorem path_assoc {p q r s : PathObj d} {n m l nm ml t : ℤ} (hnm : n + m = nm)
    (hml : m + l = ml) (h : n + m + l = t) (a : PathTerm p q n) (b : PathTerm q r m)
    (c : PathTerm r s l) : pathComp nm l t (by omega) (pathComp n m nm hnm a b) c =
      pathComp n ml t (by omega) a (pathComp m l ml hml b c) := by
  refine term_ext (l := t - 1) (by omega) (dgComp_assoc k _ _ _ hnm hml h)
    (dgComp_assoc k _ _ _ hnm hml h) ?_
  subst hnm hml
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, l = e + 1 := ⟨l - 1, by omega⟩
  have h₁ : i + (j + 1) + 1 = i + 1 + (j + 1) := by omega
  have h₂ : j + (e + 1) + 1 = j + 1 + (e + 1) := by omega
  rw [pathComp_last _ _ _ h₁ (rfl : e + 1 = e + 1), pathComp_last _ _ _ (rfl : i + 1 = i + 1) h₂,
    pathComp_last _ _ _ (rfl : i + 1 = i + 1) (rfl : j + 1 = j + 1) h₁,
    pathComp_last _ _ _ (rfl : j + 1 = j + 1) (rfl : e + 1 = e + 1) h₂]
  change _ + (i + 1 + (j + 1)).negOnePow • dgComp k (dgComp k a.2.1 b.2.1 rfl) _ _ =
    dgComp k _ (d.dgMap (j + 1 + (e + 1)) (dgComp k b.1 c.1 rfl)) _ + _
  rw [add_dgComp, d.dgMap_dgComp, units_smul_dgComp, dgComp_add, dgComp_units_smul, smul_add,
    smul_smul, ← Int.negOnePow_add,
    dgComp_assoc k (a.2.2 ⟨i, rfl⟩) (d.dgMap (j + 1) b.1) (d.dgMap (e + 1) c.1) rfl rfl
      (show i + (j + 1) + (e + 1) = t - 1 by omega),
    dgComp_assoc k a.2.1 (b.2.2 ⟨j, rfl⟩) (d.dgMap (e + 1) c.1)
      (show i + 1 + j = i + (j + 1) by omega) rfl (show i + 1 + j + (e + 1) = t - 1 by omega),
    dgComp_assoc k a.2.1 b.2.1 (c.2.2 ⟨e, rfl⟩) rfl (show j + 1 + e = j + (e + 1) by omega)
      (show i + 1 + (j + 1) + e = t - 1 by omega)]
  exact add_assoc _ _ _

/-- The identity of an object of the mapping path category. -/
def pathId (p : PathObj d) : PathTerm p p 0 := (dgId k p.src, dgId k p.tgt, 0)

theorem path_id_comp {p q : PathObj d} {m : ℤ} (b : PathTerm p q m) :
    pathComp 0 m m (zero_add m) (pathId p) b = b := by
  refine term_ext (l := m - 1) (by omega) (dgId_dgComp k _) (dgId_dgComp k _) ?_
  rw [pathComp_last (i := -1) (j := m - 1) _ _ _ (by omega) (by omega)]
  change dgComp k 0 _ _ + (0 : ℤ).negOnePow • dgComp k (dgId k p.tgt) _ _ = _
  rw [zero_dgComp, zero_add, Int.negOnePow_zero, one_smul, dgId_dgComp]

theorem path_comp_id {p q : PathObj d} {m : ℤ} (b : PathTerm p q m) :
    pathComp m 0 m (add_zero m) b (pathId q) = b := by
  refine term_ext (l := m - 1) (by omega) (dgComp_dgId k _) (dgComp_dgId k _) ?_
  rw [pathComp_last (i := m - 1) (j := -1) _ _ _ (by omega) (by omega)]
  change dgComp k _ (d.dgMap 0 (dgId k q.src)) _ + m.negOnePow • dgComp k b.2.1 0 _ = _
  rw [dgComp_zero, smul_zero, add_zero, d.dgMap_dgId, dgComp_dgId]

variable (d) in
/-- The Hom-complex data of the mapping path category. -/
def pathData : DGCategoryData k (PathObj d) where
  hom := pathComplex
  comp n m l h := pathComp n m l h
  id := pathId
  d_comp h a b := by rw [path_d, path_d, path_d]; exact path_leibniz h a b
  comp_assoc hnm hml h a b c := path_assoc hnm hml h a b c
  id_comp b := path_id_comp b
  comp_id b := path_comp_id b

instance instPathObj : DGCategory k (PathObj d) := (pathData d).toDGCategory

/-- The coordinates of a morphism of the mapping path category. -/
abbrev coords {p q : PathObj d} {n : ℤ} (a : DGHom k n p q) : PathTerm p q n := a

theorem coords_d {p q : PathObj d} {n : ℤ} (a : DGHom k n p q) :
    coords (dgDifferential k n a) = pathD p q n (coords a) :=
  congrArg (fun φ => ModuleCat.Hom.hom φ a) (path_d p q n)

theorem coords_comp {p q r : PathObj d} {n m l : ℤ} (a : DGHom k n p q) (b : DGHom k m q r)
    (h : n + m = l) : coords (dgComp k a b h) = pathComp n m l h (coords a) (coords b) :=
  (pathData d).dgComp_toDGCategory a b h

theorem coords_id (p : PathObj d) : coords (dgId k p) = pathId p :=
  (pathData d).dgId_toDGCategory p

variable (d) in
/-- The mapping path category of a DG functor `d : A ⟶ B`. -/
def pathCat : DGCat k := DGCat.of k (PathObj d)

variable (d) in
/-- The projection of the mapping path category onto the target category. -/
def pathProj : pathCat d ⟶ B :=
  EnrichedFunctor.ofDGMap (C := PathObj d) (D := B) (fun p => p.tgt)
    (fun _ => { toFun a := (coords a).2.1, map_add' _ _ := rfl, map_smul' _ _ := rfl })
    (fun _ a => congrArg (fun t => t.2.1) (coords_d a))
    (fun p => congrArg (fun t => t.2.1) (coords_id p))
    (fun a b h => congrArg (fun t => t.2.1) (coords_comp a b h))

variable (d) in
/-- The projection of the mapping path category onto the source category. -/
def pathSrc : pathCat d ⟶ A :=
  EnrichedFunctor.ofDGMap (C := PathObj d) (D := A) (fun p => p.src)
    (fun _ => { toFun a := (coords a).1, map_add' _ _ := rfl, map_smul' _ _ := rfl })
    (fun _ a => congrArg (fun t => t.1) (coords_d a))
    (fun p => congrArg (fun t => t.1) (coords_id p))
    (fun a b h => congrArg (fun t => t.1) (coords_comp a b h))

theorem pathProj_f {p q : PathObj d} {n : ℤ} (a : DGHom k n p q) :
    ((pathProj d).map p q).f n a = (coords a).2.1 := rfl

theorem pathSrc_f {p q : PathObj d} {n : ℤ} (a : DGHom k n p q) :
    ((pathSrc d).map p q).f n a = (coords a).1 := rfl

/-- A quasi-fully faithful DG functor is a quasi-isomorphism on every Hom complex. -/
public theorem _root_.CategoryTheory.EnrichedFunctor.IsQuasiFullyFaithful.quasiIso_map
    {C D : DGCat k} {f : C ⟶ D} (hf : EnrichedFunctor.IsQuasiFullyFaithful f) (x y : C) :
    QuasiIso (f.map x y) := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact EnrichedFunctor.IsQuasiFullyFaithful.isIso_homologyMap hf x y n

/-- A closed morphism representing an isomorphism of `H⁰` has a closed inverse up to
coboundaries. -/
theorem exists_homotopy_inverse {C : DGCat k} {a b : C} (h : DGHom k 0 a b)
    (hh : h ∈ dgCycles k a b) [IsIso (DGHomotopyCategory.homOf k h hh)] :
    ∃ g : DGHom k 0 b a, dgDifferential k 0 g = 0 ∧
      (∃ e : DGHom k (-1) a a, ((dgHomComplex k a a).d (-1) 0).hom e =
        dgComp k h g (add_zero 0) - dgId k a) ∧
      ∃ e : DGHom k (-1) b b, ((dgHomComplex k b b).d (-1) 0).hom e =
          dgComp k g h (add_zero 0) - dgId k b := by
  obtain ⟨g, hg, e⟩ := DGHomotopyCategory.exists_homOf_eq k
    (inv (DGHomotopyCategory.homOf k h hh))
  have h₁ := IsIso.hom_inv_id (DGHomotopyCategory.homOf k h hh)
  have h₂ := IsIso.inv_hom_id (DGHomotopyCategory.homOf k h hh)
  rw [← e, DGHomotopyCategory.homOf_comp, ← DGHomotopyCategory.homOf_dgId,
    DGHomotopyCategory.homOf_eq_iff, mem_dgBoundaries, dgCompZero_def] at h₁ h₂
  exact ⟨g, (mem_dgCycles k).1 hg, h₁, h₂⟩

theorem map_d {x y : A} (i j : ℤ) (a : DGHom k i x y) :
    d.dgMap j (((dgHomComplex k x y).d i j).hom a) =
      ((dgHomComplex k (d.obj x) (d.obj y)).d i j).hom (d.dgMap i a) := d.dgMap_d i j a

/-- Up to coboundaries, closed morphisms `p.tgt ⟶ d y` factor through the arrow of `p`. -/
theorem exists_arrow_comp (hd : EnrichedFunctor.IsQuasiFullyFaithful d) (p : PathObj d) (y : A)
    {i j l : ℤ} (hi : i + 1 = j) (hj : j + 1 = l) :
    (∀ a : DGHom k j p.src y, ((dgHomComplex k p.src y).d j l).hom a = 0 →
      ∀ u : DGHom k i p.tgt (d.obj y), ((dgHomComplex k p.tgt (d.obj y)).d i j).hom u =
        dgComp k p.arrow (d.dgMap j a) (zero_add j) →
      ∃ v : DGHom k i p.src y, ((dgHomComplex k p.src y).d i j).hom v = a) ∧
    ∀ b : DGHom k j p.tgt (d.obj y), ((dgHomComplex k p.tgt (d.obj y)).d j l).hom b = 0 →
      ∃ (a : DGHom k j p.src y) (u : DGHom k i p.tgt (d.obj y)),
        ((dgHomComplex k p.src y).d j l).hom a = 0 ∧
        dgComp k p.arrow (d.dgMap j a) (zero_add j) =
          b + ((dgHomComplex k p.tgt (d.obj y)).d i j).hom u := by
  have := p.isIso
  obtain ⟨g, hg, ⟨e₁, he₁⟩, e₂, he₂⟩ := exists_homotopy_inverse p.arrow p.closed
  have hq := (CochainComplex.quasiIso_iff_exists _).1 (hd.quasiIso_map p.src y) i j l hi hj
  have hg' : ((dgHomComplex k (d.obj p.src) p.tgt).d 0 1).hom g = 0 := hg
  constructor
  · intro a ha u hu
    refine hq.1 a ha (dgComp k g u (zero_add i) -
      dgComp k e₂ (d.dgMap j a) (by omega)) ?_
    have ha' : ((dgHomComplex k (d.obj p.src) (d.obj y)).d j l).hom (d.dgMap j a) = 0 := by
      rw [← map_d, ha, map_zero]
    refine Eq.trans ?_ (EnrichedFunctor.dgMap_apply d a)
    change ((dgHomComplex k (d.obj p.src) (d.obj y)).d i j).hom _ = _
    rw [map_sub, dgHomComplex_d_dgComp k (zero_add 1) hi hi, hg', zero_dgComp, zero_add,
      Int.negOnePow_zero, one_smul, hu, dgHomComplex_d_dgComp k (neg_add_cancel 1) hj hi, he₂, ha',
      dgComp_zero, smul_zero, add_zero, sub_eq_add_neg (dgComp k g p.arrow _), add_dgComp,
      neg_dgComp, dgId_dgComp, dgComp_assoc k g p.arrow _ (add_zero 0) (zero_add j) (by omega)]
    abel
  · intro b hb
    obtain ⟨a, u, ha, h⟩ := hq.2 (dgComp k g b (zero_add j)) (by
      change ((dgHomComplex k (d.obj p.src) (d.obj y)).d j l).hom _ = 0
      rw [dgHomComplex_d_dgComp k (zero_add 1) hj hj, hg', hb, zero_dgComp, dgComp_zero, smul_zero,
        add_zero])
    replace h : d.dgMap j a = dgComp k g b (zero_add j) +
      ((dgHomComplex k (d.obj p.src) (d.obj y)).d i j).hom u :=
        (EnrichedFunctor.dgMap_apply d a).trans h
    refine ⟨a, dgComp k e₁ b (by omega) + dgComp k p.arrow u (zero_add i), ha, ?_⟩
    rw [h, dgComp_add, ← d_arrow_dgComp p hi, map_add,
      dgHomComplex_d_dgComp k (neg_add_cancel 1) hj hi, he₁, hb, dgComp_zero, smul_zero, add_zero,
      sub_eq_add_neg, add_dgComp, neg_dgComp, dgId_dgComp,
      dgComp_assoc k p.arrow g b (add_zero 0) (zero_add j) (by omega)]
    abel

theorem coords_d' {p q : PathObj d} {n n' : ℤ} (h : n + 1 = n') (a : DGHom k n p q) :
    (coords (((dgHomComplex k p q).d n n').hom a)).1 =
        ((dgHomComplex k p.src q.src).d n n').hom (coords a).1 ∧
      (coords (((dgHomComplex k p q).d n n').hom a)).2.1 =
        ((dgHomComplex k p.tgt q.tgt).d n n').hom (coords a).2.1 ∧
      ∀ l (hl : l + 1 = n), (coords (((dgHomComplex k p q).d n n').hom a)).2.2 ⟨n, h⟩ =
        dgComp k (coords a).2.1 q.arrow (add_zero n) -
          dgComp k p.arrow (d.dgMap n (coords a).1) (zero_add n) -
          ((dgHomComplex k p.tgt (d.obj q.src)).d l n).hom ((coords a).2.2 ⟨l, hl⟩) := by
  subst h
  have e := coords_d a
  exact ⟨congrArg (fun t => t.1) e, congrArg (fun t => t.2.1) e, fun l hl =>
    (congrArg (fun t => t.2.2 ⟨n, rfl⟩) e).trans (pathD_last _ hl)⟩

/-- The projection of the mapping path category onto the target is quasi-fully faithful. -/
theorem quasiIso_pathProj (hd : EnrichedFunctor.IsQuasiFullyFaithful d) (p q : PathObj d) :
    QuasiIso ((pathProj d).map p q) := by
  rw [CochainComplex.quasiIso_iff_exists]
  intro i j l hi hj
  constructor
  · intro (a : DGHom k j p q) ha (u : DGHom k i p.tgt q.tgt) hu
    change ((dgHomComplex k p.tgt q.tgt).d i j).hom u = (coords a).2.1 at hu
    obtain ⟨h₁, h₂, h₃⟩ := coords_d' hj a
    change ((dgHomComplex k p q).d j l).hom a = 0 at ha
    rw [ha] at h₁ h₂ h₃
    have h₄ := h₃ i hi
    change (0 : DGHom k j p.tgt (d.obj q.src)) = _ at h₄
    obtain ⟨v, hv⟩ := (exists_arrow_comp hd p q.src hi hj).1 (coords a).1 h₁.symm
      (dgComp k u q.arrow (add_zero i) - (coords a).2.2 ⟨i, hi⟩) (by
        rw [map_sub, d_dgComp_arrow q hi, hu]
        rw [eq_comm, sub_sub, sub_eq_zero] at h₄
        rw [h₄, add_sub_cancel_right])
    obtain ⟨m, hm⟩ : ∃ m, m + 1 = i := ⟨i - 1, by omega⟩
    obtain ⟨c, s, hc, hs⟩ := (exists_arrow_comp hd p q.src hm hi).2
      (dgComp k p.arrow (d.dgMap i v) (zero_add i) - dgComp k u q.arrow (add_zero i) +
        (coords a).2.2 ⟨i, hi⟩) (by
        rw [map_add, map_sub, d_dgComp_arrow q hi, d_arrow_dgComp p hi, hu, ← map_d, hv]
        rw [eq_comm, sub_eq_zero] at h₄
        rw [← h₄]
        abel)
    let t : PathTerm p q i := (v - c, u, fun z => by
      have e : m = z.1 := by have := z.2; omega
      exact e ▸ s)
    have ht : t.2.2 ⟨m, hm⟩ = s := rfl
    refine ⟨t, ?_⟩
    obtain ⟨k₁, k₂, k₃⟩ := coords_d' hi (t : DGHom k i p q)
    refine term_ext hi (k₁.trans ?_) (k₂.trans hu) ((k₃ m hm).trans ?_)
    · change ((dgHomComplex k p.src q.src).d i j).hom (v - c) = _
      rw [map_sub, hv, hc, sub_zero]
    · change dgComp k u q.arrow _ - dgComp k p.arrow (d.dgMap i (v - c)) _ - _ = _
      change _ - _ - ((dgHomComplex k p.tgt (d.obj q.src)).d m i).hom s = _
      rw [map_sub, sub_eq_add_neg (d.dgMap i v), dgComp_add, dgComp_neg, hs]
      abel
  · intro (b : DGHom k j p.tgt q.tgt) hb
    change ((dgHomComplex k p.tgt q.tgt).d j l).hom b = 0 at hb
    obtain ⟨a, u, ha, hu⟩ := (exists_arrow_comp hd p q.src hi hj).2
      (dgComp k b q.arrow (add_zero j)) (by rw [d_dgComp_arrow q hj, hb, zero_dgComp])
    let t : PathTerm p q j := (a, b, fun z => by
      have e : i = z.1 := by have := z.2; omega
      exact e ▸ (-u))
    refine ⟨(t : DGHom k j p q), (0 : DGHom k i p.tgt q.tgt), ?_, ?_⟩
    · obtain ⟨k₁, k₂, k₃⟩ := coords_d' hj (t : DGHom k j p q)
      refine term_ext hj (k₁.trans ha) (k₂.trans hb) ((k₃ i hi).trans ?_)
      change dgComp k b q.arrow _ - dgComp k p.arrow (d.dgMap j a) _ -
        ((dgHomComplex k p.tgt (d.obj q.src)).d i j).hom (-u) = 0
      rw [hu, map_neg]
      abel
    · rw [map_zero, add_zero]
      rfl

theorem isTrivialFibration_pathProj (hd : EnrichedFunctor.IsQuasiEquivalence d) :
    IsTrivialFibration (pathProj d) := by
  have hq : EnrichedFunctor.IsQuasiFullyFaithful (pathProj d) := by
    rw [EnrichedFunctor.isQuasiFullyFaithful_iff_isIso_homologyMap]
    intro p q n
    have := quasiIso_pathProj (EnrichedFunctor.IsQuasiEquivalence.isQuasiFullyFaithful hd) p q
    infer_instance
  have := EnrichedFunctor.IsQuasiFullyFaithful.full_mapDGHomotopyCategory hq
  have := EnrichedFunctor.IsQuasiFullyFaithful.faithful_mapDGHomotopyCategory hq
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro p q n b
    exact ⟨((0, b, 0) : PathTerm p q n), rfl⟩
  · intro p y e
    let q := DGHomotopyCategory.underlying k p
    obtain ⟨g, hg, he⟩ := DGHomotopyCategory.exists_homOf_eq k
      (X := DGHomotopyCategory.underlying k y) (Y := q.tgt) e.inv
    let p' : PathObj d := ⟨q.src, DGHomotopyCategory.underlying k y,
      dgCompZero k g q.arrow, dgCompZero_mem_dgCycles k hg q.closed, by
        rw [← DGHomotopyCategory.homOf_comp k g q.arrow hg q.closed, he]
        have := q.isIso
        have : IsIso (C := DGHomotopyCategory k B) e.inv := inferInstance
        exact IsIso.comp_isIso⟩
    let e' : (pathProj d).mapDGHomotopyCategory.obj p ≅
      (pathProj d).mapDGHomotopyCategory.obj (DGHomotopyCategory.of k p') := e
    refine ⟨DGHomotopyCategory.of k p', (pathProj d).mapDGHomotopyCategory.preimageIso e', rfl, ?_⟩
    rw [eqToIso_refl, Iso.trans_refl]
    exact Iso.ext ((pathProj d).mapDGHomotopyCategory.map_preimage _)
  · rw [EnrichedFunctor.isQuasiEquivalence_iff_isQuasiFullyFaithful_and_essSurj]
    refine ⟨hq, ⟨fun y => ?_⟩⟩
    obtain ⟨x, ⟨e⟩⟩ := EnrichedFunctor.IsQuasiEquivalence.essentiallySurjective hd
      (DGHomotopyCategory.underlying k y)
    obtain ⟨h, hh, he⟩ := DGHomotopyCategory.exists_homOf_eq k e.inv
    let p : PathObj d := ⟨x, DGHomotopyCategory.underlying k y, h, hh, by rw [he]; infer_instance⟩
    exact ⟨DGHomotopyCategory.of k p, ⟨Iso.refl _⟩⟩

section HomotopyCategory

/-- The class of a chain map in the homotopy category of complexes. -/
abbrev cls {X Y : Cochains k} (f : X ⟶ Y) :=
  (HomotopyCategory.quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)).map f

/-- Two chain maps of complexes of modules are homotopic if linear maps of degree `-1` give a
homotopy on elements. -/
theorem cls_eq {X Y : Cochains k} (f g : X ⟶ Y)
    (ζ : ∀ i j : ℤ, i + 1 = j → (X.X j →ₗ[k] Y.X i))
    (hζ : ∀ (i j l : ℤ) (hi : i + 1 = j) (hj : j + 1 = l) (v : X.X j),
      f.f j v - g.f j v = Y.d i j (ζ i j hi v) + ζ j l hj (X.d j l v)) : cls f = cls g := by
  refine HomotopyCategory.eq_of_homotopy _ _ ((CochainComplex.HomComplex.Cochain.equivHomotopy
    f g).symm ⟨CochainComplex.HomComplex.Cochain.mk fun i j h =>
      ModuleCat.ofHom (ζ j i (by omega)), ?_⟩)
  refine CochainComplex.HomComplex.Cochain.ext₀ _ _ fun j => ModuleCat.hom_ext
    (LinearMap.ext fun v => ?_)
  rw [CochainComplex.HomComplex.Cochain.add_v, CochainComplex.HomComplex.δ_v (-1) 0
    (neg_add_cancel 1) _ j j (add_zero j) (j - 1) (j + 1) rfl rfl, Int.negOnePow_zero, one_smul]
  change f.f j v = Y.d (j - 1) j (ζ (j - 1) j (by omega) v) + ζ j (j + 1) rfl (X.d j (j + 1) v) +
    g.f j v
  rw [← hζ (j - 1) j (j + 1) (by omega) rfl v, sub_add_cancel]

variable {C : DGCat k}

/-- Composition with a closed morphism of degree zero on the right. -/
def post (a : C) {b c : C} (h : DGHom k 0 b c) (hh : dgDifferential k 0 h = 0) :
    dgHomComplex k a b ⟶ dgHomComplex k a c where
  f n := ModuleCat.ofHom
    { toFun x := dgComp k x h (add_zero n)
      map_add' _ _ := add_dgComp k _ _ _ _
      map_smul' _ _ := smul_dgComp k _ _ _ _ }
  comm' n m hnm := by
    obtain rfl : n + 1 = m := hnm
    ext x
    refine (dgDifferential_dgComp k x h (add_zero n)).trans ?_
    rw [hh, dgComp_zero, smul_zero, add_zero]
    rfl

/-- Composition with a closed morphism of degree zero on the left. -/
def pre {a b : C} (h : DGHom k 0 a b) (hh : dgDifferential k 0 h = 0) (c : C) :
    dgHomComplex k b c ⟶ dgHomComplex k a c where
  f n := ModuleCat.ofHom
    { toFun x := dgComp k h x (zero_add n)
      map_add' _ _ := dgComp_add k _ _ _ _
      map_smul' _ _ := dgComp_smul k _ _ _ _ }
  comm' n m hnm := by
    obtain rfl : n + 1 = m := hnm
    ext x
    refine (dgDifferential_dgComp k h x (zero_add n)).trans ?_
    rw [hh, zero_dgComp, zero_add, Int.negOnePow_zero, one_smul]
    rfl

theorem post_f (a : C) {b c : C} (h : DGHom k 0 b c) (hh : dgDifferential k 0 h = 0) (n : ℤ)
    (x : DGHom k n a b) : (post a h hh).f n x = dgComp k x h (add_zero n) := rfl

theorem pre_f {a b : C} (h : DGHom k 0 a b) (hh : dgDifferential k 0 h = 0) (c : C) (n : ℤ)
    (x : DGHom k n b c) : (pre h hh c).f n x = dgComp k h x (zero_add n) := rfl

theorem cls_post_comp (a : C) {b c : C} (h : DGHom k 0 b c) (hh : dgDifferential k 0 h = 0)
    (g : DGHom k 0 c b) (hg : dgDifferential k 0 g = 0) (e : DGHom k (-1) b b)
    (he : ((dgHomComplex k b b).d (-1) 0).hom e = dgComp k h g (add_zero 0) - dgId k b) :
    cls (post a h hh) ≫ cls (post a g hg) = 𝟙 _ := by
  rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
  refine cls_eq _ _ (fun i j hi =>
    { toFun x := j.negOnePow • dgComp k x e (by omega)
      map_add' x y := by rw [add_dgComp, smul_add]
      map_smul' r x := by rw [smul_dgComp, smul_comm]; rfl }) ?_
  intro i j l hi hj x
  change dgComp k (dgComp k x h (add_zero j)) g (add_zero j) - x =
    ((dgHomComplex k a b).d i j).hom (j.negOnePow • dgComp k x e (by omega)) +
      l.negOnePow • dgComp k (((dgHomComplex k a b).d j l).hom x) e (by omega)
  have hl : l.negOnePow = -j.negOnePow := by rw [← hj, Int.negOnePow_succ]
  rw [map_zsmul_unit, dgHomComplex_d_dgComp k hj (neg_add_cancel 1) hi, he, smul_add, smul_smul,
    Int.units_mul_self, one_smul, hl, Units.neg_smul, sub_eq_add_neg
    (dgComp k h g _), dgComp_add, dgComp_neg, dgComp_dgId,
    dgComp_assoc k x h g (add_zero j) (add_zero 0) (by omega)]
  abel

theorem cls_pre_comp {a b : C} (h : DGHom k 0 a b) (hh : dgDifferential k 0 h = 0)
    (g : DGHom k 0 b a) (hg : dgDifferential k 0 g = 0) (c : C) (e : DGHom k (-1) b b)
    (he : ((dgHomComplex k b b).d (-1) 0).hom e = dgComp k g h (add_zero 0) - dgId k b) :
    cls (pre h hh c) ≫ cls (pre g hg c) = 𝟙 _ := by
  rw [← Functor.map_comp, ← CategoryTheory.Functor.map_id]
  refine cls_eq _ _ (fun i j hi =>
    { toFun x := dgComp k e x (by omega)
      map_add' x y := by rw [dgComp_add]
      map_smul' r x := by rw [dgComp_smul]; rfl }) ?_
  intro i j l hi hj x
  change dgComp k g (dgComp k h x (zero_add j)) (zero_add j) - x =
    ((dgHomComplex k b c).d i j).hom (dgComp k e x (by omega)) +
      dgComp k e (((dgHomComplex k b c).d j l).hom x) (by omega)
  rw [dgHomComplex_d_dgComp k (neg_add_cancel 1) hj hi, he, Int.negOnePow_neg, Int.negOnePow_one,
    Units.neg_smul, one_smul, neg_add_cancel_right, sub_eq_add_neg (dgComp k g h _), add_dgComp,
    neg_dgComp, dgId_dgComp, dgComp_assoc k g h x (add_zero 0) (zero_add j) (by omega)]
  exact sub_eq_add_neg _ _

theorem isIso_cls_post (a : C) {b c : C} (h : DGHom k 0 b c) (hh : h ∈ dgCycles k b c)
    [IsIso (DGHomotopyCategory.homOf k h hh)] : IsIso (cls (post a h ((mem_dgCycles k).1 hh))) := by
  obtain ⟨g, hg, ⟨e₁, he₁⟩, e₂, he₂⟩ := exists_homotopy_inverse h hh
  exact ⟨cls (post a g hg), cls_post_comp a h _ g hg e₁ he₁, cls_post_comp a g hg h _ e₂ he₂⟩

theorem isIso_cls_pre {a b : C} (h : DGHom k 0 a b) (hh : h ∈ dgCycles k a b) (c : C)
    [IsIso (DGHomotopyCategory.homOf k h hh)] : IsIso (cls (pre h ((mem_dgCycles k).1 hh) c)) := by
  obtain ⟨g, hg, ⟨e₁, he₁⟩, e₂, he₂⟩ := exists_homotopy_inverse h hh
  exact ⟨cls (pre g hg c), cls_pre_comp h _ g hg c e₂ he₂, cls_pre_comp g hg h _ c e₁ he₁⟩

/-- On the mapping path category, the two ways around the square of `p` and `q` are homotopic. -/
theorem cls_square (p q : PathObj d) :
    cls ((pathProj d).map p q) ≫ cls (post p.tgt q.arrow (d_arrow q)) =
      cls ((pathSrc d).map p q) ≫ cls (d.map p.src q.src) ≫
        cls (pre p.arrow (d_arrow p) (d.obj q.src)) := by
  rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  refine cls_eq _ _ (fun i j hi =>
    { toFun x := (coords (p := p) (q := q) (n := j) x).2.2 ⟨i, hi⟩
      map_add' x y := rfl
      map_smul' r x := rfl }) ?_
  intro i j l hi hj (x : DGHom k j p q)
  have h := (coords_d' hj x).2.2 i hi
  change dgComp k (coords x).2.1 q.arrow (add_zero j) -
    dgComp k p.arrow (((d.map p.src q.src).f j) (coords x).1) (zero_add j) =
      ((dgHomComplex k p.tgt (d.obj q.src)).d i j).hom ((coords x).2.2 ⟨i, hi⟩) +
        (coords (((dgHomComplex k p q).d j l).hom x)).2.2 ⟨j, hj⟩
  rw [h, EnrichedFunctor.dgMap_apply]
  abel

section Naturality

variable {D : DGCat k} (σ : C ⟶ D)

theorem d_dgMap {b c : C} {h : DGHom k 0 b c} (hh : dgDifferential k 0 h = 0) :
    dgDifferential k 0 (σ.dgMap 0 h) = 0 :=
  (σ.dgMap_dgDifferential h).symm.trans ((congrArg (σ.dgMap (0 + 1)) hh).trans (map_zero _))

theorem post_map (a : C) {b c : C} (h : DGHom k 0 b c) (hh : dgDifferential k 0 h = 0) :
    post a h hh ≫ σ.map a c = σ.map a b ≫ post (σ.obj a) (σ.dgMap 0 h) (d_dgMap σ hh) := by
  ext n x
  change (σ.map a c).f n (dgComp k x h (add_zero n)) =
    dgComp k ((σ.map a b).f n x) (σ.dgMap 0 h) (add_zero n)
  have e₁ := EnrichedFunctor.dgMap_apply σ (dgComp k x h (add_zero n))
  have e₂ := EnrichedFunctor.dgMap_apply σ x
  exact e₁.symm.trans ((σ.dgMap_dgComp x h (add_zero n)).trans (by rw [e₂]))

theorem pre_map {a b : C} (h : DGHom k 0 a b) (hh : dgDifferential k 0 h = 0) (c : C) :
    pre h hh c ≫ σ.map a c = σ.map b c ≫ pre (σ.dgMap 0 h) (d_dgMap σ hh) (σ.obj c) := by
  ext n x
  change (σ.map a c).f n (dgComp k h x (zero_add n)) =
    dgComp k (σ.dgMap 0 h) ((σ.map b c).f n x) (zero_add n)
  have e₁ := EnrichedFunctor.dgMap_apply σ (dgComp k h x (zero_add n))
  have e₂ := EnrichedFunctor.dgMap_apply σ x
  exact e₁.symm.trans ((σ.dgMap_dgComp h x (zero_add n)).trans (by rw [e₂]))

theorem isIso_homOf_map {b c : C} (h : DGHom k 0 b c) (hh : h ∈ dgCycles k b c)
    [IsIso (DGHomotopyCategory.homOf k h hh)] :
    IsIso (DGHomotopyCategory.homOf k (σ.dgMap 0 h) (σ.dgMap_mem_dgCycles hh)) := by
  rw [← EnrichedFunctor.mapDGHomotopyCategory_map_homOf σ h hh]
  infer_instance

end Naturality

theorem isIso_of_two_sided {E : Type*} [Category* E] {W X Y Z : E} (f : W ⟶ X)
    (g : X ⟶ Y) (h : Y ⟶ Z) [IsIso (f ≫ g)] [IsIso (g ≫ h)] : IsIso g := by
  have h₁ : (inv (f ≫ g) ≫ f) ≫ g = 𝟙 _ := by rw [Category.assoc, IsIso.inv_hom_id]
  have h₂ : g ≫ h ≫ inv (g ≫ h) = 𝟙 _ := by rw [← Category.assoc, IsIso.hom_inv_id]
  have h₃ : inv (f ≫ g) ≫ f = h ≫ inv (g ≫ h) := by
    rw [← Category.comp_id (inv (f ≫ g) ≫ f), ← h₂, ← Category.assoc, h₁, Category.id_comp]
  exact ⟨_, h₂, h₃ ▸ h₁⟩

theorem isIso_map_of_eq_id {C : DGCat k} {F : C ⟶ C} (hF : F = 𝟙 C) (x y : C) :
    IsIso (F.map x y) := by
  subst hF
  exact inferInstanceAs (IsIso (𝟙 _))

/-- Let `d : A ⟶ B` be a quasi-equivalence of DG categories with `B` cofibrant. A DG functor
`σ : B ⟶ A` with `d ≫ σ = 𝟙 A` is a chain homotopy equivalence on every Hom complex: its class in
the homotopy category of complexes of modules is an isomorphism. -/
public theorem isIso_quotient_map_of_retraction (hd : EnrichedFunctor.IsQuasiEquivalence d)
    (hB : IsCofibrant B) (σ : B ⟶ A) (hσ : d ≫ σ = 𝟙 A) (x y : B) :
    IsIso ((HomotopyCategory.quotient (ModuleCat.{u} k) (ComplexShape.up ℤ)).map (σ.map x y)) := by
  obtain ⟨s, hs⟩ := hB _ _ (pathProj d) (isTrivialFibration_pathProj hd) (𝟙 B)
  let p : PathObj d := s.obj x
  let q : PathObj d := s.obj y
  have hp : p.tgt = x := congrArg (fun F : B ⟶ B => F.obj x) hs
  have hq : q.tgt = y := congrArg (fun F : B ⟶ B => F.obj y) hs
  have := p.isIso
  have := q.isIso
  have hπ : IsIso (cls (s.map x y) ≫ cls ((pathProj d).map p q)) := by
    rw [← Functor.map_comp]
    have : IsIso (s.map x y ≫ (pathProj d).map p q) := isIso_map_of_eq_id hs x y
    infer_instance
  have hdσ (a b : A) : IsIso (cls (d.map a b) ≫ cls (σ.map (d.obj a) (d.obj b))) := by
    rw [← Functor.map_comp]
    have : IsIso (d.map a b ≫ σ.map (d.obj a) (d.obj b)) := isIso_map_of_eq_id hσ a b
    infer_instance
  have hpre := isIso_cls_pre p.arrow p.closed (d.obj q.src)
  have hpost := isIso_cls_post p.tgt q.arrow q.closed
  have h₁ : IsIso ((cls (s.map x y) ≫ cls ((pathSrc d).map p q)) ≫ cls (d.map p.src q.src)) := by
    have e := congrArg (cls (s.map x y) ≫ ·) (cls_square p q)
    have : IsIso (((cls (s.map x y) ≫ cls ((pathSrc d).map p q)) ≫ cls (d.map p.src q.src)) ≫
        cls (pre p.arrow (d_arrow p) (d.obj q.src))) := by
      simp only [Category.assoc]
      rw [← e, ← Category.assoc]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (cls (pre p.arrow (d_arrow p) (d.obj q.src)))
  have h₂ : IsIso (cls (d.map p.src q.src)) := by
    have := hdσ p.src q.src
    exact isIso_of_two_sided (cls (s.map x y) ≫ cls ((pathSrc d).map p q)) _
      (cls (σ.map (d.obj p.src) (d.obj q.src)))
  have h₃ : IsIso (cls (σ.map (d.obj p.src) (d.obj q.src))) := by
    have := hdσ p.src q.src
    exact IsIso.of_isIso_comp_left (cls (d.map p.src q.src)) _
  have h₄ : IsIso (cls (σ.map p.tgt (d.obj q.src))) := by
    have e := congrArg cls (pre_map σ p.arrow (d_arrow p) (d.obj q.src))
    rw [cls, cls, Functor.map_comp, Functor.map_comp] at e
    have := isIso_homOf_map σ p.arrow p.closed
    have := isIso_cls_pre (σ.dgMap 0 p.arrow) (σ.dgMap_mem_dgCycles p.closed) (σ.obj (d.obj q.src))
    have : IsIso (cls (pre p.arrow (d_arrow p) (d.obj q.src)) ≫
        cls (σ.map p.tgt (d.obj q.src))) := by
      rw [e]
      infer_instance
    exact IsIso.of_isIso_comp_left (cls (pre p.arrow (d_arrow p) (d.obj q.src))) _
  have h₅ : IsIso (cls (σ.map p.tgt q.tgt)) := by
    have e := congrArg cls (post_map σ p.tgt q.arrow (d_arrow q))
    rw [cls, cls, Functor.map_comp, Functor.map_comp] at e
    have := isIso_homOf_map σ q.arrow q.closed
    have := isIso_cls_post (σ.obj p.tgt) (σ.dgMap 0 q.arrow) (σ.dgMap_mem_dgCycles q.closed)
    have : IsIso (cls (σ.map p.tgt q.tgt) ≫
        cls (post (σ.obj p.tgt) (σ.dgMap 0 q.arrow) (d_dgMap σ (d_arrow q)))) := by
      rw [← e]
      infer_instance
    exact IsIso.of_isIso_comp_right _
      (cls (post (σ.obj p.tgt) (σ.dgMap 0 q.arrow) (d_dgMap σ (d_arrow q))))
  rwa [hp, hq] at h₅

end HomotopyCategory

end MathlibExt.CategoryTheory.DGPathCategory
