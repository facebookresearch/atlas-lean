/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.SurfaceChart
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Artinian.Module

/-!
# The framed deformation correspondence

Over a finite local test algebra, a commuting triple reducing to the chosen
one yields a family and a frame. For any morphism of augmented test algebras,
the triples correspond under base change precisely when both the families
and the matrices of frame columns do.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes.SurfaceChart

open CategoryTheory _root_.AlgebraicGeometry

universe u

variable {k : Type u} [Field k] {X : Over (Spec (.of k))} {n : ℕ}
    {M : HilbertPointsModel X n} {h : testSpec k k ⟶ M.H}
    {R S B C : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    [CommRing B] [Algebra R B] [CommRing C] [Algebra S C]

/-- Lift a change of coefficients of the triples to the algebras over
the ground field using `MatrixTriple.Represents.exists_map`. -/
private lemma lift_map [Algebra k B] [IsScalarTower k R B] [Algebra k C] [IsScalarTower k S C]
    {t : MatrixTriple R n} {b : B ≃ₗ[R] (Fin n → R)} {x y : B}
    {d : C ≃ₗ[S] (Fin n → S)} {x' y' : C} (r : R →ₐ[k] S)
    (hr : t.Represents b x y) (ht : t.Cyclic)
    (hs : (t.map r.toRingHom).Represents d x' y') :
    ∃ g : B →ₐ[k] C, (∀ z, d (g z) = r ∘ b z) ∧
      (∀ a, g (algebraMap R B a) = algebraMap S C (r a)) ∧ g x = x' ∧ g y = y' := by
  obtain ⟨l, hl, he, hx, hy⟩ := hr.exists_map ht r.toRingHom hs
  let g : B →ₐ[k] C :=
    { l with
      commutes' := fun a ↦ by
        change l (algebraMap k B a) = _
        rw [IsScalarTower.algebraMap_apply k R B, he, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          AlgHom.commutes, ← IsScalarTower.algebraMap_apply k S C] }
  exact ⟨g, hl, he, hx, hy⟩

/-- A map reducing all coordinates of a frame along a finite local test
to the residue field is onto with nilpotent kernel, by
`Ring.KrullDimLE.isNilpotent_iff_mem_nonunits`. -/
private lemma surj_nil [Module.Finite k R] [IsLocalRing R]
    {D : Type u} [CommRing D] [Algebra k D] (p : R →ₐ[k] k) (b : B ≃ₗ[R] (Fin n → R))
    (d : D ≃ₗ[k] (Fin n → k)) (g : B → D) (hg : ∀ z, d (g z) = p ∘ b z) :
    Function.Surjective g ∧ ∀ z, g z = 0 → IsNilpotent z := by
  have : IsArtinianRing R := isArtinian_of_tower k inferInstance
  constructor
  · intro w
    refine ⟨b.symm (algebraMap k R ∘ d w), d.injective ?_⟩
    rw [hg, b.apply_symm_apply]
    ext i
    simp
  · intro z hz
    have hrep : ∑ i, b z i • b.symm (Pi.single i 1) = z := by
      apply b.injective
      rw [map_sum]
      simpa [Pi.basisFun_apply] using (Pi.basisFun R (Fin n)).sum_repr (b z)
    refine hrep ▸ isNilpotent_sum fun i _ ↦ ?_
    have hn : IsNilpotent (b z i) := by
      rw [Ring.KrullDimLE.isNilpotent_iff_mem_nonunits]
      intro hu
      have he := hg z
      rw [hz, map_zero] at he
      exact (hu.map p).ne_zero (congrFun he.symm i)
    rw [Algebra.smul_def]
    exact (Commute.all _ _).isNilpotent_mul_right (hn.map (algebraMap R B))

variable (c : SurfaceChart M h)

/-- Over an algebraically closed field, fix a chart at a rational
Hilbert point with separated ambient scheme. Every commuting triple
over a finite local test reducing to the chart triple determines a
framed family lifting that point, by `lift_prescribed`. -/
lemma exists_deformation [IsAlgClosed k] [IsSeparated X.hom] [IsLocalRing R]
    [Module.Finite k R] (p : R →ₐ[k] k) (t : MatrixTriple R n)
    (ht : t.map p.toRingHom = c.triple) (hc : Commute t.X t.Y) :
    ∃ (f : testSpec k R ⟶ M.H) (T : Matrix (Fin n) (Fin n) R),
      testMap p ≫ f = h ∧ p.toRingHom.mapMatrix T = 1 ∧ Nonempty (c.Witness p f T t) := by
  have hcy := t.cyclic_of_residue p (ht.symm ▸ c.cyclic)
  obtain ⟨D, ring, base, b, x, y, hd⟩ := hcy.exists_representation hc
  let : Algebra k D := ((algebraMap R D).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R D := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite R D := Module.Finite.equiv b.symm
  have : Module.Free R D := Module.Free.of_equiv b.symm
  have : Module.Finite k D := Module.Finite.trans R D
  have : IsNoetherianRing R := isNoetherian_of_tower k inferInstance
  have hr : Module.finrank R D = n := b.finrank_eq.trans (Module.finrank_fin_fun R)
  have h0 : (t.map p.toRingHom).Represents c.b (c.a c.x) (c.a c.y) := by
    rw [ht]
    exact MatrixTriple.represents_ofFrame _ _ _
  obtain ⟨g, hg, he, hx, hy⟩ := lift_map p hd hcy h0
  obtain ⟨hs, hn⟩ := surj_nil p b c.b g hg
  obtain ⟨a, ⟨ha, ax, ay⟩, -⟩ := lift_prescribed c.a c.x c.y c.coordinates g hs hn x y hx hy
  have gen : Algebra.adjoin R (Set.range a) = ⊤ := by
    apply top_unique
    rw [← hd.adjoin_eq_top hcy]
    exact Algebra.adjoin_mono (Set.insert_subset ⟨c.x, ax⟩ (Set.singleton_subset_iff.mpr ⟨c.y, ay⟩))
  obtain ⟨F, e, hp, he'⟩ := exists_family_of_adjoin hr c.j c.over a gen
  have hF : Realizes M c.j (M.classify F) a := ⟨F, e, rfl, hp, he'⟩
  let T := Matrix.of fun i j ↦ b (a (c.w j)) i
  refine ⟨M.classify F, T, hF.comp_eq c.family p g.toRingHom he (DFunLike.congr_fun ha),
    ?_, ⟨⟨D, a, b, hF, ?_, fun _ ↦ rfl, g, ha, hg⟩⟩⟩
  · ext i j
    change (p ∘ b (a (c.w j))) i = _
    rw [← hg, show g (a (c.w j)) = c.a (c.w j) from DFunLike.congr_fun ha _, c.basis,
      Pi.single_apply, Matrix.one_apply]
  · rwa [ax, ay]

variable {c} {p : R →ₐ[k] k} {p' : S →ₐ[k] k} {f : testSpec k R ⟶ M.H}
    {f' : testSpec k S ⟶ M.H} {T : Matrix (Fin n) (Fin n) R} {T' : Matrix (Fin n) (Fin n) S}
    {t : MatrixTriple R n} {t' : MatrixTriple S n}

/-- Consider two framed realizations over local test algebras over an
algebraically closed field, with the target algebra finite over the field.
If the triples correspond under an augmentation-preserving map, then the
families and frame matrices correspond by uniqueness in `lift_prescribed`. -/
lemma Witness.map_forward [IsAlgClosed k] [IsLocalRing R] [IsLocalRing S]
    [Module.Finite k S] (u : c.Witness p f T t) (v : c.Witness p' f' T' t')
    (r : R →ₐ[k] S) (hp : p'.comp r = p) (ht : t.map r.toRingHom = t') :
    testMap r ≫ f = f' ∧ r.toRingHom.mapMatrix T = T' := by
  subst t'
  have hcy := t.cyclic_of_residue p (u.map_eq.symm ▸ c.cyclic)
  obtain ⟨g, hg, he, hx, hy⟩ := lift_map r u.represents hcy v.represents
  have hred : v.g.comp g = u.g := by
    ext z
    apply c.b.injective
    rw [AlgHom.comp_apply, v.reduce, hg, u.reduce]
    exact funext fun i ↦ DFunLike.congr_fun hp (u.b z i)
  have : Module.Finite S v.B := Module.Finite.equiv v.b.symm
  have : Module.Finite k v.B := Module.Finite.trans S v.B
  obtain ⟨hs, hn⟩ := surj_nil p' v.b c.b v.g v.reduce
  have ha : g.comp u.a = v.a := by
    apply (lift_prescribed c.a c.x c.y c.coordinates v.g hs hn (v.a c.x) (v.a c.y)
      (DFunLike.congr_fun v.restrict _) (DFunLike.congr_fun v.restrict _)).unique
    · exact ⟨show (v.g.comp g).comp u.a = c.a by rw [hred, u.restrict], hx, hy⟩
    · exact ⟨v.restrict, rfl, rfl⟩
  refine ⟨u.family.comp_eq v.family r g.toRingHom he (DFunLike.congr_fun ha), ?_⟩
  ext i j
  have h := hg (u.a (c.w j))
  rw [show g (u.a (c.w j)) = v.a (c.w j) from DFunLike.congr_fun ha _, v.columns, u.columns] at h
  exact congrFun h.symm i

/-- Conversely, if the family and the matrix of frame columns correspond
under a map of tests and the source matrix reduces to the identity over
a local ring, the triples correspond. Use `Realizes.exists_map` and
`semilinear_ext_of_columns` to compare the frames. -/
lemma Witness.map_backward [IsLocalRing R]
    (u : c.Witness p f T t) (v : c.Witness p' f' T' t') (hT : p.toRingHom.mapMatrix T = 1)
    (r : R →ₐ[k] S) (hf : testMap r ≫ f = f') (ht : r.toRingHom.mapMatrix T = T') :
    t.map r.toRingHom = t' := by
  obtain ⟨g, hg, ha⟩ := u.family.exists_map v.family r hf
  let L : u.B →ₛₗ[r.toRingHom] (Fin n → S) :=
    { toFun z := v.b (g z)
      map_add' := by intros; simp
      map_smul' a z := by
        change v.b (g (a • z)) = r a • v.b (g z)
        rw [Algebra.smul_def, map_mul, hg, ← Algebra.smul_def, map_smul] }
  have hL (i) : L (u.a (c.w i)) = r.toRingHom ∘ T.col i := by
    change v.b (g.comp u.a (c.w i)) = _
    rw [ha, v.columns, ← ht]
    rfl
  exact u.represents.map_eq v.represents r.toRingHom g.toRingHom
    (semilinear_ext_of_columns _ u.b _ T (isUnit_of_residue p T (hT.symm ▸ isUnit_one))
      u.columns L hL) (DFunLike.congr_fun ha c.x) (DFunLike.congr_fun ha c.y)

end MathlibExt.AlgebraicGeometry.SurfaceHilbertSchemes.SurfaceChart
