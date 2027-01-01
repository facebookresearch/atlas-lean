/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Nullstellensatz
public import MathlibExt.AlgebraicGeometry.BrillNoetherChartHeight
import Mathlib.Tactic
import MathlibExt.AlgebraicGeometry.SurfaceHilbertSmoothness.TwoSurfaceParameters
import MathlibExt.LinearAlgebra.FiniteRangeTrace

@[expose] public noncomputable section

/-!
# Rank equations and the lower dimension bound

Regular families of linear maps between finite-dimensional spaces, over an algebra of functions,
have local rank equations. For a smooth proper integral curve over an algebraically closed field,
fix a point condition and twists satisfying `Twists`, with `e` at most the genus. For a nonempty
series locus of constant multiplier dimension `r + 1`, `lower` gives a lower bound on the Krull
dimension of some projection chart. For such curves, `existence_of_upper` gives existence for
nonnegative Brill–Noether number conditional on `Upper` for all compatible algebra structures
and point conditions.
-/

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module
universe u
variable {k Y U V W : Type u} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (R : Subalgebra k (Y → k))

-- All matrix entries are regular functions on `Y`.
def Regular (F : Y → U →ₗ[k] V) : Prop :=
  ∀ x : U, ∀ l : V →ₗ[k] k, (fun p ↦ l (F p x)) ∈ R

namespace Regular

-- A constant family is regular.
theorem const (F : U →ₗ[k] V) : Regular R (fun _ ↦ F) :=
  fun x l ↦ R.algebraMap_mem (l (F x))

variable {R}

-- Sums of regular families are regular.
theorem add {F G : Y → U →ₗ[k] V} (h : Regular R F) (g : Regular R G) :
    Regular R (fun p ↦ F p + G p) := by
  intro x l
  simp only [LinearMap.add_apply, map_add]
  exact add_mem (h x l) (g x l)

-- Differences of regular families are regular.
theorem sub {F G : Y → U →ₗ[k] V} (h : Regular R F) (g : Regular R G) :
    Regular R (fun p ↦ F p - G p) := by
  intro x l
  simp only [LinearMap.sub_apply, map_sub]
  exact sub_mem (h x l) (g x l)

-- Composition preserves regularity through a finite-dimensional intermediate space.
theorem comp [Module.Finite k V] {F : Y → U →ₗ[k] V} {G : Y → V →ₗ[k] W}
    (g : Regular R G) (h : Regular R F) : Regular R (fun p ↦ G p ∘ₗ F p) := by
  intro x l
  let b := Module.finBasis k V
  have he : (fun p ↦ l ((G p ∘ₗ F p) x)) = ∑ i, (fun p ↦ (b.coord i) (F p x)) *
      (fun p ↦ l (G p (b i))) := by
    ext p
    rw [Finset.sum_apply]
    calc
      _ = l (G p (∑ i, b.repr (F p x) i • b i)) := by rw [b.sum_repr]; rfl
      _ = _ := by simp only [map_sum, map_smul, Basis.coord_apply, Pi.mul_apply, smul_eq_mul]
  rw [he]
  exact R.sum_mem fun i _ ↦ R.mul_mem (h x (b.coord i)) (g (b i) l)

-- A matrix over the function algebra in finite-dimensional coordinates.
def matrix [Module.Finite k V] {F : Y → V →ₗ[k] V} (h : Regular R F) :
    Matrix (Fin (finrank k V)) (Fin (finrank k V)) R :=
  Matrix.of fun i j ↦ ⟨_, h (Module.finBasis k V j) ((Module.finBasis k V).coord i)⟩

private def ev (R : Subalgebra k (Y → k)) (p : Y) : R →+* k where
  toFun x := x.val p
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem matrix_spec [Module.Finite k V] {F : Y → V →ₗ[k] V} (h : Regular R F) (p : Y) :
    (ev R p).mapMatrix h.matrix = LinearMap.toMatrix (Module.finBasis k V) (Module.finBasis k V)
      (F p) := by
  ext i j
  rw [LinearMap.toMatrix_apply]; rfl

private theorem matrix_reg [Module.Finite k V]
    (A : Matrix (Fin (finrank k V)) (Fin (finrank k V)) R) :
    Regular R (fun p ↦ Matrix.toLin (Module.finBasis k V) (Module.finBasis k V)
      ((ev R p).mapMatrix A)) := by
  intro x l
  let b := Module.finBasis k V
  let w (c : k) : R := algebraMap k R c
  let z : R := ∑ i, (∑ j, A i j * w (b.repr x j)) * w (l (b i))
  have he : (fun p ↦ l ((Matrix.toLin b b) ((ev R p).mapMatrix A) x)) = z.val := by
    funext p
    change _ = ev R p z
    dsimp only [z]
    rw [Matrix.toLin_apply]
    simp only [map_sum, map_mul, map_smul, smul_eq_mul, Matrix.mulVec, dotProduct,
      RingHom.mapMatrix_apply, Matrix.map_apply]
    rfl
  rw [he]; exact z.property

-- Regularity of the determinant for finite-dimensional endomorphisms.
theorem det [Module.Finite k V] {F : Y → V →ₗ[k] V} (h : Regular R F) :
    (fun p ↦ LinearMap.det (F p)) ∈ R := by
  have he : (fun p ↦ LinearMap.det (F p)) = h.matrix.det.val := by
    funext p
    change _ = ev R p h.matrix.det
    rw [RingHom.map_det, matrix_spec, LinearMap.det_toMatrix]
  rw [he]; exact h.matrix.det.property

-- A regular adjugate and determinant for a finite-dimensional family through the identity.
theorem clear [Module.Finite k V] {F : Y → V →ₗ[k] V} (h : Regular R F)
    {p : Y} (hp : F p = LinearMap.id) :
    ∃ (d : R) (G : Y → V →ₗ[k] V), d.val p = 1 ∧ Regular R G ∧
      ∀ q, F q ∘ₗ G q = d.val q • LinearMap.id := by
  let b := Module.finBasis k V
  refine ⟨h.matrix.det, _, ?_, matrix_reg h.matrix.adjugate, fun q ↦ ?_⟩
  · change ev R p h.matrix.det = 1
    rw [RingHom.map_det, matrix_spec, hp, LinearMap.toMatrix_id, Matrix.det_one]
  · apply (LinearMap.toMatrix b b).injective
    rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin, RingHom.map_adjugate,
      matrix_spec, Matrix.mul_adjugate, map_smul, LinearMap.toMatrix_id]
    change _ = ev R q h.matrix.det • (1 : Matrix _ _ k)
    rw [RingHom.map_det, matrix_spec]

-- Principal neighbourhood of a surjective member of a finite-dimensional regular family.
private theorem surj_open [Module.Finite k U] [Module.Finite k V] {F : Y → U →ₗ[k] V}
    (h : Regular R F) {p : Y} (hp : Function.Surjective (F p)) :
    ∃ d : R, d.val p = 1 ∧ ∀ q, d.val q ≠ 0 → Function.Surjective (F q) := by
  obtain ⟨s, hs⟩ := (F p).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  obtain ⟨d, G, hd, _, hG⟩ := (h.comp (const R s)).clear hs
  refine ⟨d, hd, fun q hq x ↦ ⟨s (G q ((d.val q)⁻¹ • x)), ?_⟩⟩
  exact (LinearMap.congr_fun (hG q) _).trans (smul_inv_smul₀ hq x)

-- Local rank equations for finite-dimensional maps, indexed by the product of the kernel and
-- cokernel dimensions at the chosen point.
private theorem rank_equations [Module.Finite k U] [Module.Finite k V]
    {F : Y → U →ₗ[k] V} (h : Regular R F) (p : Y) :
    ∃ (d : R) (s : Fin (finrank k (F p).ker) × Fin (finrank k (V ⧸ (F p).range)) → R),
      d.val p = 1 ∧ (∀ i, (s i).val p = 0) ∧ ∀ q, d.val q ≠ 0 → (∀ i, (s i).val q = 0) →
        finrank k (F q).range ≤ finrank k (F p).range := by
  obtain ⟨S, hS⟩ := LinearMap.Internal.exists_comp_comp_eq (F p)
  let T (q : Y) := LinearMap.id + (F q - F p) ∘ₗ S
  have ht : Regular R T := (const R _).add ((h.sub (const R _)).comp (const R _))
  have hp : T p = LinearMap.id := by simp [T]
  obtain ⟨d, G, hd, hg, hg'⟩ := ht.clear hp
  let A := (F p).ker
  let B := (F p).range
  let b := Module.finBasis k A
  let c := Module.finBasis k (V ⧸ B)
  let L (q : Y) := B.mkQ ∘ₗ G q ∘ₗ F q ∘ₗ A.subtype
  have hl : Regular R L := (const R B.mkQ).comp (hg.comp (h.comp (const R A.subtype)))
  refine ⟨d, fun i ↦ ⟨_, hl (b i.1) (c.coord i.2)⟩, hd, ?_, ?_⟩
  · rintro ⟨i, j⟩
    change c.coord j (B.mkQ (G p (F p (b i).val))) = 0
    rw [show F p (b i).val = 0 from (b i).property, map_zero, map_zero, map_zero]
  · intro q hq hs
    have hlq : L q = 0 := by
      apply b.ext
      intro i
      apply c.repr.injective
      rw [LinearMap.zero_apply, map_zero]
      exact Finsupp.ext fun j ↦ hs (i, j)
    have hin : (F q).range ≤ B.map (T q) := by
      rintro _ ⟨x, rfl⟩
      have hT : T q (F p x) = F q (S (F p x)) := by
        simp only [T, LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply,
          LinearMap.sub_apply, hS]; abel
      let z : A := ⟨x - S (F p x), by rw [LinearMap.mem_ker, map_sub, hS, sub_self]⟩
      have hm : G q (F q z.val) ∈ B :=
        (Submodule.Quotient.mk_eq_zero B).mp (LinearMap.congr_fun hlq z)
      have hz : F q z.val ∈ B.map (T q) := by
        refine ⟨(d.val q)⁻¹ • G q (F q z.val), B.smul_mem _ hm, ?_⟩
        rw [map_smul, ← LinearMap.comp_apply, hg']
        exact inv_smul_smul₀ hq _
      have hu : F q (S (F p x)) ∈ B.map (T q) := ⟨_, LinearMap.mem_range_self _ x, hT⟩
      have hx := add_mem hz hu
      change F q (x - S (F p x)) + _ ∈ _ at hx
      rwa [map_sub, sub_add_cancel] at hx
    exact (Submodule.finrank_mono hin).trans (Submodule.finrank_map_le _ _)

end Regular
end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module

universe u
variable {k Y U V W : Type u} [Field k] [AddCommGroup U] [Module k U]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {R : Subalgebra k (Y → k)}

-- Regular families remain regular after restriction to a fixed subspace in the codomain.
private theorem Regular.restrict {F : Y → U →ₗ[k] V} (h : Regular R F) (D : Submodule k V)
    (hD : ∀ p x, F p x ∈ D) : Regular R (fun p ↦ (F p).codRestrict D (hD p)) := by
  intro x l
  obtain ⟨L, hL⟩ := l.exists_extend
  rw [← hL]; exact h x L

-- A principal open preserving a lower bound on the rank of a regular family with
-- finite-dimensional source.
theorem Regular.rank_open {F : Y → U →ₗ[k] V} (h : Regular R F) [Module.Finite k U]
    (p : Y) : ∃ d : R, d.val p = 1 ∧ ∀ q, d.val q ≠ 0 →
      finrank k (F p).range ≤ finrank k (F q).range := by
  let S := (F p).range
  have : Module.Finite k S := Module.Finite.range (F p)
  obtain ⟨L, hL⟩ := (LinearMap.id : S →ₗ[k] S).exists_extend
  have he : L ∘ₗ F p = (F p).rangeRestrict := by
    ext x
    exact congrArg Subtype.val (LinearMap.congr_fun hL ((F p).rangeRestrict x))
  have hsur : Function.Surjective (L ∘ₗ F p) := he.symm ▸ (F p).surjective_rangeRestrict
  have hh : Regular R (fun q ↦ L ∘ₗ F q) := fun x l ↦ h x (l ∘ₗ L)
  obtain ⟨d, hd, hd'⟩ := hh.surj_open hsur
  refine ⟨d, hd, fun q hq ↦ ?_⟩
  have e := LinearMap.range_eq_top.mpr (hd' q hq)
  have heq : (F q).range.map L = ⊤ := (LinearMap.range_comp _ _).symm.trans e
  have hr := Submodule.finrank_map_le L (F q).range
  rw [heq, finrank_top] at hr
  exact hr

-- The subalgebra generated by the linear coordinates of a family of linear maps.
def generated (f : Y → U →ₗ[k] V) : Subalgebra k (Y → k) :=
  Algebra.adjoin k {g | ∃ x : U, ∃ l : V →ₗ[k] k, g = fun p ↦ l (f p x)}

-- The point map is regular in the algebra it generates.
private theorem regular_generated (f : Y → U →ₗ[k] V) : Regular (generated f) f :=
  fun x l ↦ Algebra.subset_adjoin ⟨x, l, rfl⟩

-- Restriction of coordinate functions along a map preserving the point map.
private def restrictRing {Z : Type u} (f : Y → U →ₗ[k] V) (g : Z → Y) :
    generated f →ₐ[k] generated (f ∘ g) where
  toFun a := ⟨a.val ∘ g, by
    obtain ⟨b, hb⟩ := a
    change b ∘ g ∈ generated (f ∘ g)
    induction hb using Algebra.adjoin_induction with
    | mem b hb =>
      obtain ⟨x, l, rfl⟩ := hb
      exact regular_generated (f ∘ g) x l
    | algebraMap c => exact (generated (f ∘ g)).algebraMap_mem c
    | add _ _ _ _ h h' => exact add_mem h h'
    | mul _ _ _ _ h h' => exact mul_mem h h'⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

-- Surjectivity of restriction between the indicated generated algebras.
private theorem restrictRing_surj {Z : Type u} (f : Y → U →ₗ[k] V) (g : Z → Y) :
    Function.Surjective (restrictRing f g) := by
  have lift (b : Z → k) (hb : b ∈ generated (f ∘ g)) :
      ∃ a : generated f, (restrictRing f g a).val = b := by
    induction hb using Algebra.adjoin_induction with
    | mem c hc =>
      obtain ⟨x, l, rfl⟩ := hc
      exact ⟨⟨_, regular_generated f x l⟩, rfl⟩
    | algebraMap c => exact ⟨algebraMap k _ c, rfl⟩
    | add _ _ _ _ h h' =>
      obtain ⟨a, rfl⟩ := h
      obtain ⟨a', rfl⟩ := h'
      exact ⟨a + a', rfl⟩
    | mul _ _ _ _ h h' =>
      obtain ⟨a, rfl⟩ := h
      obtain ⟨a', rfl⟩ := h'
      exact ⟨a * a', rfl⟩
  intro b
  obtain ⟨a, ha⟩ := lift b.val b.property
  exact ⟨a, Subtype.ext ha⟩

-- Matrix coordinates of a character of the generated algebra.
private theorem lift_character [Module.Finite k V] (f : Y → U →ₗ[k] V) (φ : generated f →ₐ[k] k) :
    ∃ p : U →ₗ[k] V, ∀ (a : generated (id : (U →ₗ[k] V) → (U →ₗ[k] V))),
      φ (restrictRing id f a) = a.val p := by
  let c (x : U) (l : V →ₗ[k] k) : generated f := ⟨_, regular_generated f x l⟩
  let T : U →ₗ[k] Dual k (Dual k V) :=
    { toFun x :=
        { toFun l := φ (c x l)
          map_add' := fun l m ↦ map_add φ (c x l) (c x m)
          map_smul' := fun a l ↦ map_smul φ a (c x l) }
      map_add' := by
        intro x y
        apply LinearMap.ext; intro l
        have he : c (x + y) l = c x l + c y l := by ext; simp [c]
        exact (congrArg φ he).trans (map_add φ _ _)
      map_smul' := by
        intro a x
        apply LinearMap.ext; intro l
        have he : c (a • x) l = a • c x l := by ext; simp [c]
        exact (congrArg φ he).trans (map_smul φ _ _) }
  let p := (Module.evalEquiv k V).symm.toLinearMap ∘ₗ T
  have hc (x : U) (l : V →ₗ[k] k) : l (p x) = φ (c x l) :=
    LinearMap.congr_fun ((Module.evalEquiv k V).apply_symm_apply (T x)) l
  refine ⟨p, ?_⟩
  rintro ⟨a, ha⟩
  induction ha using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨x, l, rfl⟩ := hg
    exact (hc x l).symm
  | algebraMap a => exact φ.commutes a
  | add x y hx hy ihx ihy =>
    change φ (restrictRing id f (⟨x, hx⟩ + ⟨y, hy⟩)) = x p + y p
    rw [map_add, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    change φ (restrictRing id f (⟨x, hx⟩ * ⟨y, hy⟩)) = x p * y p
    rw [map_mul, map_mul, ihx, ihy]

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open Module
open scoped TensorProduct

universe u
variable {k F : Type u} [Field k] [Field F] [Algebra k F]
  {M B D : Submodule k F}

-- Subtract the component in the chart complement.
def rest (p : M →ₗ[k] D) := M.subtype - D.subtype ∘ₗ p

-- Matrix of multiplication of the complementary parts by an auxiliary space.
def productMap (B : Submodule k F) (p : M →ₗ[k] D) : M ⊗[k] B →ₗ[k] F :=
  TensorProduct.lift
    { toFun := fun m ↦ LinearMap.mulLeft k (rest p m) ∘ₗ B.subtype
      map_add' := by intro m n; ext; simp [add_mul]
      map_smul' := by intro c m; ext; simp }

private theorem product_tmul (p : M →ₗ[k] D) (x : M) (y : B) :
    productMap B p (x ⊗ₜ[k] y) = (x.val - (p x).val) * y.val := by
  rw [productMap, TensorProduct.lift.tmul]; rfl

-- On splittings this matrix has range equal to the space of products.
theorem product_range (hD : D ≤ M) {p : M →ₗ[k] D} (hp : SplitsOn p) :
    (productMap B p).range = plane p * B := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    induction v using TensorProduct.inductionOn with
    | tmul x y =>
      rw [product_tmul]; exact Submodule.mul_mem_mul (remainder_mem hD p hp x) y.property
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
  · apply Submodule.mul_le.mpr
    rintro _ ⟨x, hx, rfl⟩ y hy
    refine ⟨x ⊗ₜ[k] (⟨y, hy⟩ : B), ?_⟩
    rw [product_tmul, show p x = 0 from hx, Submodule.coe_zero, sub_zero]; rfl

private theorem product_le (hD : D ≤ M) (p : M →ₗ[k] D) (v : M ⊗[k] B) :
    productMap B p v ∈ M * B := by
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    rw [product_tmul]
    exact Submodule.mul_mem_mul (M.sub_mem x.property (hD (p x).property)) y.property
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

-- Regular projections give regular multiplication matrices.
theorem product_regular {Y : Type u} (f : Y → M →ₗ[k] D) (B : Submodule k F) :
    Regular (U := M ⊗[k] B) (V := F) (generated f) (fun p ↦ productMap B (f p)) := by
  let R := generated f
  intro v l
  induction v using TensorProduct.inductionOn with
  | tmul x y =>
    let L := l ∘ₗ LinearMap.mulRight k y.val ∘ₗ D.subtype
    have h : (fun p ↦ l (productMap B (f p) (x ⊗ₜ[k] y))) =
        algebraMap k (Y → k) (l (x.val * y.val)) - (fun p ↦ L (f p x)) := by
      funext p; rw [product_tmul, sub_mul, map_sub]; rfl
    rw [h]; exact R.sub_mem (R.algebraMap_mem _) (regular_generated f x L)
  | add x y hx hy =>
    simp only [map_add]
    exact R.add_mem hx hy

-- Realization of divisor-chart characters by projection matrices under the dimension conditions.
private theorem divisor_character (M B D : Submodule k F) (e : ℕ) (hD : D ≤ M)
    (he : finrank k D = e) [Module.Finite k M] [Module.Finite k D] [Module.Finite k B]
    (φ : chartRing (Divisors M B e) M D →ₐ[k] k) :
    ∃ p : Projections (Divisors M B e) M D, ∀ a, φ a = a.val p := by
  let Y := Projections (Divisors M B e) M D
  let f : Y → M →ₗ[k] D := fun q ↦ q.val
  obtain ⟨p, hp⟩ := lift_character f φ
  have hsplit : SplitsOn p := by
    intro v w hv
    apply (Module.evalEquiv k D).injective
    apply LinearMap.ext
    intro l
    let a : generated (id : (M →ₗ[k] D) → M →ₗ[k] D) := ⟨_, regular_generated id v l⟩
    have h : restrictRing id f a = algebraMap k _ (l w) := by
      apply Subtype.ext
      funext q
      exact congrArg l (q.property.1 v w hv)
    change a.val p = l w
    rw [← hp, h]; exact φ.commutes _
  have hprod : finrank k (plane p * B) + e ≤ finrank k (M * B) := by
    obtain ⟨d, hd, hd'⟩ := (product_regular (id : (M →ₗ[k] D) → M →ₗ[k] D) B).rank_open p
    have hex : ∃ q : Y, d.val q.val ≠ 0 := by
      by_contra! hn
      have ht : restrictRing id f d = 0 := Subtype.ext (funext hn)
      have hzero : φ (restrictRing id f d) = 0 :=
        (congrArg (fun w : generated f ↦ φ w) ht).trans (map_zero φ)
      exact zero_ne_one (hzero.symm.trans ((hp d).trans hd))
    obtain ⟨q, hq⟩ := hex
    have hle : finrank k (productMap B p).range ≤ finrank k (productMap B q.val).range :=
      hd' q.val hq
    rw [product_range hD hsplit, product_range hD (show SplitsOn q.val from q.property.1)] at hle
    exact (Nat.add_le_add_right hle e).trans q.property.2.2.2
  have hm : plane p ≤ M := by rintro _ ⟨v, _, rfl⟩; exact v.property
  have hdim : finrank k (plane p) + e = finrank k M := by
    have hs : Function.Surjective p := fun v ↦ ⟨⟨v.val, hD v.property⟩, hsplit _ v rfl⟩
    have hr := p.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top, he] at hr
    rw [plane, ← (Submodule.equivMapOfInjective M.subtype M.subtype_injective p.ker).finrank_eq,
      add_comm]
    exact hr
  let q : Y := ⟨p, hsplit, hm, hdim, hprod⟩
  refine ⟨q, fun a ↦ ?_⟩
  obtain ⟨d, rfl⟩ := restrictRing_surj id f a
  exact hp d

-- Persistence of the multiplication-chart condition on a principal neighbourhood.
private theorem chart_open (M B D N : Submodule k F) (e : ℕ) (hD : D ≤ M)
    [Module.Finite k M] [Module.Finite k B] [Module.Finite k N] [Module.Finite k (M * B)]
    (z : F) (p : Projections (Divisors M B e) M D)
    (hp : MultiplicationChart M B N (plane p.val) z) :
    ∃ d : chartRing (Divisors M B e) M D, d.val p = 1 ∧
      ∀ q, d.val q ≠ 0 → MultiplicationChart M B N (plane q.val) z := by
  let Y := Projections (Divisors M B e) M D
  let f : Y → M →ₗ[k] D := fun q ↦ q.val
  let L := LinearMap.mulLeft k z ∘ₗ N.subtype
  let A := fun q : Y ↦ (productMap B q.val).coprod L
  have hr (q : Y) : (A q).range = plane q.val * B ⊔ N.map (LinearMap.mulLeft k z) := by
    rw [LinearMap.range_coprod, product_range hD (show SplitsOn q.val from q.property.1)]
    simp [L, LinearMap.range_comp]
  have hA : Regular (U := (M ⊗[k] B) × N) (V := F) (generated f) A := by
    intro x l
    change (fun q : Y ↦ l (productMap B (f q) x.1 + L x.2)) ∈ _
    simp only [map_add]
    exact add_mem (product_regular f B x.1 l) ((generated f).algebraMap_mem (l (L x.2)))
  have hn : N.map (LinearMap.mulLeft k z) ≤ M * B := le_trans le_sup_right hp.le
  have hle (q : Y) : (A q).range ≤ M * B := by
    rw [hr]; apply sup_le _ hn
    rw [← product_range hD (show SplitsOn q.val from q.property.1)]
    rintro _ ⟨v, rfl⟩; exact product_le hD _ v
  let hmem := fun q v ↦ hle q (LinearMap.mem_range_self (A q) v)
  have he (q : Y) : Function.Surjective ((A q).codRestrict (M * B) (hmem q)) ↔
      MultiplicationChart M B N (plane q.val) z := by
    change _ ↔ _ = _
    rw [← hr]
    constructor
    · intro h
      refine le_antisymm (hle q) fun x hx ↦ ?_
      obtain ⟨v, hv⟩ := h ⟨x, hx⟩
      exact ⟨v, congrArg Subtype.val hv⟩
    · intro h x
      obtain ⟨v, hv⟩ := h.ge x.property
      exact ⟨v, Subtype.ext hv⟩
  obtain ⟨d, hd, hs⟩ := (hA.restrict _ hmem).surj_open ((he p).mpr hp)
  exact ⟨d, hd, fun q hq ↦ (he q).mp (hs q hq)⟩

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open scoped ENat

universe u
variable {k R S T : Type u} [Field k] [CommRing R] [CommRing S] [CommRing T]

private theorem comap_lt (f : R →+* T) (hf : Function.Surjective f)
    {p q : Ideal T} (h : q < p) : q.comap f < p.comap f := by
  apply lt_of_le_not_ge (Ideal.comap_mono h.le)
  intro h'
  have h'' := Ideal.map_mono (f := f) h'
  rw [Ideal.map_comap_of_surjective f hf, Ideal.map_comap_of_surjective f hf] at h''
  exact h.not_ge h''

private theorem map_lt (g : R →+* S) (hg : Function.Surjective g)
    {p q : Ideal R} (h : q < p) (hk : RingHom.ker g ≤ q) : q.map g < p.map g := by
  apply lt_of_le_not_ge (Ideal.map_mono h.le)
  intro h'
  have h'' := Ideal.comap_mono (f := g) h'
  rw [Ideal.comap_map_of_surjective' g hg, Ideal.comap_map_of_surjective' g hg,
    sup_eq_left.mpr hk, sup_eq_left.mpr (hk.trans h.le)] at h''
  exact h.not_ge h''

-- Prime chains in a quotient can be transferred to any other quotient whose kernel vanishes
-- along the chains.
private theorem transfer (f : R →+* T) (hf : Function.Surjective f)
    (g : R →+* S) (hg : Function.Surjective g) (p : Ideal T) [p.IsPrime] (n : ℕ)
    (h : (n : ℕ∞) ≤ p.height)
    (hk : ∀ q : Ideal T, q.IsPrime → q ≤ p → RingHom.ker g ≤ q.comap f) :
    (n : ℕ∞) ≤ ((p.comap f).map g).height := by
  induction n generalizing p with
  | zero => exact bot_le
  | succ n ih =>
    have hgt : ¬ p.height ≤ (n : ℕ∞) := not_le.mpr (lt_of_lt_of_le
      (by exact_mod_cast Nat.lt_succ_self n) h)
    rw [Ideal.height_le_iff] at hgt
    push Not at hgt
    obtain ⟨q, hq, hqp, hn⟩ := hgt
    have hsmall := ih q hn (fun r hr hre ↦ hk r hr (hre.trans hqp.le))
    have h1 := Ideal.map_isPrime_of_surjective hg (hk q hq hqp.le)
    have h2 := Ideal.map_isPrime_of_surjective hg (hk p inferInstance le_rfl)
    have hlt := map_lt g hg (comap_lt f hf hqp) (hk q hq hqp.le)
    rw [Nat.cast_succ]
    exact (add_le_add_left hsmall _).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

variable [Algebra k R] [Algebra.FiniteType k R] [IsAlgClosed k]

private theorem vanishing {ι : Type*} (g : R →+* S) (d : R) (s : ι → R)
    (h : ∀ φ : R →ₐ[k] k, φ d ≠ 0 → (∀ i, φ (s i) = 0) → RingHom.ker g ≤ RingHom.ker φ)
    (p : Ideal R) [p.IsPrime] (hd : d ∉ p) (hs : Ideal.span (Set.range s) ≤ p) :
    RingHom.ker g ≤ p := by
  have := isJacobsonRing_of_finiteType (A := k) (B := R)
  intro a ha
  have hmem : d * a ∈ (Ideal.span (Set.range s)).radical := by
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro m ⟨hsm, hm⟩
    by_cases hdm : d ∈ m
    · exact m.mul_mem_right a hdm
    obtain ⟨φ, heqPoint⟩ := SurfaceHilbertSchemes.exists_point_of_maximal (k := k) m
    have hφ : RingHom.ker φ = m := heqPoint
    apply m.mul_mem_left
    rw [← hφ]
    refine h φ (fun he ↦ hdm (hφ ▸ (show d ∈ RingHom.ker φ from he))) (fun i ↦ ?_) ha
    change s i ∈ RingHom.ker φ
    rw [hφ]; exact hsm (Ideal.subset_span (Set.mem_range_self i))
  have hh := Ideal.radical_mono hs hmem
  rw [Ideal.IsPrime.radical (inferInstance : p.IsPrime)] at hh
  exact (Ideal.IsPrime.mem_or_mem inferInstance hh).resolve_left hd

-- Krull dimension estimate after a local cut by the specified equations, with the image tested on
-- characters over the algebraically closed field.
private theorem dimension_after_cut {ι : Type*} [Fintype ι] (g : R →+* S)
    (hg : Function.Surjective g)
    (p : Ideal R) [p.IsPrime] (e : ℕ) (he : (e : ℕ∞) ≤ p.height)
    (d : R) (hd : d ∉ p) (s : ι → R) (hs : ∀ i, s i ∈ p)
    (h : ∀ φ : R →ₐ[k] k, φ d ≠ 0 → (∀ i, φ (s i) = 0) → RingHom.ker g ≤ RingHom.ker φ) :
    ((e - Fintype.card ι : ℕ) : WithBot ℕ∞) ≤ ringKrullDim S := by
  have := Algebra.FiniteType.isNoetherianRing k R
  let I := Ideal.span (Set.range s)
  let f := Ideal.Quotient.mk I
  have hf : Function.Surjective f := Ideal.Quotient.mk_surjective
  have hsub : Set.range s ⊆ (p : Set R) := by rintro _ ⟨i, rfl⟩; exact hs i
  have hI : RingHom.ker f ≤ p := by rw [show RingHom.ker f = I from Ideal.mk_ker];
                                          exact Ideal.span_le.mpr hsub
  have : (p.map f).IsPrime := Ideal.map_isPrime_of_surjective hf hI
  have hk (q : Ideal (R ⧸ I)) (hq : q.IsPrime) (hle : q ≤ p.map f) :
      RingHom.ker g ≤ q.comap f := by
    have hq' := Ideal.comap_mono (f := f) hle
    rw [Ideal.comap_map_of_surjective' f hf, sup_eq_left.mpr hI] at hq'
    apply vanishing g d s h _ (fun hq'' ↦ hd (hq' hq''))
    intro z hz
    change f z ∈ q
    rw [show f z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz]; exact zero_mem _
  have hr : (Set.range s).encard ≤ (Fintype.card ι : ℕ∞) := by
    have hh := Set.encard_image_le (f := s) (s := Set.univ)
    simpa only [Set.image_univ, Set.encard_univ, ENat.card_eq_coe_fintype_card] using hh
  have hheight : (e : ℕ∞) ≤ (p.map f).height + (Fintype.card ι : ℕ∞) :=
    he.trans ((Ideal.height_le_height_add_encard_of_subset (Set.range s) hsub).trans
      (add_le_add_right hr _))
  have hh : ((e - Fintype.card ι : ℕ) : ℕ∞) ≤ (p.map f).height := by
    by_cases htop : (p.map f).height = ⊤
    · rw [htop]; exact le_top
    rw [← ENat.natCast_toNat htop] at hheight ⊢
    norm_cast at hheight ⊢
    omega
  have ht := transfer f hf g hg (p.map f) _ hh hk
  have hm := Ideal.map_isPrime_of_surjective hg (hk _ inferInstance le_rfl)
  exact (WithBot.coe_le_coe.mpr ht).trans (Ideal.height_le_ringKrullDim_of_ne_top hm.ne_top)

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles Module
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open scoped ENat

universe u
variable {k F : Type u} [Field k] [Field F] [Algebra k F]

private theorem complement {M V : Submodule k F} [Module.Finite k M] (h : V ≤ M)
    (e : ℕ) (he : finrank k V + e = finrank k M) :
    ∃ D : Submodule k F, D ≤ M ∧ finrank k D = e ∧
      ∃ p : M →ₗ[k] D, SplitsOn p ∧ plane p = V := by
  let A := V.comap M.subtype
  obtain ⟨B, hB⟩ := A.exists_isCompl
  let D := B.map M.subtype
  let i : B ≃ₗ[k] D := Submodule.equivMapOfInjective M.subtype M.subtype_injective B
  let p := i.toLinearMap ∘ₗ B.projectionOnto A hB.symm
  have hd := Submodule.finrank_sup_add_finrank_inf_eq A B
  have ha : finrank k A = finrank k V := (Submodule.comapSubtypeEquivOfLe h).finrank_eq
  rw [hB.sup_eq_top, hB.inf_eq_bot, finrank_top, finrank_bot] at hd
  refine ⟨D, ?_, ?_, p, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩; exact x.property
  · rw [← i.finrank_eq]; omega
  · intro x w hx
    obtain ⟨y, rfl⟩ := i.surjective w
    have heq : x = y.val := Subtype.ext hx
    rw [heq, show p y.val = i (B.projectionOnto A hB.symm y.val) from rfl,
      Submodule.projectionOnto_apply_left]
  · have hker : p.ker = A := by
      ext x
      rw [LinearMap.mem_ker, show p x = i (B.projectionOnto A hB.symm x) from rfl,
        map_eq_zero_iff i i.injective, Submodule.projectionOnto_apply_eq_zero_iff]
    rw [plane, hker]
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hz; exact ⟨⟨z, h hz⟩, hz, rfl⟩

variable {M B C N R D : Submodule k F} {e r : ℕ}

private theorem eval_matrix [Module.Finite k C] {z : F} (hz : ∀ x ∈ C, z * x ∈ M)
    (p : M →ₗ[k] D) :
    let L := ((LinearMap.mulLeft k z) ∘ₗ C.subtype).codRestrict M (fun x ↦ hz x x.property)
    finrank k (p ∘ₗ L).range = finrank k (eval C (plane p) z).range := by
  intro L
  have he : (p ∘ₗ L).ker = (eval C (plane p) z).ker := by
    ext x
    change p (L x) = 0 ↔ (plane p).mkQ (L x).val = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    constructor
    · intro h; exact ⟨L x, h, rfl⟩
    · rintro ⟨v, hv, he'⟩
      rw [← show v = L x from Subtype.ext he']; exact hv
  have h₁ := (p ∘ₗ L).finrank_range_add_finrank_ker
  have h₂ := (eval C (plane p) z).finrank_range_add_finrank_ker
  rw [he] at h₁
  omega

private theorem cut_chart [IsAlgClosed k] [Module.Finite k M] [Module.Finite k B]
    [Module.Finite k D] [Module.Finite k C] [Module.Finite k N] [Module.Finite k (M * B)]
    (hD : D ≤ M) (he : finrank k D = e) (hC : e ≤ finrank k C)
    (hR : ∀ z ∈ R, ∀ x ∈ C, z * x ∈ M)
    (hl : LocalEvaluation M B C N R e)
    (p : Projections (Divisors M B e) M D) (hp : finrank k (M / plane p.val) = r + 1)
    (hh : (e : ℕ∞) ≤ (RingHom.ker (atPoint p)).height) :
    Large (SeriesLocus M B e r) M D (e - r * (finrank k C - e + r)) := by
  let Y := Projections (Divisors M B e) M D
  let f : Y → M →ₗ[k] D := fun q ↦ q.val
  obtain ⟨⟨z, hz, hzp⟩, htest⟩ := hl (plane p.val) p.property.2
  let hmul := hR z hz
  let L := ((LinearMap.mulLeft k z) ∘ₗ C.subtype).codRestrict M (fun x ↦ hmul x x.property)
  let G (q : Y) := f q ∘ₗ L
  have hG : Regular (chartRing (Divisors M B e) M D) G :=
    fun x l ↦ regular_generated f (L x) l
  obtain ⟨d, hd, hd'⟩ := chart_open M B D N e hD z p hzp
  have hdim (q : Y) (hq : d.val q ≠ 0) :
      finrank k (G q).range + finrank k (M / plane q.val) = e + 1 := by
    have hq' := (hl (plane q.val) q.property.2).2 z hz (hd' q hq)
    exact (congrArg (· + finrank k (M / plane q.val)) (eval_matrix hmul q.val)).trans hq'
  obtain ⟨δ, s, hδ, hs, heq⟩ := hG.rank_equations p
  have h₁ := hdim p (by rw [hd]; exact one_ne_zero)
  have h₂ := (G p).finrank_range_add_finrank_ker
  have h₃ := (G p).range.finrank_quotient_add_finrank
  have ha : finrank k (G p).ker = finrank k C - e + r := by omega
  have hb : finrank k (D ⧸ (G p).range) = r := by omega
  let Z := Projections (SeriesLocus M B e r) M D
  let j : Z → Y := fun q ↦ ⟨q.val, q.property.1, q.property.2.1⟩
  let π : chartRing (Divisors M B e) M D →+* chartRing (SeriesLocus M B e r) M D :=
    (restrictRing f j).toRingHom
  have hπ : Function.Surjective π := restrictRing_surj f j
  have := chart_finite (Divisors M B e) M D
  have := RingHom.ker_isPrime (atPoint p)
  have hdδ : d * δ ∉ RingHom.ker (atPoint p) := by
    change d.val p * δ.val p ≠ 0
    rw [hd, hδ, one_mul]; exact one_ne_zero
  have hcut : ∀ φ : chartRing (Divisors M B e) M D →ₐ[k] k, φ (d * δ) ≠ 0 →
      (∀ i, φ (s i) = 0) → RingHom.ker π ≤ RingHom.ker φ := by
    intro φ hφ ht a ha'
    obtain ⟨q, hq⟩ := divisor_character M B D e hD he φ
    rw [map_mul, hq, hq] at hφ
    have hk := heq q (right_ne_zero_of_mul hφ) (fun i ↦ (hq (s i)).symm.trans (ht i))
    have hr := hdim q (left_ne_zero_of_mul hφ)
    have hqY : plane q.val ∈ SeriesLocus M B e r := ⟨q.property.2, by omega⟩
    let q' : Z := ⟨q.val, q.property.1, hqY⟩
    change φ a = 0
    exact (hq a).trans (congrArg (fun v : chartRing (SeriesLocus M B e r) M D ↦ v.val q')
      (show π a = 0 from ha'))
  have : Algebra.FiniteType k (generated f) := chart_finite (Divisors M B e) M D
  have hc := dimension_after_cut π hπ (RingHom.ker (atPoint p)) e hh (d * δ) hdδ s hs hcut
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ha, hb, mul_comm] at hc
  exact hc

variable {X : Scheme.{u}} [IsIntegral X] [Algebra k X.functionField]
  {f : X ⟶ Spec (.of k)} [IsProperCurve f] [HasConstantGlobalSections f]
  [SmoothOfRelativeDimension 1 f] [IsAlgClosed k]
  (hf : ∀ c : k, algebraMap k X.functionField c = X.germToFunctionField ⊤ (globalScalarMap f c))

local notation "J" => (adeles (localRings hf))ˣ
local notation "K" => X.functionField

-- Lower bound on some chart for the nonempty series locus with constant multiplier dimension
-- `r + 1`, `e ≤ g` and twists satisfying `Twists`, over an algebraically closed field.
private theorem lower (P : Condition hf) (m b c : J) (ht : Twists hf e m b c) (he : e ≤ genus f)
    (hne : (SeriesLocus (space hf m) (space hf b) e r).Nonempty)
    (hfree : ∀ V ∈ SeriesLocus (space hf m) (space hf b) e r,
      finrank k (space hf m / V) = r + 1) :
    ∃ D : Submodule k K, D ≤ space hf m ∧ finrank k D = e ∧
      Large (SeriesLocus (space hf m) (space hf b) e r) (space hf m) D
        (e - r * (genus f - e + r)) := by
  have := finite_space hf m
  have := finite_space hf b
  have := finite_space hf c
  have := finite_space hf (c * b)
  have := finite_space hf (m * b)
  have hle : space hf m * space hf b ≤ space hf (m * b) :=
    Submodule.mul_le.mpr fun _ hx _ hy ↦ space_mul hf hx hy
  have := Module.Finite.of_injective _ (Submodule.inclusion_injective hle)
  obtain ⟨V, hV⟩ := hne
  obtain ⟨D, hD, hd, p, hp, hp'⟩ := complement hV.1.1 e hV.1.2.1
  have := Module.Finite.of_injective _ (Submodule.inclusion_injective hD)
  let q : Projections (Divisors (space hf m) (space hf b) e) (space hf m) D :=
    ⟨p, hp, show plane p ∈ _ from hp'.symm ▸ hV.1⟩
  have hc := ht.dual 1
  rw [div_one] at hc
  have hdC : finrank k (space hf c) = genus f := (dim_space hf c).trans
    (hc.trans (obstruction_dim hf))
  have hr : finrank k (space hf m / plane q.val) = r + 1 := by
    change finrank k (space hf m / plane p) = _
    rw [hp']; exact hfree V hV
  refine ⟨D, hD, hd, ?_⟩
  rw [← hdC]
  exact cut_chart hD hd (by omega) (fun _ hz _ hx ↦ by
    simpa only [div_mul_cancel] using space_mul hf hz hx)
    (local_evaluation hf P ht) q hr (divisor_height hf P ht D hD q)

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal

namespace MathlibExt.AlgebraicGeometry.BrillNoether.Internal

open CategoryTheory _root_.AlgebraicGeometry CurveAdeles Module
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u
variable {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  [Algebra k X.functionField] {f : X ⟶ Spec (.of k)} [IsProperCurve f]
  [HasConstantGlobalSections f] (hf : ∀ c : k, algebraMap k X.functionField c =
    X.germToFunctionField ⊤ (globalScalarMap f c))

-- The required upper bound on projection charts when the two multiplier dimensions are `r + 1` and
-- `r`, in the range `1 ≤ r`, `e ≤ g`, `(r + 1)² ≤ g`.
def Upper (P : Condition hf) : Prop :=
  ∀ e r : ℕ, 1 ≤ r → e ≤ genus f → (r + 1) ^ 2 ≤ genus f →
    ∀ m b c, Twists hf e m b c →
    let M := space hf m
    let Y := SeriesLocus M (space hf b) e r
    Y.Nonempty → (∀ V ∈ Y, finrank k (M / V) = r + 1) →
    (∀ V ∈ Y, finrank k (space hf (m * P.t) / V) = r) →
    ∀ D : Submodule k X.functionField, D ≤ M → finrank k D = e → ∀ n, Large Y M D n → n ≤ 2 * r

-- Reduction of the short secant estimate to `Upper` on a smooth curve over an algebraically
-- closed field.
private theorem of_upper [IsAlgClosed k] [SmoothOfRelativeDimension 1 f]
    (P : Condition hf) (hu : Upper hf P) (q : ℕ) : ShortSecant hf P q := by
  refine secant_of_dimensions hf P ?_ q
  intro e r hr he hg m b c ht M B H Y _ hn hd
  exact ⟨lower hf P m b c ht he hn hd, hu e r hr he hg m b c ht hn hd⟩

-- Existence conditional on `Upper` for smooth proper integral curves over an algebraically closed
-- field and nonnegative Brill–Noether number.
theorem existence_of_upper
    (k : Type u) [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsIntegral C.left] [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom]
    (d r : ℕ) (hρ : 0 ≤ brillNoetherNumber (genus C.hom) d r)
    (hu : ∀ [Algebra k C.left.functionField]
      (h : ∀ c : k, algebraMap k C.left.functionField c =
        C.left.germToFunctionField ⊤ (globalScalarMap C.hom c))
      (P : Condition h), Upper h P) : Nonempty (LinearSeries C.hom d r) :=
  of_short_secant k C d r hρ fun h P ↦ of_upper h P (hu h P) r

end MathlibExt.AlgebraicGeometry.BrillNoether.Internal
