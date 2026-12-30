/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.CosimplicialDGMappingModels
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Module.Shrink
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Internal.Limits
import Mathlib.Logic.Small.Set
import MathlibExt.Algebra.Homology.QuasiIsoElements
import MathlibExt.AlgebraicTopology.SimplexCategory.Reedy
import MathlibExt.CategoryTheory.Reedy.BoundaryLifting
import MathlibExt.CategoryTheory.Reedy.FactorizationCorners

/-!
# Cosimplicial resolutions of associative DG algebras

To resolve a constant diagram it suffices to factor maps of DG algebras as cofibrations
followed by surjective quasi-isomorphisms. For a map $A → B$, consider factorizations with
chosen preimages of elements of $B$ and prescribed differentials whenever compatible. Evaluate
homogeneous algebra expressions, including these lift operations, in all such factorizations.
Their simultaneous values form a small DG algebra: each degree is the image of a small type of
terms, even though the family of interpretations is large. Evaluation in $B$ gives the right
factor. Pulling a surjective quasi-isomorphism back to the middle algebra supplies a new
interpretation, whose evaluation gives the required diagonal lift for the left factor.

Evaluating terms without lift operations in cocones also gives the colimits needed to apply
Reedy factorization. The direct slice in each degree is identified with the index of proper
injective simplex maps, so the cofibration concerns the actual boundary, not just its faces.

## References

* [B. Toën and M. Vaquié, *Moduli of objects in dg-categories* (§2.1)][toenVaquie0503269v5]
-/

noncomputable section

namespace DGAlgebraCosimplicialResolution

/-! ## DG algebras of small families of sections -/

section

open CategoryTheory MonoidalCategory Limits HomologicalComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.Algebra.Homology
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open scoped TensorProduct MonObj
universe u v

private structure Sections {k : Type u} [CommRing k] {I : Type v} (A : I → DGAlgebra k) where
  M (n : ℤ) : Submodule k ((i : I) → (A i).X.X n)
  small (n : ℤ) : Small.{u} (M n)
  d_mem (p q : ℤ) (x : M p) : (fun i => (A i).X.d p q (x.val i)) ∈ M q
  one_mem (n : ℤ) (x : (𝟙_ (Cochains k)).X n) :
    (fun i => (MonObj.one (X := (A i).X)).f n x) ∈ M n
  mul_mem {p q n : ℤ} (h : p + q = n) (x : M p) (y : M q) :
    (fun i => multiplyHomogeneous (A i) (x.val i) (y.val i) h) ∈ M n

namespace Sections
variable {k : Type u} [CommRing k] {I : Type v} {A : I → DGAlgebra k} (S : Sections A)
attribute [local instance] Sections.small
private abbrev piece (n : ℤ) := Shrink.{u} (S.M n)
private abbrev iso (n : ℤ) : S.piece n ≃ₗ[k] S.M n := Shrink.linearEquiv k _
private def ev (n : ℤ) (i : I) : S.piece n →ₗ[k] (A i).X.X n :=
  (LinearMap.proj i).comp ((S.M n).subtype.comp (S.iso n).toLinearMap)

private theorem extEv {n : ℤ} {x y : S.piece n} (h : ∀ i, S.ev n i x = S.ev n i y) : x = y :=
  (S.iso n).injective (Subtype.ext (funext h))

private def diff (p q : ℤ) : ModuleCat.of k (S.piece p) ⟶ ModuleCat.of k (S.piece q) :=
  ModuleCat.ofHom {
    toFun := fun x => (S.iso q).symm ⟨_, S.d_mem p q (S.iso p x)⟩
    map_add' := fun x y => S.extEv (fun i => by simp [ev])
    map_smul' := fun t x => S.extEv (fun i => by simp [ev]) }

private theorem ev_diff (p q : ℤ) (i : I) (x : S.piece p) :
    S.ev q i (S.diff p q x) = (A i).X.d p q (S.ev p i x) := by simp [diff, ev]

private abbrev complex : Cochains k where
  X n := ModuleCat.of k (S.piece n)
  d := S.diff
  shape p q h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply S.extEv
    intro i
    rw [S.ev_diff, (A i).X.shape p q h]
    exact (S.ev q i).map_zero.symm
  d_comp_d' p q n _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply S.extEv
    intro i
    change S.ev n i (S.diff q n (S.diff p q x)) = S.ev n i 0
    rw [S.ev_diff, S.ev_diff, map_zero]
    exact congrArg (fun f : (A i).X.X p ⟶ (A i).X.X n => f (S.ev p i x)) ((A i).X.d_comp_d p q n)

private def eval (i : I) : S.complex ⟶ (A i).X where
  f n := ModuleCat.ofHom (S.ev n i)
  comm' p q _ := by ext x; exact (S.ev_diff p q i x).symm

private theorem hom_ext {K : Cochains k} {f g : K ⟶ S.complex}
    (h : ∀ i, f ≫ S.eval i = g ≫ S.eval i) : f = g := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact S.extEv (fun i => congrArg (fun e : K ⟶ (A i).X => e.f n x) (h i))

private def liftAt {V : ModuleCat.{u} k} (n : ℤ) (f : ∀ i, V ⟶ (A i).X.X n)
    (mem : ∀ x : V, (fun i => f i x) ∈ S.M n) : V ⟶ S.complex.X n :=
  ModuleCat.ofHom ((S.iso n).symm.toLinearMap.comp
    ((LinearMap.pi fun i => (f i).hom).codRestrict (S.M n) mem))

private theorem ev_liftAt {V : ModuleCat.{u} k} (n : ℤ) (f : ∀ i, V ⟶ (A i).X.X n)
    (mem : ∀ x : V, (fun i => f i x) ∈ S.M n) (i : I) (x : V) :
    S.ev n i (S.liftAt n f mem x) = f i x := by
  change (S.iso n ((S.iso n).symm _)).val i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private def oneAt (n : ℤ) : (𝟙_ (Cochains k)).X n ⟶ S.complex.X n :=
  S.liftAt n (fun i => (MonObj.one (X := (A i).X)).f n) (S.one_mem n)

private theorem ev_oneAt (i : I) (n : ℤ) (x : (𝟙_ (Cochains k)).X n) :
    S.ev n i (S.oneAt n x) = (MonObj.one (X := (A i).X)).f n x := S.ev_liftAt _ _ _ i x

private def one : 𝟙_ (Cochains k) ⟶ S.complex where
  f := S.oneAt
  comm' p q _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply S.extEv
    intro i
    change S.ev q i (S.diff p q (S.oneAt p x)) = S.ev q i (S.oneAt q ((𝟙_ (Cochains k)).d p q x))
    rw [S.ev_diff, S.ev_oneAt, S.ev_oneAt]
    exact congrArg (fun f : (𝟙_ (Cochains k)).X p ⟶ (A i).X.X q => f x)
      ((MonObj.one (X := (A i).X)).comm p q)

private def productIn (i : I) : S.complex ⊗ S.complex ⟶ (A i).X :=
  (S.eval i ⊗ₘ S.eval i) ≫ MonObj.mul

private def prodSummand (p q n : ℤ) (h : p + q = n) (i : I) :
    S.complex.X p ⊗ S.complex.X q ⟶ (A i).X.X n :=
  ιTensorObj S.complex S.complex p q n h ≫ (S.productIn i).f n

private theorem prodSummand_mem (p q n : ℤ) (h : p + q = n)
    (z : S.complex.X p ⊗[k] S.complex.X q) : (fun i => S.prodSummand p q n h i z) ∈ S.M n := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb =>
    rw [show (fun i => S.prodSummand p q n h i (a + b)) =
      (fun i => S.prodSummand p q n h i a) + (fun i => S.prodSummand p q n h i b) from
      funext (fun i => (S.prodSummand p q n h i).hom.map_add a b)]
    exact (S.M n).add_mem ha hb
  | tmul a b =>
    convert S.mul_mem h (S.iso p a) (S.iso q b) using 1
    funext i
    change (MonObj.mul (X := (A i).X)).f n
      ((HomologicalComplex.tensorHom (S.eval i) (S.eval i)).f n
        (ιTensorObj S.complex S.complex p q n h (a ⊗ₜ[k] b))) = _
    rw [ι_tensorHom_apply]
    rfl

private def mulAt (n : ℤ) : (S.complex ⊗ S.complex).X n ⟶ S.complex.X n :=
  mapBifunctorDesc fun p q h => S.liftAt n (S.prodSummand p q n h) (S.prodSummand_mem p q n h)

private theorem mulAt_eval (n : ℤ) (i : I) : S.mulAt n ≫ (S.eval i).f n = (S.productIn i).f n := by
  apply mapBifunctor.hom_ext
  intro p q h
  rw [mulAt, ι_mapBifunctorDesc_assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact S.ev_liftAt _ _ _ i x

private theorem comp_evalAt_ext {V : ModuleCat.{u} k} (n : ℤ) {f g : V ⟶ S.complex.X n}
    (h : ∀ i, f ≫ (S.eval i).f n = g ≫ (S.eval i).f n) : f = g := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact S.extEv (fun i => congrArg (fun l : V ⟶ (A i).X.X n => l x) (h i))

private def mul : S.complex ⊗ S.complex ⟶ S.complex where
  f := S.mulAt
  comm' p q _ := by
    apply S.comp_evalAt_ext q
    intro i
    rw [Category.assoc, ← (S.eval i).comm p q, ← Category.assoc, S.mulAt_eval,
      Category.assoc ((S.complex ⊗ S.complex).d p q), S.mulAt_eval]
    exact (S.productIn i).comm p q

private theorem mul_eval (i : I) : S.mul ≫ S.eval i = S.productIn i := by
  apply HomologicalComplex.Hom.ext
  exact funext (fun n => S.mulAt_eval n i)

private theorem one_eval (i : I) : S.one ≫ S.eval i = MonObj.one := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact S.ev_oneAt i n

private def algebra : DGAlgebra k where
  X := S.complex
  mon.one := S.one
  mon.mul := S.mul
  mon.one_mul := S.hom_ext fun i => by
    rw [Category.assoc, S.mul_eval, productIn, whiskerRight_comp_tensorHom_assoc, S.one_eval,
      tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality]
  mon.mul_one := S.hom_ext fun i => by
    rw [Category.assoc, S.mul_eval, productIn, whiskerLeft_comp_tensorHom_assoc, S.one_eval,
      tensorHom_def, Category.assoc, MonObj.mul_one, rightUnitor_naturality]
  mon.mul_assoc := S.hom_ext fun i => by
    simp only [Category.assoc, S.mul_eval, productIn, whiskerRight_comp_tensorHom_assoc,
      whiskerLeft_comp_tensorHom_assoc]
    rw [← tensorHom_comp_whiskerRight_assoc, ← tensorHom_comp_whiskerLeft_assoc,
      MonObj.mul_assoc, associator_naturality_assoc]

private def projection (i : I) : S.algebra ⟶ A i where
  hom := S.eval i
  isMonHom_hom.one_hom := S.one_eval i
  isMonHom_hom.mul_hom := S.mul_eval i

private def liftHom {B : DGAlgebra k} (f : ∀ i, B ⟶ A i)
    (mem : ∀ n (x : B.X.X n), (fun i => (f i).hom.f n x) ∈ S.M n) : B ⟶ S.algebra := by
  let g : B.X ⟶ S.complex := {
    f := fun n => S.liftAt n (fun i => (f i).hom.f n) (mem n)
    comm' := fun p q _ => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      apply S.extEv
      intro i
      change S.ev q i (S.diff p q (S.liftAt p (fun j => (f j).hom.f p) (mem p) x)) =
        S.ev q i (S.liftAt q (fun j => (f j).hom.f q) (mem q) (B.X.d p q x))
      rw [S.ev_diff, S.ev_liftAt, S.ev_liftAt]
      exact congrArg (fun e : B.X.X p ⟶ (A i).X.X q => e x) ((f i).hom.comm p q) }
  have hg (i) : g ≫ S.eval i = (f i).hom := by
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact S.ev_liftAt _ _ _ i
  exact { hom := g
          isMonHom_hom.one_hom := S.hom_ext fun i => by
            change (MonObj.one ≫ g) ≫ S.eval i = S.one ≫ S.eval i
            rw [Category.assoc, hg, IsMonHom.one_hom, S.one_eval]
          isMonHom_hom.mul_hom := S.hom_ext fun i => by
            change (MonObj.mul ≫ g) ≫ S.eval i = ((g ⊗ₘ g) ≫ S.mul) ≫ S.eval i
            rw [Category.assoc, hg, IsMonHom.mul_hom, Category.assoc, S.mul_eval, productIn,
              tensorHom_comp_tensorHom_assoc, hg] }

private theorem liftHom_proj {B : DGAlgebra k} (f : ∀ i, B ⟶ A i)
    (mem : ∀ n (x : B.X.X n), (fun i => (f i).hom.f n x) ∈ S.M n) (i : I) :
    S.liftHom f mem ≫ S.projection i = f i := by
  apply Mon.Hom.ext'
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact S.ev_liftAt _ _ _ i

private theorem alg_ext {B : DGAlgebra k} {f g : B ⟶ S.algebra}
    (h : ∀ i, f ≫ S.projection i = g ≫ S.projection i) : f = g :=
  Mon.Hom.ext' (S.hom_ext (fun i => congrArg Mon.Hom.hom (h i)))

end Sections

end

/-! ## Homogeneous terms and their joint interpretation -/

section

open CategoryTheory MonoidalCategory Limits HomologicalComplex
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.Algebra.Homology
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open scoped TensorProduct MonObj
universe u v

private inductive Term (k : Type u) [CommRing k] (G B : ℤ → Type u) : ℤ → Type u
  | var {n} (x : G n) : Term k G B n
  | zero (n) : Term k G B n
  | add {n} (x y : Term k G B n) : Term k G B n
  | smul {n} (t : k) (x : Term k G B n) : Term k G B n
  | one {n} (x : (𝟙_ (Cochains k)).X n) : Term k G B n
  | mul {p q n} (h : p + q = n) (x : Term k G B p) (y : Term k G B q) : Term k G B n
  | d {p} (q) (x : Term k G B p) : Term k G B q
  | fill {n} (b : B n) (x : Term k G B (n + 1)) : Term k G B n

private structure Interpretation {k : Type u} [CommRing k] (G B : ℤ → Type u) where
  alg : DGAlgebra k
  var {n} : G n → alg.X.X n
  fill {n} : B n → alg.X.X (n + 1) → alg.X.X n

namespace Interpretation
variable {k : Type u} [CommRing k] {G B : ℤ → Type u}
private def run (m : Interpretation (k := k) G B) : ∀ {n}, Term k G B n → m.alg.X.X n
  | _, .var x => m.var x
  | _, .zero _ => 0
  | _, .add x y => m.run x + m.run y
  | _, .smul t x => t • m.run x
  | _, .one x => (MonObj.one (X := m.alg.X)).f _ x
  | _, .mul h x y => multiplyHomogeneous m.alg (m.run x) (m.run y) h
  | _, .d q x => m.alg.X.d _ q (m.run x)
  | _, .fill b x => m.fill b (m.run x)

variable {I : Type v} (M : I → Interpretation (k := k) G B)
private def values {n} (x : Term k G B n) := fun i => (M i).run x

private def ranges (n : ℤ) : Submodule k ((i : I) → (M i).alg.X.X n) where
  carrier := Set.range (values M (n := n))
  zero_mem' := ⟨.zero n, rfl⟩
  add_mem' := fun ⟨x, hx⟩ ⟨y, hy⟩ => ⟨.add x y, hx ▸ hy ▸ rfl⟩
  smul_mem' := fun s _ ⟨x, hx⟩ => ⟨.smul s x, hx ▸ rfl⟩

private def sections : Sections (fun i => (M i).alg) where
  M := ranges M
  small n := inferInstanceAs (Small.{u} (Set.range (values M (n := n))))
  d_mem p q x := by obtain ⟨x, t, rfl⟩ := x; exact ⟨.d q t, rfl⟩
  one_mem n x := ⟨.one x, rfl⟩
  mul_mem h x y := by obtain ⟨x, t, rfl⟩ := x; obtain ⟨y, u, rfl⟩ := y; exact ⟨.mul h t u, rfl⟩

private def term {n : ℤ} (t : Term k G B n) : (sections M).algebra.X.X n :=
  ((sections M).iso n).symm ⟨values M t, t, rfl⟩

private theorem proj_term (i : I) {n : ℤ} (t : Term k G B n) :
    ((sections M).projection i).hom.f n (term M t) = (M i).run t := by
  change (((sections M).iso n) (((sections M).iso n).symm _)).val i = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

private theorem term_surj (n : ℤ) : Function.Surjective (term M (n := n)) := by
  intro x
  obtain ⟨t, ht⟩ := ((sections M).iso n x).property
  exact ⟨t, (sections M).extEv (fun i => (proj_term M i t).trans (congrFun ht i))⟩

private def generic : Interpretation (k := k) G B where
  alg := (sections M).algebra
  var x := term M (.var x)
  fill {n} b x := term M (.fill b ((term_surj M (n + 1) x).choose))

private theorem proj_var (i : I) {n : ℤ} (x : G n) :
    ((sections M).projection i).hom.f n ((generic M).var x) = (M i).var x := proj_term M i (.var x)

private theorem proj_fill (i : I) (n : ℤ) (b : B n) (x : (generic M).alg.X.X (n + 1)) :
    ((sections M).projection i).hom.f n ((generic M).fill b x) =
      (M i).fill b (((sections M).projection i).hom.f (n + 1) x) := by
  let t := (term_surj M (n + 1) x).choose
  exact (proj_term M i (.fill b t)).trans (congrArg ((M i).fill b)
    ((proj_term M i t).symm.trans (congrArg (((sections M).projection i).hom.f (n + 1))
      (term_surj M (n + 1) x).choose_spec)))

private theorem map_mul {X Y : DGAlgebra k} (f : X ⟶ Y) {p q n : ℤ} (h : p + q = n)
    (a : X.X.X p) (b : X.X.X q) : f.hom.f n (multiplyHomogeneous X a b h) =
      multiplyHomogeneous Y (f.hom.f p a) (f.hom.f q b) h := by
  have hm := congrArg (fun e : X.X ⊗ X.X ⟶ Y.X => e.f n (ιTensorObj X.X X.X p q n h (a ⊗ₜ[k] b)))
    (IsMonHom.mul_hom f.hom)
  change _ = (MonObj.mul (X := Y.X)).f n ((HomologicalComplex.tensorHom f.hom f.hom).f n _) at hm
  rw [ι_tensorHom_apply] at hm
  exact hm

private theorem map_run {P Q : Interpretation (k := k) G B} (f : P.alg ⟶ Q.alg)
    (hv : ∀ n (x : G n), f.hom.f n (P.var x) = Q.var x)
    (hf : ∀ n (b : B n) (x : P.alg.X.X (n + 1)), f.hom.f n (P.fill b x) = Q.fill b (f.hom.f _ x))
    {n : ℤ} (t : Term k G B n) : f.hom.f n (P.run t) = Q.run t := by
  induction t with
  | var x => exact hv _ x
  | zero n => exact (f.hom.f n).hom.map_zero
  | add x y hx hy => exact ((f.hom.f _).hom.map_add _ _).trans (congrArg₂ (· + ·) hx hy)
  | smul s x hx => exact ((f.hom.f _).hom.map_smul s _).trans (congrArg (s • ·) hx)
  | @one n x =>
    exact congrArg (fun e : 𝟙_ (Cochains k) ⟶ Q.alg.X => e.f n x) (IsMonHom.one_hom f.hom)
  | mul h x y hx hy =>
    exact (map_mul f h _ _).trans (congrArg₂ (fun a b => multiplyHomogeneous Q.alg a b h) hx hy)
  | @d p q x hx =>
    exact (congrArg (fun e : P.alg.X.X p ⟶ Q.alg.X.X q => e (P.run x))
      (f.hom.comm p q).symm).trans (congrArg (Q.alg.X.d p q) hx)
  | fill b x hx => exact (hf _ b _).trans (congrArg (Q.fill b) hx)

private theorem run_generic {n : ℤ} (t : Term k G B n) : (generic M).run t = term M t :=
  (sections M).extEv (fun i => (map_run (P := generic M) (Q := M i) ((sections M).projection i)
    (fun _ => proj_var M i) (proj_fill M i) t).trans (proj_term M i t).symm)

end Interpretation

end

/-! ## Colimits via evaluation in cocones -/

section

open CategoryTheory Limits
open MathlibExt.Algebra.Homology
universe u

namespace AlgebraColimits
variable {k : Type u} [CommRing k] {J : Type} [SmallCategory J] (F : J ⥤ DGAlgebra k)
private abbrev labels (n : ℤ) := (j : J) × (F.obj j).X.X n
private abbrev emptySort (_ : ℤ) := PEmpty.{u + 1}
private def interpret (c : Cocone F) : Interpretation (k := k) (labels F) emptySort where
  alg := c.pt
  var {n} x := (c.ι.app x.1).hom.f n x.2
  fill b := nomatch b

private abbrev sections := Interpretation.sections (interpret F)

private def ι (j : J) : F.obj j ⟶ (sections F).algebra :=
  (sections F).liftHom (fun c => c.ι.app j) fun _ x => ⟨.var ⟨j, x⟩, rfl⟩

private theorem ι_proj (j : J) (c : Cocone F) : ι F j ≫ (sections F).projection c = c.ι.app j :=
  (sections F).liftHom_proj _ _ c

private def cocone : Cocone F where
  pt := (sections F).algebra
  ι.app := ι F
  ι.naturality a b f := by
    apply (sections F).alg_ext
    intro c
    change (F.map f ≫ ι F b) ≫ (sections F).projection c =
      (ι F a ≫ 𝟙 (sections F).algebra) ≫ (sections F).projection c
    rw [Category.comp_id, Category.assoc, ι_proj, ι_proj]
    exact c.w f

private def isColimit : IsColimit (cocone F) where
  desc := (sections F).projection
  fac := fun c j => ι_proj F j c
  uniq c m hm := by
    apply Mon.Hom.ext'
    apply HomologicalComplex.Hom.ext
    funext n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨t, rfl⟩ := Interpretation.term_surj (interpret F) n z
    rw [← Interpretation.run_generic]
    apply (Interpretation.map_run (P := Interpretation.generic (interpret F))
      (Q := interpret F c) m ?_ ?_ t).trans
    · rw [Interpretation.run_generic]
      exact (Interpretation.proj_term (interpret F) c t).symm
    · rintro n ⟨j, x⟩
      have he : (Interpretation.generic (interpret F)).var ⟨j, x⟩ = (ι F j).hom.f n x := by
        apply (sections F).extEv
        intro s
        exact (Interpretation.proj_var (interpret F) s ⟨j, x⟩).trans
          (congrArg (fun f : F.obj j ⟶ s.pt => f.hom.f n x) (ι_proj F j s)).symm
      rw [he]
      exact congrArg (fun f : F.obj j ⟶ c.pt => f.hom.f n x) (hm j)
    · intro n b
      exact b.elim

private theorem finiteColimits (k : Type u) [CommRing k] : HasFiniteColimits (DGAlgebra k) where
  out _ _ _ := ⟨fun F => HasColimit.mk ⟨cocone F, isColimit F⟩⟩

end AlgebraColimits

end

/-! ## Lifting a prescribed differential -/

section

open CategoryTheory MonoidalCategory Limits HomologicalComplex
open MathlibExt.Algebra.Homology MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.CosimplicialDGMappingModels
universe u
variable {k : Type u} [CommRing k]

private theorem chain_comm {X Y : Cochains k} (f : X ⟶ Y) (p q : ℤ) (x : X.X p) :
    f.f q (X.d p q x) = Y.d p q (f.f p x) :=
  congrArg (fun e : X.X p ⟶ Y.X q => e x) (f.comm p q).symm

private theorem chain_square (X : Cochains k) (p q n : ℤ) (x : X.X p) : X.d q n (X.d p q x) = 0 :=
  congrArg (fun e : X.X p ⟶ X.X n => e x) (X.d_comp_d p q n)

private def DiskLift {X Y : DGAlgebra k} (f : X ⟶ Y) : Prop :=
  ∀ (n j : ℤ), n + 1 = j → ∀ (x : X.X.X j) (y : Y.X.X n), X.X.d j (j + 1) x = 0 →
    f.hom.f j x = Y.X.d n j y → ∃ z : X.X.X n, f.hom.f n z = y ∧ X.X.d n j z = x

private theorem disk_of_triv {X Y : DGAlgebra k} (f : X ⟶ Y)
    (hf : IsDGAlgebraTrivialFibration k f) : DiskLift f := by
  obtain ⟨hq, hs⟩ := hf
  intro n j h x y hx hxy
  obtain ⟨z, hz⟩ := ((moduleCat_quasiIsoAt_iff f.hom n j (j + 1)
    (by subst j; simp) (by simp)).mp (hq.quasiIsoAt j)).1 x hx y hxy.symm
  have hc : Y.X.d n j (y - f.hom.f n z) = 0 := by
    rw [map_sub, ← chain_comm, hz, ← hxy, sub_self]
  obtain ⟨v, w, hv, hw⟩ := ((moduleCat_quasiIsoAt_iff f.hom (n - 1) n j
    (by simp) (by simp [← h])).mp (hq.quasiIsoAt n)).2 _ hc
  obtain ⟨t, ht⟩ := hs (n - 1) w
  refine ⟨z + (v + X.X.d (n - 1) n t), ?_, ?_⟩
  · rw [map_add, map_add, chain_comm, ht, hw]; abel
  · rw [map_add, map_add, hz, hv, chain_square, add_zero, add_zero]

private theorem triv_of_disk {X Y : DGAlgebra k} (f : X ⟶ Y) (hf : DiskLift f) :
    IsDGAlgebraTrivialFibration k f := by
  have cycleLift (j : ℤ) (y : Y.X.X j) (hy : Y.X.d j (j + 1) y = 0) :=
    hf j (j + 1) rfl 0 y (map_zero _) ((map_zero _).trans hy.symm)
  constructor
  · constructor
    intro j
    apply (moduleCat_quasiIsoAt_iff f.hom (j-1) j (j + 1) (by simp) (by simp)).mpr
    constructor
    · intro x hx y hy
      obtain ⟨z, _, hz⟩ := hf (j-1) j (by omega) x y hx hy.symm
      exact ⟨z, hz⟩
    · intro y hy
      obtain ⟨z, hz, hdz⟩ := cycleLift j y hy
      exact ⟨z, 0, hdz, by rw [hz, map_zero, add_zero]⟩
  · intro n y
    obtain ⟨x, hx, hdx⟩ := cycleLift (n + 1) (Y.X.d n (n + 1) y) (chain_square _ _ _ _ _)
    obtain ⟨z, hz, _⟩ := hf n (n + 1) rfl x y hdx hx
    exact ⟨z, hz⟩

private abbrev evalAt (k : Type u) [CommRing k] (n : ℤ) : DGAlgebra k ⥤ Type u :=
  Mon.forget (Cochains k) ⋙ HomologicalComplex.eval (ModuleCat k) (.up ℤ) n ⋙ forget (ModuleCat k)

private theorem disk_pullback {W X Y Z : DGAlgebra k} {u : W ⟶ X} {v : W ⟶ Y}
    {p : X ⟶ Z} {b : Y ⟶ Z} (h : IsPullback u v p b) (hp : DiskLift p) : DiskLift v := by
  intro n j hn x y hx he
  have hs (a : ℤ) := h.map (evalAt k a)
  have hx' : X.X.d j (j + 1) (u.hom.f j x) = 0 := by
    rw [← chain_comm, hx, map_zero]
  have hw := congrArg (fun a : W ⟶ Z => a.hom.f j x) h.w
  change p.hom.f j (u.hom.f j x) = b.hom.f j (v.hom.f j x) at hw
  obtain ⟨s, hs₁, hs₂⟩ := hp n j hn _ (b.hom.f n y) hx' (hw.trans (he ▸ chain_comm b.hom n j y))
  obtain ⟨z, hzu, hzv⟩ := Types.exists_of_isPullback (hs n) s y hs₁
  refine ⟨z, hzv, Types.ext_of_isPullback (hs j) ?_ ?_⟩
  · exact (chain_comm u.hom n j z).trans ((congrArg (X.X.d n j) hzu).trans hs₂)
  · exact (chain_comm v.hom n j z).trans ((congrArg (Y.X.d n j) hzv).trans he.symm)

private theorem prescribedLift {X Y : DGAlgebra k} (v : X ⟶ Y) (hv : DiskLift v) (n : ℤ)
    (y : Y.X.X n) (x : X.X.X (n + 1)) : ∃ z : X.X.X n, v.hom.f n z = y ∧
    (X.X.d (n + 1) (n + 1 + 1) x = 0 → v.hom.f (n + 1) x = Y.X.d n (n + 1) y →
      X.X.d n (n + 1) z = x) := by
  by_cases h : X.X.d (n + 1) (n + 1 + 1) x = 0 ∧ v.hom.f (n + 1) x = Y.X.d n (n + 1) y
  · obtain ⟨z, hz, hd⟩ := hv n (n + 1) rfl x y h.1 h.2
    exact ⟨z, hz, fun _ _ => hd⟩
  · obtain ⟨z, hz⟩ := (triv_of_disk v hv).2 n y
    exact ⟨z, hz, fun h₁ h₂ => (h ⟨h₁, h₂⟩).elim⟩

end

/-! ## Factoring an algebra map by freely adjoining lifts -/

section

open CategoryTheory Limits MorphismProperty
open MathlibExt.Algebra.Homology MathlibExt.CategoryTheory.CosimplicialDGMappingModels
universe u

namespace AlgebraFactor
variable {k : Type u} [CommRing k] {A B : DGAlgebra k} (f : A ⟶ B)

private structure Test where
  alg : DGAlgebra k
  i : A ⟶ alg
  p : alg ⟶ B
  fac : i ≫ p = f
  fill {n : ℤ} : B.X.X n → alg.X.X (n + 1) → alg.X.X n
  fill_image (n) (b : B.X.X n) (x : alg.X.X (n + 1)) : p.hom.f n (fill b x) = b
  diff (n) (b : B.X.X n) (x : alg.X.X (n + 1)) : alg.X.d (n + 1) (n + 1 + 1) x = 0 →
    p.hom.f (n + 1) x = B.X.d n (n + 1) b → alg.X.d n (n + 1) (fill b x) = x

private def interpret (s : Test f) :
    Interpretation (k := k) (fun n => ↥(A.X.X n)) (fun n => ↥(B.X.X n)) where
  alg := s.alg
  var x := s.i.hom.f _ x
  fill := s.fill

private def target : Test f where
  alg := B
  i := f
  p := 𝟙 B
  fac := Category.comp_id _
  fill b _ := b
  fill_image _ _ _ := rfl
  diff _ _ _ _ he := he.symm

private abbrev G := Interpretation.generic (interpret f)
private abbrev S := Interpretation.sections (interpret f)
private abbrev mid := (G f).alg
private abbrev pr (s : Test f) := (S f).projection s
private def left : A ⟶ mid f := (S f).liftHom (fun s => s.i) fun _ x => ⟨.var x, rfl⟩
private abbrev right := pr f (target f)
private theorem left_pr (s : Test f) : left f ≫ pr f s = s.i := (S f).liftHom_proj _ _ s

private theorem var_left {n : ℤ} (x : A.X.X n) : (G f).var x = (left f).hom.f n x :=
  (S f).extEv fun s => (Interpretation.proj_var (interpret f) s x).trans
    (congrArg (fun e : A ⟶ s.alg => e.hom.f n x) (left_pr f s)).symm

private theorem pr_right (s : Test f) : pr f s ≫ s.p = right f := by
  apply Mon.Hom.ext'
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨t, rfl⟩ := Interpretation.term_surj (interpret f) n x
  rw [← Interpretation.run_generic]
  apply (Interpretation.map_run (P := G f) (Q := interpret f (target f))
    (pr f s ≫ s.p) ?_ ?_ t).trans
  · rw [Interpretation.run_generic]
    exact (Interpretation.proj_term (interpret f) (target f) t).symm
  · intro j a
    exact (congrArg (s.p.hom.f j) (Interpretation.proj_var (interpret f) s a)).trans
      (congrArg (fun g : A ⟶ B => g.hom.f j a) s.fac)
  · intro n b x
    exact (congrArg (s.p.hom.f n) (Interpretation.proj_fill (interpret f) s n b x)).trans
      (s.fill_image n b _)

private theorem right_diff (n : ℤ) (b : B.X.X n) (x : (mid f).X.X (n + 1))
    (hx : (mid f).X.d (n + 1) (n + 1 + 1) x = 0)
    (he : (right f).hom.f (n + 1) x = B.X.d n (n + 1) b) :
    (mid f).X.d n (n + 1) ((G f).fill b x) = x := by
  apply (S f).extEv
  intro s
  refine (chain_comm (pr f s).hom n (n + 1) _).trans ?_
  refine (congrArg (s.alg.X.d n (n + 1)) (Interpretation.proj_fill (interpret f) s n b x)).trans ?_
  apply s.diff
  · exact (chain_comm (pr f s).hom _ _ x).symm.trans ((congrArg _ hx).trans (map_zero _))
  · exact (congrArg (fun g : mid f ⟶ B => g.hom.f (n + 1) x) (pr_right f s)).trans he

private theorem right_triv : IsDGAlgebraTrivialFibration k (right f) := by
  apply triv_of_disk
  rintro n _ rfl x y hx he
  exact ⟨(G f).fill y x, Interpretation.proj_fill (interpret f) (target f) n y x,
    right_diff f n y x hx he⟩

private def liftTest {C : DGAlgebra k} (a : A ⟶ C) (v : C ⟶ mid f) (hv : DiskLift v)
    (ha : a ≫ v = left f) : Test f where
  alg := C
  i := a
  p := v ≫ right f
  fac := (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ right f) ha).trans (left_pr f (target f)))
  fill {n} b x := (prescribedLift v hv n ((G f).fill b (v.hom.f _ x)) x).choose
  fill_image n b x := (congrArg ((right f).hom.f n) (prescribedLift v hv n _ x).choose_spec.1).trans
    (Interpretation.proj_fill (interpret f) (target f) n b _)
  diff n b x hx he := (prescribedLift v hv n _ x).choose_spec.2 hx ((right_diff f n b _
    ((chain_comm v.hom _ _ x).symm.trans ((congrArg _ hx).trans (map_zero _))) he).symm)

private theorem splitLift {C : DGAlgebra k} (a : A ⟶ C) (v : C ⟶ mid f) (hv : DiskLift v)
    (ha : a ≫ v = left f) : pr f (liftTest f a v hv ha) ≫ v = 𝟙 (mid f) := by
  let s := liftTest f a v hv ha
  apply Mon.Hom.ext'
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  obtain ⟨t, rfl⟩ := Interpretation.term_surj (interpret f) n x
  rw [← Interpretation.run_generic]
  apply Interpretation.map_run (P := G f) (Q := G f) (pr f s ≫ v) ?_ ?_ t
  · intro n z
    exact (congrArg (v.hom.f n) (Interpretation.proj_var (interpret f) s z)).trans
      ((congrArg (fun e : A ⟶ mid f => e.hom.f n z) ha).trans (var_left f z).symm)
  · intro n b x
    exact (congrArg (v.hom.f n) (Interpretation.proj_fill (interpret f) s n b x)).trans
      (prescribedLift v hv n _ _).choose_spec.1

private theorem left_cof : algebraCofibrations k (left f) := by
  let hlim : HasFiniteLimits (DGAlgebra k) := ⟨fun J _ _ =>
    inferInstanceAs (HasLimitsOfShape J (Mon _))⟩
  intro C D p hp a b he
  let j := pullback.lift a (left f) he
  let v := pullback.snd p b
  have hv : DiskLift v := disk_pullback (IsPullback.of_hasPullback p b) (disk_of_triv p hp)
  have hj : j ≫ v = left f := pullback.lift_snd _ _ _
  let s := liftTest f j v hv hj
  let lift : mid f ⟶ pullback p b := pr f s
  have hl : left f ≫ lift = j := left_pr f s
  have hr : lift ≫ pullback.snd p b = 𝟙 _ := splitLift f j v hv hj
  refine ⟨lift ≫ pullback.fst p b, ?_, ?_⟩
  · rw [← Category.assoc, hl]
    exact pullback.lift_fst _ _ _
  · rw [Category.assoc, pullback.condition, ← Category.assoc, hr, Category.id_comp]

private theorem factorizes (k : Type u) [CommRing k] : HasFactorization (algebraCofibrations k)
    (fun _ _ p => IsDGAlgebraTrivialFibration k p) where
  nonempty_mapFactorizationData f := ⟨⟨mid f, left f, right f, left_pr f (target f),
    left_cof f, right_triv f⟩⟩

end AlgebraFactor

end

/-! ## Passing to the Reedy resolution -/

section

open CategoryTheory Limits MorphismProperty
open MathlibExt.Algebra.Homology MathlibExt.CategoryTheory.CosimplicialDGMappingModels


universe v u

private abbrev r := SimplexCategory.reedy

private theorem component_right {C : Type u} [Category.{v} C] [HasFiniteLimits C]
    {P Q : MorphismProperty C} [IsWeakFactorizationSystem P Q]
    {X Y : SimplexCategory ⥤ C} (f : X ⟶ Y) (hf : r.matchingClass Q f) (j : SimplexCategory) :
    Q (f.app j) := by
  let hcomp : Q.IsMultiplicative := rlp_eq_of_wfs P Q ▸ inferInstance
  let hbase : Q.IsStableUnderBaseChange := rlp_eq_of_wfs P Q ▸ inferInstance
  have hlim := r.matchingLimMap_mem f j P Q (fun i _ => hf i)
  have hpull := Q.pullback_snd (limMap (r.matchingTransformation f j)) (r.matchingMap Y j) hlim
  simpa only [ReedyStructure.matchingCorner_snd] using Q.comp_mem _ _ (hf j) hpull

private def directFaces (j : SimplexCategory) : LatchingIndex j ⥤ r.Latching j where
  obj a := r.latchingMk a.obj.hom (SimplexCategory.mono_iff_injective.mpr a.property.2) a.property.1
  map {a b} f := ObjectProperty.homMk (Over.homMk ⟨f.hom.left, by
    have hmono : Mono a.obj.hom := SimplexCategory.mono_iff_injective.mpr a.property.2
    exact @mono_of_mono_fac _ _ _ _ _ _ _ _ hmono (Over.w f.hom)⟩ (by
      ext1
      exact Over.w f.hom))
  map_id _ := rfl
  map_comp _ _ := rfl

private def underlyingFaces (j : SimplexCategory) : r.Latching j ⥤ LatchingIndex j where
  obj a := ⟨Over.mk (r.latchingArrow a), a.property,
    SimplexCategory.mono_iff_injective.mp a.obj.hom.property⟩
  map f := ObjectProperty.homMk (Over.homMk (r.latchingComparison f) (r.latchingComparison_arrow f))
  map_id _ := rfl
  map_comp _ _ := rfl

private def faceEquivalence (j : SimplexCategory) : LatchingIndex j ≌ r.Latching j where
  functor := directFaces j
  inverse := underlyingFaces j
  unitIso := Iso.refl _
  counitIso := Iso.refl _

private def facesColimit {C : Type u} [Category.{v} C] [HasFiniteColimits C]
    (X : SimplexCategory ⥤ C) (j : SimplexCategory) : ColimitCocone (latchingDiagram X j) where
  cocone := (colimit.cocone (r.latchingDiagram X j)).whisker (directFaces j)
  isColimit := (colimit.isColimit (r.latchingDiagram X j)).whiskerEquivalence (faceEquivalence j)

private theorem facesColimit_desc {C : Type u} [Category.{v} C] [HasFiniteColimits C]
    (X : SimplexCategory ⥤ C) (j : SimplexCategory) :
    (facesColimit X j).isColimit.desc (latchingCocone X j) = r.latchingMap X j := by
  apply (facesColimit X j).isColimit.hom_ext
  intro b
  rw [(facesColimit X j).isColimit.fac]
  exact (r.latchingMap_ι X j ((directFaces j).obj b)).symm

private theorem fromInitial_latching {C : Type u} [Category.{v} C] [HasFiniteColimits C]
    (P : MorphismProperty C) [P.IsMultiplicative] [P.RespectsIso]
    {Z : SimplexCategory ⥤ C} (i : (Functor.const SimplexCategory).obj (⊥_ C) ⟶ Z)
    (hi : r.latchingClass P i) (j : SimplexCategory) : P (r.latchingMap Z j) := by
  let B := (Functor.const SimplexCategory).obj (⊥_ C)
  have hsrc : IsInitial (colimit (r.latchingDiagram B j)) :=
    initialIsInitial.ofIso (colimitConstInitial (J := r.Latching j) (C := C)).symm
  have hiso : IsIso (r.latchingMap B j) := isIso_of_isInitial hsrc initialIsInitial _
  let b := pushout.inr (r.latchingMap B j) (colimMap (r.latchingTransformation i j))
  have hb : IsIso b := by dsimp only [b]; infer_instance
  rw [← r.latchingCorner_inr i j]
  exact P.comp_mem _ _ (P.of_isIso b) (hi j)

private abbrev surjQuasi (k : Type u) [CommRing k] : MorphismProperty (DGAlgebra k) :=
  fun _ _ f => IsDGAlgebraTrivialFibration k f

private theorem cof_eq_llp (k : Type u) [CommRing k] :
    algebraCofibrations k = (surjQuasi k).llp := by
  ext X Y i
  constructor
  · intro h C D p hp
    constructor
    intro a b s
    obtain ⟨l, hl, hr⟩ := h C D p hp a b s.w
    exact CommSq.HasLift.mk' ⟨l, hl, hr⟩
  · intro h C D p hp a b eq
    let sq : CommSq a i p b := ⟨eq⟩
    have hlift : sq.HasLift := (h p hp).sq_hasLift sq
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

private theorem surjQuasi_retract (k : Type u) [CommRing k] :
    (surjQuasi k).IsStableUnderRetracts where
  of_retract {A B C D f g} h hg := by
    let U := Mon.forget (MathlibExt.CategoryTheory.DGModelContracts.Cochains k)
    constructor
    · exact of_retract (P := HomologicalComplex.quasiIso (ModuleCat.{u} k) (.up ℤ)) (h.map U) hg.1
    · intro n
      apply (ModuleCat.epi_iff_surjective _).mp
      exact of_retract (P := epimorphisms (ModuleCat.{u} k))
        ((h.map U).map (HomologicalComplex.eval _ _ n))
        ((ModuleCat.epi_iff_surjective _).mpr (hg.2 n))

private def frameOfFactorization (k : Type u) [CommRing k]
    [HasFiniteColimits (DGAlgebra k)]
    [HasFactorization (algebraCofibrations k) (surjQuasi k)] (A : DGAlgebra k) :
    AlgebraFrame k A := by
  letI hlim : HasFiniteLimits (DGAlgebra k) := ⟨fun J _ _ =>
    inferInstanceAs (HasLimitsOfShape J (Mon _))⟩
  letI hretract : (surjQuasi k).IsStableUnderRetracts := surjQuasi_retract k
  letI hcretract : (algebraCofibrations k).IsStableUnderRetracts := cof_eq_llp k ▸ inferInstance
  letI hcmul : (algebraCofibrations k).IsMultiplicative := cof_eq_llp k ▸ inferInstance
  letI hwfs : IsWeakFactorizationSystem (algebraCofibrations k) (surjQuasi k) :=
    .mk' _ _ (fun i p hi hp => (show (surjQuasi k).llp i from cof_eq_llp k ▸ hi) p hp)
  let q := (Functor.const SimplexCategory).map (initial.to A)
  let F := ReedyStructure.DegreeFactorization.classifiedFactor r q
    (factorizationData (algebraCofibrations k) (surjQuasi k))
  refine ⟨F.Z, F.p, fun j => ?_, facesColimit F.Z, fun j => ?_⟩
  · exact (component_right (P := algebraCofibrations k) F.p F.hp j).1
  · rw [facesColimit_desc]
    exact fromInitial_latching (algebraCofibrations k) F.i F.hi j

end

end DGAlgebraCosimplicialResolution

open MathlibExt.CategoryTheory.CosimplicialDGMappingModels DGAlgebraCosimplicialResolution

public section

universe u

/-- DG-algebra frames use the actual cochain-map and degreewise-surjective model tests. -/
noncomputable def dg_algebra_cosimplicial_resolution (k : Type u) [CommRing k]
    (A : MathlibExt.Algebra.Homology.DGCyclicBarModels.DGAlgebra k) : AlgebraFrame k A := by
  letI finiteColimits := AlgebraColimits.finiteColimits k
  letI factorization := AlgebraFactor.factorizes k
  exact frameOfFactorization k A
