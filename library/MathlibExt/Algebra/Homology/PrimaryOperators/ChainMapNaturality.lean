/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.Algebra.Homology.PrimaryOperators.HomologyDecomposition

/-!
# Original chain-map naturality of finite primary homology comparisons

Let $K,L$ be complexes of $R$-modules with the same arbitrary shape, equipped
with actual representations of a commutative ring $S$. An original chain map
$f:K\to L$ intertwining those representations induces native maps of the
actual primary kernels. Their degree charts read the original linear maps.
The finite primary complex isomorphisms and the genuine finite-biproduct
homology comparisons commute with these maps. No comparison square is assumed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.PrimaryOperators

universe uR uS uM uI

variable {R : Type uR} [Ring R] {S : Type uS} [CommRing S]
variable {I : Type uI} {c : ComplexShape I}
variable {K L : HomologicalComplex (ModuleCat.{uM} R) c}
variable (ρ : S →+* End K) (σ : S →+* End L) (f : K ⟶ L)
variable (hf : ∀ a, (ρ a).asHom ≫ f = f ≫ (σ a).asHom)

/-- **An original intertwining chain map induces actual primary kernel maps.**
For representations $\rho,\sigma$ and a chain map $f$ with
$f\circ\rho(a)=\sigma(a)\circ f$, the native kernel map sends
$K_a$ to $L_a$. Its composite with the target kernel inclusion is the
source kernel inclusion followed by the original $f$.

Let $R$ be a ring and $S$ a commutative ring. Let $K,L$ be complexes of $R$-modules with the
same arbitrary shape, equipped with $S$-representations $\rho,\sigma$, and let $f:K\to L$
intertwine them.

Source: derived here.
-/
def primaryKernelMap (a : S) : primaryKernel K ρ a ⟶ primaryKernel L σ a :=
  kernel.map (ρ a).asHom (σ a).asHom f f (hf a)

/-- **The original degree map intertwines the original degree operators.**
For an intertwining chain map $f:K\to L$, evaluation gives
$f_i\rho_i(a)x=\sigma_i(a)f_i x$ for each scalar, degree and original element.

Let $R$ be a ring and $S$ a commutative ring. Let $K,L$ be complexes of $R$-modules with the
same arbitrary shape, equipped with $S$-representations $\rho,\sigma$, and let $f:K\to L$
intertwine them.

Source: derived here.
-/
theorem degreeMap_intertwines (a : S) (i : I) (x : K.X i) :
    f.f i (degreeAction K ρ i a x) = degreeAction L σ i a (f.f i x) :=
  congrArg (fun g : K ⟶ L => g.f i x) (hf a)

/-- **Primary kernel degree charts read the original chain map.**
For an intertwining $f:K\to L$, the canonical kernel degree charts identify
the native primary kernel map with the original linear map $f_i$ restricted
to the two actual degree kernels.

Let $R$ be a ring and $S$ a commutative ring. Let $K,L$ be complexes of $R$-modules with the
same arbitrary shape, equipped with $S$-representations $\rho,\sigma$, and let $f:K\to L$
intertwine them.

Source: derived here.
-/
theorem primaryKernelMap_degree (a : S) (i : I) (x : (primaryKernel K ρ a).X i) :
    (kernelDegreeIso L σ a i).hom ((primaryKernelMap ρ σ f hf a).f i x) =
      LinearMap.CoprimeOperators.kernelTransport
        (degreeAction K ρ i) (degreeAction L σ i) (f.f i).hom
        (fun b y => degreeMap_intertwines ρ σ f hf b i y) a
        ((kernelDegreeIso K ρ a i).hom x) := by
  apply Subtype.ext
  rw [kernelDegreeIso_val]
  change (kernel.ι (σ a).asHom).f i ((primaryKernelMap ρ σ f hf a).f i x) =
    f.f i ((kernelDegreeIso K ρ a i).hom x : K.X i)
  rw [kernelDegreeIso_val]
  have hh : primaryKernelMap ρ σ f hf a ≫ kernel.ι (σ a).asHom =
      kernel.ι (ρ a).asHom ≫ f := by
    simp [primaryKernelMap, kernel.map]
  exact congrArg (fun g : primaryKernel K ρ a ⟶ L => g.f i x)
    hh

/-- **Actual finite product map of the original primary kernel maps.**
For an intertwining chain map $f$ and finite labels $a_i$, the native product
map applies the original induced map $K_{a_i}\to L_{a_i}$ to each component.

Let $R$ be a ring and $S$ a commutative ring. Let $K,L$ be complexes of $R$-modules with the
same arbitrary shape, equipped with $S$-representations $\rho,\sigma$, and let $f:K\to L$
intertwine them.

Source: derived here.
-/
def primaryProductMap {n : ℕ} (a : Fin n → S) :
    primaryProduct K ρ a ⟶ primaryProduct L σ a :=
  Pi.map (fun i => primaryKernelMap ρ σ f hf (a i))

/-- **The actual primary product map reads componentwise original transport.**
For an intertwining $f$ and finite labels, the product degree charts identify
the native product map with componentwise transport by the original $f_i$.

Let $R$ be a ring and $S$ a commutative ring. Let $K,L$ be complexes of $R$-modules with the
same arbitrary shape, equipped with $S$-representations $\rho,\sigma$, and let $f:K\to L$
intertwine them.

Source: derived here.
-/
theorem primaryProductMap_degree {n : ℕ} (a : Fin n → S) (j : I)
    (x : (primaryProduct K ρ a).X j) :
    (productDegreeIso L σ a j).hom ((primaryProductMap ρ σ f hf a).f j x) =
      LinearMap.CoprimeOperators.finiteKernelProductTransport
        (degreeAction K ρ j) (degreeAction L σ j) (f.f j).hom
        (fun b y => degreeMap_intertwines ρ σ f hf b j y) a
        ((productDegreeIso K ρ a j).hom x) := by
  funext i
  calc
    (productDegreeIso L σ a j).hom ((primaryProductMap ρ σ f hf a).f j x) i =
        (kernelDegreeIso L σ (a i) j).hom
          ((Pi.π (fun q => primaryKernel L σ (a q)) i).f j
            ((primaryProductMap ρ σ f hf a).f j x)) :=
      productDegreeIso_apply L σ a j _ i
    _ = (kernelDegreeIso L σ (a i) j).hom
        ((primaryKernelMap ρ σ f hf (a i)).f j
          ((Pi.π (fun q => primaryKernel K ρ (a q)) i).f j x)) :=
      congrArg (kernelDegreeIso L σ (a i) j).hom
        (congrArg (fun g : primaryProduct K ρ a ⟶ primaryKernel L σ (a i) => g.f j x)
          (Pi.map_π (fun q => primaryKernelMap ρ σ f hf (a q)) i))
    _ = LinearMap.CoprimeOperators.kernelTransport
        (degreeAction K ρ j) (degreeAction L σ j) (f.f j).hom
        (fun b y => degreeMap_intertwines ρ σ f hf b j y) (a i)
          ((kernelDegreeIso K ρ (a i) j).hom
            ((Pi.π (fun q => primaryKernel K ρ (a q)) i).f j x)) :=
      primaryKernelMap_degree ρ σ f hf (a i) j _
    _ = _ := congrArg
      (LinearMap.CoprimeOperators.kernelTransport
        (degreeAction K ρ j) (degreeAction L σ j) (f.f j).hom
        (fun b y => degreeMap_intertwines ρ σ f hf b j y) (a i))
      (productDegreeIso_apply K ρ a j x i).symm

/-- **Actual finite primary complex isomorphisms are natural in original chain maps.**
For an intertwining $f$ and pairwise-coprime labels, the native product-kernel
map followed by target primary projection equals source primary projection
followed by the actual native product of the induced primary kernel maps.

Let $R$ be a ring and $S$ a commutative ring. Let $K,L$ be complexes of $R$-modules with the
same arbitrary shape, equipped with $S$-representations $\rho,\sigma$, and let $f:K\to L$
intertwine them.

Source: derived here.
-/
theorem finiteDecompositionIso_naturality {n : ℕ} (a : Fin n → S)
    (h : Pairwise (fun i k => IsCoprime (a i) (a k))) :
    primaryKernelMap ρ σ f hf (∏ i, a i) ≫ (finiteDecompositionIso L σ a h).hom =
      (finiteDecompositionIso K ρ a h).hom ≫ primaryProductMap ρ σ f hf a := by
  ext j : 1
  apply (cancel_mono (productDegreeIso L σ a j).hom).mp
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (productDegreeIso L σ a j).hom
      ((degreeDecompositionIso L σ a h j).hom
        ((primaryKernelMap ρ σ f hf (∏ i, a i)).f j x)) =
    (productDegreeIso L σ a j).hom
      ((primaryProductMap ρ σ f hf a).f j ((degreeDecompositionIso K ρ a h j).hom x))
  rw [degreeDecompositionIso_hom_apply, primaryKernelMap_degree,
    primaryProductMap_degree, degreeDecompositionIso_hom_apply]
  exact LinearMap.CoprimeOperators.finiteKernelEquiv_naturality
    (degreeAction K ρ j) (degreeAction L σ j) (f.f j).hom
    (fun b y => degreeMap_intertwines ρ σ f hf b j y) a h
      ((kernelDegreeIso K ρ (∏ i, a i) j).hom x)

/-- **The actual finite primary biproduct comparison is natural in original chain maps.**
For an intertwining $f$ and pairwise-coprime labels, the product-kernel map
commutes with the original finite primary biproduct comparison and the
native finite biproduct of the induced primary kernel maps.

Let $R$ be a ring and $S$ a commutative ring. Let $K,L$ be complexes of $R$-modules with the
same arbitrary shape, equipped with $S$-representations $\rho,\sigma$, and let $f:K\to L$
intertwine them.

Source: derived here.
-/
theorem finiteBiproductIso_naturality {n : ℕ} (a : Fin n → S)
    (h : Pairwise (fun i k => IsCoprime (a i) (a k))) :
    primaryKernelMap ρ σ f hf (∏ i, a i) ≫ (finiteBiproductIso L σ a h).hom =
      (finiteBiproductIso K ρ a h).hom ≫
        biproduct.map (fun i => primaryKernelMap ρ σ f hf (a i)) := by
  have hb : biproduct.map (fun i => primaryKernelMap ρ σ f hf (a i)) ≫
      (biproduct.isoProduct (fun i => primaryKernel L σ (a i))).hom =
        (biproduct.isoProduct (fun i => primaryKernel K ρ (a i))).hom ≫
          primaryProductMap ρ σ f hf a := by
    ext i
    simp [biproduct.isoProduct_hom, primaryProductMap, Category.assoc]
  apply (cancel_mono (biproduct.isoProduct (fun i => primaryKernel L σ (a i))).hom).mp
  simpa only [finiteBiproductIso, Iso.trans_hom, Category.assoc, hb,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using
      finiteDecompositionIso_naturality ρ σ f hf a h

/-- **Genuine finite primary homology comparisons are natural in original chain maps.**
For an intertwining $f$ and pairwise-coprime labels, homology of the actual
product-kernel map commutes with the finite primary homology comparisons and
the biproduct of the actual induced primary homology maps.

Let $R$ be a ring and $S$ a commutative ring. Let $K,L$ be complexes of $R$-modules with the
same arbitrary shape, equipped with $S$-representations $\rho,\sigma$, and let $f:K\to L$
intertwine them.

Source: derived here.
-/
theorem finiteHomologyIso_naturality {n : ℕ} (a : Fin n → S)
    (h : Pairwise (fun i k => IsCoprime (a i) (a k))) (j : I) :
    HomologicalComplex.homologyMap (primaryKernelMap ρ σ f hf (∏ i, a i)) j ≫
        (finiteHomologyIso L σ a h j).hom =
      (finiteHomologyIso K ρ a h j).hom ≫
        biproduct.map (fun i => HomologicalComplex.homologyMap
          (primaryKernelMap ρ σ f hf (a i)) j) := by
  apply biproduct.hom_ext
  intro i
  rw [Category.assoc, finiteHomologyIso_hom_π, Category.assoc, biproduct.map_π,
    ← Category.assoc, finiteHomologyIso_hom_π]
  have hc : primaryKernelMap ρ σ f hf (∏ k, a k) ≫
      (finiteBiproductIso L σ a h).hom ≫ biproduct.π _ i =
        (finiteBiproductIso K ρ a h).hom ≫ biproduct.π _ i ≫
          primaryKernelMap ρ σ f hf (a i) := by
    rw [← Category.assoc, finiteBiproductIso_naturality, Category.assoc, biproduct.map_π]
  simpa only [HomologicalComplex.homologyMap_comp, Category.assoc] using
    congrArg (fun g => HomologicalComplex.homologyMap g j) hc

end HomologicalComplex.PrimaryOperators
