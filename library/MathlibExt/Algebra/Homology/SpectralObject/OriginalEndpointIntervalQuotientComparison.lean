/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Functor.OriginalEndpointFiniteRestriction
public import MathlibExt.Algebra.Homology.SpectralObject.FilteredComplex

/-!
# Original finite endpoint maps and interval quotients

For a given diagram $F:I\to C$, its actual zero/full extension $F^+$ keeps
each finite object and map. The finite embedding $e:I\to I^+$ therefore keeps
the same interval cokernel and the same quotient map. The comparison below
uses the actual native cokernels, with identity components.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

universe u v w

namespace CategoryTheory

variable {I : Type w} [Preorder I]
  {C : Type u} [Category.{v} C] [Abelian C]
  (F : I ⥤ C) (K : C) (ι : F ⟶ (Functor.const I).obj K)

/-- **The finite endpoint arrow is the original diagram arrow.**
Let $C$ be abelian, $I$ a preorder, $F:I\to C$ the given diagram, $K\in C$
and $\iota:F\to\operatorname{const}(K)$ the actual endpoint data. With
$e(i)=\operatorname{some}(\operatorname{some}(i))$, every $f:i\to j$
satisfies $F^+(e(f))=F(f)$ on the original finite objects.

Source: derived here. -/
theorem originalEndpointFinite_map {i j : I} (f : i ⟶ j) :
    (originalZeroFullEndpointFunctor F K ι).map
        (originalEndpointFiniteIndexFunctor.map f) = F.map f := by
  change F.map (homOfLE _) = F.map f
  congr 1

/-- **The finite endpoint interval quotient is the original cokernel.**
Let $C$ be abelian, $I$ a preorder, $F:I\to C$ the given diagram, $K\in C$
and $\iota:F\to\operatorname{const}(K)$ the actual endpoint data. Let $S$
be a composable single arrow in $I$ and $e(i)=\operatorname{some}
(\operatorname{some}(i))$. The finite embedding gives a canonical comparison
$\operatorname{coker}(F^+(e(S)))\cong\operatorname{coker}(F(S))$.
It is the equality isomorphism from the actual finite-map identity.

Source: derived here. -/
def originalEndpointIntervalQuotientIso (S : ComposableArrows I 1) :
    (intervalQuotientFunctor (originalZeroFullEndpointFunctor F K ι)).obj
        ((originalEndpointFiniteIndexFunctor.mapComposableArrows 1).obj S) ≅
      (intervalQuotientFunctor F).obj S := by
  change cokernel ((originalZeroFullEndpointFunctor F K ι).map
      (originalEndpointFiniteIndexFunctor.map S.hom)) ≅ cokernel (F.map S.hom)
  rw [originalEndpointFinite_map]
  exact Iso.refl _

/-- **The quotient projection is preserved by the finite endpoint comparison.**
Let $C$ be abelian, $I$ a preorder, $F:I\to C$ the given diagram, $K\in C$
and $\iota:F\to\operatorname{const}(K)$ the actual endpoint data. Let $S$
be a composable single arrow in $I$, $e$ the finite endpoint embedding and
$\epsilon_S$ the interval quotient comparison. Its homomorphism satisfies
$\pi_{F^+(eS)}\gg\epsilon_S=\pi_{FS}$, so it keeps the original interval class.

Source: derived here. -/
theorem originalEndpointIntervalQuotientIso_π (S : ComposableArrows I 1) :
    cokernel.π ((originalZeroFullEndpointFunctor F K ι).map
        (originalEndpointFiniteIndexFunctor.map S.hom)) ≫
      (originalEndpointIntervalQuotientIso F K ι S).hom =
        cokernel.π (F.map S.hom) := by
  let X := F.obj (S.obj' 0)
  let Y := F.obj (S.obj' 1)
  let f : X ⟶ Y := (originalZeroFullEndpointFunctor F K ι).map (originalEndpointFiniteIndexFunctor.map S.hom)
  let g : X ⟶ Y := F.map S.hom
  have he : f = g := originalEndpointFinite_map F K ι S.hom
  let transport (k : X ⟶ Y) (hk : k = g) : cokernel k ≅ cokernel g :=
    Eq.mpr (congrArg (fun u : X ⟶ Y => cokernel u ≅ cokernel g) hk) (Iso.refl (cokernel g))
  have hπ (k : X ⟶ Y) (hk : k = g) :
      cokernel.π k ≫ (transport k hk).hom = cokernel.π g := by
    subst k
    exact Category.comp_id (cokernel.π g)
  change cokernel.π f ≫ (transport f he).hom = cokernel.π g
  exact hπ f he

/-- **Finite endpoint interval comparisons are natural in the interval arrow.**
Let $C$ be abelian, $I$ a preorder, $F:I\to C$, $K\in C$ and
$\iota:F\to\operatorname{const}(K)$ the actual endpoint data. For the finite
embedding $e$ and an actual square $\phi:S\to T$ of interval arrows, the
comparison maps $\epsilon$ satisfy
$\overline{F^+}(e\phi)\gg\epsilon_T=\epsilon_S\gg\overline F(\phi)$,
where each bar denotes the native interval cokernel functor.

Source: derived here. -/
@[reassoc]
theorem originalEndpointIntervalQuotientIso_naturality
    {S T : ComposableArrows I 1} (φ : S ⟶ T) :
    (intervalQuotientFunctor (originalZeroFullEndpointFunctor F K ι)).map
        ((originalEndpointFiniteIndexFunctor.mapComposableArrows 1).map φ) ≫
      (originalEndpointIntervalQuotientIso F K ι T).hom =
    (originalEndpointIntervalQuotientIso F K ι S).hom ≫
      (intervalQuotientFunctor F).map φ := by
  let E : I ⥤ OriginalEndpointIndex I := originalEndpointFiniteIndexFunctor
  let G := originalZeroFullEndpointFunctor F K ι
  let fS := G.map (E.map S.hom)
  let fT := G.map (E.map T.hom)
  let πS := cokernel.π fS
  let πT := cokernel.π fT
  let πFS := cokernel.π (F.map S.hom)
  let πFT := cokernel.π (F.map T.hom)
  let s := (originalEndpointIntervalQuotientIso F K ι S).hom
  let t := (originalEndpointIntervalQuotientIso F K ι T).hom
  let u := (intervalQuotientFunctor G).map ((E.mapComposableArrows 1).map φ)
  let v := (intervalQuotientFunctor F).map φ
  let lift : F.obj (S.obj' 1) ⟶ F.obj (T.obj' 1) := G.map (E.map (φ.app 1))
  let base : F.obj (S.obj' 1) ⟶ F.obj (T.obj' 1) := F.map (φ.app 1)
  have hu : πS ≫ u = lift ≫ πT := intervalQuotientFunctor_π_map G ((E.mapComposableArrows 1).map φ)
  have hv : πFS ≫ v = base ≫ πFT := intervalQuotientFunctor_π_map F φ
  have hs : πS ≫ s = πFS := originalEndpointIntervalQuotientIso_π F K ι S
  have ht : πT ≫ t = πFT := originalEndpointIntervalQuotientIso_π F K ι T
  have hmap : lift = base := originalEndpointFinite_map F K ι (φ.app 1)
  apply (cancel_epi πS).1
  change πS ≫ u ≫ t = πS ≫ s ≫ v
  have hl : πS ≫ u ≫ t = base ≫ πFT :=
    Eq.trans (Category.assoc πS u t).symm
      (Eq.trans (congrArg (fun f : F.obj (S.obj' 1) ⟶ cokernel fT => f ≫ t) hu)
        (Eq.trans (Category.assoc lift πT t)
          (Eq.trans (congrArg (fun f : F.obj (T.obj' 1) ⟶ cokernel (F.map T.hom) => lift ≫ f) ht)
            (congrArg (fun f : F.obj (S.obj' 1) ⟶ F.obj (T.obj' 1) => f ≫ πFT) hmap))))
  have hr : πS ≫ s ≫ v = base ≫ πFT :=
    Eq.trans (Category.assoc πS s v).symm
      (Eq.trans (congrArg (fun f : F.obj (S.obj' 1) ⟶ cokernel (F.map S.hom) => f ≫ v) hs) hv)
  exact hl.trans hr.symm

/-- **The whole finite interval diagram is the same original quotient diagram.**
Let $C$ be abelian, $I$ a preorder, $F:I\to C$, $K\in C$ and
$\iota:F\to\operatorname{const}(K)$ the actual endpoint data. If $e$ is
the finite endpoint embedding, the actual interval quotient functors satisfy
$e_*\gg\overline{F^+}\cong\overline F$. The components are the canonical
finite-map equality isomorphisms and preserve every quotient projection.

Source: derived here. -/
def originalEndpointIntervalQuotientNatIso :
    originalEndpointFiniteIndexFunctor.mapComposableArrows 1 ⋙
        intervalQuotientFunctor (originalZeroFullEndpointFunctor F K ι) ≅
      intervalQuotientFunctor F :=
  NatIso.ofComponents (originalEndpointIntervalQuotientIso F K ι)
    (by
      intro S T φ
      exact originalEndpointIntervalQuotientIso_naturality F K ι φ)

/-- **Finite endpoint quotient sequences are the original short complexes.**
Let $C$ be abelian, $I$ a preorder, $F:I\to C$, $K\in C$ and
$\iota:F\to\operatorname{const}(K)$ the actual endpoint data. For a native
composable pair $S=(i\to j\to k)$ and the finite embedding $e$, the three
interval cokernels and their actual arrows satisfy
$\operatorname{Seq}(F^+,eS)=\operatorname{Seq}(F,S)$.

Source: derived here. -/
theorem originalEndpointIntervalQuotientSequence_eq (S : ComposableArrows I 2) :
    intervalQuotientSequence (originalZeroFullEndpointFunctor F K ι)
        ((originalEndpointFiniteIndexFunctor.mapComposableArrows 2).obj S) =
      intervalQuotientSequence F S := by
  let E : I ⥤ OriginalEndpointIndex I := originalEndpointFiniteIndexFunctor
  let G := originalZeroFullEndpointFunctor F K ι
  let T := (E.mapComposableArrows 2).obj S
  let X := F.obj (S.obj' 0)
  let Y := F.obj (S.obj' 1)
  let Z := F.obj (S.obj' 2)
  let f : X ⟶ Y := F.map (S.map' 0 1)
  let g : Y ⟶ Z := F.map (S.map' 1 2)
  let h : X ⟶ Z := F.map (S.map' 0 2)
  let f' : X ⟶ Y := G.map (T.map' 0 1)
  let g' : Y ⟶ Z := G.map (T.map' 1 2)
  let h' : X ⟶ Z := G.map (T.map' 0 2)
  have w : f ≫ g = h :=
    (F.map_comp (S.map' 0 1) (S.map' 1 2)).symm.trans (F.congr_map (S.map'_comp 0 1 2).symm)
  have w' : f' ≫ g' = h' :=
    (G.map_comp (T.map' 0 1) (T.map' 1 2)).symm.trans (G.congr_map (T.map'_comp 0 1 2).symm)
  have hf : f' = f := originalEndpointFinite_map F K ι (S.map' 0 1)
  have hg : g' = g := originalEndpointFinite_map F K ι (S.map' 1 2)
  have hh : h' = h := originalEndpointFinite_map F K ι (S.map' 0 2)
  have transport (u : X ⟶ Y) (v : Y ⟶ Z) (t : X ⟶ Z) (ht : u ≫ v = t)
      (hu : u = f) (hv : v = g) (he : t = h) :
      Abelian.cokernelTriangleSequence u v t ht = Abelian.cokernelTriangleSequence f g h w := by
    subst u
    subst v
    subst t
    rfl
  change Abelian.cokernelTriangleSequence f' g' h' w' = Abelian.cokernelTriangleSequence f g h w
  exact transport f' g' h' w' hf hg hh

end CategoryTheory

namespace CategoryTheory.Abelian.SpectralObject

variable {I : Type w} [Preorder I]
  {C : Type u} [Category.{v} C] [Abelian C]
  (F : I ⥤ CochainComplex C ℤ) (K : CochainComplex C ℤ)
  (ι : F ⟶ (Functor.const I).obj K)
  (hF : ∀ {i j : I} (f : i ⟶ j), Mono (F.map f))
  (hF' : ∀ {i j : OriginalEndpointIndex I} (f : i ⟶ j),
    Mono ((originalZeroFullEndpointFunctor F K ι).map f))

/-- **The native finite connecting maps are the original connecting maps.**
Let $C$ be abelian, $I$ a preorder, $F:I\to\operatorname{Cochain}(C,\mathbb Z)$
the given monic diagram, $K$ the given full cochain complex and
$\iota:F\to\operatorname{const}(K)$ the endpoint data. Assume its actual
zero/full extension $F^+$ is monic. For $S=(i\to j\to k)$, let $eS$ be the
finite endpoint embedding and $\epsilon$ the equality of the actual quotient
short complexes. If $n+1=n'$, native homology naturality gives
$\delta_{eS}\gg H^{n'}(\epsilon_1)=H^n(\epsilon_3)\gg\delta_S$.

Source: derived here. -/
theorem originalEndpointIntervalConnecting_naturality
    (S : ComposableArrows I 2) (n n' : ℤ) (hn : n + 1 = n') :
    let e := eqToIso (originalEndpointIntervalQuotientSequence_eq F K ι S)
    (intervalQuotientSequence_shortExact
      (originalZeroFullEndpointFunctor F K ι) hF'
      ((originalEndpointFiniteIndexFunctor.mapComposableArrows 2).obj S)).δ n n' hn ≫
        HomologicalComplex.homologyMap e.hom.τ₁ n' =
      HomologicalComplex.homologyMap e.hom.τ₃ n ≫
        (intervalQuotientSequence_shortExact F hF S).δ n n' hn := by
  dsimp only
  exact HomologicalComplex.HomologySequence.δ_naturality _
    (intervalQuotientSequence_shortExact (originalZeroFullEndpointFunctor F K ι) hF'
      ((originalEndpointFiniteIndexFunctor.mapComposableArrows 2).obj S))
    (intervalQuotientSequence_shortExact F hF S) n n' hn

end CategoryTheory.Abelian.SpectralObject
