/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.ReflectiveExactLocalizationDefects

/-!
# Naturality of localized derived defects

Coefficient squares remain commutative after additive postcomposition, right
derivation, and arbitrary further postcomposition. For a reflector, write
$A_θ=L\mathrm R^nθ$, $B_θ=L\mathrm R^n(RLθ)$. The endpoint units induce
kernel and cokernel comparisons natural for these squares.

**Hypotheses.** For defects, $C,E,D$ abelian; injective resolutions in $C$;
additive coefficient functors and $L:E\to D\dashv R$; $L$ left exact and
$R$ fully faithful.

**Source.** Functoriality, unit naturality, and defect universal properties.
-/

@[expose] public noncomputable section

open CategoryTheory.Limits CategoryTheory.Functor

universe uC vC uE vE uD vD uB vB

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {B : Type uB} [Category.{vB} B] [Abelian B]
  {D : Type uD} [Category.{vD} D]
  {F G F' G' : C ⥤ E}
  [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]

/-- **Transport of a square.** Let additive $F,G,F',G':C\to E$ and
$α:F\to G$, $β:F'\to G'$, $p:F\to F'$, $q:G\to G'$ satisfy
$q\circ α=β\circ p$. For additive $U:E\to B$, any $V:B\to D$,
$n\ge0$, set $T_n(θ)=V\mathrm R^n(Uθ)$. Then
$T_n(q)\circ T_n(α)=T_n(β)\circ T_n(p)$.

**Hypotheses.** $C,E,B$ abelian; injective resolutions in $C$; $D$ a category.

**Source.** Composition preserved by $U$, right derivation, and $V$. -/
theorem rightDerived_whisker_mapped_square
    (α : F ⟶ G) (β : F' ⟶ G') (p : F ⟶ F') (q : G ⟶ G')
    (h : α ≫ q = p ≫ β) (U : E ⥤ B) [U.Additive] (V : B ⥤ D) (n : ℕ) :
    whiskerRight (NatTrans.rightDerived (whiskerRight α U) n) V ≫
        whiskerRight (NatTrans.rightDerived (whiskerRight q U) n) V =
      whiskerRight (NatTrans.rightDerived (whiskerRight p U) n) V ≫
        whiskerRight (NatTrans.rightDerived (whiskerRight β U) n) V := by
  have hU : whiskerRight α U ≫ whiskerRight q U =
      whiskerRight p U ≫ whiskerRight β U := by
    apply NatTrans.ext'
    funext X
    simpa only [NatTrans.comp_app, CategoryTheory.Functor.map_comp] using
      congrArg (fun τ : F ⟶ G' => U.map (τ.app X)) h
  apply NatTrans.ext'
  funext X
  have hd := congrArg
    (fun τ : F ⋙ U ⟶ G' ⋙ U => (NatTrans.rightDerived τ n).app X) hU
  simpa only [NatTrans.rightDerived_comp, NatTrans.comp_app,
    CategoryTheory.Functor.map_comp] using
    congrArg (fun f => V.map f) hd

end CategoryTheory.NatTrans

namespace CategoryTheory.Adjunction

variable {E : Type uE} [Category.{vE} E] [Abelian E]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {L : E ⥤ D} {R : D ⥤ E}
  [L.Additive] [R.Additive] [PreservesFiniteLimits L]
  [R.Full] [R.Faithful] (adj : L ⊣ R)

include adj

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [HasInjectiveResolutions C]
  (F G F' G' : C ⥤ E)
  [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]

/-- **Kernel-map naturality.** Let additive $F,G,F',G':C\to E$ and
$α:F\to G$, $β:F'\to G'$, $p:F\to F'$, $q:G\to G'$ satisfy
$q\circ α=β\circ p$. For $n\ge0$, put $A_θ=L\mathrm R^nθ$,
$B_θ=L\mathrm R^n(RLθ)$. Endpoint units induce $k_α:\ker A_α\cong\ker B_α$
and $k_β$. For the induced kernel maps of the squares,
$k_β\circ\ker(A_p,A_q)=\ker(B_p,B_q)\circ k_α$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$L:E\to D\dashv R$ with $L$ left exact and $R$ fully faithful. The units
are $L\mathrm R^nH\cong L\mathrm R^n(RLH)$ for the four coefficients $H$.

**Source.** The kernel universal property and unit naturality with $p$. -/
theorem rightDerivedLocalizationKernelIso_naturality
    (α : F ⟶ G) (β : F' ⟶ G') (p : F ⟶ F') (q : G ⟶ G')
    (h : α ≫ q = p ≫ β) (n : ℕ) :
    kernel.map
        (whiskerRight (NatTrans.rightDerived α n) L)
        (whiskerRight (NatTrans.rightDerived β n) L)
        (whiskerRight (NatTrans.rightDerived p n) L)
        (whiskerRight (NatTrans.rightDerived q n) L)
        (NatTrans.rightDerived_whisker_mapped_square α β p q h (𝟭 E) L n) ≫
      (adj.rightDerivedLocalizationKernelIso F' G' β n).hom =
    (adj.rightDerivedLocalizationKernelIso F G α n).hom ≫
      kernel.map
        (whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L)
        (whiskerRight (NatTrans.rightDerived (whiskerRight β (L ⋙ R)) n) L)
        (whiskerRight (NatTrans.rightDerived (whiskerRight p (L ⋙ R)) n) L)
        (whiskerRight (NatTrans.rightDerived (whiskerRight q (L ⋙ R)) n) L)
        (NatTrans.rightDerived_whisker_mapped_square α β p q h (L ⋙ R) L n) := by
  let a := whiskerRight (NatTrans.rightDerived α n) L
  let b := whiskerRight (NatTrans.rightDerived β n) L
  let a' := whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L
  let b' := whiskerRight (NatTrans.rightDerived (whiskerRight β (L ⋙ R)) n) L
  let pn := whiskerRight (NatTrans.rightDerived p n) L
  let qn := whiskerRight (NatTrans.rightDerived q n) L
  let pc := whiskerRight (NatTrans.rightDerived (whiskerRight p (L ⋙ R)) n) L
  let qc := whiskerRight (NatTrans.rightDerived (whiskerRight q (L ⋙ R)) n) L
  let m := kernel.map a b pn qn
    (NatTrans.rightDerived_whisker_mapped_square α β p q h (𝟭 E) L n)
  let m' := kernel.map a' b' pc qc
    (NatTrans.rightDerived_whisker_mapped_square α β p q h (L ⋙ R) L n)
  let k := adj.rightDerivedLocalizationKernelIso F G α n
  let l := adj.rightDerivedLocalizationKernelIso F' G' β n
  let u := adj.rightDerivedLocalizationUnitIso F n
  let u' := adj.rightDerivedLocalizationUnitIso F' n
  have hk : k.hom ≫ kernel.ι a' = kernel.ι a ≫ u.hom :=
    adj.rightDerivedLocalizationKernelIso_hom_ι F G α n
  have hl : l.hom ≫ kernel.ι b' = kernel.ι b ≫ u'.hom :=
    adj.rightDerivedLocalizationKernelIso_hom_ι F' G' β n
  have hm : m ≫ kernel.ι b = kernel.ι a ≫ pn := by
    simp [m, kernel.map]
  have hm' : m' ≫ kernel.ι b' = kernel.ι a' ≫ pc := by
    simp [m', kernel.map]
  have hp : u.hom ≫ pc = pn ≫ u'.hom :=
    adj.rightDerivedLocalizationUnitIso_naturality F F' p n
  change m ≫ l.hom = k.hom ≫ m'
  apply (cancel_mono (kernel.ι b')).mp
  calc
    (m ≫ l.hom) ≫ kernel.ι b' = m ≫ (l.hom ≫ kernel.ι b') := by
      simp only [Category.assoc]
    _ = m ≫ (kernel.ι b ≫ u'.hom) := by rw [hl]
    _ = (m ≫ kernel.ι b) ≫ u'.hom := by simp only [Category.assoc]
    _ = (kernel.ι a ≫ pn) ≫ u'.hom := by rw [hm]
    _ = kernel.ι a ≫ (pn ≫ u'.hom) := by simp only [Category.assoc]
    _ = kernel.ι a ≫ (u.hom ≫ pc) := by rw [← hp]
    _ = (kernel.ι a ≫ u.hom) ≫ pc := by simp only [Category.assoc]
    _ = (k.hom ≫ kernel.ι a') ≫ pc := by rw [← hk]
    _ = k.hom ≫ (kernel.ι a' ≫ pc) := by simp only [Category.assoc]
    _ = k.hom ≫ (m' ≫ kernel.ι b') := by rw [← hm']
    _ = (k.hom ≫ m') ≫ kernel.ι b' := by simp only [Category.assoc]

/-- **Cokernel-map naturality.** Let additive $F,G,F',G':C\to E$ and
$α:F\to G$, $β:F'\to G'$, $p:F\to F'$, $q:G\to G'$ satisfy
$q\circ α=β\circ p$. For $n\ge0$, put $A_θ=L\mathrm R^nθ$,
$B_θ=L\mathrm R^n(RLθ)$. Endpoint units induce
$c_α:\operatorname{coker}A_α\cong\operatorname{coker}B_α$ and $c_β$.
For the induced cokernel maps of the squares,
$c_β\circ\operatorname{coker}(A_p,A_q)=\operatorname{coker}(B_p,B_q)\circ c_α$.

**Hypotheses.** $C,E,D$ abelian; injective resolutions in $C$; additive
$L:E\to D\dashv R$ with $L$ left exact and $R$ fully faithful. The units
are $L\mathrm R^nH\cong L\mathrm R^n(RLH)$ for the four coefficients $H$.

**Source.** The cokernel universal property and unit naturality with $q$. -/
theorem rightDerivedLocalizationCokernelIso_naturality
    (α : F ⟶ G) (β : F' ⟶ G') (p : F ⟶ F') (q : G ⟶ G')
    (h : α ≫ q = p ≫ β) (n : ℕ) :
    cokernel.map
        (whiskerRight (NatTrans.rightDerived α n) L)
        (whiskerRight (NatTrans.rightDerived β n) L)
        (whiskerRight (NatTrans.rightDerived p n) L)
        (whiskerRight (NatTrans.rightDerived q n) L)
        (NatTrans.rightDerived_whisker_mapped_square α β p q h (𝟭 E) L n) ≫
      (adj.rightDerivedLocalizationCokernelIso F' G' β n).hom =
    (adj.rightDerivedLocalizationCokernelIso F G α n).hom ≫
      cokernel.map
        (whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L)
        (whiskerRight (NatTrans.rightDerived (whiskerRight β (L ⋙ R)) n) L)
        (whiskerRight (NatTrans.rightDerived (whiskerRight p (L ⋙ R)) n) L)
        (whiskerRight (NatTrans.rightDerived (whiskerRight q (L ⋙ R)) n) L)
        (NatTrans.rightDerived_whisker_mapped_square α β p q h (L ⋙ R) L n) := by
  let a := whiskerRight (NatTrans.rightDerived α n) L
  let b := whiskerRight (NatTrans.rightDerived β n) L
  let a' := whiskerRight (NatTrans.rightDerived (whiskerRight α (L ⋙ R)) n) L
  let b' := whiskerRight (NatTrans.rightDerived (whiskerRight β (L ⋙ R)) n) L
  let pn := whiskerRight (NatTrans.rightDerived p n) L
  let qn := whiskerRight (NatTrans.rightDerived q n) L
  let pc := whiskerRight (NatTrans.rightDerived (whiskerRight p (L ⋙ R)) n) L
  let qc := whiskerRight (NatTrans.rightDerived (whiskerRight q (L ⋙ R)) n) L
  let m := cokernel.map a b pn qn
    (NatTrans.rightDerived_whisker_mapped_square α β p q h (𝟭 E) L n)
  let m' := cokernel.map a' b' pc qc
    (NatTrans.rightDerived_whisker_mapped_square α β p q h (L ⋙ R) L n)
  let k := adj.rightDerivedLocalizationCokernelIso F G α n
  let l := adj.rightDerivedLocalizationCokernelIso F' G' β n
  let v := adj.rightDerivedLocalizationUnitIso G n
  let v' := adj.rightDerivedLocalizationUnitIso G' n
  have hk : cokernel.π a ≫ k.hom = v.hom ≫ cokernel.π a' :=
    adj.rightDerivedLocalizationCokernelIso_π_hom F G α n
  have hl : cokernel.π b ≫ l.hom = v'.hom ≫ cokernel.π b' :=
    adj.rightDerivedLocalizationCokernelIso_π_hom F' G' β n
  have hm : cokernel.π a ≫ m = qn ≫ cokernel.π b := by
    simp [m, cokernel.map]
  have hm' : cokernel.π a' ≫ m' = qc ≫ cokernel.π b' := by
    simp [m', cokernel.map]
  have hq : v.hom ≫ qc = qn ≫ v'.hom :=
    adj.rightDerivedLocalizationUnitIso_naturality G G' q n
  change m ≫ l.hom = k.hom ≫ m'
  apply (cancel_epi (cokernel.π a)).mp
  calc
    cokernel.π a ≫ (m ≫ l.hom) = (cokernel.π a ≫ m) ≫ l.hom := by
      simp only [Category.assoc]
    _ = (qn ≫ cokernel.π b) ≫ l.hom := by rw [hm]
    _ = qn ≫ (cokernel.π b ≫ l.hom) := by simp only [Category.assoc]
    _ = qn ≫ (v'.hom ≫ cokernel.π b') := by rw [hl]
    _ = (qn ≫ v'.hom) ≫ cokernel.π b' := by simp only [Category.assoc]
    _ = (v.hom ≫ qc) ≫ cokernel.π b' := by rw [← hq]
    _ = v.hom ≫ (qc ≫ cokernel.π b') := by simp only [Category.assoc]
    _ = v.hom ≫ (cokernel.π a' ≫ m') := by rw [← hm']
    _ = (v.hom ≫ cokernel.π a') ≫ m' := by simp only [Category.assoc]
    _ = (cokernel.π a ≫ k.hom) ≫ m' := by rw [← hk]
    _ = cokernel.π a ≫ (k.hom ≫ m') := by simp only [Category.assoc]

end CategoryTheory.Adjunction
