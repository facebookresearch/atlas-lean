/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomotopyCofiberDownNatQuasiIso
public import MathlibExt.Algebra.Homology.ShortComplex.MiddleQuasiIso
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Homotopy squares and maps of homotopy cofibers

Let C be preadditive with binary biproducts, and let c have decidable
differential relation and a predecessor in every degree. For complex maps
φ:F → G and ψ:F′ → G′, maps a:F → F′ and b:G → G′, and a homotopy
H:b∘φ ∼ ψ∘a, there is an induced map M:Cofib(φ) → Cofib(ψ).
In degree j with c.Rel(j,i), its biproduct coordinates are
(x,y) ↦ (aᵢ(x),Hᵢⱼ(x)+bⱼ(y)).
The homotopy occurs with a positive sign. A commuting square with its
zero-component homotopy gives the ordinary arrow-induced cofiber map.

If C has a zero object, the target inclusion and projection to Cofib(F → 0)
form the sequence G → Cofib(φ) → Cofib(F → 0), split in every degree.
The homotopy square induces a map of these sequences with components
b, M and the zero-target cofiber map induced by a.

For an abelian category the target sequence is short exact.
For nonnegative chain complexes, if a and b are quasi-isomorphisms then
M is a quasi-isomorphism. The constructions use an arbitrary shape; its index universe is
  independent
of the category object and morphism universes.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

universe u v w

namespace HomologicalComplex.homotopyCofiber

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasBinaryBiproducts C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G F' G' : HomologicalComplex C c}
  (φ : F ⟶ G) (ψ : F' ⟶ G')
  (hc : ∀ j : ι, ∃ i, c.Rel i j)
  (a : F ⟶ F') (b : G ⟶ G')
  (H : _root_.Homotopy (φ ≫ b) (a ≫ ψ))

/-- **Nullhomotopy used by a homotopy-square cofiber map.** Let $\mathcal C$ be a preadditive
category with binary biproducts, and let $c$ have decidable differential relation with every
degree the target of a differential. For complex maps $\varphi:F\to G$, $\psi:F'\to G'$, $a:F\to
F'$, $b:G\to G'$ and a homotopy $H:b\circ\varphi\simeq\psi\circ a$, let
$u_\psi:G'\to\operatorname{Cofib}(\psi)$ be the target inclusion. Compose $H$ with $u_\psi$,
then append the canonical nullhomotopy of $u_\psi\circ\psi$ precomposed with $a$. This gives a
nullhomotopy of $u_\psi\circ b\circ\varphi$.

Source: derived here. -/
def mapOfHomotopyNull :
    _root_.Homotopy (φ ≫ (b ≫ inr ψ)) 0 :=
  (_root_.Homotopy.ofEq ((Category.assoc φ b (inr ψ)).symm)).trans
    ((H.compRight (inr ψ)).trans
      ((_root_.Homotopy.ofEq (Category.assoc a ψ (inr ψ))).trans
        (((inrCompHomotopy ψ hc).compLeft a).trans
          (_root_.Homotopy.ofEq (comp_zero : a ≫ 0 = 0)))))

/-- **Map of homotopy cofibers from a homotopy-commuting square.** Let $\mathcal C$ be a preadditive
category with binary biproducts, and let $c$ have decidable differential relation with every
degree the target of a differential. For complex maps $\varphi:F\to G$, $\psi:F'\to G'$, $a:F\to
F'$ and $b:G\to G'$, a homotopy $H:b\circ\varphi\simeq\psi\circ a$ induces
$M:\operatorname{Cofib}(\varphi)\to\operatorname{Cofib}(\psi)$. Whenever the shape permits $j\to
i$, its degree-$j$ coordinates are $(x,y)\mapsto(a_i x,H_{ij}x+b_jy)$ on $F_i\oplus G_j$. The
homotopy component is the positive off-diagonal term.

Source: derived here. -/
def mapOfHomotopy : homotopyCofiber φ ⟶ homotopyCofiber ψ :=
  desc φ (b ≫ inr ψ) (mapOfHomotopyNull φ ψ hc a b H)

/-- **Target inclusion for a homotopy-square cofiber map.** Let $\mathcal C$ be a preadditive
category with binary biproducts, and let $c$ have decidable differential relation with every
degree the target of a differential. For complex maps $\varphi:F\to G$, $\psi:F'\to G'$, $a:F\to
F'$, $b:G\to G'$ and a homotopy $H:b\circ\varphi\simeq\psi\circ a$, let $M$ be the induced
cofiber map and let $u_\varphi:G\to\operatorname{Cofib}(\varphi)$ and
$u_\psi:G'\to\operatorname{Cofib}(\psi)$ be the target inclusions. Then $M\circ
u_\varphi=u_\psi\circ b$.

Source: derived here. -/
@[reassoc]
theorem inr_mapOfHomotopy :
    inr φ ≫ mapOfHomotopy φ ψ hc a b H = b ≫ inr ψ :=
  inr_desc φ (b ≫ inr ψ) (mapOfHomotopyNull φ ψ hc a b H)

/-- **Shifted-source coordinate of a homotopy-square cofiber map.** Let $\mathcal C$ be a
preadditive category with binary biproducts, and let $c$ have decidable differential relation
with every degree the target of a differential. For complex maps $\varphi:F\to G$, $\psi:F'\to
G'$, $a:F\to F'$, $b:G\to G'$ and a homotopy $H:b\circ\varphi\simeq\psi\circ a$, let $M$ be the
induced cofiber map. Whenever the shape permits $j\to i$, write
$v^\varphi_{ij}:F_i\to\operatorname{Cofib}(\varphi)_j$ and
$v^\psi_{ij}:F'_i\to\operatorname{Cofib}(\psi)_j$ for the shifted-source inclusions and
$u^\psi_j:G'_j\to\operatorname{Cofib}(\psi)_j$ for the target inclusion. Then $M_j\circ
v^\varphi_{ij}=u^\psi_j\circ H_{ij}+v^\psi_{ij}\circ a_i$.

Source: derived here. -/
@[reassoc]
theorem inlX_mapOfHomotopy (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ (mapOfHomotopy φ ψ hc a b H).f j =
      H.hom i j ≫ inrX ψ j + a.f i ≫ inlX ψ i j hji := by
  rw [mapOfHomotopy, inlX_desc_f]
  simp only [mapOfHomotopyNull, _root_.Homotopy.trans_hom,
    _root_.Homotopy.ofEq_hom, _root_.Homotopy.compRight_hom,
    _root_.Homotopy.compLeft_hom, Pi.zero_apply, zero_add, add_zero,
    inrCompHomotopy_hom ψ hc i j hji, inr_f]

/-- **Target coordinate of a homotopy-square cofiber map.** Let $\mathcal C$ be a preadditive
category with binary biproducts, and let $c$ have decidable differential relation with every
degree the target of a differential. For complex maps $\varphi:F\to G$, $\psi:F'\to G'$, $a:F\to
F'$, $b:G\to G'$ and a homotopy $H:b\circ\varphi\simeq\psi\circ a$, let $M$ be the induced
cofiber map. With $u^\varphi_j$ and $u^\psi_j$ the degree-$j$ target inclusions, one has
$M_j\circ u^\varphi_j=u^\psi_j\circ b_j$ in every degree $j$.

Source: derived here. -/
@[reassoc]
theorem inrX_mapOfHomotopy (j : ι) :
    inrX φ j ≫ (mapOfHomotopy φ ψ hc a b H).f j =
      b.f j ≫ inrX ψ j := by
  simpa only [HomologicalComplex.comp_f, inr_f] using
    congrArg (fun f => f.f j) (inr_mapOfHomotopy φ ψ hc a b H)

/-- **Cofiber map of a strictly commuting square.** Let $\mathcal C$ be a preadditive category with
binary biproducts, and let $c$ have decidable differential relation with every degree the target
of a differential. Suppose complex maps $\varphi:F\to G$, $\psi:F'\to G'$, $a:F\to F'$ and
$b:G\to G'$ satisfy $b\circ\varphi=\psi\circ a$. The cofiber map formed using the equality's
homotopy with zero components equals the cofiber map induced directly by that commuting square.

Source: derived here. -/
theorem mapOfHomotopy_ofEq (h : φ ≫ b = a ≫ ψ) :
    mapOfHomotopy φ ψ hc a b (_root_.Homotopy.ofEq h) =
      mapArrowHom φ ψ hc (Arrow.homMk' a b h.symm) := by
  let s : Arrow.mk φ ⟶ Arrow.mk ψ := Arrow.homMk' a b h.symm
  change mapOfHomotopy φ ψ hc a b (_root_.Homotopy.ofEq h) = mapArrowHom φ ψ hc s
  ext j
  by_cases hj : c.Rel j (c.next j)
  · apply ext_from_X φ (c.next j) j hj
    · rw [inlX_mapOfHomotopy φ ψ hc a b (_root_.Homotopy.ofEq h) (c.next j) j hj,
        inlX_mapArrowHom hc s (c.next j) j hj]
      simp only [_root_.Homotopy.ofEq_hom, Pi.zero_apply, zero_comp, zero_add]
      rfl
    · rw [inrX_mapOfHomotopy φ ψ hc a b (_root_.Homotopy.ofEq h) j,
        inrX_mapArrowHom hc s j]
      rfl
  · apply ext_from_X' φ j hj
    rw [inrX_mapOfHomotopy φ ψ hc a b (_root_.Homotopy.ofEq h) j,
      inrX_mapArrowHom hc s j]
    rfl

section TargetSequence

variable [HasZeroObject C]

/-- **Cofiber of a map to zero.** Let $\mathcal C$ be a preadditive category with a zero object and
binary biproducts, let $c$ have decidable differential relation, and let $F$ be a complex of
shape $c$. Its zero-target cofiber is $\operatorname{Cofib}(0:F\to0)$.

Source: derived here. -/
abbrev zeroTarget (F : HomologicalComplex C c) :=
  homotopyCofiber (0 : F ⟶ (HomologicalComplex.zero : HomologicalComplex C c))

/-- **Square defining the zero-target projection.** Let $\mathcal C$ be a preadditive category with
a zero object and binary biproducts, let $c$ have decidable differential relation, and let
$\varphi:F\to G$ be a map of complexes of shape $c$. The commuting square from $\varphi$ to the
zero map $F\to0$ has source component $\mathrm{id}_F$ and target component the zero map $G\to0$.

Source: derived here. -/
def targetProjectionArrow :
    Arrow.mk φ ⟶ Arrow.mk (0 : F ⟶ (HomologicalComplex.zero : HomologicalComplex C c)) :=
  Arrow.homMk' (𝟙 F) (0 : G ⟶ (HomologicalComplex.zero : HomologicalComplex C c)) (by simp)

/-- **Projection from a homotopy cofiber to the cofiber of the zero map.** Let $\mathcal C$ be a
preadditive category with a zero object and binary biproducts, and let $c$ have decidable
differential relation with every degree $j$ the target of a differential $i\to j$. For a map
$\varphi:F\to G$ of complexes of shape $c$, the projection
$p_\varphi:\operatorname{Cofib}(\varphi)\to\operatorname{Cofib}(F\to0)$ is induced by the
commuting square from $\varphi$ to $F\to0$ whose components are $\mathrm{id}_F$ and the zero map
$G\to0$.

Source: derived here. -/
def targetProjection : homotopyCofiber φ ⟶ zeroTarget F :=
  mapArrowHom φ (0 : F ⟶ (HomologicalComplex.zero : HomologicalComplex C c)) hc
    (targetProjectionArrow φ)

@[reassoc]
theorem inrX_targetProjection (j : ι) :
    inrX φ j ≫ (targetProjection φ hc).f j = 0 := by
  have h := inrX_mapArrowHom hc (targetProjectionArrow φ) j
  change inrX φ j ≫ (targetProjection φ hc).f j =
    (0 : G ⟶ (HomologicalComplex.zero : HomologicalComplex C c)).f j ≫
      inrX (0 : F ⟶ (HomologicalComplex.zero : HomologicalComplex C c)) j at h
  exact h.trans (by simp only [HomologicalComplex.zero_f, zero_comp])

@[reassoc]
theorem inlX_targetProjection (i j : ι) (hji : c.Rel j i) :
    inlX φ i j hji ≫ (targetProjection φ hc).f j =
      inlX (0 : F ⟶ (HomologicalComplex.zero : HomologicalComplex C c)) i j hji := by
  have h := inlX_mapArrowHom hc (targetProjectionArrow φ) i j hji
  change inlX φ i j hji ≫ (targetProjection φ hc).f j =
    (𝟙 (F.X i)) ≫
      inlX (0 : F ⟶ (HomologicalComplex.zero : HomologicalComplex C c)) i j hji at h
  exact h.trans (by simp only [HomologicalComplex.id_f, Category.id_comp])

/-- **Target short complex of a homotopy cofiber.** Let $\mathcal C$ be a preadditive category with
a zero object and binary biproducts, and let $c$ have decidable differential relation with every
degree the target of a differential. For a complex map $\varphi:F\to G$, the target inclusion
$u_\varphi$ and zero-target projection $p_\varphi$ form the short complex
$G\xrightarrow{u_\varphi}\operatorname{Cofib}(\varphi)
\xrightarrow{p_\varphi}\operatorname{Cofib}(F\to0)$. Its composite is zero.

Source: derived here. -/
abbrev targetShortComplex : ShortComplex (HomologicalComplex C c) :=
  ShortComplex.mk (inr φ) (targetProjection φ hc) (by
    have h := inr_mapArrowHom hc (targetProjectionArrow φ)
    change inr φ ≫ targetProjection φ hc =
      (0 : G ⟶ (HomologicalComplex.zero : HomologicalComplex C c)) ≫
        inr (0 : F ⟶ (HomologicalComplex.zero : HomologicalComplex C c)) at h
    exact h.trans (by simp only [zero_comp]))

/-- **Section of the zero-target cofiber projection in one degree.** Let $\mathcal C$ be a
preadditive category with a zero object and binary biproducts, let $c$ have decidable
differential relation, and let $\varphi:F\to G$ be a complex map. In degree $j$, the map
$\operatorname{Cofib}(F\to0)_j\to\operatorname{Cofib}(\varphi)_j$ includes the shifted-source
coordinate. If there is no shape differential out of $j$, this map is zero.

Source: derived here. -/
def targetSection (j : ι) : (zeroTarget F).X j ⟶ (homotopyCofiber φ).X j :=
  if hj : c.Rel j (c.next j) then
    fstX (0 : F ⟶ (HomologicalComplex.zero : HomologicalComplex C c)) j (c.next j) hj ≫
      inlX φ (c.next j) j hj
  else 0

/-- **Degreewise splitting of the target short complex.** Let $\mathcal C$ be a preadditive category
with a zero object and binary biproducts, and let $c$ have decidable differential relation with
every degree the target of a differential. For a complex map $\varphi:F\to G$, the short complex
$G_j\to\operatorname{Cofib}(\varphi)_j\to\operatorname{Cofib}(F\to0)_j$ splits in every degree
$j$. Its retraction onto $G_j$ is the target-coordinate projection, and its section includes the
shifted-source coordinate.

Source: derived here. -/
def targetShortComplexSplitting (j : ι) :
    ((targetShortComplex φ hc).map (HomologicalComplex.eval C c j)).Splitting where
  r := sndX φ j
  s := targetSection φ j
  f_r := inrX_sndX φ j
  s_g := by
    change targetSection φ j ≫ (targetProjection φ hc).f j = 𝟙 _
    by_cases hj : c.Rel j (c.next j)
    · apply ext_from_X
        (0 : F ⟶ (HomologicalComplex.zero : HomologicalComplex C c)) (c.next j) j hj
      · simp only [targetSection, dite_eq_left hj, Category.assoc, inlX_fstX_assoc,
          Category.id_comp, Category.comp_id, inlX_targetProjection]
        exact (Category.comp_id _).symm
      · have hZ : IsZero ((HomologicalComplex.zero : HomologicalComplex C c).X j) := by
          exact (HomologicalComplex.eval C c j).map_isZero HomologicalComplex.isZero_zero
        exact hZ.eq_of_src _ _
    · have hZ : IsZero ((HomologicalComplex.zero : HomologicalComplex C c).X j) := by
        exact (HomologicalComplex.eval C c j).map_isZero HomologicalComplex.isZero_zero
      exact (hZ.of_iso (XIso (0 : F ⟶
        (HomologicalComplex.zero : HomologicalComplex C c)) j hj)).eq_of_src _ _
  id := by
    let r : (homotopyCofiber φ).X j ⟶ G.X j := sndX φ j
    let i : G.X j ⟶ (homotopyCofiber φ).X j := inrX φ j
    change r ≫ i +
      (targetProjection φ hc).f j ≫ targetSection φ j = 𝟙 _
    by_cases hj : c.Rel j (c.next j)
    · apply ext_from_X φ (c.next j) j hj
      · simp only [r, i, comp_add, Category.assoc, inlX_sndX_assoc,
          zero_comp, zero_add, inlX_targetProjection_assoc, targetSection,
          dite_eq_left hj, inlX_fstX_assoc, Category.id_comp, Category.comp_id]
        exact (Category.comp_id _).symm
      · simp only [r, i, comp_add, Category.assoc, inrX_sndX_assoc,
          Category.id_comp, inrX_targetProjection_assoc, zero_comp, add_zero,
          Category.comp_id]
        exact (Category.comp_id _).symm
    · simp only [r, i, targetSection, dite_eq_right hj, comp_zero, add_zero, sndX_inrX φ j hj]
      rfl

/-- **Map of zero-target cofibers.** Let $\mathcal C$ be a preadditive category with a zero object
and binary biproducts, and let $c$ have decidable differential relation with every degree the
target of a differential. A map $a:F\to F'$ of complexes of shape $c$ induces
$\operatorname{Cofib}(F\to0)\to\operatorname{Cofib}(F'\to0)$ through the commuting square whose
source component is $a$ and whose target component is the unique map between the zero targets.

Source: derived here. -/
def zeroTargetMap (a : F ⟶ F') : zeroTarget F ⟶ zeroTarget F' :=
  mapArrowHom
    (0 : F ⟶ (HomologicalComplex.zero : HomologicalComplex C c))
    (0 : F' ⟶ (HomologicalComplex.zero : HomologicalComplex C c)) hc
    (Arrow.homMk' a (0 : (HomologicalComplex.zero : HomologicalComplex C c) ⟶
      HomologicalComplex.zero) (by simp))

@[reassoc]
theorem inlX_zeroTargetMap (a : F ⟶ F') (i j : ι) (hji : c.Rel j i) :
    inlX (0 : F ⟶ (HomologicalComplex.zero : HomologicalComplex C c)) i j hji ≫
        (zeroTargetMap hc a).f j =
      a.f i ≫
        inlX (0 : F' ⟶ (HomologicalComplex.zero : HomologicalComplex C c)) i j hji := by
  let s : Arrow.mk (0 : F ⟶ (HomologicalComplex.zero : HomologicalComplex C c)) ⟶
      Arrow.mk (0 : F' ⟶ (HomologicalComplex.zero : HomologicalComplex C c)) :=
    Arrow.homMk' a (0 : (HomologicalComplex.zero : HomologicalComplex C c) ⟶
      HomologicalComplex.zero) (by simp)
  exact inlX_mapArrowHom hc s i j hji

/-- **Map of target short complexes.** Let $\mathcal C$ be a preadditive category with a zero object
and binary biproducts, and let $c$ have decidable differential relation with every degree the
target of a differential. For complex maps $\varphi:F\to G$, $\psi:F'\to G'$, $a:F\to F'$,
$b:G\to G'$ and a homotopy $H:b\circ\varphi\simeq\psi\circ a$, the induced map between the
target short complexes $G\to\operatorname{Cofib}(\varphi)\to\operatorname{Cofib}(F\to0)$ and
$G'\to\operatorname{Cofib}(\psi)\to\operatorname{Cofib}(F'\to0)$ has components $b$, the
homotopy-square cofiber map $M(a,b,H)$, and the zero-target cofiber map induced by $a$.

Source: derived here. -/
def targetShortComplexMap :
    targetShortComplex φ hc ⟶ targetShortComplex ψ hc where
  τ₁ := b
  τ₂ := mapOfHomotopy φ ψ hc a b H
  τ₃ := zeroTargetMap hc a
  comm₁₂ := (inr_mapOfHomotopy φ ψ hc a b H).symm
  comm₂₃ := by
    change mapOfHomotopy φ ψ hc a b H ≫ targetProjection ψ hc =
      targetProjection φ hc ≫ zeroTargetMap hc a
    ext j
    by_cases hj : c.Rel j (c.next j)
    · apply ext_from_X φ (c.next j) j hj
      · simp only [HomologicalComplex.comp_f, inlX_mapOfHomotopy_assoc,
          add_comp, Category.assoc, inrX_targetProjection, comp_zero,
          zero_add, inlX_targetProjection, inlX_targetProjection_assoc, inlX_zeroTargetMap]
      · simp only [HomologicalComplex.comp_f, inrX_mapOfHomotopy_assoc,
          Category.assoc, inrX_targetProjection, comp_zero,
          inrX_targetProjection_assoc, zero_comp]
    · apply ext_from_X' φ j hj
      simp only [HomologicalComplex.comp_f, inrX_mapOfHomotopy_assoc,
        Category.assoc, inrX_targetProjection, comp_zero,
        inrX_targetProjection_assoc, zero_comp]

end TargetSequence

end Preadditive

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type w} {c : ComplexShape ι} [DecidableRel c.Rel]
  {F G : HomologicalComplex C c} (φ : F ⟶ G)
  (hc : ∀ j : ι, ∃ i, c.Rel i j)

/-- **Short exact target sequence of a homotopy cofiber.** Let $\mathcal C$ be an abelian category,
and let $c$ have decidable differential relation with every degree the target of a differential.
For a map $\varphi:F\to G$ of complexes of shape $c$, the target inclusion and zero-target
projection give the short exact sequence $0\to
G\to\operatorname{Cofib}(\varphi)\to\operatorname{Cofib}(F\to0)\to0$.

Source: derived here. -/
theorem targetShortComplex_shortExact :
    (targetShortComplex φ hc).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (fun j => (targetShortComplexSplitting φ hc j).shortExact)

section DownNat

variable {F G F' G' : ChainComplex C ℕ}

/-- **Quasi-isomorphism of zero-target cofibers.** Let $\mathcal C$ be an abelian category, and let
$a:F\to F'$ be a quasi-isomorphism of nonnegative chain complexes. The induced map
$\operatorname{Cofib}(F\to0)\to\operatorname{Cofib}(F'\to0)$ is a quasi-isomorphism. The
chain-shape incoming degree at $n$ is $n+1$.

Source: derived here. -/
theorem quasiIso_zeroTargetMap_downNat (a : F ⟶ F') (ha : QuasiIso a) :
    QuasiIso (zeroTargetMap (fun j : ℕ => ⟨j + 1, by simp⟩) a) := by
  let Z : ChainComplex C ℕ := HomologicalComplex.zero
  let q : Arrow.mk (0 : F ⟶ Z) ⟶ Arrow.mk (0 : F' ⟶ Z) :=
    Arrow.homMk' a 0 (by simp)
  have hZ : IsZero Z := HomologicalComplex.isZero_zero
  have hRight : QuasiIso q.right := by
    change QuasiIso (0 : Z ⟶ Z)
    rw [hZ.eq_of_src (0 : Z ⟶ Z) (𝟙 Z)]
    infer_instance
  exact quasiIso_mapArrowHom_downNat q ha hRight

/-- **Quasi-isomorphism of homotopy-square cofibers.** Let $\mathcal C$ be an abelian category, let
$\varphi:F\to G$ and $\psi:F'\to G'$ be maps of nonnegative chain complexes, and let $a:F\to F'$
and $b:G\to G'$ be quasi-isomorphisms. Any homotopy $H:b\circ\varphi\simeq\psi\circ a$ induces a
quasi-isomorphism $M(a,b,H):\operatorname{Cofib}(\varphi)\to\operatorname{Cofib}(\psi)$. The
chain-shape incoming degree at $n$ is $n+1$.

Source: derived here. -/
theorem quasiIso_mapOfHomotopy_downNat
    {φ : F ⟶ G} {ψ : F' ⟶ G'} (a : F ⟶ F') (b : G ⟶ G')
    (H : _root_.Homotopy (φ ≫ b) (a ≫ ψ))
    (ha : QuasiIso a) (hb : QuasiIso b) :
    QuasiIso (mapOfHomotopy φ ψ (fun j : ℕ => ⟨j + 1, by simp⟩) a b H) := by
  let hc : ∀ j : ℕ, ∃ i, (ComplexShape.down ℕ).Rel i j :=
    fun j => ⟨j + 1, by simp⟩
  let s := targetShortComplexMap φ ψ hc a b H
  have hThird : QuasiIso s.τ₃ := quasiIso_zeroTargetMap_downNat a ha
  exact HomologicalComplex.HomologySequence.quasiIso_τ₂ s
    (targetShortComplex_shortExact φ hc) (targetShortComplex_shortExact ψ hc)
    hb hThird

end DownNat

end Abelian

end HomologicalComplex.homotopyCofiber

end
