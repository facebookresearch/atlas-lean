import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderCoefficientClasses
import MathlibExt.CategoryTheory.Functor.Derived.RelativeOriginalCoefficients

/-!
# Source transformations on original coefficient classes

Precomposing an original coefficient by a source transformation gives an original coefficient
for the new source functor. The actual relative source-naturality square implies containment
of the two original model kernels. The native quotient map then acts on the actual original
coefficient classes.

The maps compose in the order forced by source precomposition. A natural isomorphism of source
coefficient functors gives mutually inverse maps, and hence a bijection on the original
coefficient quotients. Each source functor retains its own structural derivability witness.


## Common mathematical data and notation

Let \(A,A^{\prime},C,C^{\prime},D,D^{\prime},E,E^{\prime}\) be categories with independent
object and morphism universes. \(E^{\prime}\), and each reader target when present, is
preadditive. \(W_A,W_A^{\prime},W,W^{\prime}\) are morphism properties on
\(A,A^{\prime},C,C^{\prime}\), respectively.

\(\Gamma:(C,W)\to(C^{\prime},W^{\prime})\), \(\Phi:(A,W_A)\to(C,W)\), and
\(\Phi^{\prime}:(A^{\prime},W_A^{\prime})\to(C^{\prime},W^{\prime})\) are the original localizer
morphisms. \(T,T_0,T_{00}:C\to E\), \(T^{\prime}:C^{\prime}\to E^{\prime}\), and \(H:E\to
E^{\prime}\) are the coefficient and postcomposition functors.

\(W\) contains identities; \(L:C\to D\) and \(L^{\prime}:C^{\prime}\to D^{\prime}\) localize
\(W,W^{\prime}\). \(B:D\to D^{\prime}\) and \(\omega:L\star B\cong\Gamma\star L^{\prime}\) are
specified. \(\Phi,\Phi^{\prime}\) are right derivability structures.

Retain the witnesses \(h:\Phi.\mathrm{Derives}(T),\ h_0:\Phi.\mathrm{Derives}(T_0),\
h_{00}:\Phi.\mathrm{Derives}(T_{00}),\ h^{\prime}:\Phi^{\prime}.\mathrm{Derives}(T^{\prime})\).
Every named coefficient functor has its native right-derived functor with respect to its source
weak maps.

For a source-target pair, \(G_{i,j}=\operatorname{Nat}(T_i\star H,\Gamma\star T^{\prime}_j)\)
and \(V_{i,j}(\mu)_{I,R}=\mu_{\Phi I}\gg T^{\prime}_j(R.w)\), where \(I\in A\) and
\(R\in\Phi^{\prime}.\mathrm{RightResolution}(\Gamma\Phi I)\). Write \(N_{i,j}=\ker V_{i,j}\) and
\(N_{i,j,P}=\ker(\mu\mapsto P(V_{i,j}(\mu)))\) for an additive reader \(P\).

Source precomposition sends \(\mu\) to \((\tau\star H)\gg\mu\); target postcomposition sends it
to \(\mu\gg(\Gamma\star\theta)\). The projection \(\pi_P:G_{i,j}/N_{i,j}\to G_{i,j}/N_{i,j,P}\)
and further projections retain \(\mu\). Lost-class maps are restrictions to \(\ker\pi_P\).

Canonical quotient notation: \(q_N:G\to_{+}G/N\) is the native quotient homomorphism.

Notation: \(V,V_P,D,D_P\) are the original model, reader model, derived, and reader-derived
coefficient homomorphisms; \(S_\tau,J_\theta\) are the source and target quotient maps, and
\(\pi_P,\pi_{P,Q}\) the reader projections. \(R_\rho\) is the reader-transformation quotient
map; \(C_{R,S},e_R\) change selected families or pass to all models. \(K^s,K^t\) restrict
source/target maps to lost-class kernels, and \(E_\theta\) is the target quotient equivalence.
\(\ell_f(g)=f\gg g\), \(r_g(f)=f\gg g\), and subgroup comap is inverse image. Map comp is
ordinary function composition. Superscripts specify the actual source/target functors. These are
the named native/class maps imported or defined here. Composition is \(f\gg g=g\circ f\), and
\(F\star G=G\circ F\).

Source: native `Preadditive.leftComp` and `rightComp` in
`Mathlib/CategoryTheory/Preadditive/Basic.lean:146`, and `QuotientAddGroup.map` in
`Mathlib/GroupTheory/QuotientGroup/Defs.lean:309`. Kernel containment and squares use
`relativeRightDerivedMap_source_naturality` and `relativeRightDerivedMap_coefficient_naturality`
in `MathlibExt/CategoryTheory/Functor/Derived/RelativeOriginalCoefficients.lean`, together with
the actual class maps and projections imported here.
-/

noncomputable section

namespace CategoryTheory.Functor

open CategoryTheory

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE'

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E'] [Preadditive E']
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'} [W.ContainsIdentities]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T₀ T T₀₀ : C ⥤ E) (T' : C' ⥤ E')
  [T₀.HasRightDerivedFunctor W] [T.HasRightDerivedFunctor W]
  [T₀₀.HasRightDerivedFunctor W] [T'.HasRightDerivedFunctor W'] (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure]
  (h₀ : Φ.Derives T₀) (h : Φ.Derives T) (h₀₀ : Φ.Derives T₀₀)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure] (h' : Φ'.Derives T')

include h₀ h h' in
/-- Source precomposition sends the original source model kernel into the new source model kernel.
This is earned from the actual relative derived source-naturality square.

Use the common relative data with retained witnesses \(h_{0} h h'\); the local maps and
additional hypotheses have the displayed types.

$$
\forall (\tau : T_{0} \longrightarrow T),\quad \ker(V^{T,T'}) \le
\ker(V^{T_{0},T'}).\operatorname{comap} (\ell_{(\tau\star H)})
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderSourceCoefficient_modelKernel_le (τ : T₀ ⟶ T) :
    (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker ≤
      (fixedReaderModelValuesHom Γ T₀ T' H Φ Φ').ker.comap
        (Preadditive.leftComp (Γ.functor ⋙ T') (whiskerRight τ H)) := by
  have hs := fixedReaderDerivedCoefficientHom_ker_eq_modelValues
    (Γ := Γ) (L := L) (L' := L') (B := B) (ω := ω) (T := T) (T' := T')
    (H := H) (Φ := Φ) (h := h) (Φ' := Φ') (h' := h')
  have ht := fixedReaderDerivedCoefficientHom_ker_eq_modelValues
    (Γ := Γ) (L := L) (L' := L') (B := B) (ω := ω) (T := T₀) (T' := T')
    (H := H) (Φ := Φ) (h := h₀) (Φ' := Φ') (h' := h')
  rw [← hs, ← ht]
  intro μ hμ
  change relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W')
    (whiskerRight τ H ≫ μ) Φ h₀ (T₀.totalRightDerivedUnit L W) = 0
  change relativeRightDerivedMap Γ L L' B ω H (T'.totalRightDerivedUnit L' W')
    μ Φ h (T.totalRightDerivedUnit L W) = 0 at hμ
  have hc := relativeRightDerivedMap_source_naturality
    (Γ := Γ) (L := L) (L' := L') (B := B) (ω := ω) (H := H)
    (RF₀ := T₀.totalRightDerived L W) (RF := T.totalRightDerived L W)
    (RF' := T'.totalRightDerived L' W') (α := T.totalRightDerivedUnit L W)
    (α' := T'.totalRightDerivedUnit L' W') (Φ := Φ) (h := h)
    (T₀.totalRightDerivedUnit L W) h₀ τ μ
  exact hc.symm.trans (by rw [hμ, Limits.comp_zero])

include h₀ h h' in
/-- The actual original coefficient-class map induced by source precomposition. The two structural
source witnesses and the target witness earn its kernel containment.

Use the common relative data with retained witnesses \(h_{0} h h'\); the local maps and
additional hypotheses have the displayed types.

$$
S(\tau : T_{0} \longrightarrow T)\colon ((T \star H \longrightarrow
\Gamma.\operatorname{functor} \star T') / \ker(V^{T,T'})) \to_{+} ((T_{0} \star H
\longrightarrow \Gamma.\operatorname{functor} \star T') / \ker(V^{T_{0},T'}))
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

def fixedReaderSourceCoefficientClassMap (τ : T₀ ⟶ T) :
    ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸ (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker) →+
      ((T₀ ⋙ H ⟶ Γ.functor ⋙ T') ⧸ (fixedReaderModelValuesHom Γ T₀ T' H Φ Φ').ker) :=
  QuotientAddGroup.map _ _ (Preadditive.leftComp (Γ.functor ⋙ T') (whiskerRight τ H))
    (fixedReaderSourceCoefficient_modelKernel_le (Γ := Γ) (L := L) (L' := L')
      (B := B) (ω := ω) (T₀ := T₀) (T := T) (T' := T') (H := H)
      (Φ := Φ) (h₀ := h₀) (h := h) (Φ' := Φ') (h' := h') τ)

include h₀ h h' in
/-- The original representative of the source coefficient-class map is the whiskered source
transformation followed by the original coefficient.

Use the common relative data with retained witnesses \(h_{0} h h'\); the local maps and
additional hypotheses have the displayed types.

$$
\forall (\tau : T_{0} \longrightarrow T) (\mu : T \star H \longrightarrow
\Gamma.\operatorname{functor} \star T'),\quad S_{\tau}^{T_{0},T,T'} (q_{\ker(V^{T,T'})} \mu) = q_{\ker(V^{T_{0},T'})} (\tau\star H \gg \mu)
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderSourceCoefficientClassMap_mk (τ : T₀ ⟶ T)
    (μ : T ⋙ H ⟶ Γ.functor ⋙ T') :
    fixedReaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ' h' τ
      (QuotientAddGroup.mk' (fixedReaderModelValuesHom Γ T T' H Φ Φ').ker μ) =
      QuotientAddGroup.mk' (fixedReaderModelValuesHom Γ T₀ T' H Φ Φ').ker
        (whiskerRight τ H ≫ μ) := rfl

include h h' in
/-- The identity original source transformation gives the identity quotient map.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
S_{(𝟙 T)}^{T,T,T'} = \mathrm{id}
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderSourceCoefficientClassMap_id :
    fixedReaderSourceCoefficientClassMap Γ L L' B ω T T T' H Φ h h Φ' h' (𝟙 T) =
      AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  simp [fixedReaderSourceCoefficientClassMap]

include h₀ h h₀₀ h' in
/-- Successive source quotient maps precompose by the composite source transformation in its
original order. The target coefficient functor remains the same.

Use the common relative data with retained witnesses \(h_{0} h h_{00} h'\); the local maps and
additional hypotheses have the displayed types.

$$
\forall (\tau : T_{0} \longrightarrow T) (\upsilon : T_{00} \longrightarrow T_{0}),\quad
S_{\upsilon}^{T_{00},T_{0},T'}\circ S_{\tau}^{T_{0},T,T'} = S_{(\upsilon \gg
\tau)}^{T_{00},T,T'}
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderSourceCoefficientClassMap_comp (τ : T₀ ⟶ T) (υ : T₀₀ ⟶ T₀) :
    (fixedReaderSourceCoefficientClassMap Γ L L' B ω T₀₀ T₀ T' H Φ h₀₀ h₀ Φ' h' υ).comp
        (fixedReaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ' h' τ) =
      fixedReaderSourceCoefficientClassMap Γ L L' B ω T₀₀ T T' H Φ h₀₀ h Φ' h' (υ ≫ τ) := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  simp [fixedReaderSourceCoefficientClassMap, Category.assoc]

include h₀ h h' in
/-- The inverse source transformation recovers the original coefficient class after precomposition
by the hom of a source natural isomorphism.

Use the common relative data with retained witnesses \(h_{0} h h'\); the local maps and
additional hypotheses have the displayed types.

$$
\forall (\tau : T_{0} \cong T),\quad S_{\tau.\operatorname{inv}}^{T,T_{0},T'}\circ
S_{\tau.\operatorname{hom}}^{T_{0},T,T'} = \mathrm{id}
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderSourceCoefficientClassMap_inv_hom (τ : T₀ ≅ T) :
    (fixedReaderSourceCoefficientClassMap Γ L L' B ω T T₀ T' H Φ h h₀ Φ' h' τ.inv).comp
        (fixedReaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ' h' τ.hom) =
      AddMonoidHom.id _ := by
  rw [fixedReaderSourceCoefficientClassMap_comp, τ.inv_hom_id,
    fixedReaderSourceCoefficientClassMap_id]

include h₀ h h' in
/-- The hom source transformation recovers the new source class after precomposition by the inv of
the same source natural isomorphism.

Use the common relative data with retained witnesses \(h_{0} h h'\); the local maps and
additional hypotheses have the displayed types.

$$
\forall (\tau : T_{0} \cong T),\quad S_{\tau.\operatorname{hom}}^{T_{0},T,T'}\circ
S_{\tau.\operatorname{inv}}^{T,T_{0},T'} = \mathrm{id}
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderSourceCoefficientClassMap_hom_inv (τ : T₀ ≅ T) :
    (fixedReaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ' h' τ.hom).comp
        (fixedReaderSourceCoefficientClassMap Γ L L' B ω T T₀ T' H Φ h h₀ Φ' h' τ.inv) =
      AddMonoidHom.id _ := by
  rw [fixedReaderSourceCoefficientClassMap_comp, τ.hom_inv_id,
    fixedReaderSourceCoefficientClassMap_id]

include h₀ h h' in
/-- Source natural isomorphisms give bijections of the original coefficient quotients, using the two
actual inverse quotient maps.

Use the common relative data with retained witnesses \(h_{0} h h'\); the local maps and
additional hypotheses have the displayed types.

$$
\forall (\tau : T_{0} \cong T),\quad \operatorname{Function.Bijective}
(S_{\tau.\operatorname{hom}}^{T_{0},T,T'})
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderSourceCoefficientClassMap_bijective (τ : T₀ ≅ T) :
    Function.Bijective
      (fixedReaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ' h' τ.hom) := by
  have hl := fixedReaderSourceCoefficientClassMap_inv_hom Γ L L' B ω T₀ T T' H Φ h₀ h Φ' h' τ
  have hr := fixedReaderSourceCoefficientClassMap_hom_inv Γ L L' B ω T₀ T T' H Φ h₀ h Φ' h' τ
  constructor
  · intro x y hxy
    have hh := congrArg
      (fixedReaderSourceCoefficientClassMap Γ L L' B ω T T₀ T' H Φ h h₀ Φ' h' τ.inv) hxy
    have hx := congrArg (fun f => f x) hl
    have hy := congrArg (fun f => f y) hl
    exact hx.symm.trans (hh.trans hy)
  · intro x
    refine ⟨fixedReaderSourceCoefficientClassMap Γ L L' B ω T T₀ T' H Φ h h₀ Φ' h' τ.inv x, ?_⟩
    exact congrArg (fun f => f x) hr

end CategoryTheory.Functor
