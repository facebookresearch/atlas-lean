import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderSourceCoefficientClassMaps
import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderPostreaderTargetClassMaps

/-!
# Source coefficient maps after additive readers

The actual source-naturality square earns original postreader model-kernel containment.
Source precomposition therefore acts on the original coefficient quotients seen by an
arbitrary additive reader. The two structural source witnesses are retained separately.

The maps preserve original identity and ordered source composition. They commute with
original-class projections, with further-reader projections, and with original target
coefficient transformations on the same reader quotient.


## Common mathematical data and notation

Let \(A,A^{\prime},C,C^{\prime},D,D^{\prime},E,E^{\prime},Z,Z^{\prime}\) be categories with
independent object and morphism universes. \(E^{\prime}\), and each reader target when present,
is preadditive. \(W_A,W_A^{\prime},W,W^{\prime}\) are morphism properties on
\(A,A^{\prime},C,C^{\prime}\), respectively.

\(\Gamma:(C,W)\to(C^{\prime},W^{\prime})\), \(\Phi:(A,W_A)\to(C,W)\), and
\(\Phi^{\prime}:(A^{\prime},W_A^{\prime})\to(C^{\prime},W^{\prime})\) are the original localizer
morphisms. \(T,T_0,T_{00}:C\to E\), \(T^{\prime},T^{\prime\prime}:C^{\prime}\to E^{\prime}\),
and \(H:E\to E^{\prime}\) are the coefficient and postcomposition functors.

\(W\) contains identities; \(L:C\to D\) and \(L^{\prime}:C^{\prime}\to D^{\prime}\) localize
\(W,W^{\prime}\). \(B:D\to D^{\prime}\) and \(\omega:L\star B\cong\Gamma\star L^{\prime}\) are
specified. \(\Phi,\Phi^{\prime}\) are right derivability structures.

Retain the witnesses \(h:\Phi.\mathrm{Derives}(T),\ h_0:\Phi.\mathrm{Derives}(T_0),\
h_{00}:\Phi.\mathrm{Derives}(T_{00}),\ h^{\prime}:\Phi^{\prime}.\mathrm{Derives}(T^{\prime}),\
h^{\prime\prime}:\Phi^{\prime}.\mathrm{Derives}(T^{\prime\prime})\). Every named coefficient
functor has its native right-derived functor with respect to its source weak maps.

For a source-target pair, \(G_{i,j}=\operatorname{Nat}(T_i\star H,\Gamma\star T^{\prime}_j)\)
and \(V_{i,j}(\mu)_{I,R}=\mu_{\Phi I}\gg T^{\prime}_j(R.w)\), where \(I\in A\) and
\(R\in\Phi^{\prime}.\mathrm{RightResolution}(\Gamma\Phi I)\). Write \(N_{i,j}=\ker V_{i,j}\) and
\(N_{i,j,P}=\ker(\mu\mapsto P(V_{i,j}(\mu)))\) for an additive reader \(P\).

\(P:E^{\prime}\to Z\) is additive. \(Q:Z\to Z^{\prime}\) is the additive further reader. Source
precomposition sends \(\mu\) to \((\tau\star H)\gg\mu\); target postcomposition sends it to
\(\mu\gg(\Gamma\star\theta)\). The projection \(\pi_P:G_{i,j}/N_{i,j}\to G_{i,j}/N_{i,j,P}\) and
further projections retain \(\mu\). Lost-class maps are restrictions to \(\ker\pi_P\).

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

universe uA vA uA' vA' uC vC uC' vC' uD vD uD' vD' uE vE uE' vE' uZ vZ uZ' vZ'

variable {A : Type uA} [Category.{vA} A] {A' : Type uA'} [Category.{vA'} A']
  {C : Type uC} [Category.{vC} C] {C' : Type uC'} [Category.{vC'} C']
  {D : Type uD} [Category.{vD} D] {D' : Type uD'} [Category.{vD'} D']
  {E : Type uE} [Category.{vE} E] {E' : Type uE'} [Category.{vE'} E'] [Preadditive E']
  {Z : Type uZ} [Category.{vZ} Z] [Preadditive Z]
  {Z' : Type uZ'} [Category.{vZ'} Z'] [Preadditive Z']
  {W : MorphismProperty C} {W' : MorphismProperty C'}
  {W_A : MorphismProperty A} {W_A' : MorphismProperty A'} [W.ContainsIdentities]
  (Γ : LocalizerMorphism W W') (L : C ⥤ D) (L' : C' ⥤ D')
  [L.IsLocalization W] [L'.IsLocalization W']
  (B : D ⥤ D') (ω : L ⋙ B ≅ Γ.functor ⋙ L')
  (T₀ T T₀₀ : C ⥤ E) (T' T'' : C' ⥤ E')
  [T₀.HasRightDerivedFunctor W] [T.HasRightDerivedFunctor W]
  [T₀₀.HasRightDerivedFunctor W] [T'.HasRightDerivedFunctor W']
  [T''.HasRightDerivedFunctor W'] (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure]
  (h₀ : Φ.Derives T₀) (h : Φ.Derives T) (h₀₀ : Φ.Derives T₀₀)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure]
  (h' : Φ'.Derives T') (h'' : Φ'.Derives T'')
  (P : E' ⥤ Z) [P.Additive] (Q : Z ⥤ Z') [Q.Additive]

include h₀ h h' in
/-- Source precomposition preserves the original model kernel after an additive reader. Applying
that reader to the actual relative source square earns the containment.

Use the common relative data with retained witnesses \(h_{0} h h'\); the local maps and
additional hypotheses have the displayed types.

$$
\forall (\tau : T_{0} \longrightarrow T),\quad \ker(V_{P}^{T,T'}) \le
\ker(V_{P}^{T_{0},T'}).\operatorname{comap} (\ell_{(\tau\star H)})
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderPostreaderSourceCoefficient_modelKernel_le (τ : T₀ ⟶ T) :
    (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker ≤
      (fixedReaderPostreaderModelValuesHom Γ T₀ T' H Φ Φ' P).ker.comap
        (Preadditive.leftComp (Γ.functor ⋙ T') (whiskerRight τ H)) := by
  have hs := fixedReaderPostreaderDerivedCoefficientHom_ker_eq_values
    (Γ := Γ) (L := L) (L' := L') (B := B) (ω := ω) (T := T) (T' := T')
    (H := H) (Φ := Φ) (h := h) (Φ' := Φ') (h' := h') (P := P)
  have ht := fixedReaderPostreaderDerivedCoefficientHom_ker_eq_values
    (Γ := Γ) (L := L) (L' := L') (B := B) (ω := ω) (T := T₀) (T' := T')
    (H := H) (Φ := Φ) (h := h₀) (Φ' := Φ') (h' := h') (P := P)
  rw [← hs, ← ht]
  intro μ hμ
  change whiskerRight (relativeRightDerivedMap Γ L L' B ω H
    (T'.totalRightDerivedUnit L' W') (whiskerRight τ H ≫ μ) Φ h₀
    (T₀.totalRightDerivedUnit L W)) P = 0
  change whiskerRight (relativeRightDerivedMap Γ L L' B ω H
    (T'.totalRightDerivedUnit L' W') μ Φ h (T.totalRightDerivedUnit L W)) P = 0 at hμ
  have hc := relativeRightDerivedMap_source_naturality
    (Γ := Γ) (L := L) (L' := L') (B := B) (ω := ω) (H := H)
    (RF₀ := T₀.totalRightDerived L W) (RF := T.totalRightDerived L W)
    (RF' := T'.totalRightDerived L' W') (α := T.totalRightDerivedUnit L W)
    (α' := T'.totalRightDerivedUnit L' W') (Φ := Φ) (h := h)
    (T₀.totalRightDerivedUnit L W) h₀ τ μ
  ext X
  have hx := congrArg (fun η => P.map (η.app X)) hc
  have hz : P.map ((relativeRightDerivedMap Γ L L' B ω H
      (T'.totalRightDerivedUnit L' W') μ Φ h (T.totalRightDerivedUnit L W)).app X) = 0 := by
    simpa using congrArg (fun η => η.app X) hμ
  exact hx.symm.trans (by rw [NatTrans.comp_app, P.map_comp, hz, Limits.comp_zero])

include h₀ h h' in
/-- The source coefficient map on the original quotient seen by an additive reader. Its
representative is original source precomposition.

Use the common relative data with retained witnesses \(h_{0} h h'\); the local maps and
additional hypotheses have the displayed types.

$$
S(\tau : T_{0} \longrightarrow T)\colon ((T \star H \longrightarrow
\Gamma.\operatorname{functor} \star T') / \ker(V_{P}^{T,T'})) \to_{+} ((T_{0} \star H
\longrightarrow \Gamma.\operatorname{functor} \star T') / \ker(V_{P}^{T_{0},T'}))
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

def fixedReaderPostreaderSourceCoefficientClassMap (τ : T₀ ⟶ T) :
    ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸
      (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker) →+
      ((T₀ ⋙ H ⟶ Γ.functor ⋙ T') ⧸
        (fixedReaderPostreaderModelValuesHom Γ T₀ T' H Φ Φ' P).ker) :=
  QuotientAddGroup.map _ _ (Preadditive.leftComp (Γ.functor ⋙ T') (whiskerRight τ H))
    (fixedReaderPostreaderSourceCoefficient_modelKernel_le (Γ := Γ) (L := L) (L' := L')
      (B := B) (ω := ω) (T₀ := T₀) (T := T) (T' := T') (H := H)
      (Φ := Φ) (h₀ := h₀) (h := h) (Φ' := Φ') (h' := h') (P := P) τ)

include h₀ h h' in
/-- The literal source-precomposed coefficient is retained by the reader quotient map.

Use the common relative data with retained witnesses \(h_{0} h h'\); the local maps and
additional hypotheses have the displayed types.

$$
\forall (\tau : T_{0} \longrightarrow T) (\mu : T \star H \longrightarrow
\Gamma.\operatorname{functor} \star T'),\quad S_{\tau,P}^{T_{0},T,T'} (q_{\ker(V_{P}^{T,T'})} \mu) = q_{\ker(V_{P}^{T_{0},T'})} (\tau\star H \gg \mu)
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderPostreaderSourceCoefficientClassMap_mk (τ : T₀ ⟶ T)
    (μ : T ⋙ H ⟶ Γ.functor ⋙ T') :
    fixedReaderPostreaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ' h' P τ
      (QuotientAddGroup.mk' (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker μ) =
      QuotientAddGroup.mk' (fixedReaderPostreaderModelValuesHom Γ T₀ T' H Φ Φ' P).ker
        (whiskerRight τ H ≫ μ) := rfl

include h h' in
/-- Original source identity induces identity on the additive-reader coefficient quotient.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
S_{(𝟙 T),P}^{T,T,T'} = \mathrm{id}
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderPostreaderSourceCoefficientClassMap_id :
    fixedReaderPostreaderSourceCoefficientClassMap Γ L L' B ω T T T' H Φ h h Φ' h' P
      (𝟙 T) = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  simp [fixedReaderPostreaderSourceCoefficientClassMap]

include h₀ h h₀₀ h' in
/-- The actual order of source precomposition is preserved after an additive reader.

Use the common relative data with retained witnesses \(h_{0} h h_{00} h'\); the local maps and
additional hypotheses have the displayed types.

$$
\forall (\tau : T_{0} \longrightarrow T) (\upsilon : T_{00} \longrightarrow T_{0}),\quad
S_{\upsilon,P}^{T_{00},T_{0},T'}\circ S_{\tau,P}^{T_{0},T,T'} = S_{(\upsilon \gg
\tau),P}^{T_{00},T,T'}
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderPostreaderSourceCoefficientClassMap_comp (τ : T₀ ⟶ T) (υ : T₀₀ ⟶ T₀) :
    (fixedReaderPostreaderSourceCoefficientClassMap Γ L L' B ω T₀₀ T₀ T' H Φ h₀₀ h₀ Φ'
      h' P υ).comp
        (fixedReaderPostreaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ'
          h' P τ) =
      fixedReaderPostreaderSourceCoefficientClassMap Γ L L' B ω T₀₀ T T' H Φ h₀₀ h Φ'
        h' P (υ ≫ τ) := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  simp [fixedReaderPostreaderSourceCoefficientClassMap, Category.assoc]

include h₀ h h' in
/-- Source coefficient maps commute with the projection to the reader quotient.

Use the common relative data with retained witnesses \(h_{0} h h'\); the local maps and
additional hypotheses have the displayed types.

$$
\forall (\tau : T_{0} \longrightarrow T),\quad \pi_{P}^{T_{0},T'}\circ S_{\tau}^{T_{0},T,T'} =
S_{\tau,P}^{T_{0},T,T'}\circ \pi_{P}^{T,T'}
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderSourceCoefficientClassMap_projection (τ : T₀ ⟶ T) :
    (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T₀ T' H Φ h₀ Φ' h' P).comp
        (fixedReaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ' h' τ) =
      (fixedReaderPostreaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ'
        h' P τ).comp
          (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P) := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  rfl

include h₀ h h' in
/-- Original source maps commute with the quotient from a reader to a further reader.

Use the common relative data with retained witnesses \(h_{0} h h'\); the local maps and
additional hypotheses have the displayed types.

$$
\forall (\tau : T_{0} \longrightarrow T),\quad \pi_{P,Q}^{T_{0},T'}\circ S_{\tau,P}^{T_{0},T,T'}
= S_{\tau,(P \star Q)}^{T_{0},T,T'}\circ \pi_{P,Q}^{T,T'}
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderPostreaderSourceCoefficientClassMap_furtherProjection (τ : T₀ ⟶ T) :
    (fixedReaderFurtherCoefficientClassProjection Γ T₀ T' H Φ Φ' P Q).comp
        (fixedReaderPostreaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ'
          h' P τ) =
      (fixedReaderPostreaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ'
        h' (P ⋙ Q) τ).comp
          (fixedReaderFurtherCoefficientClassProjection Γ T T' H Φ Φ' P Q) := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  rfl

include h₀ h h' h'' in
/-- The actual source and target quotient maps commute after any additive reader.

Use the common relative data with retained witnesses \(h_{0} h h' h''\); the local maps and
additional hypotheses have the displayed types.

$$
\forall (\tau : T_{0} \longrightarrow T) (\theta : T' \longrightarrow T''),\quad
J_{\theta,P}^{T_{0},T',T''}\circ S_{\tau,P}^{T_{0},T,T'} = S_{\tau,P}^{T_{0},T,T''}\circ
J_{\theta,P}^{T,T',T''}
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderPostreaderSourceTargetCoefficientClass_interchange
    (τ : T₀ ⟶ T) (θ : T' ⟶ T'') :
    (fixedReaderPostreaderTargetCoefficientClassMap Γ L L' B ω T₀ T' T'' H Φ h₀ Φ'
      h' h'' P θ).comp
        (fixedReaderPostreaderSourceCoefficientClassMap Γ L L' B ω T₀ T T' H Φ h₀ h Φ'
          h' P τ) =
      (fixedReaderPostreaderSourceCoefficientClassMap Γ L L' B ω T₀ T T'' H Φ h₀ h Φ'
        h'' P τ).comp
          (fixedReaderPostreaderTargetCoefficientClassMap Γ L L' B ω T T' T'' H Φ h Φ'
            h' h'' P θ) := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  simp only [AddMonoidHom.comp_apply, fixedReaderPostreaderSourceCoefficientClassMap_mk,
    fixedReaderPostreaderTargetCoefficientClassMap_mk]
  exact congrArg (QuotientAddGroup.mk'
    (fixedReaderPostreaderModelValuesHom Γ T₀ T'' H Φ Φ' P).ker)
    (Category.assoc (whiskerRight τ H) μ (whiskerLeft Γ.functor θ))

end CategoryTheory.Functor
