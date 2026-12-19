import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderTargetCoefficientClassMaps
import MathlibExt.CategoryTheory.Functor.Derived.FixedReaderFurtherCoefficientClassProjection
import MathlibExt.CategoryTheory.Functor.Derived.RelativeOriginalCoefficients

/-!
# Target coefficient maps after additive readers

The actual relative target coefficient square remains a square after an additive reader.
It earns containment of the original postreader model kernels and therefore gives a target
map between the original quotients seen by that reader. Faithfulness is unnecessary.

The maps preserve identities and composition. They commute both with the projection from
original classes and with further additive-reader projections. All squares retain the same
original coefficient representatives.


## Common mathematical data and notation

Let \(A,A^{\prime},C,C^{\prime},D,D^{\prime},E,E^{\prime},Z,Z^{\prime}\) be categories with
independent object and morphism universes. \(E^{\prime}\), and each reader target when present,
is preadditive. \(W_A,W_A^{\prime},W,W^{\prime}\) are morphism properties on
\(A,A^{\prime},C,C^{\prime}\), respectively.

\(\Gamma:(C,W)\to(C^{\prime},W^{\prime})\), \(\Phi:(A,W_A)\to(C,W)\), and
\(\Phi^{\prime}:(A^{\prime},W_A^{\prime})\to(C^{\prime},W^{\prime})\) are the original localizer
morphisms. \(T:C\to E\), \(T^{\prime},T^{\prime\prime},T^{\prime\prime\prime}:C^{\prime}\to
E^{\prime}\), and \(H:E\to E^{\prime}\) are the coefficient and postcomposition functors.

\(W\) contains identities; \(L:C\to D\) and \(L^{\prime}:C^{\prime}\to D^{\prime}\) localize
\(W,W^{\prime}\). \(B:D\to D^{\prime}\) and \(\omega:L\star B\cong\Gamma\star L^{\prime}\) are
specified. \(\Phi,\Phi^{\prime}\) are right derivability structures.

Retain the witnesses \(h:\Phi.\mathrm{Derives}(T),\
h^{\prime}:\Phi^{\prime}.\mathrm{Derives}(T^{\prime}),\
h^{\prime\prime}:\Phi^{\prime}.\mathrm{Derives}(T^{\prime\prime}),\
h^{\prime\prime\prime}:\Phi^{\prime}.\mathrm{Derives}(T^{\prime\prime\prime})\). Every named
coefficient functor has its native right-derived functor with respect to its source weak maps.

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
  (T : C ⥤ E) (T' T'' T''' : C' ⥤ E') [T.HasRightDerivedFunctor W]
  [T'.HasRightDerivedFunctor W'] [T''.HasRightDerivedFunctor W']
  [T'''.HasRightDerivedFunctor W'] (H : E ⥤ E')
  (Φ : LocalizerMorphism W_A W) [Φ.IsRightDerivabilityStructure] (h : Φ.Derives T)
  (Φ' : LocalizerMorphism W_A' W') [Φ'.IsRightDerivabilityStructure]
  (h' : Φ'.Derives T') (h'' : Φ'.Derives T'') (h''' : Φ'.Derives T''')
  (P : E' ⥤ Z) [P.Additive] (Q : Z ⥤ Z') [Q.Additive]

include h h' h'' in
/-- The original target transformation preserves the model kernel after any additive reader. The
proof applies that reader to the actual relative derived coefficient square.

Use the common relative data with retained witnesses \(h h' h''\); the local maps and additional
hypotheses have the displayed types.

$$
\forall (\theta : T' \longrightarrow T''),\quad \ker(V_{P}^{T,T'}) \le
\ker(V_{P}^{T,T''}).\operatorname{comap} (r_{(\Gamma.\operatorname{functor}\star \theta)})
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderPostreaderTargetCoefficient_modelKernel_le (θ : T' ⟶ T'') :
    (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker ≤
      (fixedReaderPostreaderModelValuesHom Γ T T'' H Φ Φ' P).ker.comap
        (Preadditive.rightComp (T ⋙ H) (whiskerLeft Γ.functor θ)) := by
  have hs := fixedReaderPostreaderDerivedCoefficientHom_ker_eq_values
    (Γ := Γ) (L := L) (L' := L') (B := B) (ω := ω) (T := T) (T' := T')
    (H := H) (Φ := Φ) (h := h) (Φ' := Φ') (h' := h') (P := P)
  have ht := fixedReaderPostreaderDerivedCoefficientHom_ker_eq_values
    (Γ := Γ) (L := L) (L' := L') (B := B) (ω := ω) (T := T) (T' := T'')
    (H := H) (Φ := Φ) (h := h) (Φ' := Φ') (h' := h'') (P := P)
  rw [← hs, ← ht]
  intro μ hμ
  change whiskerRight (relativeRightDerivedMap Γ L L' B ω H
    (T''.totalRightDerivedUnit L' W') (μ ≫ whiskerLeft Γ.functor θ) Φ h
    (T.totalRightDerivedUnit L W)) P = 0
  change whiskerRight (relativeRightDerivedMap Γ L L' B ω H
    (T'.totalRightDerivedUnit L' W') μ Φ h (T.totalRightDerivedUnit L W)) P = 0 at hμ
  have hc := relativeRightDerivedMap_coefficient_naturality
    (Γ := Γ) (L := L) (L' := L') (B := B) (ω := ω) (H := H)
    (RF := T.totalRightDerived L W) (RF' := T'.totalRightDerived L' W')
    (RF'' := T''.totalRightDerived L' W') (α := T.totalRightDerivedUnit L W)
    (α' := T'.totalRightDerivedUnit L' W') (α'' := T''.totalRightDerivedUnit L' W')
    (Φ := Φ) (h := h) μ θ
  ext X
  have hx := congrArg (fun η => P.map (η.app X)) hc
  have hz : P.map ((relativeRightDerivedMap Γ L L' B ω H
      (T'.totalRightDerivedUnit L' W') μ Φ h (T.totalRightDerivedUnit L W)).app X) = 0 := by
    simpa using congrArg (fun η => η.app X) hμ
  exact hx.symm.trans (by rw [NatTrans.comp_app, P.map_comp, hz, Limits.zero_comp])

include h h' h'' in
/-- The actual target coefficient map on original coefficient classes seen by an additive reader.
Its input is the original postcomposition map.

Use the common relative data with retained witnesses \(h h' h''\); the local maps and additional
hypotheses have the displayed types.

$$
J(\theta : T' \longrightarrow T'')\colon ((T \star H \longrightarrow
\Gamma.\operatorname{functor} \star T') / \ker(V_{P}^{T,T'})) \to_{+} ((T \star H
\longrightarrow \Gamma.\operatorname{functor} \star T'') / \ker(V_{P}^{T,T''}))
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

def fixedReaderPostreaderTargetCoefficientClassMap (θ : T' ⟶ T'') :
    ((T ⋙ H ⟶ Γ.functor ⋙ T') ⧸
      (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker) →+
      ((T ⋙ H ⟶ Γ.functor ⋙ T'') ⧸
        (fixedReaderPostreaderModelValuesHom Γ T T'' H Φ Φ' P).ker) :=
  QuotientAddGroup.map _ _ (Preadditive.rightComp (T ⋙ H) (whiskerLeft Γ.functor θ))
    (fixedReaderPostreaderTargetCoefficient_modelKernel_le (Γ := Γ) (L := L) (L' := L')
      (B := B) (ω := ω) (T := T) (T' := T') (T'' := T'') (H := H)
      (Φ := Φ) (h := h) (Φ' := Φ') (h' := h') (h'' := h'') (P := P) θ)

include h h' h'' in
/-- The postreader target quotient map retains the original postcomposed representative.

Use the common relative data with retained witnesses \(h h' h''\); the local maps and additional
hypotheses have the displayed types.

$$
\forall (\theta : T' \longrightarrow T'') (\mu : T \star H \longrightarrow
\Gamma.\operatorname{functor} \star T'),\quad J_{\theta,P}^{T,T',T''} (q_{\ker(V_{P}^{T,T'})} \mu) = q_{\ker(V_{P}^{T,T''})} (\mu \gg \Gamma.\operatorname{functor}\star \theta)
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderPostreaderTargetCoefficientClassMap_mk (θ : T' ⟶ T'')
    (μ : T ⋙ H ⟶ Γ.functor ⋙ T') :
    fixedReaderPostreaderTargetCoefficientClassMap Γ L L' B ω T T' T'' H Φ h Φ' h' h'' P θ
      (QuotientAddGroup.mk' (fixedReaderPostreaderModelValuesHom Γ T T' H Φ Φ' P).ker μ) =
      QuotientAddGroup.mk' (fixedReaderPostreaderModelValuesHom Γ T T'' H Φ Φ' P).ker
        (μ ≫ whiskerLeft Γ.functor θ) := rfl

include h h' in
/-- The original target identity acts as the identity on the reader quotient.

Use the common relative data with retained witnesses \(h h'\); the local maps and additional
hypotheses have the displayed types.

$$
J_{(𝟙 T'),P}^{T,T',T'} = \mathrm{id}
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderPostreaderTargetCoefficientClassMap_id :
    fixedReaderPostreaderTargetCoefficientClassMap Γ L L' B ω T T' T' H Φ h Φ' h' h' P
      (𝟙 T') = AddMonoidHom.id _ := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  simp [fixedReaderPostreaderTargetCoefficientClassMap]

include h h' h'' h''' in
/-- Ordered original target composition is preserved on the additive-reader quotient.

Use the common relative data with retained witnesses \(h h' h'' h'''\); the local maps and
additional hypotheses have the displayed types.

$$
\forall (\theta : T' \longrightarrow T'') (ψ : T'' \longrightarrow T'''),\quad
J_{ψ,P}^{T,T'',T'''}\circ J_{\theta,P}^{T,T',T''} = J_{(\theta \gg ψ),P}^{T,T',T'''}
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderPostreaderTargetCoefficientClassMap_comp (θ : T' ⟶ T'')
    (ψ : T'' ⟶ T''') :
    (fixedReaderPostreaderTargetCoefficientClassMap Γ L L' B ω T T'' T''' H Φ h Φ'
      h'' h''' P ψ).comp
        (fixedReaderPostreaderTargetCoefficientClassMap Γ L L' B ω T T' T'' H Φ h Φ'
          h' h'' P θ) =
      fixedReaderPostreaderTargetCoefficientClassMap Γ L L' B ω T T' T''' H Φ h Φ'
        h' h''' P (θ ≫ ψ) := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  simp [fixedReaderPostreaderTargetCoefficientClassMap, Category.assoc]

include h h' h'' in
/-- Original target coefficient maps commute with forgetting to the additive reader's coefficient
quotient. The two maps have the same original representatives.

Use the common relative data with retained witnesses \(h h' h''\); the local maps and additional
hypotheses have the displayed types.

$$
\forall (\theta : T' \longrightarrow T''),\quad \pi_{P}^{T,T''}\circ J_{\theta}^{T,T',T''} =
J_{\theta,P}^{T,T',T''}\circ \pi_{P}^{T,T'}
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderTargetCoefficientClassMap_projection (θ : T' ⟶ T'') :
    (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T'' H Φ h Φ' h'' P).comp
        (fixedReaderTargetCoefficientClassMap Γ L L' B ω T T' T'' H Φ h Φ' h' h'' θ) =
      (fixedReaderPostreaderTargetCoefficientClassMap Γ L L' B ω T T' T'' H Φ h Φ'
        h' h'' P θ).comp
          (fixedReaderOriginalCoefficientClassProjection Γ L L' B ω T T' H Φ h Φ' h' P) := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  rfl

include h h' h'' in
/-- Target coefficient maps commute with one further additive-reader quotient. This does not require
that either reader detect zero morphisms.

Use the common relative data with retained witnesses \(h h' h''\); the local maps and additional
hypotheses have the displayed types.

$$
\forall (\theta : T' \longrightarrow T''),\quad \pi_{P,Q}^{T,T''}\circ J_{\theta,P}^{T,T',T''} =
J_{\theta,(P \star Q)}^{T,T',T''}\circ \pi_{P,Q}^{T,T'}
$$

Source: native preadditive/quotient maps and the original relative coefficient squares.
-/

theorem fixedReaderPostreaderTargetCoefficientClassMap_furtherProjection (θ : T' ⟶ T'') :
    (fixedReaderFurtherCoefficientClassProjection Γ T T'' H Φ Φ' P Q).comp
        (fixedReaderPostreaderTargetCoefficientClassMap Γ L L' B ω T T' T'' H Φ h Φ'
          h' h'' P θ) =
      (fixedReaderPostreaderTargetCoefficientClassMap Γ L L' B ω T T' T'' H Φ h Φ'
        h' h'' (P ⋙ Q) θ).comp
          (fixedReaderFurtherCoefficientClassProjection Γ T T' H Φ Φ' P Q) := by
  apply AddMonoidHom.ext
  intro x
  refine QuotientAddGroup.induction_on x (fun μ => ?_)
  rfl

end CategoryTheory.Functor
