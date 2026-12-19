/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialChosenLimitNormComposition
public import MathlibExt.CategoryTheory.Limits.Shapes.ChosenLimitPreDiagramCoefficients
public import Mathlib.CategoryTheory.Limits.Final

/-!
# Actual norm sequences under initial reindexing

The native limit.pre coefficient intertwines the original and reindexed
limit endomorphisms. Finite norms therefore give four actual coefficient
row maps. Initiality makes the existing pre coefficient an isomorphism,
so all four maps become isomorphisms without expected models or exact
limit-functor hypotheses.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor

universe uJ vJ uK vK uC vC

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {J : Type uJ} [Category.{vJ} J] {K : Type uK} [Category.{vK} K]
  {C : Type uC} [Category.{vC} C] [Abelian C]
  (E : K ⥤ J) (A : J ⥤ C) [HasLimit A] [HasLimit (E ⋙ A)]
  (θ : A ⟶ A) (d k l : ℕ)

/-- **The native pre coefficient intertwines the actual reindexed limit endomorphism.**
Let \(J,K\) be categories, \(C\) abelian, \(E:K\to J\), \(A:J\to C\),
\(\theta:A\to A\), and assume the two displayed diagrams have limits.
The native coefficient \(p:\lim A\to\lim(EA)\) satisfies
\[\lim(\theta);p=p;\lim(E\theta).\]
Actual limit projections and the unchanged component \(\theta_{E(k)}\)
prove the equality, with no initiality or limit-preservation hypothesis.

Source: derived here.
-/
theorem chosenLimitPre_endomorphism :
    limMap θ ≫ limit.pre A E = limit.pre A E ≫ limMap (whiskerLeft E θ) :=
  limit_pre_diagram_coefficient E θ

/-- **The actual reindexing coefficient intertwines every finite norm.**
For \(J,K,C,E,A,\theta\) with the two actual limits as above, and
\(d,k\in\mathbb N\),
\[N_d^k(\lim\theta);p=p;N_d^k(\lim(E\theta)).\]
The proved endomorphism square supplies the existing norm naturality theorem.
No finite-period or expected norm-comparison premise is used.

Source: derived here.
-/
theorem chosenLimitPre_norm_square :
    normMap (limMap θ) d k ≫ limit.pre A E =
      limit.pre A E ≫ normMap (limMap (whiskerLeft E θ)) d k :=
  normMap_naturality _ _ _ (chosenLimitPre_endomorphism E A θ) d k

/-- **The actual native pre coefficient gives the norm kernel-row reindexing map.**
Let \(J,K\) be categories, \(C\) abelian, \(E:K\to J\), \(A:J\to C\),
\(\theta:A\to A\), and the two diagrams have limits. For \(d,k,l\in\mathbb N\),
put \(a=N_d^k(\lim\theta),b=N_{dk}^l(\lim\theta)\), and let primes use
\(\lim(E\theta)\). The actual coefficient gives
\[[\ker a\to\ker(ab)\to\ker b]\longrightarrow[\ker a'\to\ker(a'b')\to\ker b'].\]
The two original norm squares earn this native row morphism.

Source: derived here.
-/
def chosenLimitPreKernelRowHom :
    normCompositeKernelRow (normMap (limMap θ) d k) (normMap (limMap θ) (d * k) l) ⟶
      normCompositeKernelRow (normMap (limMap (whiskerLeft E θ)) d k)
        (normMap (limMap (whiskerLeft E θ)) (d * k) l) :=
  normCompositeKernelRowHom _ _ _ _ (limit.pre A E) (limit.pre A E) (limit.pre A E)
    (chosenLimitPre_norm_square E A θ d k) (chosenLimitPre_norm_square E A θ (d * k) l)

/-- **The actual native pre coefficient gives the first obstruction-row reindexing map.**
For a category pair \(J,K\), abelian \(C\), \(E:K\to J\), diagrams \(A,EA\)
with limits, \(\theta:A\to A\), and \(d,k,l\in\mathbb N\), the actual map is
\[[\ker(ab)\to\ker b\to\operatorname{coker}a]
 \longrightarrow[\ker(a'b')\to\ker b'\to\operatorname{coker}a'],\]
where \(a=N_d^k(\lim\theta),b=N_{dk}^l(\lim\theta)\), and primes use
\(\lim(E\theta)\). The positive connecting square retains the actual pre coefficient.

Source: derived here.
-/
def chosenLimitPreFirstObstructionRowHom :
    normCompositeFirstObstructionRow (normMap (limMap θ) d k)
        (normMap (limMap θ) (d * k) l) ⟶
      normCompositeFirstObstructionRow (normMap (limMap (whiskerLeft E θ)) d k)
        (normMap (limMap (whiskerLeft E θ)) (d * k) l) :=
  normCompositeFirstObstructionRowHom _ _ _ _ (limit.pre A E) (limit.pre A E) (limit.pre A E)
    (chosenLimitPre_norm_square E A θ d k) (chosenLimitPre_norm_square E A θ (d * k) l)

/-- **The actual native pre coefficient gives the second obstruction-row reindexing map.**
Let \(J,K\) be categories, \(C\) abelian, \(E:K\to J\), \(A:J\to C\),
\(\theta:A\to A\), and both limits exist. For \(d,k,l\in\mathbb N\),
the actual finite norm maps give
\[[\ker b\to\operatorname{coker}a\to\operatorname{coker}(ab)]
 \longrightarrow[\ker b'\to\operatorname{coker}a'\to\operatorname{coker}(a'b')].\]
Here \(a=N_d^k(\lim\theta),b=N_{dk}^l(\lim\theta)\), and primes use
\(\lim(E\theta)\). No result-level comparison square is assumed.

Source: derived here.
-/
def chosenLimitPreSecondObstructionRowHom :
    normCompositeSecondObstructionRow (normMap (limMap θ) d k)
        (normMap (limMap θ) (d * k) l) ⟶
      normCompositeSecondObstructionRow (normMap (limMap (whiskerLeft E θ)) d k)
        (normMap (limMap (whiskerLeft E θ)) (d * k) l) :=
  normCompositeSecondObstructionRowHom _ _ _ _
    (limit.pre A E) (limit.pre A E) (limit.pre A E)
    (chosenLimitPre_norm_square E A θ d k) (chosenLimitPre_norm_square E A θ (d * k) l)

/-- **The actual native pre coefficient gives the final norm quotient-row reindexing map.**
For \(J,K,C,E,A,\theta\) with both actual limits and \(C\) abelian,
let \(d,k,l\in\mathbb N\), \(a=N_d^k(\lim\theta),b=N_{dk}^l(\lim\theta)\),
and let primes use \(\lim(E\theta)\). The native pre coefficient gives
\[[\operatorname{coker}a\to\operatorname{coker}(ab)\to\operatorname{coker}b]
 \longrightarrow[\operatorname{coker}a'\to\operatorname{coker}(a'b')\to\operatorname{coker}b'].\]
All components use the actual original coefficient map and the two proved norm squares.

Source: derived here.
-/
def chosenLimitPreCokernelRowHom :
    normCompositeCokernelRow (normMap (limMap θ) d k) (normMap (limMap θ) (d * k) l) ⟶
      normCompositeCokernelRow (normMap (limMap (whiskerLeft E θ)) d k)
        (normMap (limMap (whiskerLeft E θ)) (d * k) l) :=
  normCompositeCokernelRowHom _ _ _ _ (limit.pre A E) (limit.pre A E) (limit.pre A E)
    (chosenLimitPre_norm_square E A θ d k) (chosenLimitPre_norm_square E A θ (d * k) l)

/-- **Initiality earns isomorphisms for all four actual reindexed norm rows.**
Let \(J,K\) be categories, \(C\) abelian, \(E:K\to J\) initial,
\(A:J\to C\), \(\theta:A\to A\), and the displayed limits exist.
For \(d,k,l\in\mathbb N\), all four constructed native norm-row maps are
isomorphisms. The native initial-functor theorem makes the actual pre map an
isomorphism; the original coefficient-row criterion then applies to that map.
No expected limit or norm-sequence isomorphism is a hypothesis.

Source: derived here.
-/
theorem chosenLimitPre_allRows_isIso [E.Initial] :
    IsIso (chosenLimitPreKernelRowHom E A θ d k l) ∧
      IsIso (chosenLimitPreFirstObstructionRowHom E A θ d k l) ∧
      IsIso (chosenLimitPreSecondObstructionRowHom E A θ d k l) ∧
      IsIso (chosenLimitPreCokernelRowHom E A θ d k l) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold chosenLimitPreKernelRowHom
    exact normCompositeKernelRowHom_isIso _ _ _ _ _ _ _ _ _
  · unfold chosenLimitPreFirstObstructionRowHom
    exact normCompositeFirstObstructionRowHom_isIso _ _ _ _ _ _ _ _ _
  · unfold chosenLimitPreSecondObstructionRowHom
    exact normCompositeSecondObstructionRowHom_isIso _ _ _ _ _ _ _ _ _
  · unfold chosenLimitPreCokernelRowHom
    exact normCompositeCokernelRowHom_isIso _ _ _ _ _ _ _ _ _

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
