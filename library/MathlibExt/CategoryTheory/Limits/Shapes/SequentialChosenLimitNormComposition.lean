/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.NormCompositionSequenceMaps
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeLimitNormTransport
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodNormComposition

/-!
# Actual chosen-limit norm factorization and its natural six-term sequence

The two finite norms of an actual limit endomorphism multiply to its longer
norm. Identity coefficient squares give native kernel and cokernel charts
between that actual norm and the composite. The composition snake sequence
is exact without exactness of the limit functor. Original diagram coefficients
commuting with the endomorphisms give morphisms of all four adjacent rows.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Abelian

universe uJ vJ uC vC

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

section Identity

variable {C : Type uC} [Category.{vC} C] [Preadditive C]

/-- **The actual finite norm of the identity is its integer multiple.**
Let \(C\) be preadditive, \(M\in C\), and \(d,k\in\mathbb N\).
For the existing finite norm \(N_d^k(t)=\sum_{j<k}t^{dj}\),
\[N_d^k(1_M)=k\,1_M.\]
Every actual endomorphism power is identity. This requires neither a positive
period nor a scalar ring, exactness, or a chosen norm model.

Source: derived here.
-/
theorem normMap_identity {M : C} (d k : ℕ) :
    normMap (𝟙 M) d k = k • 𝟙 M := by
  rw [normMap_as_sum]
  have h : ∀ j : ℕ, ((End.of (𝟙 M)) ^ (d * j)).asHom = 𝟙 M := by
    intro j
    change ((1 : End M) ^ (d * j)).asHom = 𝟙 M
    simpa only [one_pow]
  simp only [h, Finset.sum_const, Finset.card_range]

end Identity

variable {J : Type uJ} [Category.{vJ} J]
  {C : Type uC} [Category.{vC} C] [Abelian C] [HasLimitsOfShape J C]

/-- **The two actual chosen-limit norms multiply to the longer finite norm.**
Let \(J\) be a category, \(C\) abelian with limits of shape \(J\),
\(A:J\to C\), \(\theta:A\to A\), and \(d,k,l\in\mathbb N\).
On the actual chosen object \(\lim A\), put \(t=\lim(\theta)\). Then
\[N_d^{kl}(t)=N_d^k(t);N_{dk}^l(t).\]
This is the existing norm factorization on the actual limit endomorphism.
No exactness of limits or invertibility of a norm is assumed.

Source: derived here.
-/
theorem chosenLimitNorm_factorization {A : J ⥤ C} (θ : A ⟶ A) (d k l : ℕ) :
    normMap (limMap θ) d (k * l) =
      normMap (limMap θ) d k ≫ normMap (limMap θ) (d * k) l :=
  normMap_comp (limMap θ) d k l

/-- **The actual longer norm has the constructed composite-kernel chart.**
Let \(J\) be a category, \(C\) abelian with \(J\)-limits, \(A:J\to C\),
\(\theta:A\to A\), and \(d,k,l\in\mathbb N\). Put
\(a=N_d^k(\lim\theta)\), \(b=N_{dk}^l(\lim\theta)\). The actual
identity coefficient square constructs
\[\ker N_d^{kl}(\lim\theta)\simeq\ker(a;b).\]
The forward map is the native kernel map induced by the two identity arrows,
with commutativity earned from the norm equation.

Source: derived here.
-/
def chosenLimitNormKernelIso {A : J ⥤ C} (θ : A ⟶ A) (d k l : ℕ) :
    kernel (normMap (limMap θ) d (k * l)) ≅
      kernel (normMap (limMap θ) d k ≫ normMap (limMap θ) (d * k) l) :=
  asIso (kernel.map (normMap (limMap θ) d (k * l))
    (normMap (limMap θ) d k ≫ normMap (limMap θ) (d * k) l) (𝟙 _) (𝟙 _)
    (by simp only [Category.comp_id, Category.id_comp, normMap_comp]))

/-- **The actual longer norm has the constructed composite-cokernel chart.**
Let \(J\) be a category and \(C\) abelian with its chosen \(J\)-limits.
For \(A:J\to C\), \(\theta:A\to A\), and \(d,k,l\in\mathbb N\),
write \(a=N_d^k(\lim\theta)\), \(b=N_{dk}^l(\lim\theta)\). Then
\[\operatorname{coker}N_d^{kl}(\lim\theta)\simeq\operatorname{coker}(a;b).\]
The existing native cokernel map of the earned identity square supplies the
actual isomorphism; no intended cokernel comparison is a hypothesis.

Source: derived here.
-/
def chosenLimitNormCokernelIso {A : J ⥤ C} (θ : A ⟶ A) (d k l : ℕ) :
    cokernel (normMap (limMap θ) d (k * l)) ≅
      cokernel (normMap (limMap θ) d k ≫ normMap (limMap θ) (d * k) l) :=
  asIso (cokernel.map (normMap (limMap θ) d (k * l))
    (normMap (limMap θ) d k ≫ normMap (limMap θ) (d * k) l) (𝟙 _) (𝟙 _)
    (by simp only [Category.comp_id, Category.id_comp, normMap_comp]))

/-- **The actual norm-kernel chart retains the chosen kernel inclusion.**
For a diagram \(A:J\to C\) in an abelian category with \(J\)-limits,
\(\theta:A\to A\), and \(d,k,l\in\mathbb N\), the chart above satisfies
\[K.\mathrm{hom};\iota_{a;b}=\iota_{N_d^{kl}(\lim\theta)}.\]
Thus its forward map preserves the original chosen-limit coordinate.

Source: derived here.
-/
theorem chosenLimitNormKernelIso_inclusion {A : J ⥤ C}
    (θ : A ⟶ A) (d k l : ℕ) :
    (chosenLimitNormKernelIso θ d k l).hom ≫
        kernel.ι (normMap (limMap θ) d k ≫ normMap (limMap θ) (d * k) l) =
      kernel.ι (normMap (limMap θ) d (k * l)) := by
  change kernel.map _ _ (𝟙 _) (𝟙 _) _ ≫ kernel.ι _ = kernel.ι _
  simp only [kernel.map, kernel.lift_ι, Category.comp_id]

/-- **The actual norm-cokernel chart retains the original quotient projection.**
Let \(J\) be a category, \(C\) abelian with \(J\)-limits, \(A:J\to C\),
\(\theta:A\to A\), and \(d,k,l\in\mathbb N\). For
\(a=N_d^k(\lim\theta),b=N_{dk}^l(\lim\theta)\),
the constructed chart satisfies
\[\pi_{N_d^{kl}(\lim\theta)};Q.\mathrm{hom}=\pi_{a;b}.\]
The original quotient class therefore maps through the actual norm equation.

Source: derived here.
-/
theorem chosenLimitNormCokernelIso_projection {A : J ⥤ C}
    (θ : A ⟶ A) (d k l : ℕ) :
    cokernel.π (normMap (limMap θ) d (k * l)) ≫
        (chosenLimitNormCokernelIso θ d k l).hom =
      cokernel.π (normMap (limMap θ) d k ≫ normMap (limMap θ) (d * k) l) := by
  change cokernel.π _ ≫ cokernel.map _ _ (𝟙 _) (𝟙 _) _ = cokernel.π _
  simp only [cokernel.map, cokernel.π_desc, Category.id_comp]

/-- **The actual chosen-limit norm factorization has an exact six-term sequence.**
Let \(J\) be a category, \(C\) abelian with \(J\)-limits,
\(A:J\to C\), \(\theta:A\to A\), and \(d,k,l\in\mathbb N\).
For \(a=N_d^k(\lim\theta)\), \(b=N_{dk}^l(\lim\theta)\), the sequence
\[0\to\ker a\to\ker(ab)\to\ker b
 \xrightarrow{\iota_b;\pi_a}\operatorname{coker}a
 \to\operatorname{coker}(ab)\to\operatorname{coker}b\to0\]
has all four adjacent exact rows, monic first map and epic last map.
The preceding charts identify its middle kernel and cokernel with the actual
longer norm. No exactness of the limit functor or zero-norm premise is required.

Source: derived here.
-/
theorem chosenLimitNorm_sixTerm_exact {A : J ⥤ C} (θ : A ⟶ A) (d k l : ℕ) :
    let a := normMap (limMap θ) d k
    let b := normMap (limMap θ) (d * k) l
    (normCompositeKernelRow a b).Exact ∧
      (normCompositeFirstObstructionRow a b).Exact ∧
      (normCompositeSecondObstructionRow a b).Exact ∧
      (normCompositeCokernelRow a b).Exact ∧
      Mono (normCompositeKernelInclusion a b) ∧
      Epi (normCompositeCokernelProjection a b) := by
  exact ⟨normCompositeKernelRow_exact _ _, normCompositeFirstObstructionRow_exact _ _,
    normCompositeSecondObstructionRow_exact _ _, normCompositeCokernelRow_exact _ _,
    normCompositeKernelInclusion_mono _ _, normCompositeCokernelProjection_epi _ _⟩

section Coefficients

variable {A B : J ⥤ C} (θ : A ⟶ A) (ψ : B ⟶ B) (ζ : A ⟶ B)
  (hζ : θ ≫ ζ = ζ ≫ ψ) (d k l : ℕ)

/-- **An actual diagram coefficient gives the chosen-limit norm kernel-row map.**
Let \(J\) be a category, \(C\) abelian with \(J\)-limits, \(A,B:J\to C\),
\(\theta:A\to A\), \(\psi:B\to B\), and \(\zeta:A\to B\) satisfy
\(\theta;\zeta=\zeta;\psi\). For \(d,k,l\in\mathbb N\), the actual
coefficient \(\lim\zeta\) gives a morphism between the kernel rows of
\(N_d^k(\lim\theta),N_{dk}^l(\lim\theta)\) and their \(\psi\)-counterparts.
Both factor squares are earned by the published chosen-limit norm naturality.

Source: derived here.
-/
def chosenLimitNormKernelRowHom :
    normCompositeKernelRow (normMap (limMap θ) d k) (normMap (limMap θ) (d * k) l) ⟶
      normCompositeKernelRow (normMap (limMap ψ) d k) (normMap (limMap ψ) (d * k) l) :=
  normCompositeKernelRowHom _ _ _ _ (limMap ζ) (limMap ζ) (limMap ζ)
    (limMap_normMap_naturality θ ψ ζ hζ d k)
    (limMap_normMap_naturality θ ψ ζ hζ (d * k) l)

/-- **The actual diagram coefficient transports the first norm-obstruction row.**
For a category \(J\), abelian \(C\) with \(J\)-limits, diagrams \(A,B\),
endomorphisms \(\theta,\psi\), and \(\zeta:A\to B\) satisfying their
original square, \(\lim\zeta\) gives the morphism
\[[\ker(ab)\to\ker b\to\operatorname{coker}a]
 \longrightarrow[\ker(a'b')\to\ker b'\to\operatorname{coker}a'],\]
where \(a=N_d^k(\lim\theta),b=N_{dk}^l(\lim\theta)\), and primes use
\(\psi\). The positive connecting square retains the actual limit coefficient.

Source: derived here.
-/
def chosenLimitNormFirstObstructionRowHom :
    normCompositeFirstObstructionRow (normMap (limMap θ) d k)
        (normMap (limMap θ) (d * k) l) ⟶
      normCompositeFirstObstructionRow (normMap (limMap ψ) d k)
        (normMap (limMap ψ) (d * k) l) :=
  normCompositeFirstObstructionRowHom _ _ _ _ (limMap ζ) (limMap ζ) (limMap ζ)
    (limMap_normMap_naturality θ ψ ζ hζ d k)
    (limMap_normMap_naturality θ ψ ζ hζ (d * k) l)

/-- **The original diagram square transports the second norm-obstruction row.**
Let \(J\) be a category, \(C\) abelian with \(J\)-limits, \(A,B:J\to C\),
\(\theta:A\to A\), \(\psi:B\to B\), and \(\zeta:A\to B\) satisfy
\(\theta;\zeta=\zeta;\psi\). Let \(d,k,l\in\mathbb N\) and set
\(a=N_d^k(\lim\theta),b=N_{dk}^l(\lim\theta)\). The actual coefficient
maps \([\ker b\to\operatorname{coker}a\to\operatorname{coker}(ab)]\)
to its \(\psi\)-counterpart. Native kernel and quotient maps supply all
components; no obstruction square is an additional assumption.

Source: derived here.
-/
def chosenLimitNormSecondObstructionRowHom :
    normCompositeSecondObstructionRow (normMap (limMap θ) d k)
        (normMap (limMap θ) (d * k) l) ⟶
      normCompositeSecondObstructionRow (normMap (limMap ψ) d k)
        (normMap (limMap ψ) (d * k) l) :=
  normCompositeSecondObstructionRowHom _ _ _ _ (limMap ζ) (limMap ζ) (limMap ζ)
    (limMap_normMap_naturality θ ψ ζ hζ d k)
    (limMap_normMap_naturality θ ψ ζ hζ (d * k) l)

/-- **The actual diagram coefficient transports the final norm quotient row.**
Let \(J\) be a category, \(C\) abelian with \(J\)-limits, \(A,B:J\to C\),
\(\theta:A\to A\), \(\psi:B\to B\), and \(\zeta:A\to B\) satisfy
\(\theta;\zeta=\zeta;\psi\). For \(d,k,l\in\mathbb N\), the actual
coefficient gives a morphism of the final quotient rows
\([\operatorname{coker}a\to\operatorname{coker}(ab)\to\operatorname{coker}b]\),
with \(a=N_d^k(\lim\theta),b=N_{dk}^l(\lim\theta)\) and target from \(\psi\).
All components are the native cokernel maps induced by \(\lim\zeta\).

Source: derived here.
-/
def chosenLimitNormCokernelRowHom :
    normCompositeCokernelRow (normMap (limMap θ) d k) (normMap (limMap θ) (d * k) l) ⟶
      normCompositeCokernelRow (normMap (limMap ψ) d k) (normMap (limMap ψ) (d * k) l) :=
  normCompositeCokernelRowHom _ _ _ _ (limMap ζ) (limMap ζ) (limMap ζ)
    (limMap_normMap_naturality θ ψ ζ hζ d k)
    (limMap_normMap_naturality θ ψ ζ hζ (d * k) l)

end Coefficients

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
