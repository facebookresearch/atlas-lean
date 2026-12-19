/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCoefficientSnakeNormRefinement

/-!
# The actual monic-norm period-refinement quotient sequence

For the proved relation factorization \(\rho_{dk}=\rho_dN_{d,k}(t)\), native
cokernel maps give
\[
\operatorname{coker}\rho_d\to\operatorname{coker}\rho_{dk}
\to\operatorname{coker}N_{d,k}(t).
\]
The sequence is exact and its last map is epic. If the actual norm is monic,
the first map is monic, so the sequence is short exact. The proof uses actual
module representatives and native cokernel-sequence exactness, not a chosen
quotient presentation or an assumed exactness model.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.NormRefinement

variable {R : Type uR} [Ring R]
  (M N : ModuleCat.{vM} R) (t : M ⟶ M) (d : ℕ) (hd : 0 < d)
  (w : Fin d → (N ⟶ M)) (k : ℕ)

/-- **The actual last norm-refinement quotient projection.** For
\(M,N,t,d,w,k\) with \(d>0\), the proved relation factorization gives
\[
P_{d,k}:\operatorname{coker}\rho_{dk}\to\operatorname{coker}N_{d,k}(t),
\qquad\pi_{dk}P_{d,k}=\pi_N.
\]
The source-pair action is \(\rho_d\), and the coefficient action is identity.

Source: derived here. -/
def refinementNormProjection :
    cokernel (finiteRelation M N t (d * k) (repeatedWord hd w k)) ⟶
      cokernel (normMap t d k) :=
  cokernel.map _ _ (finiteRelation M N t d w) (𝟙 M)
    (by simpa using finiteRelation_repeatedWord M N t d hd w k)

/-- **The actual norm quotient projection retains coefficient representatives.**
For \(M,N,t,d,w,k\),
\[
\pi_{dk}P_{d,k}=\pi_N.
\]

Source: derived here. -/
@[reassoc]
theorem π_refinementNormProjection :
    cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k)) ≫
      refinementNormProjection M N t d hd w k = cokernel.π (normMap t d k) := by
  simpa using cokernel.π_desc
    (finiteRelation M N t (d * k) (repeatedWord hd w k)) _ _

/-- **The actual two refinement quotient maps compose to zero.**
For \(M,N,t,d,w,k\),
\[
Q_{d,k}P_{d,k}=0.
\]

Source: derived here. -/
theorem refinementQuotient_projection_zero :
    refinementQuotientMap M N t d hd w k ≫ refinementNormProjection M N t d hd w k = 0 := by
  apply (cancel_epi (cokernel.π (finiteRelation M N t d w))).1
  rw [← Category.assoc, π_refinementQuotientMap, Category.assoc,
    π_refinementNormProjection, cokernel.condition, comp_zero]

/-- **The original norm-refinement quotient row.** For \(M,N,t,d,w,k\), use
\[
\operatorname{coker}\rho_d\xrightarrow{Q_{d,k}}\operatorname{coker}\rho_{dk}
\xrightarrow{P_{d,k}}\operatorname{coker}N_{d,k}(t).
\]

Source: derived here. -/
def refinementQuotientRow := ShortComplex.mk (refinementQuotientMap M N t d hd w k)
  (refinementNormProjection M N t d hd w k) (refinementQuotient_projection_zero M N t d hd w k)

/-- **Exactness of the actual norm-refinement quotient row.** For
\(M,N,t,d,w,k\),
\[
\operatorname{im}Q_{d,k}=\ker P_{d,k}.
\]
Lift an actual coefficient representative through the native norm cokernel,
then use the original relation quotient. No monicity is needed for exactness.

Source: derived here. -/
theorem refinementQuotientRow_exact : (refinementQuotientRow M N t d hd w k).Exact := by
  apply (ShortComplex.moduleCat_exact_iff (refinementQuotientRow M N t d hd w k)).2
  intro x hx
  obtain ⟨m, hm⟩ := (ModuleCat.epi_iff_surjective
    (cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k)))).1 inferInstance x
  have hπ : (cokernel.π (normMap t d k)).hom m = 0 := by
    have h := congrArg (fun f => f.hom m) (π_refinementNormProjection M N t d hd w k)
    change (refinementNormProjection M N t d hd w k).hom
      ((cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k))).hom m) =
        (cokernel.π (normMap t d k)).hom m at h
    rw [hm, hx] at h
    exact h.symm
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff
    (ShortComplex.cokernelSequence (normMap t d k))).1
      (ShortComplex.cokernelSequence_exact (normMap t d k)) m hπ
  refine ⟨(cokernel.π (finiteRelation M N t d w)).hom y, ?_⟩
  have h := congrArg (fun f => f.hom y) (π_refinementQuotientMap M N t d hd w k)
  change (refinementQuotientMap M N t d hd w k).hom
    ((cokernel.π (finiteRelation M N t d w)).hom y) =
      (cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k))).hom
        ((normMap t d k).hom y) at h
  rw [hy, hm] at h
  exact h

/-- **The actual last norm-refinement quotient map is epic.** For
\(M,N,t,d,w,k\),
\[
\operatorname{Epi}(P_{d,k}).
\]
Every norm-quotient representative is also an actual repeated-relation quotient
representative, through the original coefficient module.

Source: derived here. -/
theorem refinementNormProjection_epi : Epi (refinementNormProjection M N t d hd w k) := by
  apply (ModuleCat.epi_iff_surjective _).2
  intro z
  obtain ⟨m, hm⟩ := (ModuleCat.epi_iff_surjective
    (cokernel.π (normMap t d k))).1 inferInstance z
  refine ⟨(cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k))).hom m, ?_⟩
  have h := congrArg (fun f => f.hom m) (π_refinementNormProjection M N t d hd w k)
  exact h.trans hm

/-- **A monic actual norm makes the first quotient refinement map monic.**
For \(M,N,t,d,w,k\), if \(N_{d,k}(t)\) is monic, then
\[
\operatorname{Mono}(Q_{d,k}).
\]
The proof cancels the actual norm after lifting a zero repeated-relation
quotient representative through its native cokernel sequence.

Source: derived here. -/
theorem refinementQuotientMap_mono [Mono (normMap t d k)] :
    Mono (refinementQuotientMap M N t d hd w k) := by
  apply (ModuleCat.mono_iff_injective _).2
  intro u v h
  obtain ⟨m, hm⟩ := (ModuleCat.epi_iff_surjective
    (cokernel.π (finiteRelation M N t d w))).1 inferInstance (u - v)
  have hπ :
      (cokernel.π (finiteRelation M N t (d * k) (repeatedWord hd w k))).hom
        ((normMap t d k).hom m) = 0 := by
    have hp := congrArg (fun f => f.hom m) (π_refinementQuotientMap M N t d hd w k)
    change (refinementQuotientMap M N t d hd w k).hom
      ((cokernel.π (finiteRelation M N t d w)).hom m) = _ at hp
    rw [hm, map_sub, h, sub_self] at hp
    exact hp.symm
  obtain ⟨p, hp⟩ := (ShortComplex.moduleCat_exact_iff
    (ShortComplex.cokernelSequence
      (finiteRelation M N t (d * k) (repeatedWord hd w k)))).1
      (ShortComplex.cokernelSequence_exact _) ((normMap t d k).hom m) hπ
  rw [finiteRelation_repeatedWord] at hp
  change (normMap t d k).hom ((finiteRelation M N t d w).hom p) =
    (normMap t d k).hom m at hp
  have hpm := (ModuleCat.mono_iff_injective (normMap t d k)).1 inferInstance hp
  have hz : (cokernel.π (finiteRelation M N t d w)).hom m = 0 := by
    rw [← hpm]
    exact congrArg (fun f => f.hom p) (cokernel.condition (finiteRelation M N t d w))
  exact sub_eq_zero.1 (hm.symm.trans hz)

/-- **The actual monic-norm refinement quotient sequence is short exact.**
For \(M,N,t,d,w,k\) with \(d>0\) and monic actual norm,
\[
0\to\operatorname{coker}\rho_d\to\operatorname{coker}\rho_{dk}
\to\operatorname{coker}N_{d,k}(t)\to0.
\]
The first map is the native norm action on coefficient representatives.

Source: derived here. -/
theorem refinementQuotientRow_shortExact [Mono (normMap t d k)] :
    (refinementQuotientRow M N t d hd w k).ShortExact :=
  ShortComplex.ShortExact.mk' (refinementQuotientRow_exact M N t d hd w k)
    (refinementQuotientMap_mono M N t d hd w k) (refinementNormProjection_epi M N t d hd w k)

/-- **The quotient of the actual refinement map is the actual norm quotient.**
Under the monic-norm hypothesis, the earned short exact sequence gives
\[
\operatorname{coker}Q_{d,k}\cong\operatorname{coker}N_{d,k}(t).
\]
Both objects are the original native chosen cokernels.

Source: derived here. -/
def refinementMapCokernelIso [Mono (normMap t d k)] :
    cokernel (refinementQuotientMap M N t d hd w k) ≅ cokernel (normMap t d k) :=
  (cokernelIsCokernel (refinementQuotientMap M N t d hd w k)).coconePointUniqueUpToIso
    (refinementQuotientRow_shortExact M N t d hd w k).gIsCokernel

end CategoryTheory.Limits.PeriodicGeneral.NormRefinement
