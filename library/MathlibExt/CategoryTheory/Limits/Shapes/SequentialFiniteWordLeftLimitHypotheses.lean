/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialFiniteWordResidualQuotient
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPeriodTwoPolynomialModel

/-!
# Homogeneous left-limit hypotheses for coefficient submodules and pairs

A genuine endomorphism intertwiner gives a map of the original homogeneous
left towers. If it is monic, zero of the target chosen limit implies zero of
the source chosen limit. For the actual pair module with the diagonal
endomorphism, two zero homogeneous left limits imply zero of the pair limit.

These statements prove the hypotheses used by polynomial coefficient
examples. They do not replace them by finite generation, nilpotence, or a
proposed finite relation-kernel isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR vM

namespace CategoryTheory.Limits.PeriodicGeneral.FiniteExact

variable {R : Type uR} [Ring R]

/-- **An actual homogeneous left-tower intertwiner.** For \(R\)-modules
\(M,N\), endomorphisms \(t,u\), and \(a:M\to N\) with \(ta=au\), use
\[
T(a):T(M,t)\to T(N,u),\qquad T(a)_n=a.
\]
These are the original native inverse-sequence towers.

Source: derived here. -/
def leftTowerIntertwiner {M N : ModuleCat.{vM} R} (t : M ⟶ M) (u : N ⟶ N)
    (a : M ⟶ N) (ha : t ≫ a = a ≫ u) :
    PeriodTwo.leftTower M t ⟶ PeriodTwo.leftTower N u :=
  NatTrans.ofOpSequence (fun _ => a) (fun _ => ha)

/-- **A monic intertwiner reflects zero of the actual homogeneous limit.**
For \(ta=au\) and monic \(a:M\to N\), if the original chosen limit of
\(T(N,u)\) is zero, then
\[
\lim T(M,t)=0.
\]
Monicity of the induced limit map is proved from the actual limit projections.

Source: derived here. -/
theorem leftLimit_isZero_of_mono_intertwiner {M N : ModuleCat.{vM} R}
    (t : M ⟶ M) (u : N ⟶ N) (a : M ⟶ N) [Mono a]
    (ha : t ≫ a = a ≫ u) (hN : IsZero (limit (PeriodTwo.leftTower N u))) :
    IsZero (limit (PeriodTwo.leftTower M t)) := by
  let α := leftTowerIntertwiner t u a ha
  letI : Mono (limMap α) := by
    constructor
    intro Z f g h
    apply limit.hom_ext
    intro j
    apply (cancel_mono a).1
    simpa [Category.assoc, α, leftTowerIntertwiner] using
      congrArg (fun q => q ≫ limit.π (PeriodTwo.leftTower N u) j) h
  exact IsZero.of_mono (limMap α) hN

/-- **The diagonal pair homogeneous limit is zero.** Let \(M,N\) be
\(R\)-modules with endomorphisms \(t,u\). If the actual homogeneous left
limits of both are zero, then
\[
\lim T(M\times N,\operatorname{diag}(t,u))=0.
\]
The proof uses the two original pair projections and their actual tower maps.

Source: derived here. -/
theorem leftLimit_pair_isZero (M N : ModuleCat.{vM} R) (t : M ⟶ M) (u : N ⟶ N)
    (hM : IsZero (limit (PeriodTwo.leftTower M t)))
    (hN : IsZero (limit (PeriodTwo.leftTower N u))) :
    IsZero (limit (PeriodTwo.leftTower (PeriodTwo.middle M N) (PeriodTwo.pairMap t u))) := by
  let T := PeriodTwo.leftTower (PeriodTwo.middle M N) (PeriodTwo.pairMap t u)
  have hf : PeriodTwo.pairMap t u ≫ PeriodTwo.first M N = PeriodTwo.first M N ≫ t := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  have hg : PeriodTwo.pairMap t u ≫ PeriodTwo.second M N = PeriodTwo.second M N ≫ u := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  let α := leftTowerIntertwiner (PeriodTwo.pairMap t u) t (PeriodTwo.first M N) hf
  let β := leftTowerIntertwiner (PeriodTwo.pairMap t u) u (PeriodTwo.second M N) hg
  have hα : limMap α = 0 := hM.eq_of_tgt _ _
  have hβ : limMap β = 0 := hN.eq_of_tgt _ _
  apply (IsZero.iff_id_eq_zero (limit T)).2
  apply limit.hom_ext
  intro j
  simp only [Category.id_comp, zero_comp]
  have hfirst : limit.π T j ≫ PeriodTwo.first M N = 0 := by
    simpa [Category.assoc, T, α, leftTowerIntertwiner] using
      congrArg (fun q => q ≫ limit.π (PeriodTwo.leftTower M t) j) hα
  have hsecond : limit.π T j ≫ PeriodTwo.second M N = 0 := by
    simpa [Category.assoc, T, β, leftTowerIntertwiner] using
      congrArg (fun q => q ≫ limit.π (PeriodTwo.leftTower N u) j) hβ
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx := congrArg (fun q => q.hom x) hfirst
  have hy := congrArg (fun q => q.hom x) hsecond
  change ((limit.π T j).hom x).1 = 0 at hx
  change ((limit.π T j).hom x).2 = 0 at hy
  exact Prod.ext hx hy

end CategoryTheory.Limits.PeriodicGeneral.FiniteExact
