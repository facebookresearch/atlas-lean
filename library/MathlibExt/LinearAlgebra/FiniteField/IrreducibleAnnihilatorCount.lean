/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.FieldTheory.Finiteness

/-!
# Matrices annihilated by a fixed irreducible polynomial

An action of the residue field on the underlying vector space is determined by what the
residue of the polynomial variable does. Counting choices of coordinates for that action
gives the quotient of two general linear group orders.
-/

namespace Matrix.IrreducibleAnnihilator

open Module Polynomial

variable {K E V : Type*} [Field K] [Field E] [Algebra K E] [AddCommGroup V] [Module K V]

private noncomputable def rootEquiv (f : K[X]) :
    {a : End K V // aeval a f = 0} ≃ (AdjoinRoot f →ₐ[K] End K V) where
  toFun a := Ideal.Quotient.liftₐ _ (aeval a.val) (by
    intro p hp
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hp
    rw [map_mul, a.prop, zero_mul])
  invFun ρ := ⟨ρ (AdjoinRoot.root f), by
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]⟩
  left_inv a := Subtype.ext (by change aeval a.val X = a.val; exact aeval_X ..)
  right_inv ρ := AdjoinRoot.algHom_ext (by change aeval (ρ (AdjoinRoot.root f)) X = _; rw [aeval_X])

private abbrev Space (E : Type*) (m : ℕ) := Fin m → E
private abbrev Chart (K E V : Type*) [Field K] [Field E] [Algebra K E] [AddCommGroup V]
    [Module K V] (m : ℕ) := Space E m ≃ₗ[K] V

private def chartAction {m : ℕ} (e : Chart K E V m) : E →ₐ[K] End K V :=
  (e.conjAlgEquiv K).toAlgHom.comp (Algebra.lsmul K K (Space E m))

private theorem action_iff {m : ℕ} (e : Chart K E V m) (ρ : E →ₐ[K] End K V) :
    chartAction e = ρ ↔ ∀ c x, e (c • x) = (ρ c) (e x) := by
  constructor
  · intro h c x
    have ht := congrArg (fun p : E →ₐ[K] End K V => p c (e x)) h
    change e (c • e.symm (e x)) = _ at ht
    rwa [e.symm_apply_apply] at ht
  · intro h
    apply AlgHom.ext; intro c
    apply LinearMap.ext; intro y
    change e (c • e.symm y) = _
    rw [h, e.apply_symm_apply]

private abbrev induced (ρ : E →ₐ[K] End K V) : Module E V := Module.compHom V ρ.toRingHom

private theorem tower (ρ : E →ₐ[K] End K V) : letI := induced ρ; IsScalarTower K E V := by
  let _ := induced ρ
  apply IsScalarTower.of_algebraMap_smul
  intro r x
  change ρ (algebraMap K E r) x = r • x
  rw [ρ.commutes]; rfl

private theorem action_dim (ρ : E →ₐ[K] End K V) :
    letI := induced ρ
    finrank K E * finrank E V = finrank K V := by
  let _ := induced ρ
  let _ := tower ρ
  exact Module.finrank_mul_finrank K E V

private def chartsFor (ρ : E →ₐ[K] End K V) (m : ℕ) :
    letI := induced ρ
    (Space E m ≃ₗ[E] V) ≃ {e : Chart K E V m // chartAction e = ρ} := by
  letI := induced ρ
  let _ := tower ρ
  exact {
    toFun := fun f => ⟨f.restrictScalars K, (action_iff _ _).mpr (fun c x => f.map_smul c x)⟩
    invFun := fun e => { __ := e.val.toAddEquiv, map_smul' := (action_iff _ _).mp e.prop }
    left_inv := fun _ => LinearEquiv.ext fun _ => rfl
    right_inv := fun _ => Subtype.ext (LinearEquiv.ext fun _ => rfl) }

private def coordsEquiv {W : Type*} [AddCommGroup W] [Module K W] {m : ℕ}
    (b : V ≃ₗ[K] Space K m) (d : W ≃ₗ[K] Space K m) :
    (V ≃ₗ[K] W) ≃ (Space K m ≃ₗ[K] Space K m) where
  toFun f := (b.symm.trans f).trans d
  invFun f := (b.trans f).trans d.symm
  left_inv _ := LinearEquiv.ext fun _ => by simp
  right_inv _ := LinearEquiv.ext fun _ => by simp

private def GLcoords (K : Type*) [Field K] (m : ℕ) : GL (Fin m) K ≃ (Space K m ≃ₗ[K] Space K m) :=
  (Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv K _)).toEquiv

private noncomputable def fiberGL [FiniteDimensional K V]
    (ρ : E →ₐ[K] End K V) (m : ℕ) (hpos : 0 < finrank K E) (h : finrank K V = finrank K E * m) :
    {e : Chart K E V m // chartAction e = ρ} ≃ GL (Fin m) E := by
  letI := induced ρ
  let _ := tower ρ
  let _ := Module.Finite.of_restrictScalars_finite K E V
  have hm : finrank E V = m := Nat.eq_of_mul_eq_mul_left hpos ((action_dim ρ).trans h)
  let b := (finBasisOfFinrankEq E V hm).equivFun
  exact ((chartsFor ρ m).symm.trans (coordsEquiv (LinearEquiv.refl E (Space E m)) b)).trans
    (GLcoords E m).symm

private theorem card_actions [FiniteDimensional K E] [FiniteDimensional K V] [Finite E]
    (m n : ℕ) (hn : finrank K V = n) (hm : n = finrank K E * m) (hpos : 0 < finrank K E) :
    Nat.card (E →ₐ[K] End K V) = Nat.card (GL (Fin n) K) / Nat.card (GL (Fin m) E) := by
  classical
  have hd : finrank K (Space E m) = n := by
    rw [← Module.finrank_mul_finrank K E (Space E m), finrank_fin_fun, ← hm]
  let b := (finBasisOfFinrankEq K (Space E m) hd).equivFun
  let c := (finBasisOfFinrankEq K V hn).equivFun
  let e := (coordsEquiv b c).trans (GLcoords K n).symm
  let f := (Equiv.sigmaFiberEquiv (@chartAction K E V _ _ _ _ _ m)).symm.trans
    ((Equiv.sigmaCongrRight (fun ρ => fiberGL ρ m hpos (hn.trans hm))).trans
      (Equiv.sigmaEquivProd _ _))
  have h := Nat.card_congr (e.symm.trans f)
  rw [Nat.card_prod] at h
  rw [h, Nat.mul_div_cancel _ Nat.card_pos]

private noncomputable def matrixEquiv (f : K[X]) (n : ℕ) :
    {A : Matrix (Fin n) (Fin n) K // aeval A f = 0} ≃
      (AdjoinRoot f →ₐ[K] End K (Space K n)) := by
  refine (toLinAlgEquiv'.toEquiv.subtypeEquiv (q := fun a => aeval a f = 0) ?_).trans (rootEquiv f)
  intro A
  change aeval A f = 0 ↔ aeval (toLinAlgEquiv' A) f = 0
  rw [aeval_algHom_apply, map_eq_zero_iff _ toLinAlgEquiv'.injective]

end Matrix.IrreducibleAnnihilator

namespace Matrix

open Polynomial Module IrreducibleAnnihilator

/-- **Matrices annihilated by a fixed irreducible polynomial.** Let $f$ be monic irreducible of
degree $d$ over a finite field $K$ of order $q$. There are no $n$-by-$n$ matrices $A$ with
$f(A)=0$ unless $d$ divides $n$. For $n=dm$ the count is

$$\frac{|\mathrm{GL}_n(q)|}{|\mathrm{GL}_m(q^d)|}.$$

The denominator uses the residue field $K[X]/(f)$. This counts matrices for one prescribed $f$,
not all irreducible polynomials of its degree. For $n=0$ the empty matrix is counted once.

Source: J. Fulman, *Random Matrix Theory over Finite Fields*, Bulletin of the American
Mathematical Society (N.S.) 39 (2002), no. 1, 51–85,
[DOI](https://doi.org/10.1090/S0273-0979-01-00920-X), read in
[arXiv:math/0003195v2](https://arxiv.org/pdf/math/0003195v2#page=4), §2.1, pp. 4–5.
Fulman gives the partition parametrization and reciprocal centralizer orders, citing Macdonald,
Kung and Stong; the matrix-algebra cycle index also includes the polynomial $X$. The
specialization to $m$ parts of size one for $f$, the nondivisible case, and dimension zero are
derived here. -/
public theorem natCard_aeval_eq_zero_of_irreducible {K : Type*} [Field K] [Finite K]
    (f : K[X]) (hf : f.Monic) (hi : Irreducible f) (n : ℕ) :
    Nat.card {A : Matrix (Fin n) (Fin n) K // aeval A f = 0} =
      if f.natDegree ∣ n then
        Nat.card (GL (Fin n) K) / Nat.card (GL (Fin (n / f.natDegree)) (AdjoinRoot f))
      else 0 := by
  classical
  let _ : Fact (Irreducible f) := ⟨hi⟩
  let _ := hf.finite_adjoinRoot
  have : _root_.Finite (AdjoinRoot f) := Module.finite_of_finite K
  have hd : finrank K (AdjoinRoot f) = f.natDegree := finrank_quotient_span_eq_natDegree
  rw [Nat.card_congr (matrixEquiv f n)]
  split_ifs with h
  · exact card_actions (n / f.natDegree) n (finrank_fin_fun K) (by rw [hd, Nat.mul_div_cancel' h])
      Module.finrank_pos
  · have : IsEmpty (AdjoinRoot f →ₐ[K] End K (Space K n)) := ⟨fun ρ => by
      apply h
      let _ := induced ρ
      refine ⟨finrank (AdjoinRoot f) (Space K n), ?_⟩
      simpa only [hd, finrank_fin_fun] using (action_dim ρ).symm⟩
    exact Nat.card_of_isEmpty

end Matrix
