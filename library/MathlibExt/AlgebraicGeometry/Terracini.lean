/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AffineTangent
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Locus

/-!
# Terracini's lemma

`WantedExt.AlgebraicGeometry.TerraciniWanted.terracini` proves the generic tangent
formula for the closure of the sum of two irreducible affine sets.

This module proves the affine form of Terracini's lemma: the Zariski tangent space at a
generic point of the Zariski closure of $X + Y$ for nonempty irreducible affine sets
$X, Y ⊆ k^n$ over a field of characteristic zero. Applying this affine formula to cones
supplies the projective join/secant input.

## References

* J. M. Landsberg, *Tensors: Geometry and Applications*, Graduate Studies in Mathematics 128,
  American Mathematical Society, 2012, §5.3 (Terracini's lemma).
* F. L. Zak, *Tangents and Secants of Algebraic Varieties*, Translations of Mathematical
  Monographs 127, American Mathematical Society, 1993, Ch. II, §1, Proposition 1.10(b)
  (the projective relative-secant case).
-/

@[expose] public noncomputable section

namespace WantedExt.AlgebraicGeometry.TerraciniWanted

open MvPolynomial MathlibExt.AlgebraicGeometry.AffineTangent

section Helpers

open TrivSqZeroExt
open scoped nonZeroDivisors Pointwise

variable {k : Type*} [Field k] {σ τ : Type*}

private abbrev Dual (k : Type*) := TrivSqZeroExt k k

private def jet (p v : σ → k) : MvPolynomial σ k →ₐ[k] Dual k :=
  aeval fun i => (⟨p i, v i⟩ : Dual k)

private lemma jet_X (p v : σ → k) (i : σ) :
    jet p v (X i) = ⟨p i, v i⟩ :=
  aeval_X _ _

private lemma jet_fst (p v : σ → k) (f : MvPolynomial σ k) :
    (jet p v f).fst = eval p f := by
  have h : (fstHom k k k).comp (jet p v) = aeval p := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, fstHom_apply, jet_X]
    rfl
  exact AlgHom.congr_fun h f

private lemma jet_snd [Fintype σ] (p v : σ → k) (f : MvPolynomial σ k) :
    (jet p v f).snd = differential f p v := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [jet, algebraMap_eq_inl]
  | add f g hf hg => simp [map_add, differential_add, hf, hg]
  | mul_X f i hf =>
    have hi : (jet p v (X i)).snd = v i := congrArg snd (jet_X p v i)
    rw [map_mul, snd_mul, jet_fst, jet_fst, hi, hf, eval_X, differential_mul]
    simp only [op_smul_eq_smul, smul_eq_mul, LinearMap.add_apply, LinearMap.smul_apply,
      differential_X]
    rw [eval_X, mul_comm (p i)]

private abbrev Coord (S : Set (σ → k)) := MvPolynomial σ k ⧸ vanishingIdeal k S

private def pointHom {S : Set (σ → k)} {p : σ → k} (hp : p ∈ S) : Coord S →ₐ[k] k :=
  Ideal.Quotient.liftₐ _ (aeval p) fun _ hf => hf p hp

private def jetHom [Fintype σ] {S : Set (σ → k)} {p v : σ → k}
    (hp : p ∈ S) (hv : v ∈ tangentSet S p) : Coord S →ₐ[k] Dual k :=
  Ideal.Quotient.liftₐ _ (jet p v) fun f hf => by
    apply TrivSqZeroExt.ext
    · simpa [jet_fst] using hf p hp
    · simpa [jet_snd] using (mem_tangentSet_iff.mp hv f hf)

private lemma tangent_of_jet [Fintype σ] {S : Set (σ → k)} {p v : σ → k}
    (g : Coord S →ₐ[k] Dual k)
    (hg : g.comp (Ideal.Quotient.mkₐ k (vanishingIdeal k S)) = jet p v) :
    v ∈ tangentSet S p := by
  apply mem_tangentSet_iff.mpr
  intro f hf
  have h := AlgHom.congr_fun hg f
  change g (Ideal.Quotient.mk _ f) = jet p v f at h
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero] at h
  simpa only [jet_snd, snd_zero] using congrArg snd h.symm

private def polynomialMap (φ : τ → MvPolynomial σ k) (p : σ → k) : τ → k :=
  fun i => eval p (φ i)

private lemma polynomialMap_X (i : τ → σ) (p : σ → k) :
    polynomialMap (fun j => X (i j)) p = p ∘ i :=
  funext fun j => eval_X (i j)

private lemma eval_bind (φ : τ → MvPolynomial σ k) (p : σ → k)
    (f : MvPolynomial τ k) :
    eval p (bind₁ φ f) = eval (polynomialMap φ p) f := by
  have h : (aeval (R := k) p).comp (bind₁ φ) = aeval (polynomialMap φ p) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, bind₁_X_right, aeval_X]
    rfl
  exact AlgHom.congr_fun h f

private def pullback (φ : τ → MvPolynomial σ k) {S : Set (σ → k)} {T : Set (τ → k)}
    (hφ : Set.MapsTo (polynomialMap φ) S T) : Coord T →ₐ[k] Coord S :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ k _).comp (bind₁ φ)) fun f hf => by
    change Ideal.Quotient.mk (vanishingIdeal k S) (bind₁ φ f) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr fun p hp => (eval_bind φ p f).trans (hf _ (hφ hp))

private lemma pointHom_pullback (φ : τ → MvPolynomial σ k) {S : Set (σ → k)}
    {T : Set (τ → k)} (hφ : Set.MapsTo (polynomialMap φ) S T) {p : σ → k} (hp : p ∈ S) :
    (pointHom hp).comp (pullback φ hφ) = pointHom (hφ hp) := by
  apply Ideal.Quotient.algHom_ext
  exact AlgHom.ext (eval_bind φ p)

private lemma tangent_push [Fintype σ] [Fintype τ] (φ : τ → MvPolynomial σ k)
    {S : Set (σ → k)} {T : Set (τ → k)} (hφ : Set.MapsTo (polynomialMap φ) S T)
    {p v : σ → k} (hp : p ∈ S) (hv : v ∈ tangentSet S p) :
    (fun i => differential (φ i) p v) ∈ tangentSet T (polynomialMap φ p) := by
  apply tangent_of_jet ((jetHom hp hv).comp (pullback φ hφ))
  apply MvPolynomial.algHom_ext
  intro i
  change jet p v (bind₁ φ (X i)) = jet (polynomialMap φ p)
    (fun j => differential (φ j) p v) (X i)
  rw [bind₁_X_right, jet_X]
  exact TrivSqZeroExt.ext (jet_fst p v _) (jet_snd p v _)

-- At the generic point the map is a tower through a separably generated field extension.
private lemma smooth_principal [CharZero k] {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain A] [IsDomain B] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
    (hf : Function.Injective (algebraMap A B)) :
    ∃ b : B, b ≠ 0 ∧ Algebra.FormallySmooth A (Localization.Away b) := by
  let K := FractionRing A
  let L := FractionRing B
  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A B L]
    exact (IsFractionRing.injective B L).comp hf
  let ι : K →ₐ[A] L := IsFractionRing.liftAlgHom (g := Algebra.ofId A L) hAL
  let : Algebra K L := ι.toRingHom.toAlgebra
  let : IsScalarTower A K L := IsScalarTower.of_algHom ι
  let : CharZero A := Algebra.charZero_of_charZero k A
  let : CharZero K := Algebra.charZero_of_charZero A K
  let : Algebra.FiniteType A B := Algebra.FiniteType.of_restrictScalars_finiteType k A B
  let : Algebra.EssFiniteType B L := Algebra.EssFiniteType.of_isLocalization L B⁰
  let : Algebra.EssFiniteType A L := Algebra.EssFiniteType.comp A B L
  let : Algebra.EssFiniteType K L := Algebra.EssFiniteType.of_comp A K L
  let : Algebra.FormallySmooth A K := Algebra.FormallySmooth.of_isLocalization A⁰
  let : Algebra.FormallySmooth A L := Algebra.FormallySmooth.comp A K L
  let : (⊥ : Ideal B).IsPrime := Ideal.isPrime_bot
  let : IsLocalization B⁰ (Localization.AtPrime (⊥ : Ideal B)) := by
    rw [← Ideal.primeCompl_bot]
    infer_instance
  let : Algebra.IsSmoothAt A (⊥ : Ideal B) :=
    Algebra.FormallySmooth.of_equiv
      ((IsLocalization.algEquiv B⁰ L (Localization.AtPrime (⊥ : Ideal B))).restrictScalars A)
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  let : Algebra.FinitePresentation A B := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨b, hb, hs⟩ := Algebra.IsSmoothAt.exists_notMem_smooth A (⊥ : Ideal B)
  exact ⟨b, by simpa only [Ideal.mem_bot] using hb, hs.1⟩

private lemma lift_jet {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (a : A →ₐ[k] Dual k) (p : B →ₐ[k] k)
    (h : p.comp f = (fstHom k k k).comp a)
    (b : B) (hb : p b ≠ 0) :
    let : Algebra A B := f.toRingHom.toAlgebra
    Algebra.FormallySmooth A (Localization.Away b) →
      ∃ g : B →ₐ[k] Dual k, (fstHom k k k).comp g = p ∧ g.comp f = a := by
  intro _ hs
  let : Algebra A (Dual k) := a.toRingHom.toAlgebra
  let : Algebra A k := (p.comp f).toRingHom.toAlgebra
  let π : Dual k →ₐ[A] k :=
    { __ := (fstHom k k k).toRingHom
      commutes' x := (AlgHom.congr_fun h x).symm }
  let pA : B →ₐ[A] k := { __ := p.toRingHom, commutes' _ := rfl }
  let p' : Localization.Away b →ₐ[A] k :=
    IsLocalization.Away.liftAlgHom b (f := pA) (isUnit_iff_ne_zero.mpr hb)
  have hπ : Function.Surjective π := fun x => ⟨inl x, rfl⟩
  have hn : IsNilpotent (RingHom.ker π) := ⟨2, kerIdeal_sq k k⟩
  let g' := Algebra.FormallySmooth.liftOfSurjective p' π hπ hn
  let gA := g'.comp (IsScalarTower.toAlgHom A B (Localization.Away b))
  have hg (x : B) : (gA x).fst = p x := by
    change π (g' (algebraMap B (Localization.Away b) x)) = p x
    rw [Algebra.FormallySmooth.liftOfSurjective_apply]
    exact IsLocalization.Away.lift_eq b (isUnit_iff_ne_zero.mpr hb) x
  let g : B →ₐ[k] Dual k :=
    { __ := gA.toRingHom
      commutes' x := by
        change gA (algebraMap k B x) = algebraMap k (Dual k) x
        rw [← f.commutes, show f (algebraMap k A x) = algebraMap A B (algebraMap k A x) from rfl,
          gA.commutes]
        exact a.commutes x }
  exact ⟨g, AlgHom.ext hg, AlgHom.ext fun x => gA.commutes x⟩

private lemma generic_tangent_lift [CharZero k] [Fintype σ] [Fintype τ]
    (S : Set (σ → k)) (φ : τ → MvPolynomial σ k) (hS : (vanishingIdeal k S).IsPrime) :
    ∃ F : MvPolynomial σ k, (∃ p ∈ S, eval p F ≠ 0) ∧
      ∀ p ∈ S, eval p F ≠ 0 →
        ∀ v ∈ tangentSet (polynomialMap φ '' S) (polynomialMap φ p),
          ∃ w ∈ tangentSet S p, (fun i => differential (φ i) p w) = v := by
  classical
  let T := polynomialMap φ '' S
  have hφ : Set.MapsTo (polynomialMap φ) S T := fun p hp => ⟨p, hp, rfl⟩
  let f := pullback φ hφ
  have hinj : Function.Injective f := by
    rw [RingHom.injective_iff_ker_eq_bot f]
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hf : Ideal.Quotient.mk (vanishingIdeal k S) (bind₁ φ g) = 0 := hx
    have hg := Ideal.Quotient.eq_zero_iff_mem.mp hf
    apply Ideal.mem_bot.mpr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rintro _ ⟨p, hp, rfl⟩
    exact (eval_bind φ p g).symm.trans (hg p hp)
  let : IsDomain (Coord S) := Ideal.Quotient.isDomain _
  let : IsDomain (Coord T) := Function.Injective.isDomain f.toRingHom hinj
  let : Algebra (Coord T) (Coord S) := f.toRingHom.toAlgebra
  let : IsScalarTower k (Coord T) (Coord S) := IsScalarTower.of_algHom f
  obtain ⟨b, hb, hs⟩ := smooth_principal (k := k) hinj
  obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨F, ?_, ?_⟩
  · by_contra! h
    exact hb (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  intro p hp hF v hv
  let a := jetHom (hφ hp) hv
  let q := pointHom hp
  have ha : (fstHom k k k).comp a = pointHom (hφ hp) := by
    apply Ideal.Quotient.algHom_ext
    exact AlgHom.ext (jet_fst (polynomialMap φ p) v)
  have hq : q.comp f = (fstHom k k k).comp a :=
    (pointHom_pullback φ hφ hp).trans ha.symm
  obtain ⟨g, hg, hgf⟩ := lift_jet f a q hq _ hF hs
  let w : σ → k := fun i => (g (Ideal.Quotient.mk _ (X i))).snd
  have hjet : g.comp (Ideal.Quotient.mkₐ k (vanishingIdeal k S)) = jet p w := by
    apply MvPolynomial.algHom_ext
    intro i
    change g (Ideal.Quotient.mk _ (X i)) = jet p w (X i)
    rw [show jet p w (X i) = (⟨p i, w i⟩ : Dual k) from aeval_X _ _]
    exact TrivSqZeroExt.ext ((AlgHom.congr_fun hg _).trans (aeval_X p i)) rfl
  refine ⟨w, tangent_of_jet g hjet, funext fun i => ?_⟩
  have h₁ : g (Ideal.Quotient.mk _ (φ i)) = jet p w (φ i) := AlgHom.congr_fun hjet (φ i)
  have h₂ : g (Ideal.Quotient.mk _ (φ i)) = jet (polynomialMap φ p) v (X i) := by
    have h := AlgHom.congr_fun hgf (Ideal.Quotient.mk (vanishingIdeal k T) (X i))
    change g (Ideal.Quotient.mk _ (bind₁ φ (X i))) = jet (polynomialMap φ p) v (X i) at h
    simpa only [bind₁_X_right] using h
  simpa only [jet_snd, differential_X] using congrArg snd (h₁.symm.trans h₂)

private def productPoints (S : Set (σ → k)) (T : Set (τ → k)) : Set (σ ⊕ τ → k) :=
  {r | (r ∘ Sum.inl) ∈ S ∧ (r ∘ Sum.inr) ∈ T}

private lemma eval_slice (p : σ → k) (q : τ → k) (f : MvPolynomial (σ ⊕ τ) k) :
    eval q (bind₁ (Sum.elim (fun i => C (p i)) X) f) = eval (Sum.elim p q) f := by
  rw [eval_bind]
  congr 2
  funext i
  cases i <;> simp [polynomialMap]

private lemma eval_slice' (p : σ → k) (q : τ → k) (f : MvPolynomial (σ ⊕ τ) k) :
    eval p (bind₁ (Sum.elim X (fun i => C (q i))) f) = eval (Sum.elim p q) f := by
  rw [eval_bind]
  congr 2
  funext i
  cases i <;> simp [polynomialMap]

private lemma exists_common_nonzero {S : Set (σ → k)}
    (hS : (vanishingIdeal k S).IsPrime) (f g : MvPolynomial σ k)
    (hf : ∃ p ∈ S, eval p f ≠ 0) (hg : ∃ p ∈ S, eval p g ≠ 0) :
    ∃ p ∈ S, eval p f ≠ 0 ∧ eval p g ≠ 0 := by
  classical
  by_contra! H
  have hfg : f * g ∈ vanishingIdeal k S := fun p hp => by
    change eval p (f * g) = 0
    rw [map_mul]
    by_cases h : eval p f = 0
    · rw [h, zero_mul]
    · rw [H p hp h, mul_zero]
  obtain ⟨p, hp, hpf⟩ := hf
  obtain ⟨q, hq, hqg⟩ := hg
  exact (hS.mem_or_mem hfg).elim (fun h => hpf (h p hp)) (fun h => hqg (h q hq))

private lemma product_prime {S : Set (σ → k)} {T : Set (τ → k)}
    (hneS : S.Nonempty) (hneT : T.Nonempty)
    (hS : (vanishingIdeal k S).IsPrime) (hT : (vanishingIdeal k T).IsPrime) :
    (vanishingIdeal k (productPoints S T)).IsPrime := by
  classical
  rw [Ideal.isPrime_iff]
  constructor
  · obtain ⟨p, hp⟩ := hneS
    obtain ⟨q, hq⟩ := hneT
    intro h
    have h₁ : (1 : MvPolynomial (σ ⊕ τ) k) ∈ vanishingIdeal k (productPoints S T) :=
      h.symm ▸ (Submodule.mem_top : (1 : MvPolynomial (σ ⊕ τ) k) ∈ ⊤)
    exact one_ne_zero ((map_one (eval (Sum.elim p q))).symm.trans (h₁ _ ⟨hp, hq⟩))
  · intro f g hfg
    by_contra! h
    have hex (a : MvPolynomial (σ ⊕ τ) k) (ha : a ∉ vanishingIdeal k (productPoints S T)) :
        ∃ p ∈ S, ∃ q ∈ T, eval (Sum.elim p q) a ≠ 0 := by
      change ¬ ∀ r ∈ productPoints S T, eval r a = 0 at ha
      push Not at ha
      obtain ⟨r, ⟨h₁, h₂⟩, hr⟩ := ha
      refine ⟨r ∘ Sum.inl, h₁, r ∘ Sum.inr, h₂, ?_⟩
      have he : Sum.elim (r ∘ Sum.inl) (r ∘ Sum.inr) = r := by
        funext i
        cases i <;> rfl
      rwa [he]
    obtain ⟨p₁, hp₁, q₁, hq₁, hf⟩ := hex f h.1
    obtain ⟨p₂, hp₂, q₂, hq₂, hg⟩ := hex g h.2
    obtain ⟨q, hq, hqf, hqg⟩ :=
      exists_common_nonzero hT (bind₁ (Sum.elim (fun i => C (p₁ i)) X) f)
        (bind₁ (Sum.elim (fun i => C (p₂ i)) X) g)
        ⟨q₁, hq₁, by simpa only [eval_slice] using hf⟩
        ⟨q₂, hq₂, by simpa only [eval_slice] using hg⟩
    obtain ⟨p, hp, hpf, hpg⟩ :=
      exists_common_nonzero hS (bind₁ (Sum.elim X (fun i => C (q i))) f)
        (bind₁ (Sum.elim X (fun i => C (q i))) g)
        ⟨p₁, hp₁, by simpa only [eval_slice', eval_slice] using hqf⟩
        ⟨p₂, hp₂, by simpa only [eval_slice', eval_slice] using hqg⟩
    exact (mul_ne_zero (by simpa only [eval_slice'] using hpf)
      (by simpa only [eval_slice'] using hpg))
      ((map_mul (eval (Sum.elim p q)) f g).symm.trans (hfg _ ⟨hp, hq⟩))

private lemma tangent_product_iff [Fintype σ] [Fintype τ]
    {S : Set (σ → k)} {T : Set (τ → k)} {p : σ → k} {q : τ → k}
    (hp : p ∈ S) (hq : q ∈ T) (w : σ ⊕ τ → k) :
    w ∈ tangentSet (productPoints S T) (Sum.elim p q) ↔
      (w ∘ Sum.inl) ∈ tangentSet S p ∧ (w ∘ Sum.inr) ∈ tangentSet T q := by
  have hpq : Sum.elim p q ∈ productPoints S T := ⟨hp, hq⟩
  constructor
  · intro hw
    constructor
    · change (fun i => w (Sum.inl i)) ∈ tangentSet S p
      simpa only [polynomialMap_X, differential_X, Sum.elim_comp_inl] using
        tangent_push (S := productPoints S T) (T := S) (fun i => X (Sum.inl i))
          (fun r hr => polynomialMap_X Sum.inl r ▸ hr.1) hpq hw
    · change (fun i => w (Sum.inr i)) ∈ tangentSet T q
      simpa only [polynomialMap_X, differential_X, Sum.elim_comp_inr] using
        tangent_push (S := productPoints S T) (T := T) (fun i => X (Sum.inr i))
          (fun r hr => polynomialMap_X Sum.inr r ▸ hr.2) hpq hw
  · rintro ⟨h₁, h₂⟩
    let l : σ ⊕ τ → MvPolynomial σ k := Sum.elim X (fun i => C (q i))
    let r : σ ⊕ τ → MvPolynomial τ k := Sum.elim (fun i => C (p i)) X
    have hl (x : σ → k) : polynomialMap l x = Sum.elim x q := by
      funext i
      cases i <;> simp [polynomialMap, l]
    have hr (y : τ → k) : polynomialMap r y = Sum.elim p y := by
      funext i
      cases i <;> simp [polynomialMap, r]
    have hlm : Set.MapsTo (polynomialMap l) S (productPoints S T) :=
      fun x hx => hl x ▸ ⟨hx, hq⟩
    have hrm : Set.MapsTo (polynomialMap r) T (productPoints S T) :=
      fun y hy => hr y ▸ ⟨hp, hy⟩
    have hleft := tangent_push l hlm hp h₁
    have hright := tangent_push r hrm hq h₂
    rw [hl] at hleft
    rw [hr] at hright
    convert (tangentSet (productPoints S T) (Sum.elim p q)).add_mem hleft hright using 1
    funext i
    cases i <;> simp [l, r, Function.comp_def]

private lemma addition_formula [Fintype σ] [CharZero k] (S T : Set (σ → k))
    (hneS : S.Nonempty) (hneT : T.Nonempty)
    (hS : (vanishingIdeal k S).IsPrime) (hT : (vanishingIdeal k T).IsPrime) :
    ∃ F : MvPolynomial (σ ⊕ σ) k,
      (∃ p ∈ S, ∃ q ∈ T, eval (Sum.elim p q) F ≠ 0) ∧
      ∀ p ∈ S, ∀ q ∈ T, eval (Sum.elim p q) F ≠ 0 →
        tangentSet (additionImageClosure S T) (p + q) = tangentSet S p ⊔ tangentSet T q := by
  let φ : σ → MvPolynomial (σ ⊕ σ) k := fun i => X (Sum.inl i) + X (Sum.inr i)
  let P := productPoints S T
  have hadd (p q : σ → k) : polynomialMap φ (Sum.elim p q) = p + q := by
    funext i
    simp [polynomialMap, φ]
  have hdiff (z w : σ ⊕ σ → k) :
      (fun i => differential (φ i) z w) = (w ∘ Sum.inl) + (w ∘ Sum.inr) := by
    funext i
    simp [φ, differential_add]
  have helim (r : σ ⊕ σ → k) : Sum.elim (r ∘ Sum.inl) (r ∘ Sum.inr) = r := by
    funext i
    cases i <;> rfl
  have him : polynomialMap φ '' P = S + T := by
    ext x
    constructor
    · rintro ⟨r, ⟨hp, hq⟩, rfl⟩
      exact ⟨_, hp, _, hq, (hadd _ _).symm.trans (congrArg (polynomialMap φ) (helim r))⟩
    · rintro ⟨p, hp, q, hq, rfl⟩
      exact ⟨Sum.elim p q, ⟨hp, hq⟩, hadd p q⟩
  have hvan : vanishingIdeal k (additionImageClosure S T) = vanishingIdeal k (S + T) :=
    (vanishingIdeal_anti_mono (subset_zariskiClosure _)).antisymm
      (le_vanishingIdeal_zeroLocus _)
  have ht (x : σ → k) :
      tangentSet (polynomialMap φ '' P) x = tangentSet (additionImageClosure S T) x := by
    rw [him, tangentSet, tangentSet, hvan]
  obtain ⟨F, ⟨r, ⟨hp, hq⟩, hF⟩, hlift⟩ :=
    generic_tangent_lift P φ (product_prime hneS hneT hS hT)
  refine ⟨F, ⟨_, hp, _, hq, by rw [helim]; exact hF⟩, ?_⟩
  intro p hp q hq hpq
  rw [← ht, ← hadd]
  ext v
  constructor
  · intro hv
    obtain ⟨w, hw, hwv⟩ := hlift (Sum.elim p q) ⟨hp, hq⟩ hpq v hv
    have h := (tangent_product_iff hp hq w).mp hw
    exact Submodule.mem_sup.mpr ⟨_, h.1, _, h.2, (hdiff _ _).symm.trans hwv⟩
  · intro hv
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
    have hw : Sum.elim a b ∈ tangentSet P (Sum.elim p q) :=
      (tangent_product_iff hp hq _).mpr ⟨ha, hb⟩
    have hpoint : Sum.elim p q ∈ P := ⟨hp, hq⟩
    simpa only [hdiff, Sum.elim_comp_inl, Sum.elim_comp_inr] using
      tangent_push φ (fun x hx => Set.mem_image_of_mem (polynomialMap φ) hx) hpoint hw

end Helpers

/-- **Affine Terracini lemma over a characteristic-zero field.** Let $k$ be a field of
characteristic zero, $\sigma$ a finite index type, and $X, Y \subseteq k^\sigma$ nonempty subsets
whose vanishing ideals are prime (neither algebraic closure of $k$ nor Zariski closedness of
$X$ and $Y$ is required). Then there is a polynomial $F \in k[\sigma \oplus \sigma]$, nonzero at
some point of $X \times Y$, such that for all $p \in X$ and $q \in Y$ with $F(p, q) \neq 0$, the
Zariski tangent space at $p + q$ of the Zariski closure of $X + Y$ equals the sum of the Zariski
tangent spaces of $X$ at $p$ and of $Y$ at $q$.

Source: derived here. -/
public theorem terracini_of_isPrime {k : Type*} [Field k] [CharZero k] {σ : Type*} [Fintype σ]
    (X Y : Set (σ → k))
    (hneX : X.Nonempty) (hneY : Y.Nonempty)
    (hprimeX : (vanishingIdeal k X).IsPrime)
    (hprimeY : (vanishingIdeal k Y).IsPrime) :
    ∃ F : MvPolynomial (σ ⊕ σ) k,
      (∃ p ∈ X, ∃ q ∈ Y, eval (Sum.elim p q) F ≠ 0) ∧
      ∀ p ∈ X, ∀ q ∈ Y, eval (Sum.elim p q) F ≠ 0 →
        tangentSet (additionImageClosure X Y) (p + q) =
          tangentSet X p ⊔ tangentSet Y q :=
  addition_formula X Y hneX hneY hprimeX hprimeY

set_option linter.unusedVariables false in
/-- **Terracini's lemma.** Let $k$ be an algebraically closed field of characteristic zero and
$X, Y ⊆ k^n$ nonempty Zariski-closed sets whose vanishing ideals are prime. Then there is a
polynomial $F$ in $2n$ variables, nonzero at some point of $X × Y$, such that for all $p ∈ X$ and
$q ∈ Y$ with $F(p, q) ≠ 0$, the Zariski tangent space at $p + q$ of the Zariski closure of $X + Y$
is the sum of the Zariski tangent spaces of $X$ at $p$ and of $Y$ at $q$. -/
-- Retain `[IsAlgClosed k]`, `hX`, and `hY` to preserve the exact retired `WantedExt` target
-- signature; see `terracini_of_isPrime` for the general statement without those hypotheses.
@[nolint unusedArguments]
public theorem terracini {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {n : ℕ}
    (X Y : Set (Fin n → k))
    (hX : X = zariskiClosure X) (hY : Y = zariskiClosure Y)
    (hneX : X.Nonempty) (hneY : Y.Nonempty)
    (hprimeX : (vanishingIdeal k X).IsPrime)
    (hprimeY : (vanishingIdeal k Y).IsPrime) :
    ∃ F : MvPolynomial (Fin n ⊕ Fin n) k,
      (∃ p ∈ X, ∃ q ∈ Y, eval (Sum.elim p q) F ≠ 0) ∧
      ∀ p ∈ X, ∀ q ∈ Y, eval (Sum.elim p q) F ≠ 0 →
        tangentSet (additionImageClosure X Y) (p + q) =
          tangentSet X p ⊔ tangentSet Y q
    :=
  terracini_of_isPrime X Y hneX hneY hprimeX hprimeY

end WantedExt.AlgebraicGeometry.TerraciniWanted
