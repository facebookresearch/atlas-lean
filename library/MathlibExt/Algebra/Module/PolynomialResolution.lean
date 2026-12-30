/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.FiniteFreeResolution
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.Algebra.Polynomial.Module.TensorProduct
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.Localization.BaseChange
/-!
# Finite free resolutions over polynomial rings

Let `R` be a commutative ring such that every finitely generated `R`-module has a finite free
resolution. Then `R` is Noetherian. Every finitely generated module over `R[X]`, the Laurent
polynomial ring of `R` or any localization of `R` has a finite free resolution. The same is true
over every principal ideal domain. For finitely generated modules over a polynomial ring in `n`
variables over a field, `hilbert_syzygy` in `MathlibExt.RingTheory.Polynomial.HilbertSyzygy` bounds
the projective dimension by `n`. Here the resolutions have finite free terms, with no prescribed
length bound.
-/

@[expose] public section

universe u

open Function Polynomial

namespace MathlibExt.Algebra

variable {R : Type u} [CommRing R]

/-- Every finitely generated module over the commutative ring $R$ has a finite free resolution. -/
def AllResolved (R : Type u) [CommRing R] : Prop :=
  ∀ (M : Type u) [AddCommGroup M] [Module R M], Module.Finite R M → HasFiniteFreeResolution R M

/-- If every finitely generated module over a commutative ring has a finite free resolution, then
the ring is Noetherian. -/
theorem AllResolved.isNoetherianRing (h : AllResolved R) : IsNoetherianRing R := by
  refine (isNoetherianRing_iff_ideal_fg R).2 fun I => ?_
  -- the quotient by an ideal is finitely presented
  have : Module.FinitePresentation R (R ⧸ I) := by
    obtain ⟨_ | d, hd⟩ := h (R ⧸ I) inferInstance
    · have : Subsingleton (R ⧸ I) := hd
      exact Module.finitePresentation_of_projective _ _
    · obtain ⟨m, f, hf, hk⟩ := hd
      refine Module.finitePresentation_of_surjective f hf ?_
      cases d with
      | zero =>
        have : Subsingleton (LinearMap.ker f) := hk
        exact .of_finite
      | succ d =>
        obtain ⟨k, g, hg, _⟩ := hk
        have := Module.Finite.of_surjective g hg
        exact .of_finite
  change Submodule.FG I
  simpa using Module.FinitePresentation.fg_ker I.mkQ I.mkQ_surjective

section BaseChange

variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

-- The map of polynomial modules induced by a linear map, as a map over `R[X]`.
private noncomputable def polyMap (f : M →ₗ[R] N) : PolynomialModule R M →ₗ[R[X]] PolynomialModule R
    N where
  toFun := PolynomialModule.map R f
  map_add' := map_add _
  map_smul' p q := by simpa using PolynomialModule.map_smul R f p q

private theorem polyMap_coeff (f : M →ₗ[R] N) (q : PolynomialModule R M) (i : ℕ) :
    (polyMap f q).coeff i = f (q.coeff i) := rfl

private theorem polyMap_surjective {f : M →ₗ[R] N} (hf : Surjective f) :
    Surjective (polyMap f) := by
  intro q
  obtain ⟨p, hp⟩ := Finsupp.mapRange_surjective f (map_zero f) hf q.coeff
  exact ⟨PolynomialModule.ofCoeff R p, PolynomialModule.coeff_injective hp⟩

private theorem polynomialModule_ext {p q : PolynomialModule R M} (h : ∀ i, p.coeff i = q.coeff i) :
    p = q := PolynomialModule.coeff_injective (Finsupp.ext h)

-- If the `R`-module `M` has a finite free resolution of length `d`, then so has its polynomial
-- module over `R[X]`.
private theorem HasFreeResolution.polynomialModule {d : ℕ} :
    ∀ {M : Type u} [AddCommGroup M] [Module R M],
    HasFreeResolution R d M → HasFreeResolution R[X] d (PolynomialModule R M) := by
  induction d with
  | zero =>
    intro M _ _ h
    have : Subsingleton M := h
    exact (inferInstance : Subsingleton (PolynomialModule R M))
  | succ d ih =>
    intro M _ _ h
    obtain ⟨m, f, hf, hk⟩ := h
    -- the polynomial module of a finite free module is finite free
    let e : (Fin m → R[X]) ≃ₗ[R[X]] PolynomialModule R (Fin m → R) :=
      (TensorProduct.piScalarRight R R[X] R[X] (Fin m)).symm.trans
        (PolynomialModule.polynomialTensorProductLEquivPolynomialModule R (Fin m → R))
    refine ⟨m, polyMap f ∘ₗ e.toLinearMap, (polyMap_surjective hf).comp e.surjective, ?_⟩
    -- the kernel is the polynomial module of the kernel
    let k : PolynomialModule R (LinearMap.ker f) →ₗ[R[X]] LinearMap.ker (polyMap f) :=
      (polyMap (LinearMap.ker f).subtype).codRestrict _ fun q => by
        refine polynomialModule_ext fun i => ?_
        rw [polyMap_coeff, polyMap_coeff]
        exact (q.coeff i).2
    have hkb : Bijective k := by
      constructor
      · intro a b h
        refine polynomialModule_ext fun i => Subtype.ext ?_
        have h1 := congrArg (fun q : LinearMap.ker (polyMap f) =>
          (q : PolynomialModule R (Fin m → R)).coeff i) h
        change (polyMap (LinearMap.ker f).subtype a).coeff i =
          (polyMap (LinearMap.ker f).subtype b).coeff i at h1
        rwa [polyMap_coeff, polyMap_coeff] at h1
      · rintro ⟨q, hq⟩
        classical
        have h1 : ∀ i, f (q.coeff i) = 0 := fun i => by
          rw [← polyMap_coeff, show polyMap f q = 0 from hq]
          simp
        refine ⟨PolynomialModule.ofCoeff R (q.coeff.mapRange
          (fun x => if h : f x = 0 then (⟨x, h⟩ : LinearMap.ker f) else 0) (by simp; rfl)), ?_⟩
        refine Subtype.ext (polynomialModule_ext fun i => ?_)
        change (polyMap (LinearMap.ker f).subtype _).coeff i = _
        rw [polyMap_coeff, PolynomialModule.coeff_ofCoeff, Finsupp.mapRange_apply,
          dite_eq_left (h1 i)]
        rfl
    have h1 := (ih hk).equiv (LinearEquiv.ofBijective k hkb)
    rw [LinearMap.ker_comp]
    exact h1.equiv (e.ofSubmodule' _).symm

end BaseChange

section Characteristic

variable {L : Type u} [AddCommGroup L] [Module R L] [Module R[X] L] [IsScalarTower R R[X] L]

-- The evaluation `∑ Xⁱ bᵢ ↦ ∑ Xⁱ • bᵢ` for a submodule `B` of a module over `R[X]`.
private noncomputable def polyEval (B : Submodule R L) : PolynomialModule R B →ₗ[R[X]] L where
  toFun q := q.coeff.sum fun i b => (X ^ i : R[X]) • (b : L)
  map_add' p q := by
    rw [PolynomialModule.coeff_add]
    exact Finsupp.sum_add_index' (by simp) (by simp)
  map_smul' p q := by
    have eval_eq (t : PolynomialModule R B) :
        (t.coeff.sum fun i b => (X ^ i : R[X]) • (b : L)) =
          PolynomialModule.eval (X : R[X]) (PolynomialModule.map R[X] B.subtype t) := by
      change _ = (t.coeff.mapRange B.subtype (map_zero _)).sum (fun i b => (X ^ i : R[X]) • b)
      rw [Finsupp.sum_mapRange_index (by simp)]
      rfl
    rw [eval_eq, eval_eq, PolynomialModule.map_smul, PolynomialModule.eval_smul,
      Polynomial.eval_map, ← Polynomial.aeval_def, Polynomial.aeval_X_left_apply, RingHom.id_apply]

private theorem polyEval_single (B : Submodule R L) (i : ℕ) (b : B) :
    polyEval B (PolynomialModule.single R i b) = (X ^ i : R[X]) • (b : L) := by
  change (PolynomialModule.single R i b).coeff.sum (fun i b => (X ^ i : R[X]) • (b : L)) = _
  rw [PolynomialModule.coeff_single, Finsupp.sum_single_index (by simp)]

-- Multiplication by `X` as a map between submodules.
private noncomputable def mulX {A B : Submodule R L} (hX : ∀ a ∈ A, (X : R[X]) • a ∈ B) :
    A →ₗ[R] B where
  toFun a := ⟨(X : R[X]) • (a : L), hX a a.2⟩
  map_add' _ _ := Subtype.ext (smul_add _ _ _)
  map_smul' _ _ := Subtype.ext (smul_comm _ _ _)

-- The map `∑ Xⁱ aᵢ ↦ ∑ (Xⁱ⁺¹ aᵢ - Xⁱ (X • aᵢ))`.
private noncomputable def polyShift {A B : Submodule R L} (hAB : A ≤ B)
    (hX : ∀ a ∈ A, (X : R[X]) • a ∈ B) : PolynomialModule R A →ₗ[R[X]] PolynomialModule R B :=
  (X : R[X]) • polyMap (Submodule.inclusion hAB) -
    polyMap (mulX hX)

private theorem polyShift_single {A B : Submodule R L} (hAB : A ≤ B)
    (hX : ∀ a ∈ A, (X : R[X]) • a ∈ B)
    (i : ℕ) (a : A) : polyShift hAB hX (PolynomialModule.single R i a) =
      PolynomialModule.single R (i + 1) (Submodule.inclusion hAB a) -
        PolynomialModule.single R i ⟨(X : R[X]) • (a : L), hX a a.2⟩ := by
  have h1 : ∀ f : A →ₗ[R] B, polyMap f (PolynomialModule.single R i a) =
      PolynomialModule.single R i (f a) := fun f => PolynomialModule.map_single R f i a
  change (X : R[X]) • polyMap (Submodule.inclusion hAB) (PolynomialModule.single R i a) -
    polyMap (mulX hX) (PolynomialModule.single R i a) = _
  have h2 : ∀ b : B, (X : R[X]) • PolynomialModule.single R i b =
      PolynomialModule.single R (i + 1) b := fun b => by
    rw [← monomial_one_one_eq_X, PolynomialModule.monomial_smul_single, one_smul, add_comm 1 i]
  rw [h1, h1, h2]
  rfl

private theorem polyEval_polyShift {A B : Submodule R L} (hAB : A ≤ B)
    (hX : ∀ a ∈ A, (X : R[X]) • a ∈ B) (q : PolynomialModule R A) :
    polyEval B (polyShift hAB hX q) = 0 := by
  induction q using PolynomialModule.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | single i a =>
    rw [polyShift_single, map_sub, polyEval_single, polyEval_single, smul_smul, ← pow_succ]
    exact sub_self _

private theorem polyShift_coeff_succ {A B : Submodule R L} (hAB : A ≤ B)
    (hX : ∀ a ∈ A, (X : R[X]) • a ∈ B) (q : PolynomialModule R A) (i : ℕ) :
    ((polyShift hAB hX q).coeff (i + 1) : L) = q.coeff i - (X : R[X]) • (q.coeff (i + 1) : L) := by
  classical
  induction q using PolynomialModule.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, PolynomialModule.coeff_add, Finsupp.add_apply, Submodule.coe_add, ha, hb,
      smul_add]
    abel
  | single j a =>
    rw [polyShift_single]
    change (((PolynomialModule.single R (j + 1) (Submodule.inclusion hAB a)).coeff (i + 1) -
      (PolynomialModule.single R j ⟨(X : R[X]) • (a : L), hX a a.2⟩).coeff (i + 1) : B) : L) = _
    rw [PolynomialModule.coeff_single, PolynomialModule.coeff_single, PolynomialModule.coeff_single]
    simp only [Finsupp.single_apply, add_left_inj, Submodule.coe_sub]
    split_ifs <;> simp

-- The characteristic sequence. Let `A ≤ B` be `R`-submodules of `L` such that `X • A` lies in `B`,
-- `B` generates `L` over `R[X]`, and the top coefficient of every relation `∑ Xⁱ • bᵢ = 0` with
-- `bᵢ` in `B` lies in `A`. If `A` and `B` have finite free resolutions over `R`, then `L` has one
-- over `R[X]`.
private theorem HasFiniteFreeResolution.of_submodules {A B : Submodule R L} (hAB : A ≤ B)
    (hX : ∀ a ∈ A, (X : R[X]) • a ∈ B) (hgen : Submodule.span R[X] (B : Set L) = ⊤)
    (htop : ∀ (q : PolynomialModule R B) (k : ℕ), polyEval B q = 0 →
      (∀ j, k < j → q.coeff j = 0) → (q.coeff k : L) ∈ A)
    (hA : HasFiniteFreeResolution R A) (hB : HasFiniteFreeResolution R B) :
    HasFiniteFreeResolution R[X] L := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  refine HasFiniteFreeResolution.quotient (polyShift hAB hX) (polyEval B) ?_ ?_ ?_
    ⟨a, ha.polynomialModule⟩ ⟨b, hb.polynomialModule⟩
  · -- injectivity: look at the top coefficient
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    have hq0 : polyShift hAB hX q = 0 := hq
    have hstep : ∀ i, (q.coeff i : L) = (X : R[X]) • (q.coeff (i + 1) : L) := fun i => by
      have h1 := polyShift_coeff_succ hAB hX q i
      rw [hq0] at h1
      exact (sub_eq_zero.1 (h1.symm.trans (by simp)))
    obtain ⟨n, hn⟩ : ∃ n, ∀ i, n ≤ i → q.coeff i = 0 := by
      refine ⟨q.coeff.support.sup id + 1, fun i hi => ?_⟩
      by_contra h
      have h1 : i ≤ q.coeff.support.sup id :=
        Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
      omega
    have hall : ∀ k i, n ≤ i + k → q.coeff i = 0 := by
      intro k
      induction k with
      | zero => exact fun i hi => hn i hi
      | succ k ih =>
        intro i hi
        have h1 := hstep i
        rw [ih (i + 1) (by omega)] at h1
        exact Subtype.ext (by simpa using h1)
    exact polynomialModule_ext fun i => hall n i (by omega)
  · rw [← LinearMap.range_eq_top, eq_top_iff, ← hgen, Submodule.span_le]
    intro b hb
    exact ⟨PolynomialModule.single R 0 ⟨b, hb⟩, by rw [polyEval_single]; simp⟩
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨q, rfl⟩
      exact polyEval_polyShift hAB hX q
    · have key : ∀ (k : ℕ) (q : PolynomialModule R B), polyEval B q = 0 →
          (∀ j, k < j → q.coeff j = 0) → q ∈ LinearMap.range (polyShift hAB hX) := by
        intro k
        induction k with
        | zero =>
          intro q hq hk
          have h1 : q = PolynomialModule.single R 0 (q.coeff 0) := polynomialModule_ext fun i => by
            rw [PolynomialModule.coeff_single]
            rcases i with _ | i
            · simp
            · rw [hk _ (Nat.succ_pos i)]
              simp
          rw [h1, polyEval_single, pow_zero, one_smul] at hq
          rw [h1, show q.coeff 0 = 0 from Subtype.ext hq]
          simp
        | succ k ih =>
          intro q hq hk
          have ha := htop q (k + 1) hq hk
          set a : A := ⟨(q.coeff (k + 1) : L), ha⟩
          set q' := q - polyShift hAB hX (PolynomialModule.single R k a) with hq'
          have h1 : q' ∈ LinearMap.range (polyShift hAB hX) := by
            refine ih q' (by rw [hq', map_sub, hq, polyEval_polyShift, sub_zero]) fun j hj => ?_
            obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
            refine Subtype.ext ?_
            change ((q.coeff (j + 1) - (polyShift hAB hX (PolynomialModule.single R k a)).coeff
              (j + 1) : B) : L) = 0
            rw [Submodule.coe_sub, polyShift_coeff_succ, PolynomialModule.coeff_single]
            rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 (Nat.succ_lt_succ_iff.2 hj)) with h | h
            · obtain rfl : k = j := by omega
              simp [a]
            · have h2 : k ≠ j := by omega
              have h3 : k ≠ j + 1 := by omega
              rw [hk _ (by omega)]
              simp [h2, h3]
          have h2 : q = q' + polyShift hAB hX (PolynomialModule.single R k a) := by
            rw [hq']
            abel
          rw [h2]
          exact Submodule.add_mem _ h1 (LinearMap.mem_range_self _ _)
      intro q hq
      refine key (q.coeff.support.sup id) q hq fun j hj => ?_
      by_contra h
      have h1 : j ≤ q.coeff.support.sup id :=
        Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
      omega

end Characteristic

section Polynomial

-- The elements of a submodule of `R[X]ʳ` whose coordinates have degree less than `d`.
private def degreePart {r : ℕ} (N : Submodule R[X] (Fin r → R[X])) (d : ℕ) : Submodule R N where
  carrier := {x | ∀ c, (x : Fin r → R[X]) c ∈ degreeLT R d}
  add_mem' hx hy c := Submodule.add_mem _ (hx c) (hy c)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' a _ hx c := Submodule.smul_mem _ a (hx c)

private theorem finite_degreePart [IsNoetherianRing R] {r : ℕ} (N : Submodule R[X] (Fin r → R[X]))
    (d : ℕ) : Module.Finite R (degreePart N d) := by
  have : Module.Finite R (degreeLT R d) := Module.Finite.equiv (degreeLTEquiv R d).symm
  let f : degreePart N d →ₗ[R] (Fin r → degreeLT R d) :=
    { toFun x c := ⟨((x : N) : Fin r → R[X]) c, x.2 c⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  exact Module.Finite.of_injective f fun x y h =>
    Subtype.ext (Subtype.ext (funext fun c => congrArg Subtype.val (congrFun h c)))

-- Let `R` be Noetherian and let every finitely generated `R`-module have a finite free resolution.
-- Then every submodule of `R[X]ʳ` has a finite free resolution over `R[X]`.
private theorem hasFiniteFreeResolution_submodule [IsNoetherianRing R] (h : AllResolved R) {r : ℕ}
    (N : Submodule R[X] (Fin r → R[X])) : HasFiniteFreeResolution R[X] N := by
  classical
  -- a degree that bounds a finite generating set
  obtain ⟨d, hd⟩ : ∃ d, Submodule.span R[X] (degreePart N (d + 1) : Set N) = ⊤ := by
    obtain ⟨S, hS⟩ := (inferInstance : Module.Finite R[X] N).fg_top
    refine ⟨S.sup fun x => Finset.univ.sup fun c => ((x : Fin r → R[X]) c).natDegree, ?_⟩
    rw [eq_top_iff, ← hS, Submodule.span_le]
    intro x hx
    refine Submodule.subset_span fun c => mem_degreeLT.2 ?_
    refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
    have h1 : ((x : Fin r → R[X]) c).natDegree ≤
        S.sup fun x => Finset.univ.sup fun c => ((x : Fin r → R[X]) c).natDegree :=
      (Finset.le_sup (f := fun c => ((x : Fin r → R[X]) c).natDegree) (Finset.mem_univ c)).trans
        (Finset.le_sup (f := fun x : N => Finset.univ.sup
          fun c => ((x : Fin r → R[X]) c).natDegree) hx)
    exact_mod_cast Nat.lt_succ_of_le h1
  have hle : degreePart N d ≤ degreePart N (d + 1) := fun x hx c =>
    degreeLT_mono (Nat.le_succ d) (hx c)
  have hX : ∀ a ∈ degreePart N d, (X : R[X]) • a ∈ degreePart N (d + 1) := by
    intro a ha c
    refine mem_degreeLT.2 ?_
    have h1 := mem_degreeLT.1 (ha c)
    change ((X : R[X]) * (a : Fin r → R[X]) c).degree < _
    rw [Polynomial.degree_lt_iff_coeff_zero] at h1 ⊢
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Polynomial.coeff_X_mul]
    exact h1 m (by omega)
  refine HasFiniteFreeResolution.of_submodules hle hX hd ?_ (h _ (finite_degreePart N d))
    (h _ (finite_degreePart N (d + 1)))
  -- the top coefficient of a relation has smaller degree
  intro q k hq hk c
  refine mem_degreeLT.2 ?_
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  have hdeg : ∀ (i m : ℕ), d + 1 ≤ m → (((q.coeff i : N) : Fin r → R[X]) c).coeff m = 0 :=
    fun i m hm => (Polynomial.degree_lt_iff_coeff_zero _ _).1 (mem_degreeLT.1 ((q.coeff i).2 c)) m
      hm
  rcases eq_or_lt_of_le hm with rfl | hm'
  · have h1 : polyEval (degreePart N (d + 1)) q =
        ∑ i ∈ Finset.range (k + 1), (X ^ i : R[X]) • (q.coeff i : N) := by
      refine Finsupp.sum_of_support_subset _ (fun i hi => ?_)
        (fun i (b : degreePart N (d + 1)) => (X ^ i : R[X]) • (b : N)) (fun i _ => ?_)
      swap
      · rw [ZeroMemClass.coe_zero, smul_zero]
      rw [Finset.mem_range]
      by_contra h2
      exact (Finsupp.mem_support_iff.1 hi) (hk i (by omega))
    rw [hq] at h1
    have h2 := congrArg (fun x : N => ((x : Fin r → R[X]) c).coeff (k + d)) h1
    simp only [ZeroMemClass.coe_zero, Pi.zero_apply, Polynomial.coeff_zero] at h2
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, Polynomial.finsetSum_coeff,
      Finset.sum_range_succ, Finset.sum_eq_zero, zero_add] at h2
    · have h3 : ((X ^ k : R[X]) * ((q.coeff k : N) : Fin r → R[X]) c).coeff (k + d) = 0 := h2.symm
      rwa [add_comm k d, Polynomial.coeff_X_pow_mul] at h3
    · intro i hi
      have hi' := Finset.mem_range.1 hi
      change ((X ^ i : R[X]) * ((q.coeff i : N) : Fin r → R[X]) c).coeff (k + d) = 0
      obtain ⟨j, hj⟩ : ∃ j, k + d = j + i := ⟨k + d - i, by omega⟩
      rw [hj, Polynomial.coeff_X_pow_mul]
      exact hdeg i j (by omega)
  · exact hdeg k m (by omega)

/-- **Polynomial rings.** Let $R$ be a commutative ring such that every finitely generated
$R$-module has a finite free resolution. Then every finitely generated $R[X]$-module has a finite
free resolution. -/
theorem AllResolved.polynomial (h : AllResolved R) : AllResolved R[X] := by
  intro M _ _ hM
  have := h.isNoetherianRing
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R[X] M
  exact .of_surjective hf (hasFiniteFreeResolution_submodule h _)

end Polynomial

section Localization

variable {S : Type u} [CommRing S] [Algebra R S] (W : Submonoid R) [IsLocalization W S]

-- Let `M` be the localization of the `R`-module `N` at `W`. If `N` has a finite free resolution of
-- length `d` over `R`, then so has `M` over `S`.
private theorem HasFreeResolution.localized {d : ℕ} : ∀ {N M : Type u} [AddCommGroup N] [Module R N]
    [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M] (φ : N →ₗ[R] M)
    [IsLocalizedModule W φ], HasFreeResolution R d N → HasFreeResolution S d M := by
  induction d with
  | zero =>
    intro N M _ _ _ _ _ _ φ _ h
    have : Subsingleton N := h
    exact IsLocalizedModule.subsingleton_of_subsingleton W φ
  | succ d ih =>
    intro N M _ _ _ _ _ _ φ _ h
    obtain ⟨m, f, hf, hk⟩ := h
    let ι := ((TensorProduct.piScalarRight R S S (Fin m)).restrictScalars R).toLinearMap ∘ₗ
      TensorProduct.mk R S (Fin m → R) 1
    have : IsLocalizedModule W ι := by unfold ι; infer_instance
    refine ⟨m, (IsLocalizedModule.map W ι φ f).extendScalarsOfIsLocalization W S,
      IsLocalizedModule.map_surjective W ι φ f hf, ?_⟩
    rw [← LinearMap.localized'_ker_eq_ker_localizedMap]
    exact ih (Submodule.toLocalized' S W ι (LinearMap.ker f)) hk

include W in
/-- **Localizations.** Let $S$ be the localization of a commutative ring $R$ at a submonoid. If
every finitely generated $R$-module has a finite free resolution, then every finitely generated
$S$-module has a finite free resolution. -/
theorem AllResolved.localization (h : AllResolved R) : AllResolved S := by
  intro M _ _ hM
  let _ : Module R M := Module.compHom M (algebraMap R S)
  have : IsScalarTower R S M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' S M
  -- the `R`-module generated by the generators
  let g : (Fin r → R) →ₗ[R] M := (f.restrictScalars R) ∘ₗ
    (LinearMap.pi fun j => (Algebra.linearMap R S) ∘ₗ LinearMap.proj j)
  have hloc : IsLocalizedModule W (LinearMap.range g).subtype :=
    { map_units := (isLocalizedModule_id W M S).map_units
      surj := fun x => by
        obtain ⟨z, rfl⟩ := hf x
        obtain ⟨w, hw⟩ := IsLocalization.exist_integer_multiples_of_finite W z
        choose z₀ hz₀ using hw
        refine ⟨⟨⟨g z₀, LinearMap.mem_range_self g z₀⟩, w⟩, ?_⟩
        change (w : R) • f z = f (fun j => algebraMap R S (z₀ j))
        have h1 : (fun j => algebraMap R S (z₀ j)) = (w : R) • z := funext hz₀
        rw [h1, ← algebraMap_smul S (w : R) z, map_smul, algebraMap_smul]
      exists_of_eq := fun {a b} hab => ⟨1, by rw [Subtype.ext hab]⟩ }
  obtain ⟨d, hd⟩ := h (LinearMap.range g) inferInstance
  exact ⟨d, hd.localized W (LinearMap.range g).subtype⟩

end Localization

/-- **Laurent polynomial rings.** Let $R$ be a commutative ring such that every finitely generated
$R$-module has a finite free resolution. Then every finitely generated module over the Laurent
polynomial ring $R[T,T^{-1}]$ has a finite free resolution. -/
theorem AllResolved.laurentPolynomial (h : AllResolved R) : AllResolved (LaurentPolynomial R) :=
  h.polynomial.localization (Submonoid.powers (X : R[X]))

/-- Every finitely generated module over a principal ideal domain has a finite free resolution. -/
theorem allResolved_of_isPrincipalIdealRing [IsDomain R] [IsPrincipalIdealRing R] :
    AllResolved R := by
  intro M _ _ hM
  obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' R M
  refine .of_surjective hf ?_
  let b := Module.finBasis R (LinearMap.ker f)
  exact (HasFiniteFreeResolution.pi _).equiv b.equivFun.symm

end MathlibExt.Algebra
