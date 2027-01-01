/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization

/-!
# Two affine charts on a proper scheme of dimension at most one

A nonempty scheme proper over a field and of Krull dimension at most one is the union of two affine
open subschemes. The functions on the overlap are, up to a finite-dimensional space, sums of
functions extending to the first and to the second open.

## Main results

* `MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries.exists_two_affine_charts`
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Polynomial Opposite Order
open _root_.AlgebraicGeometry

universe u

namespace MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

section Polynomials

variable {B B' : Type*} [CommRing B] [CommRing B'] [Algebra B B']

private theorem pow_eq_of_inverse {γ φ : B'} (h : γ * φ = 1) (q : B[X]) :
    φ ^ q.natDegree * aeval γ q = aeval φ (q.reflect q.natDegree) := by
  let _ : Invertible γ := ⟨φ, by rw [mul_comm]; exact h, h⟩
  have h1 : ⅟γ = φ := rfl
  have := eval₂_reflect_mul_pow (algebraMap B B') γ q.natDegree q le_rfl
  rw [h1] at this
  rw [aeval_def, aeval_def, ← this]
  rw [mul_comm, mul_assoc, ← mul_pow, h, one_pow, mul_one]

private theorem exists_pow_mul_mem_range {R : Type*} [CommRing R] (ρ : R →+* B') (γ φ : B')
    (hint : ∀ x : R, IsIntegral (Algebra.adjoin B {γ}) (ρ x))
    (hgen : Algebra.adjoin B (Set.range ρ) = ⊤) (hφ : γ * φ = 1)
    (I : Ideal B) (hI : I.map (algebraMap B B') = ⊤)
    (hfin : ∀ x : B', ∃ c : ℕ, ∀ b ∈ I ^ c, algebraMap B B' b * x ∈ (algebraMap B B').range)
    (h : B') : ∃ N₀ : ℕ, ∀ N ≥ N₀, φ ^ N * h ∈ (algebraMap B B').range := by
  set D := Algebra.adjoin B {γ} with hD
  have hDint : Algebra.IsIntegral D B' := by
    refine ⟨fun x => ?_⟩
    have hx : x ∈ Algebra.adjoin B (Set.range ρ) := hgen ▸ Algebra.mem_top
    induction hx using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨r, rfl⟩ := hx; exact hint r
    | algebraMap b =>
      exact isIntegral_algebraMap (R := D) (x := (algebraMap B D b))
    | add x y _ _ hx hy => exact hx.add hy
    | mul x y _ _ hx hy => exact hx.mul hy
  have hinj : Function.Injective (algebraMap D B') := Subtype.val_injective
  have hIsInt : (algebraMap D B').IsIntegral := fun x => hDint.isIntegral x
  -- `φ` lies in `B[γ]`
  have hφD : φ ∈ D := by
    have hγ : IsUnit (algebraMap D B' ⟨γ, Algebra.self_mem_adjoin_singleton B γ⟩) :=
      IsUnit.of_mul_eq_one φ hφ
    obtain ⟨u, hu⟩ := (hIsInt.isLocalHom hinj).map_nonunit _ hγ
    have h1 : γ * ((↑u⁻¹ : D) : B') = 1 := by
      have := congrArg (algebraMap D B') u.mul_inv
      rw [hu] at this
      simpa using this
    have : φ = ((↑u⁻¹ : D) : B') := by
      calc φ = φ * (γ * ((↑u⁻¹ : D) : B')) := by rw [h1, mul_one]
        _ = ((↑u⁻¹ : D) : B') := by rw [← mul_assoc, mul_comm φ, hφ, one_mul]
    rw [this]
    exact Subtype.coe_prop _
  -- hence `φ` is integral over `B`
  have hφint : IsIntegral B φ := by
    rw [hD, Algebra.adjoin_singleton_eq_range_aeval] at hφD
    obtain ⟨p, hp⟩ := hφD
    have h2 := pow_eq_of_inverse hφ p
    change aeval γ p = φ at hp
    rw [hp, ← pow_succ] at h2
    refine ⟨X ^ (p.natDegree + 1) - p.reflect p.natDegree, monic_X_pow_sub ?_, ?_⟩
    · rw [degree_lt_iff_coeff_zero]
      intro m hm
      have hm' : p.natDegree < m := by exact_mod_cast hm
      rw [coeff_reflect, revAt_eq_self_of_lt hm']
      exact coeff_eq_zero_of_natDegree_lt hm'
    · rw [← aeval_def, map_sub, map_pow, aeval_X, h2, sub_self]
  -- a power of `φ` lies in `I B[φ]`
  obtain ⟨m, q, hq, hmq⟩ : ∃ (m : ℕ) (q : B[X]), q ∈ I.map (C : B →+* B[X]) ∧
      φ ^ m = aeval φ q := by
    have h1 : (I.map (algebraMap B D)) = ⊤ := by
      rw [← Ideal.map_eq_top_iff (algebraMap D B') hinj hIsInt, Ideal.map_map]
      exact hI
    let ψ : B[X] →+* D := ((aeval γ : B[X] →ₐ[B] B').codRestrict D (fun p => by
      rw [hD, Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩)).toRingHom
    have hψ : Function.Surjective ψ := by
      rintro ⟨x, hx⟩
      have hx' := hx
      rw [hD, Algebra.adjoin_singleton_eq_range_aeval] at hx'
      obtain ⟨p, hp⟩ := hx'
      exact ⟨p, Subtype.ext hp⟩
    have h2 : (I.map (C : B →+* B[X])).map ψ = ⊤ := by
      rw [Ideal.map_map, ← h1]
      congr 1
      ext b
      change aeval γ (C b) = algebraMap B B' b
      simp
    obtain ⟨q, hq, hq1⟩ := (Ideal.mem_map_iff_of_surjective ψ hψ).1 (h2 ▸ Submodule.mem_top :
      (1 : D) ∈ (I.map (C : B →+* B[X])).map ψ)
    have h3 : aeval γ q = 1 := congrArg Subtype.val hq1
    refine ⟨q.natDegree, q.reflect q.natDegree, ?_, ?_⟩
    · rw [Ideal.mem_map_C_iff] at hq ⊢
      intro n
      rw [coeff_reflect]
      exact hq _
    · rw [← pow_eq_of_inverse hφ q, h3, mul_one]
  -- uniform denominators for `B[φ] h`
  let S : ℕ → Submodule B B' := fun c =>
    { carrier := {e | ∀ b ∈ I ^ c, algebraMap B B' b * (e * h) ∈ (algebraMap B B').range}
      add_mem' := fun {x y} hx hy b hb => by
        rw [add_mul, mul_add]
        exact add_mem (hx b hb) (hy b hb)
      zero_mem' := fun b _ => by simp
      smul_mem' := fun a x hx b hb => by
        have := mul_mem (⟨a, rfl⟩ : algebraMap B B' a ∈ (algebraMap B B').range) (hx b hb)
        rw [Algebra.smul_def]
        convert this using 1
        ring }
  have hSmono : ∀ {c d : ℕ}, c ≤ d → S c ≤ S d := fun hcd x hx b hb =>
    hx b (Ideal.pow_le_pow_right hcd hb)
  obtain ⟨c, hc⟩ : ∃ c, Subalgebra.toSubmodule (Algebra.adjoin B {φ}) ≤ S c := by
    obtain ⟨s, hs⟩ := hφint.fg_adjoin_singleton
    choose c hc using fun x : B' => hfin (x * h)
    refine ⟨s.sup c, ?_⟩
    rw [← hs, Submodule.span_le]
    intro x hx
    exact hSmono (Finset.le_sup hx) (hc x)
  refine ⟨m * c, fun N hN => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hN
  have h4 : φ ^ (m * c + j) * h = aeval φ (q ^ c) * (φ ^ j * h) := by
    rw [map_pow, ← hmq, ← pow_mul, pow_add, mul_assoc]
  have h5 : ∀ n, (q ^ c).coeff n ∈ I ^ c := by
    rw [← Ideal.mem_map_C_iff, Ideal.map_pow]
    exact Ideal.pow_mem_pow hq c
  rw [h4, aeval_eq_sum_range, Finset.sum_mul]
  refine sum_mem fun i _ => ?_
  have h6 : φ ^ (i + j) ∈ S c :=
    hc (pow_mem (Algebra.self_mem_adjoin_singleton B φ) _)
  have := h6 _ (h5 i)
  rw [Algebra.smul_def]
  convert this using 1
  ring

end Polynomials

section Separated

variable {Y S : Scheme.{u}}

private theorem homOfLE_appTop_topIso {V W : Y.Opens} (e : W ≤ V) (a : Γ(V, ⊤)) :
    W.topIso.hom ((Y.homOfLE e).appTop a) = Y.presheaf.map (homOfLE e).op (V.topIso.hom a) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
  congr 2
  simp only [Scheme.Opens.topIso, Scheme.homOfLE_app]
  exact ((Y.presheaf.map_comp _ _).symm.trans (congrArg _ (Subsingleton.elim _ _))).trans
    (Y.presheaf.map_comp _ _)

/-- On a separated scheme, sections over an intersection of affine opens are generated by the
restrictions of the sections over the two opens. -/
private theorem adjoin_eq_top (f : Y ⟶ S) [IsSeparated f] [IsAffine S] {V U : Y.Opens}
    (hV : IsAffineOpen V) (hU : IsAffineOpen U) :
    letI := (Y.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op).hom.toAlgebra
    Algebra.adjoin Γ(Y, V) (Set.range (Y.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op).hom)
      = (⊤ : Subalgebra Γ(Y, V) Γ(Y, V ⊓ U)) := by
  let _ := (Y.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op).hom.toAlgebra
  have : IsAffine V := hV
  have : IsAffine U := hU
  let P := pullback (V.ι ≫ f) (U.ι ≫ f)
  let j : (V ⊓ U).toScheme ⟶ P := (isPullback_opens_inf V U).isoPullback.hom ≫
    pullback.mapDesc V.ι U.ι f
  have hj : IsClosedImmersion j := inferInstance
  have h1 : j ≫ pullback.fst _ _ = Y.homOfLE inf_le_left := by
    simp [j, pullback.mapDesc]
  have h2 : j ≫ pullback.snd _ _ = Y.homOfLE inf_le_right := by
    simp [j, pullback.mapDesc]
  have hsurj := (IsClosedImmersion.isAffine_surjective_of_isAffine j).2
  have hP := CommRingCat.closure_range_union_range_eq_top_of_isPushout
    (isPushout_appTop_of_isPullback (IsPullback.of_hasPullback (V.ι ≫ f) (U.ι ≫ f)))
  rw [eq_top_iff]
  intro x _
  obtain ⟨z, hz⟩ := hsurj ((V ⊓ U).topIso.inv x)
  have hx : x = (V ⊓ U).topIso.hom (j.appTop z) := by
    rw [hz]; exact (ConcreteCategory.congr_hom (V ⊓ U).topIso.inv_hom_id x).symm
  rw [hx]
  clear hx hz
  have hz : z ∈ Subring.closure (Set.range (pullback.fst (V.ι ≫ f) (U.ι ≫ f)).appTop ∪
      Set.range (pullback.snd (V.ι ≫ f) (U.ι ≫ f)).appTop) := hP ▸ Subring.mem_top z
  induction hz using Subring.closure_induction with
  | mem z hz =>
    rcases hz with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have : j.appTop ((pullback.fst (V.ι ≫ f) (U.ι ≫ f)).appTop a) =
          (Y.homOfLE (inf_le_left : V ⊓ U ≤ V)).appTop a := by
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h1]
      rw [this, homOfLE_appTop_topIso]
      exact Subalgebra.algebraMap_mem _ (V.topIso.hom a)
    · have : j.appTop ((pullback.snd (V.ι ≫ f) (U.ι ≫ f)).appTop a) =
          (Y.homOfLE (inf_le_right : V ⊓ U ≤ U)).appTop a := by
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, h2]
      rw [this, homOfLE_appTop_topIso]
      exact Algebra.subset_adjoin ⟨_, rfl⟩
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => rw [map_add, map_add]; exact add_mem hx hy
  | neg x _ hx => rw [map_neg, map_neg]; exact neg_mem hx
  | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact mul_mem hx hy

end Separated

section Extension

variable {Y : Scheme.{u}} [Y.IsSeparated]

omit [Y.IsSeparated] in
/-- the finite family of basic opens -/
private theorem exists_ideal {V O : Y.Opens} (hV : IsAffineOpen V) (hO : IsAffineOpen O)
    (hOV : O ≤ V) :
    ∃ I : Ideal Γ(Y, V), I.map (Y.presheaf.map (homOfLE hOV).op).hom = ⊤ ∧
      ∀ x : Γ(Y, O), ∃ c : ℕ, ∀ b ∈ I ^ c, Y.presheaf.map (homOfLE hOV).op b * x ∈
        (Y.presheaf.map (homOfLE hOV).op).hom.range := by
  -- finitely many basic opens of `V` cover `O`
  have h1 : ∀ x : O, ∃ b : Γ(Y, V), Y.basicOpen b ≤ O ∧ (x : Y) ∈ Y.basicOpen b := fun x =>
    hV.exists_basicOpen_le x (hOV x.2)
  choose b hbO hxb using h1
  obtain ⟨t, ht⟩ := hO.isCompact.elim_finite_subcover (fun x : O => (Y.basicOpen (b x) : Set Y))
    (fun x => (Y.basicOpen (b x)).2) (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, hxb ⟨x, hx⟩⟩)
  let s : Set Γ(Y, V) := b '' t
  have hs : s.Finite := t.finite_toSet.image b
  refine ⟨Ideal.span s, ?_, fun x => ?_⟩
  · rw [Ideal.map_span, ← hO.self_le_iSup_basicOpen_iff]
    intro x hx
    obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 (ht hx)
    refine Opens.mem_iSup.2 ⟨⟨_, ⟨b i, ⟨i, hi, rfl⟩, rfl⟩⟩, ?_⟩
    change x ∈ Y.basicOpen (Y.presheaf.map (homOfLE hOV).op (b i))
    rw [Scheme.basicOpen_res]
    exact ⟨hx, hxi⟩
  · let J : Ideal Γ(Y, V) :=
      { carrier := {a | Y.presheaf.map (homOfLE hOV).op a * x ∈
          (Y.presheaf.map (homOfLE hOV).op).hom.range}
        add_mem' := fun {p q} hp hq => by
          simp only [Set.mem_ofPred_eq, map_add, add_mul] at hp hq ⊢
          exact add_mem hp hq
        zero_mem' := by simpa using ⟨0, map_zero _⟩
        smul_mem' := fun p q hq => by
          simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul, mul_assoc] at hq ⊢
          exact mul_mem ⟨p, rfl⟩ hq }
    suffices h : Ideal.span s ≤ J.radical by
      obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h ⟨hs.toFinset, by simp⟩
      exact ⟨n, fun b hb => hn hb⟩
    rw [Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    -- the localization property
    have := hV.isLocalization_basicOpen (b i)
    obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, hy⟩ := IsLocalization.surj (Submonoid.powers (b i))
      (Y.presheaf.map (homOfLE (hbO i)).op x)
    have h2 : (Y.presheaf.map (homOfLE hOV).op y - (Y.presheaf.map (homOfLE hOV).op (b i)) ^ n * x)
        |_ Y.basicOpen (Y.presheaf.map (homOfLE hOV).op (b i)) = 0 := by
      have hW : Y.basicOpen (Y.presheaf.map (homOfLE hOV).op (b i)) ≤ Y.basicOpen (b i) := by
        rw [Scheme.basicOpen_res]; exact inf_le_right
      have h3 := congrArg (Y.presheaf.map (homOfLE hW).op) hy
      change Y.presheaf.map (homOfLE (Y.basicOpen_le _)).op (_ - _) = 0
      rw [map_sub, sub_eq_zero]
      simp only [RingHom.algebraMap_toAlgebra, map_mul, map_pow, ← CommRingCat.comp_apply,
        ← Functor.map_comp, ← op_comp, homOfLE_comp] at h3 ⊢
      rw [mul_comm] at h3
      exact h3.symm
    obtain ⟨m, hm⟩ := exists_of_res_zero_of_qcqs hO.isCompact hO.isQuasiSeparated h2
    refine ⟨m + n, (b i) ^ m * y, ?_⟩
    rw [mul_sub, sub_eq_zero] at hm
    change Y.presheaf.map (homOfLE hOV).op _ = _
    rw [map_mul, map_pow, map_pow, hm, pow_add, mul_assoc]

/-- The scalars of the base field as functions on an open. -/
private noncomputable def scalar {Y : Scheme.{u}} {k : Type u} [Field k] (f : Y ⟶ Spec (.of k))
    (U : Y.Opens) :
    k →+* Γ(Y, U) :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ Y.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom

omit [Y.IsSeparated] in
private theorem scalar_res {k : Type u} [Field k] (f : Y ⟶ Spec (.of k)) {U W : Y.Opens} (h : W ≤ U)
    (c : k) : Y.presheaf.map (homOfLE h).op (scalar f U c) = scalar f W c := by
  change ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ Y.presheaf.map _ ≫ Y.presheaf.map _) c =
    ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ Y.presheaf.map _) c
  rw [← Functor.map_comp]
  rfl

/-- Let `U` and `V` be affine opens of a separated scheme over a field `k`. If the functions
on `U` are integral over `k[g]` and `g` is invertible on `V ⊓ U`, then for any function `h` on
`V ⊓ U`, the quotient `h / g^N` extends to `V` for all sufficiently large `N`. -/
private theorem exists_extend {k : Type u} [Field k] (f : Y ⟶ Spec (.of k)) {V U : Y.Opens}
    (hV : IsAffineOpen V) (hU : IsAffineOpen U) (g : Γ(Y, U))
    (hg : (eval₂RingHom (scalar f U) g).IsIntegral)
    (hVU : V ⊓ U ≤ Y.basicOpen g) (h : Γ(Y, V ⊓ U)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ ψ : Γ(Y, V),
      Y.presheaf.map (homOfLE inf_le_left).op ψ *
        Y.presheaf.map (homOfLE inf_le_right).op g ^ N = h := by
  have : IsSeparated f := inferInstance
  have hO : IsAffineOpen (V ⊓ U) := hV.inf hU
  let _ := (Y.presheaf.map (homOfLE (inf_le_left : V ⊓ U ≤ V)).op).hom.toAlgebra
  let ρ : Γ(Y, U) →+* Γ(Y, V ⊓ U) := (Y.presheaf.map (homOfLE (inf_le_right : V ⊓ U ≤ U)).op).hom
  have hu : IsUnit (ρ g) := by
    have h1 := (RingedSpace.isUnit_res_basicOpen _ g).map (Y.presheaf.map (homOfLE hVU).op).hom
    have h2 : (Y.presheaf.map (homOfLE hVU).op).hom
        (Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op g) = ρ g := by
      change (Y.presheaf.map _ ≫ Y.presheaf.map _) g = _
      rw [← Functor.map_comp]
      rfl
    rw [← h2]
    exact h1
  obtain ⟨φ, hφ⟩ := hu.exists_right_inv
  obtain ⟨I, hI, hfin⟩ := exists_ideal hV hO inf_le_left
  have hint : ∀ x : Γ(Y, U), IsIntegral (Algebra.adjoin Γ(Y, V) {ρ g}) (ρ x) := by
    intro x
    obtain ⟨p, hp, hpx⟩ := hg x
    let D := Algebra.adjoin Γ(Y, V) {ρ g}
    let θ : k[X] →+* D := eval₂RingHom ((algebraMap Γ(Y, V) D).comp (scalar f V))
      ⟨ρ g, Algebra.self_mem_adjoin_singleton _ _⟩
    have hθ : (algebraMap D Γ(Y, V ⊓ U)).comp θ = ρ.comp
        (eval₂RingHom (scalar f U) g) := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [θ, RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
        exact (scalar_res f _ c).trans (scalar_res f _ c).symm
      · simp only [θ, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
        rfl
    refine ⟨p.map θ, hp.map θ, ?_⟩
    rw [eval₂_map, hθ, ← hom_eval₂, hpx, map_zero]
  obtain ⟨N₀, hN₀⟩ := exists_pow_mul_mem_range ρ (ρ g) φ hint
    (adjoin_eq_top f hV hU) hφ I hI hfin h
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨ψ, hψ⟩ := hN₀ N hN
  refine ⟨ψ, ?_⟩
  change algebraMap Γ(Y, V) Γ(Y, V ⊓ U) ψ * (ρ g) ^ N = h
  rw [hψ, mul_right_comm, ← mul_pow, mul_comm φ, hφ, one_pow, one_mul]

end Extension

section Dense

section Top

variable {Y : Type*} [TopologicalSpace Y] [NoetherianSpace Y] [QuasiSober Y] [T0Space Y]

/-- In a Noetherian sober space of dimension at most one, every point outside a dense open is
closed. -/
private theorem isClosed_singleton_of_dense (hdim : topologicalKrullDim Y ≤ 1) {U : Set Y}
    (hU : IsOpen U) (hd : Dense U) {y : Y} (hy : y ∉ U) : IsClosed ({y} : Set Y) := by
  by_contra hcl
  have h1 : ¬ closure ({y} : Set Y) ⊆ {y} := fun h =>
    hcl (closure_eq_iff_isClosed.1 (h.antisymm subset_closure))
  obtain ⟨z, hz, hzy⟩ := Set.not_subset.1 h1
  have hzy' : z ≠ y := hzy
  let K := irreducibleComponent y
  have hK : IsIrreducible K := isIrreducible_irreducibleComponent
  have hKc : IsClosed K := isClosed_irreducibleComponent
  obtain ⟨η, hη⟩ := QuasiSober.sober hK hKc
  obtain ⟨o, ho, hon, hoK⟩ := NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent K
    (irreducibleComponent_mem_irreducibleComponents y)
  obtain ⟨w, hwo, hwU⟩ := hd.inter_open_nonempty o ho hon
  have hηU : η ∈ U := (hη.specializes (hoK hwo)).mem_open hU hwU
  have hηy : η ⤳ y := hη.specializes mem_irreducibleComponent
  have hyz : y ⤳ z := specializes_iff_mem_closure.2 hz
  let cl : Y → IrreducibleCloseds Y := fun x =>
    ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hlt : ∀ {a b : Y}, b ⤳ a → a ≠ b → cl a < cl b := by
    intro a b hab hne
    refine lt_of_le_of_ne ?_ ?_
    · change closure {a} ⊆ closure {b}
      exact hab.closure_subset
    · intro h
      have h' : closure {a} = closure {b} := congrArg (fun t : IrreducibleCloseds Y => (t : Set Y))
        h
      exact hne ((specializes_iff_closure_subset.2 h'.ge).antisymm
        (specializes_iff_closure_subset.2 h'.le)).eq
  have h2 : cl z < cl y := hlt hyz hzy'
  have h3 : cl y < cl η := hlt hηy (fun h => hy (h ▸ hηU))
  let p : LTSeries (IrreducibleCloseds Y) :=
    ((RelSeries.singleton _ (cl η)).cons (cl y) (by exact h3)).cons (cl z) (by exact h2)
  have h4 := (Order.LTSeries.length_le_krullDim p).trans hdim
  have h5 : p.length = 2 := rfl
  rw [h5] at h4
  norm_num at h4

private theorem finite_compl_of_dense (hdim : topologicalKrullDim Y ≤ 1) {U : Set Y}
    (hU : IsOpen U) (hd : Dense U) : (Uᶜ).Finite := by
  obtain ⟨S, hS, hSc, hSi, hSU⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hU.isClosed_compl
  rw [hSU]
  refine hS.sUnion fun t ht => ?_
  obtain ⟨η, hη⟩ := QuasiSober.sober (hSi t ht) (hSc t ht)
  have h1 : η ∈ Uᶜ := by
    rw [hSU]
    exact ⟨t, ht, hη.mem⟩
  have h2 : t = {η} := by
    rw [← hη.def, (isClosed_singleton_of_dense hdim hU hd h1).closure_eq]
  rw [h2]
  exact Set.finite_singleton η

end Top

section Sch

variable {Y : Scheme.{u}}

private theorem isAffineOpen_sup {U V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (h : Disjoint U V) : IsAffineOpen (U ⊔ V) := by
  let g : Bool → Y.Opens := fun b => cond b U V
  have : ∀ b, IsAffine (g b).toScheme := by
    intro b
    cases b
    · exact hV
    · exact hU
  have hd : Pairwise (Function.onFun Disjoint (fun b => Set.range (g b).ι)) := by
    have key : Disjoint (Set.range U.ι) (Set.range V.ι) := by
      rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
      rw [Set.disjoint_iff]
      intro x hx
      have := (disjoint_iff.1 h).le hx
      exact this
    intro a b hab
    cases a <;> cases b
    · exact absurd rfl hab
    · exact key.symm
    · exact key
    · exact absurd rfl hab
  have := isOpenImmersion_sigmaDesc (g := fun b => (g b).toScheme) (fun b => (g b).ι) hd
  have h1 := isAffineOpen_opensRange (Sigma.desc fun b => (g b).ι)
  have key : ∀ (i : Bool) (w : (g i).toScheme),
      (Sigma.desc fun b => (g b).ι) (Sigma.ι (fun b => (g b).toScheme) i w) = w.1 := by
    intro i w
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
    rfl
  convert h1
  ext x
  constructor
  · rintro (hx | hx)
    · exact ⟨_, key true ⟨x, hx⟩⟩
    · exact ⟨_, key false ⟨x, hx⟩⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨i, w, rfl⟩ : ∃ (i : Bool) (w : (g i).toScheme),
        Sigma.ι (fun b => (g b).toScheme) i w = z := by
      obtain ⟨i, w, hw⟩ := (sigmaOpenCover (fun b => (g b).toScheme)).exists_eq z
      exact ⟨i, w, hw⟩
    change (Sigma.desc fun b => (g b).ι) (Sigma.ι (fun b => (g b).toScheme) i w) ∈ U ⊔ V
    rw [key]
    cases i
    · exact Or.inr w.2
    · exact Or.inl w.2

private theorem exists_dense_isAffineOpen [NoetherianSpace Y] :
    ∃ U : Y.Opens, IsAffineOpen U ∧ Dense (U : Set Y) := by
  obtain ⟨U, hU, hmax⟩ := (wellFounded_gt (α := Y.Opens)).has_min {U | IsAffineOpen U}
    ⟨⊥, isAffineOpen_bot Y⟩
  refine ⟨U, hU, ?_⟩
  rw [dense_iff_inter_open]
  intro O hO ⟨x, hx⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  obtain ⟨V, hV, hxV, hVO⟩ := exists_isAffineOpen_mem_and_subset (U := ⟨O, hO⟩) hx
  have hdisj : Disjoint U V := by
    rw [disjoint_iff]
    ext z
    constructor
    · intro hz
      have : z ∈ O ∩ U := ⟨hVO hz.2, hz.1⟩
      rw [hne] at this
      exact this
    · intro hz; exact hz.elim
  refine hmax (U ⊔ V) (isAffineOpen_sup hU hV hdisj) ?_
  refine lt_of_le_of_ne le_sup_left fun h => ?_
  have hxU : x ∈ U := by rw [h]; exact Or.inr hxV
  have : x ∈ O ∩ U := ⟨hx, hxU⟩
  rw [hne] at this
  exact this

end Sch

section Noether

private theorem ringKrullDim_le_of_injective_isIntegral {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Algebra.IsIntegral A B] (h : Function.Injective (algebraMap A B)) :
    ringKrullDim A ≤ ringKrullDim B := by
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 h
  refine iSup_le fun l => ?_
  obtain ⟨Q, hQ1, hQ2⟩ := Ideal.nonempty_primesOver (S := B) l.head.asIdeal
  have := hQ1
  obtain ⟨L, hL, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
  rw [← hL]
  exact Order.LTSeries.length_le_krullDim L

/-- A finitely generated algebra of dimension at most one over a field is finite over the
polynomial ring in one element. -/
private theorem exists_finite_eval₂ {k R : Type u} [Field k] [CommRing R] [Nontrivial R]
    (c : k →+* R)
    (hc : c.FiniteType) (hdim : ringKrullDim R ≤ 1) : ∃ g : R, (eval₂RingHom c g).Finite := by
  algebraize [c]
  obtain ⟨s, φ, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k R
  have hs : s ≤ 1 := by
    algebraize [φ.toRingHom]
    have : Module.Finite (MvPolynomial (Fin s) k) R := hfin
    have : Algebra.IsIntegral (MvPolynomial (Fin s) k) R := inferInstance
    have h1 := ringKrullDim_le_of_injective_isIntegral (A := MvPolynomial (Fin s) k) (B := R) hinj
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      zero_add] at h1
    have h2 := h1.trans hdim
    simpa using h2
  obtain ⟨g, hg⟩ : ∃ g : R, ∀ i : Fin s, φ (MvPolynomial.X i) = g := by
    interval_cases s
    · exact ⟨0, fun i => i.elim0⟩
    · exact ⟨φ (MvPolynomial.X 0), fun i => by rw [Subsingleton.elim i 0]⟩
  refine ⟨g, ?_⟩
  let σ : MvPolynomial (Fin s) k →+* k[X] := MvPolynomial.eval₂Hom C fun _ => X
  have hσ : (eval₂RingHom c g).comp σ = φ.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun i => ?_)
    · simp only [σ, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, coe_eval₂RingHom, eval₂_C]
      exact (φ.commutes a).symm
    · simp only [σ, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', coe_eval₂RingHom, eval₂_X]
      exact (hg i).symm
  refine RingHom.Finite.of_comp_finite (f := σ) ?_
  rw [hσ]
  exact hfin

end Noether

end Dense

section Gluing

variable {Y : Scheme.{u}} {k : Type u} [Field k] (f : Y ⟶ Spec (.of k))

/-- The zero locus of a function `g` on an affine open `U` is closed in the whole scheme, when the
functions on `U` are finite over the polynomial ring in `g`. -/
private theorem isClosed_sdiff_basicOpen [IsSeparated f] {U : Y.Opens} (hU : IsAffineOpen U)
    (g : Γ(Y, U))
    (hg : (eval₂RingHom (scalar f U) g).Finite) :
    IsClosed ((U : Set Y) \ Y.basicOpen g) := by
  let q : Γ(Y, U) →+* Γ(Y, U) ⧸ Ideal.span {g} := Ideal.Quotient.mk _
  have h1 : (q.comp (scalar f U)).Finite := by
    refine RingHom.Finite.of_comp_finite (f := evalRingHom (0 : k)) ?_
    have h2 : (q.comp (scalar f U)).comp (evalRingHom (0 : k)) =
        q.comp (eval₂RingHom (scalar f U) g) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simp
      · have : q g = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self g)
        simp [this]
    rw [h2]
    exact (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp hg
  let e : U ≤ f ⁻¹ᵁ ⊤ := le_top
  have h3 : (q.comp (f.appLE ⊤ U e).hom).Finite := by
    refine RingHom.Finite.of_comp_finite (f := (Scheme.ΓSpecIso (.of k)).inv.hom) ?_
    exact h1
  let i : Spec (.of (Γ(Y, U) ⧸ Ideal.span {g})) ⟶ Y := Spec.map (CommRingCat.ofHom q) ≫ hU.fromSpec
  have hi : IsFinite (i ≫ f) := by
    have h4 : i ≫ f = Spec.map (f.appLE ⊤ U e ≫ CommRingCat.ofHom q) ≫
        (isAffineOpen_top (Spec (.of k))).fromSpec := by
      rw [Spec.map_comp, Category.assoc, Category.assoc]
      rw [IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU e]
    rw [h4]
    have : IsFinite (Spec.map (f.appLE ⊤ U e ≫ CommRingCat.ofHom q)) := by
      rw [IsFinite.SpecMap_iff]
      exact h3
    have : IsIso (isAffineOpen_top (Spec (.of k))).fromSpec := by
      rw [IsAffineOpen.fromSpec_top]
      infer_instance
    infer_instance
  have : IsProper i := IsProper.of_comp i f
  have h5 : Set.range i = (U : Set Y) \ Y.basicOpen g := by
    have h6 : Set.range (Spec.map (CommRingCat.ofHom q)) =
        ((PrimeSpectrum.basicOpen g : Opens (PrimeSpectrum Γ(Y, U))) : Set (PrimeSpectrum _))ᶜ := by
      change Set.range (PrimeSpectrum.comap q) = _
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
        PrimeSpectrum.zeroLocus_span, PrimeSpectrum.basicOpen_eq_zeroLocus_compl, compl_compl]
    have h7 : Set.range i = hU.fromSpec '' Set.range (Spec.map (CommRingCat.ofHom q)) := by
      rw [← Set.range_comp]; rfl
    rw [h7, h6]
    refine (Set.image_compl_eq_range_sdiff_image hU.fromSpec.isOpenEmbedding.injective _).trans ?_
    rw [hU.range_fromSpec, ← hU.fromSpec_image_basicOpen g]
    rfl
  rw [← h5]
  exact i.isClosedMap.isClosed_range

/-- Let `U` and `W` cover a separated scheme over a field `k`, with `U` affine and its complement
a finite set of closed points. Suppose the functions on `U` are integral over `k[g]` and `g` is
invertible on `W ⊓ U`. For each function `h` on `W ⊓ U`, the quotient `h / g^N` extends to `W`
for all sufficiently large `N`. -/
private theorem exists_extend_both [IsSeparated f] {U W : Y.Opens} (hU : IsAffineOpen U)
    (hfin : ((U : Set Y)ᶜ).Finite) (hcl : ∀ y ∈ (U : Set Y)ᶜ, IsClosed ({y} : Set Y))
    (g : Γ(Y, U)) (hg : (eval₂RingHom (scalar f U) g).IsIntegral)
    (hW : W ⊓ U ≤ Y.basicOpen g) (hUW : U ⊔ W = ⊤) (h : Γ(Y, W ⊓ U)) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ ψ : Γ(Y, W),
      Y.presheaf.map (homOfLE inf_le_left).op ψ *
        Y.presheaf.map (homOfLE inf_le_right).op g ^ N = h := by
  have : Y.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  -- affine neighbourhoods of the missing points
  have h1 : ∀ y : ((U : Set Y)ᶜ : Set Y), ∃ V : Y.Opens, IsAffineOpen V ∧ y.1 ∈ V ∧ V ≤ W ∧
      ∀ z ∈ V, z ∉ U → z = y.1 := by
    intro y
    have hyW : y.1 ∈ W := by
      have : y.1 ∈ U ⊔ W := by rw [hUW]; trivial
      exact this.resolve_left y.2
    let O : Y.Opens := W ⊓ ⟨((U : Set Y)ᶜ \ {y.1})ᶜ, by
      rw [isOpen_compl_iff]
      have : ((U : Set Y)ᶜ \ {y.1}) = ⋃ z ∈ ((U : Set Y)ᶜ \ {y.1}), {z} := by
        ext z; simp
      rw [this]
      exact (hfin.subset Set.sdiff_subset).isClosed_biUnion fun z hz => hcl z hz.1⟩
    obtain ⟨V, hV, hyV, hVO⟩ := exists_isAffineOpen_mem_and_subset (U := O) (x := y.1)
      ⟨hyW, fun h => h.2 rfl⟩
    refine ⟨V, hV, hyV, fun z hz => (hVO hz).1, fun z hz hzU => ?_⟩
    by_contra hne
    exact (hVO hz).2 ⟨hzU, hne⟩
  choose V hV hyV hVW hVU using h1
  have h2 : ∀ y : ((U : Set Y)ᶜ : Set Y), V y ⊓ U ≤ W ⊓ U := fun y => inf_le_inf_right _ (hVW y)
  choose N hN using fun y => exists_extend f (hV y) hU g hg ((h2 y).trans hW)
    (Y.presheaf.map (homOfLE (h2 y)).op h)
  have := hfin.fintype
  refine ⟨Finset.univ.sup N, fun n hn => ?_⟩
  choose ψ hψ using fun y => hN y n ((Finset.le_sup (Finset.mem_univ y)).trans hn)
  -- the inverse of `g` on the overlap
  have hu : IsUnit (Y.presheaf.map (homOfLE (inf_le_right : W ⊓ U ≤ U)).op g) := by
    have h1 := (RingedSpace.isUnit_res_basicOpen _ g).map (Y.presheaf.map (homOfLE hW).op).hom
    have h2 : (Y.presheaf.map (homOfLE hW).op).hom
        (Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op g) =
        Y.presheaf.map (homOfLE (inf_le_right : W ⊓ U ≤ U)).op g := by
      change (Y.presheaf.map _ ≫ Y.presheaf.map _) g = _
      rw [← Functor.map_comp]
      rfl
    rw [← h2]
    exact h1
  obtain ⟨φ, hφ⟩ := hu.exists_right_inv
  let VV : Option ((U : Set Y)ᶜ : Set Y) → Y.Opens := fun i => i.elim (W ⊓ U) V
  let sf : ∀ i, Γ(Y, VV i) := fun i => match i with
    | none => h * φ ^ n
    | some y => ψ y
  have hVVW : ∀ i, VV i ≤ W := by
    rintro (_ | y)
    · exact inf_le_left
    · exact hVW y
  have key : ∀ (i) (O : Y.Opens) (hO : O ≤ VV i) (hO' : O ≤ W ⊓ U),
      Y.presheaf.map (homOfLE hO).op (sf i) *
        Y.presheaf.map (homOfLE (hO'.trans inf_le_right)).op g ^ n =
          Y.presheaf.map (homOfLE hO').op h := by
    rintro (_ | y) O hO hO'
    · change Y.presheaf.map (homOfLE hO').op (h * φ ^ n) * _ = _
      have e1 : Y.presheaf.map (homOfLE (hO'.trans inf_le_right)).op g =
          Y.presheaf.map (homOfLE hO').op (Y.presheaf.map (homOfLE inf_le_right).op g) := by
        rw [← CommRingCat.comp_apply, ← Functor.map_comp]
        rfl
      rw [e1, ← map_pow, ← map_mul, mul_assoc, ← mul_pow, mul_comm φ, hφ, one_pow, mul_one]
    · have hO'' : O ≤ V y ⊓ U := le_inf hO (hO'.trans inf_le_right)
      have := congrArg (Y.presheaf.map (homOfLE hO'').op) (hψ y)
      rw [map_mul, map_pow] at this
      simp only [← CommRingCat.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp] at this
      exact this
  have hunit : ∀ (O : Y.Opens) (hO' : O ≤ W ⊓ U),
      IsUnit (Y.presheaf.map (homOfLE (hO'.trans inf_le_right)).op g ^ n) := by
    intro O hO'
    have e1 : Y.presheaf.map (homOfLE (hO'.trans inf_le_right)).op g =
        Y.presheaf.map (homOfLE hO').op (Y.presheaf.map (homOfLE inf_le_right).op g) := by
      rw [← CommRingCat.comp_apply, ← Functor.map_comp]
      rfl
    rw [e1]
    exact (hu.map (Y.presheaf.map (homOfLE hO').op).hom).pow n
  have hinter : ∀ i j, i ≠ j → VV i ⊓ VV j ≤ W ⊓ U := by
    rintro (_ | y) (_ | z) hij
    · exact absurd rfl hij
    · exact inf_le_left
    · exact inf_le_right
    · intro x hx
      refine ⟨hVW y hx.1, ?_⟩
      by_contra hxU
      exact hij (congrArg some (Subtype.ext ((hVU y x hx.1 hxU).symm.trans (hVU z x hx.2 hxU))))
  obtain ⟨σ, hσ, -⟩ := TopCat.Sheaf.existsUnique_gluing' Y.sheaf VV W
    (fun i => homOfLE (hVVW i)) (by
      intro x hx
      by_cases hxU : x ∈ U
      · exact Opens.mem_iSup.2 ⟨none, hx, hxU⟩
      · exact Opens.mem_iSup.2 ⟨some ⟨x, hxU⟩, hyV ⟨x, hxU⟩⟩) sf (by
      intro i j
      by_cases hij : i = j
      · subst hij; rfl
      · have h3 := hinter i j hij
        apply (hunit _ h3).mul_left_injective
        exact (key i _ inf_le_left h3).trans (key j _ inf_le_right h3).symm)
  refine ⟨σ, ?_⟩
  have h4 := key none (W ⊓ U) le_rfl le_rfl
  have h5 := hσ none
  have h6 : Y.presheaf.map (homOfLE (inf_le_left : W ⊓ U ≤ W)).op σ = sf none := h5
  rw [h6]
  have h7 : ∀ z : Γ(Y, W ⊓ U), Y.presheaf.map (homOfLE (le_refl (W ⊓ U))).op z = z := fun z => by
    have : (homOfLE (le_refl (W ⊓ U))).op = 𝟙 _ := Subsingleton.elim _ _
    rw [this, CategoryTheory.Functor.map_id]
    rfl
  have h8 := h4.trans (h7 h)
  refine Eq.trans ?_ h8
  congr 1
  exact (h7 _).symm

end Gluing

section Line

variable {Y : Scheme.{u}} {k : Type u} [Field k] (f : Y ⟶ Spec (.of k))

/-- The morphism from an open to the affine line given by a function on it. -/
private noncomputable def toLine (O : Y.Opens) (s : Γ(Y, O)) : O.toScheme ⟶ Spec (.of k[X]) :=
  O.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (eval₂RingHom (scalar f O) s))

private theorem mem_toLine_iff (O : Y.Opens) (s : Γ(Y, O)) (w : O.toScheme) (p : k[X]) :
    p ∈ (show PrimeSpectrum k[X] from toLine f O s w).asIdeal ↔
      w.1 ∉ Y.basicOpen (eval₂ (scalar f O) s p) := by
  have h : w ∈ (O.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen (eval₂ (scalar f O) s p)) ↔
      w ∈ O.ι ⁻¹ᵁ Y.basicOpen (eval₂ (scalar f O) s p) := by
    rw [Scheme.Opens.toSpecΓ_preimage_basicOpen]
  have h2 : p ∈ (show PrimeSpectrum k[X] from toLine f O s w).asIdeal ↔
      eval₂ (scalar f O) s p ∈ (show PrimeSpectrum Γ(Y, O) from O.toSpecΓ w).asIdeal := by
    rfl
  rw [h2, ← not_iff_not, not_not]
  exact h

private theorem scalar_comp_toSpecΓ (O : Y.Opens) :
    O.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (scalar f O)) = O.ι ≫ f := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop]
  let φ : CommRingCat.of k ⟶ Γ(Y, O) :=
    (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ Y.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op
  have h1 : (Spec.map φ).appTop ≫ (Scheme.ΓSpecIso Γ(Y, O)).hom = _ :=
    Scheme.ΓSpecIso_naturality φ
  rw [← Category.assoc]
  refine Eq.trans (congrArg (fun t => t ≫ O.topIso.inv) h1) ?_
  simp only [φ, Category.assoc, Iso.hom_inv_id_assoc]
  congr 1
  rw [Scheme.Opens.ι_appTop]
  exact (Y.presheaf.map_comp _ _).symm.trans (congrArg _ (Subsingleton.elim _ _))

private theorem toLine_comp (O : Y.Opens) (s : Γ(Y, O)) :
    toLine f O s ≫ Spec.map (CommRingCat.ofHom C) = O.ι ≫ f := by
  rw [toLine, Category.assoc, ← Spec.map_comp, ← scalar_comp_toSpecΓ]
  congr 3
  ext c
  simp

/-- On the overlap, two points with the same image under `s` have the same image under its
inverse `g`. -/
private theorem toLine_eq_of_inverse {O₁ O₂ : Y.Opens} (s : Γ(Y, O₁)) (g : Γ(Y, O₂))
    (h : Y.presheaf.map (homOfLE inf_le_left).op s * Y.presheaf.map (homOfLE inf_le_right).op g =
      (1 : Γ(Y, O₁ ⊓ O₂))) {w w' : Y} (hw : w ∈ O₁ ⊓ O₂) (hw' : w' ∈ O₁ ⊓ O₂)
    (hs : toLine f O₁ s ⟨w, hw.1⟩ = toLine f O₁ s ⟨w', hw'.1⟩) :
    toLine f O₂ g ⟨w, hw.2⟩ = toLine f O₂ g ⟨w', hw'.2⟩ := by
  have key : ∀ (p : k[X]) (z : Y), z ∈ O₁ ⊓ O₂ →
      (z ∈ Y.basicOpen (eval₂ (scalar f O₂) g p) ↔
        z ∈ Y.basicOpen (eval₂ (scalar f O₁) s p.reverse)) := by
    intro p z hz
    let ρ₁ : Γ(Y, O₁) →+* Γ(Y, O₁ ⊓ O₂) := (Y.presheaf.map (homOfLE inf_le_left).op).hom
    let ρ₂ : Γ(Y, O₂) →+* Γ(Y, O₁ ⊓ O₂) := (Y.presheaf.map (homOfLE inf_le_right).op).hom
    have h' : ρ₂ g * ρ₁ s = 1 := by rw [mul_comm]; exact h
    let _ : Invertible (ρ₂ g) := ⟨ρ₁ s, by rw [mul_comm]; exact h', h'⟩
    have e1 : ρ₂ (eval₂ (scalar f O₂) g p) = eval₂ (scalar f (O₁ ⊓ O₂)) (ρ₂ g) p := by
      rw [hom_eval₂]
      congr 1
      ext c
      exact scalar_res f _ c
    have e2 : ρ₁ (eval₂ (scalar f O₁) s p.reverse) =
        eval₂ (scalar f (O₁ ⊓ O₂)) (⅟(ρ₂ g)) p.reverse := by
      rw [hom_eval₂]
      congr 1
      ext c
      exact scalar_res f _ c
    have e3 := eval₂_reverse_mul_pow (scalar f (O₁ ⊓ O₂)) (ρ₂ g) p
    rw [← e1, ← e2] at e3
    have e4 : Y.basicOpen (ρ₂ (eval₂ (scalar f O₂) g p)) =
        Y.basicOpen (ρ₁ (eval₂ (scalar f O₁) s p.reverse)) := by
      rw [← e3, Scheme.basicOpen_mul, Scheme.basicOpen_of_isUnit _ ((isUnit_of_invertible _).pow _)]
      exact inf_eq_left.2 (Y.basicOpen_le _)
    have e5 : Y.basicOpen (ρ₂ (eval₂ (scalar f O₂) g p)) = (O₁ ⊓ O₂) ⊓
        Y.basicOpen (eval₂ (scalar f O₂) g p) := Scheme.basicOpen_res _ _ _
    have e6 : Y.basicOpen (ρ₁ (eval₂ (scalar f O₁) s p.reverse)) = (O₁ ⊓ O₂) ⊓
        Y.basicOpen (eval₂ (scalar f O₁) s p.reverse) := Scheme.basicOpen_res _ _ _
    have e7 := congrArg (fun T : Y.Opens => z ∈ T) (e5.symm.trans (e4.trans e6))
    simp only [Opens.mem_inf, eq_iff_iff] at e7
    constructor
    · intro hz'; exact (e7.1 ⟨hz, hz'⟩).2
    · intro hz'; exact (e7.2 ⟨hz, hz'⟩).2
  apply PrimeSpectrum.ext
  ext p
  have h1 := mem_toLine_iff f O₂ g ⟨w, hw.2⟩ p
  have h2 := mem_toLine_iff f O₂ g ⟨w', hw'.2⟩ p
  have h3 := mem_toLine_iff f O₁ s ⟨w, hw.1⟩ p.reverse
  have h4 := mem_toLine_iff f O₁ s ⟨w', hw'.1⟩ p.reverse
  rw [hs, h4] at h3
  refine h1.trans (Iff.trans ?_ h2.symm)
  change w ∉ _ ↔ w' ∉ _
  rw [key p w hw, key p w' hw']
  exact h3.symm

end Line

section Graph

variable {k : Type u} [Field k]

/-- The coordinate on the affine line. -/
private noncomputable def coord (k : Type u) [Field k] : Γ(Spec (.of k[X]), ⊤) :=
  (Scheme.ΓSpecIso (.of k[X])).inv X

private theorem hom_ext_line {Z : Scheme.{u}} {a b : Z ⟶ Spec (.of k[X])}
    (h1 : a ≫ Spec.map (CommRingCat.ofHom C) = b ≫ Spec.map (CommRingCat.ofHom C))
    (h2 : a.appTop (coord k) = b.appTop (coord k)) : a = b := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of k[X])).inv]
  refine CommRingCat.hom_ext (Polynomial.ringHom_ext (fun c => ?_) h2)
  have h3 := congrArg (fun t => (Scheme.ΓSpecIso (.of k)).inv ≫ Scheme.Hom.appTop t) h1
  simp only [Scheme.Hom.comp_appTop] at h3
  have h4 : (Scheme.ΓSpecIso (.of k)).inv ≫ (Spec.map (CommRingCat.ofHom (C : k →+* k[X]))).appTop =
      CommRingCat.ofHom C ≫ (Scheme.ΓSpecIso (.of k[X])).inv :=
    (Scheme.ΓSpecIso_inv_naturality _).symm
  rw [reassoc_of% h4, reassoc_of% h4] at h3
  exact ConcreteCategory.congr_hom h3 c

variable {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k))

private theorem toLine_appTop_coord (O : Y.Opens) (s : Γ(Y, O)) :
    (toLine f O s).appTop (coord k) = O.topIso.inv s := by
  let φ : CommRingCat.of k[X] ⟶ Γ(Y, O) := CommRingCat.ofHom (eval₂RingHom (scalar f O) s)
  have h1 : (Scheme.ΓSpecIso (.of k[X])).inv ≫ (Spec.map φ).appTop =
      φ ≫ (Scheme.ΓSpecIso Γ(Y, O)).inv := (Scheme.ΓSpecIso_inv_naturality _).symm
  have h2 : (Scheme.ΓSpecIso (.of k[X])).inv ≫ (toLine f O s).appTop = φ ≫ O.topIso.inv := by
    rw [toLine, Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop]
    change (Scheme.ΓSpecIso (.of k[X])).inv ≫ (Spec.map φ).appTop ≫ _ = _
    rw [reassoc_of% h1, Iso.inv_hom_id_assoc]
  have h3 := ConcreteCategory.congr_hom h2 X
  refine h3.trans ?_
  change O.topIso.inv (eval₂ (scalar f O) s X) = _
  rw [eval₂_X]

private theorem le_pre_top {Z X : Scheme.{u}} (q : Z ⟶ X) (O : Z.Opens) : O ≤ q ⁻¹ᵁ ⊤ := fun _ _ =>
    trivial

private theorem appLE_appLE_apply {Z X X' : Scheme.{u}} (q : Z ⟶ X) (a : X ⟶ X') (V : X'.Opens)
    (O : X.Opens)
    (O' : Z.Opens) (e₁ : O ≤ a ⁻¹ᵁ V) (e₂ : O' ≤ q ⁻¹ᵁ O) (e₃ : O' ≤ (q ≫ a) ⁻¹ᵁ V) (s : Γ(X', V)) :
    q.appLE O O' e₂ (a.appLE V O e₁ s) = (q ≫ a).appLE V O' e₃ s :=
  ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE q a V O O' e₁ e₂) s

private theorem appLE_congr_apply {Z X : Scheme.{u}} {q q' : Z ⟶ X} (h : q = q') (V : X.Opens)
    (O : Z.Opens)
    (e : O ≤ q ⁻¹ᵁ V) (e' : O ≤ q' ⁻¹ᵁ V) (s : Γ(X, V)) : q.appLE V O e s = q'.appLE V O e' s := by
  subst h; rfl

/-- The graph of the function `ψ` on `W` is closed in the product of `Y` with the affine line, when
`Y` is covered by `U` and `W` and `ψ` is the inverse of `g` on the overlap `D(g)`. -/
private theorem isClosed_range_graph {P : Scheme.{u}} {a : P ⟶ Y} {b : P ⟶ Spec (.of k[X])}
    (hP : IsPullback a b f (Spec.map (CommRingCat.ofHom C))) {U W : Y.Opens} (g : Γ(Y, U))
    (ψ : Γ(Y, W)) (hW' : Y.basicOpen g ≤ W) (hUW : U ⊔ W = ⊤)
    (h : Y.presheaf.map (homOfLE inf_le_left).op ψ * Y.presheaf.map (homOfLE inf_le_right).op g =
      (1 : Γ(Y, W ⊓ U)))
    (ι : W.toScheme ⟶ P) (hι1 : ι ≫ a = W.ι) (hι2 : ι ≫ b = toLine f W ψ) :
    IsClosed (Set.range ι) := by
  let δ : Γ(P, a ⁻¹ᵁ W) := a.appLE W (a ⁻¹ᵁ W) le_rfl ψ -
    b.appLE ⊤ (a ⁻¹ᵁ W) (le_pre_top _ _) (coord k)
  let δ' : Γ(P, a ⁻¹ᵁ U) := b.appLE ⊤ (a ⁻¹ᵁ U) (le_pre_top _ _) (coord k) *
    a.appLE U (a ⁻¹ᵁ U) le_rfl g - 1
  -- the value of `ψ` on `W`
  have hcoord : ∀ (O : W.toScheme.Opens) (e : O ≤ W.ι ⁻¹ᵁ W),
      (toLine f W ψ).appLE ⊤ O (le_pre_top _ _) (coord k) = W.ι.appLE W O e ψ := by
    intro O e
    have h1 : (toLine f W ψ).appLE ⊤ O (le_pre_top _ _) (coord k) =
        W.toScheme.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op ((toLine f W ψ).appTop (coord k)) :=
      rfl
    rw [h1, toLine_appTop_coord, Scheme.Opens.ι_appLE, ← CommRingCat.comp_apply]
    congr 2
    exact (Y.presheaf.map_comp _ _).symm.trans (congrArg _ (Subsingleton.elim _ _))
  -- a residue field point at which the coordinate is the value of `ψ` lies on the graph
  have hmem : ∀ (z : P) (hz : a z ∈ W)
      (e : (⊤ : (Spec (P.residueField z)).Opens) ≤ (P.fromSpecResidueField z ≫ a) ⁻¹ᵁ W),
      ((P.fromSpecResidueField z ≫ a).appLE W ⊤ e ψ =
        (P.fromSpecResidueField z ≫ b).appLE ⊤ ⊤ le_top (coord k)) → z ∈ Set.range ι := by
    intro z hz e hval
    let z₀ := P.fromSpecResidueField z
    let t : Spec (P.residueField z) ⟶ W.toScheme := IsOpenImmersion.lift W.ι (z₀ ≫ a) (by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact e (Set.mem_univ x))
    have ht : t ≫ W.ι = z₀ ≫ a := IsOpenImmersion.lift_fac _ _ _
    have ht' : t ≫ ι = z₀ := by
      apply hP.hom_ext
      · rw [Category.assoc, hι1, ht]
      · rw [Category.assoc, hι2]
        apply hom_ext_line
        · rw [Category.assoc, toLine_comp, reassoc_of% ht, Category.assoc, hP.w]
        · have h1 : (t ≫ toLine f W ψ).appTop (coord k) =
              (t ≫ W.ι).appLE W ⊤ (by rw [ht]; exact e) ψ := by
            rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
            have h2 := hcoord ⊤ (fun x _ => x.2)
            have h3 : (toLine f W ψ).appLE ⊤ ⊤ (le_pre_top _ _) = (toLine f W ψ).appTop :=
              Scheme.Hom.appLE_eq_app _
            rw [h3] at h2
            rw [h2]
            have h4 : t.appTop = t.appLE ⊤ ⊤ le_top := (Scheme.Hom.appLE_eq_app _).symm
            rw [h4]
            exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE t W.ι W ⊤ ⊤ _ _) ψ
          rw [h1]
          simp only [ht]
          refine hval.trans ?_
          exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app (z₀ ≫ b) (U := ⊤)) _
    obtain ⟨x, hx⟩ : z ∈ Set.range z₀ := by rw [P.range_fromSpecResidueField]; rfl
    exact ⟨t x, by rw [← Scheme.Hom.comp_apply, ht', hx]⟩
  have hset : Set.range ι = ((P.basicOpen δ ⊔ P.basicOpen δ' : P.Opens) : Set P)ᶜ := by
    ext z
    constructor
    · rintro ⟨w, rfl⟩ (hw | hw)
      · have e : (⊤ : W.toScheme.Opens) ≤ ι ⁻¹ᵁ (a ⁻¹ᵁ W) := by
          intro x _
          change (ι ≫ a) x ∈ W
          rw [hι1]; exact x.2
        have h1 : ι.appLE (a ⁻¹ᵁ W) ⊤ e δ = 0 := by
          have e2 : (⊤ : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ W := fun x _ => x.2
          rw [map_sub, appLE_appLE_apply ι a W _ ⊤ _ e (by rw [hι1]; exact e2),
            appLE_appLE_apply ι b ⊤ _ ⊤ _ e (le_pre_top _ _),
            appLE_congr_apply hι1 W ⊤ _ e2, appLE_congr_apply hι2 ⊤ ⊤ _ (le_pre_top _ _),
            hcoord ⊤ e2, sub_self]
        have h2 := Scheme.basicOpen_appLE ι ⊤ (a ⁻¹ᵁ W) e δ
        rw [h1, Scheme.basicOpen_zero] at h2
        have h3 : w ∈ (⊤ : W.toScheme.Opens) ⊓ ι ⁻¹ᵁ P.basicOpen δ := ⟨trivial, hw⟩
        rw [← h2] at h3
        exact h3
      · have hwU : w.1 ∈ U := by
          have h1 : (ι ≫ a) w ∈ U := P.basicOpen_le δ' hw
          rw [hι1] at h1; exact h1
        have e : W.ι ⁻¹ᵁ U ≤ ι ⁻¹ᵁ (a ⁻¹ᵁ U) := by
          intro x hx
          change (ι ≫ a) x ∈ U
          rw [hι1]; exact hx
        have e' : W.ι ⁻¹ᵁ U ≤ W.ι ⁻¹ᵁ (W ⊓ U) := fun x hx => ⟨x.2, hx⟩
        have h1 : ι.appLE (a ⁻¹ᵁ U) (W.ι ⁻¹ᵁ U) e δ' = 0 := by
          have e2 : W.ι ⁻¹ᵁ U ≤ W.ι ⁻¹ᵁ W := fun x _ => x.2
          rw [map_sub, map_mul, map_one, appLE_appLE_apply ι a U _ _ _ e (by rw [hι1]),
            appLE_appLE_apply ι b ⊤ _ _ _ e (le_pre_top _ _),
            appLE_congr_apply hι1 U _ _ le_rfl, appLE_congr_apply hι2 ⊤ _ _ (le_pre_top _ _),
            hcoord _ e2]
          have h2 := congrArg (W.ι.appLE (W ⊓ U) (W.ι ⁻¹ᵁ U) e') h
          rw [map_mul, map_one, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
            Scheme.Hom.map_appLE, Scheme.Hom.map_appLE] at h2
          rw [h2, sub_self]
        have h2 := Scheme.basicOpen_appLE ι (W.ι ⁻¹ᵁ U) (a ⁻¹ᵁ U) e δ'
        rw [h1, Scheme.basicOpen_zero] at h2
        have h3 : w ∈ (W.ι ⁻¹ᵁ U) ⊓ ι ⁻¹ᵁ P.basicOpen δ' := ⟨hwU, hw⟩
        rw [← h2] at h3
        exact h3
    · intro hz
      have hz1 : z ∉ P.basicOpen δ := fun h => hz (Or.inl h)
      have hz2 : z ∉ P.basicOpen δ' := fun h => hz (Or.inr h)
      let z₀ := P.fromSpecResidueField z
      have hz₀ : ∀ x, z₀ x = z := fun x => P.fromSpecResidueField_apply z x
      have hvan : ∀ (O : P.Opens) (e : (⊤ : (Spec (P.residueField z)).Opens) ≤ z₀ ⁻¹ᵁ O)
          (s : Γ(P, O)), z ∉ P.basicOpen s → z₀.appLE O ⊤ e s = 0 := by
        intro O e s hs
        rw [← basicOpen_eq_bot_iff, Scheme.basicOpen_appLE]
        rw [eq_bot_iff]
        intro x hx
        apply hs
        rw [← hz₀ x]
        exact hx.2
      by_cases hW : a z ∈ W
      · have e : (⊤ : (Spec (P.residueField z)).Opens) ≤ z₀ ⁻¹ᵁ (a ⁻¹ᵁ W) := by
          intro x _
          change a (z₀ x) ∈ W
          rw [hz₀]; exact hW
        have h1 := hvan _ e δ hz1
        have e3 : (⊤ : (Spec (P.residueField z)).Opens) ≤ (z₀ ≫ a) ⁻¹ᵁ W := e
        rw [map_sub, appLE_appLE_apply z₀ a W _ ⊤ _ e e3,
            appLE_appLE_apply z₀ b ⊤ _ ⊤ _ e le_top] at h1
        exact hmem z hW e (sub_eq_zero.1 h1)
      · exfalso
        have hU : a z ∈ U := by
          have : a z ∈ U ⊔ W := by rw [hUW]; trivial
          exact this.resolve_right hW
        have e : (⊤ : (Spec (P.residueField z)).Opens) ≤ z₀ ⁻¹ᵁ (a ⁻¹ᵁ U) := by
          intro x _
          change a (z₀ x) ∈ U
          rw [hz₀]; exact hU
        have h1 := hvan _ e δ' hz2
        have e3 : (⊤ : (Spec (P.residueField z)).Opens) ≤ (z₀ ≫ a) ⁻¹ᵁ U := e
        rw [map_sub, map_mul, map_one, appLE_appLE_apply z₀ a U _ ⊤ _ e e3,
            appLE_appLE_apply z₀ b ⊤ _ ⊤ _ e le_top] at h1
        have h2 := IsUnit.of_mul_eq_one_right _ (sub_eq_zero.1 h1)
        have h3 := Scheme.basicOpen_of_isUnit _ h2
        rw [Scheme.basicOpen_appLE] at h3
        obtain ⟨x, -⟩ : z ∈ Set.range z₀ := by rw [P.range_fromSpecResidueField]; rfl
        have h4 : x ∈ (⊤ : (Spec (P.residueField z)).Opens) := trivial
        rw [← h3] at h4
        apply hW
        apply hW'
        have h5 : a (z₀ x) ∈ Y.basicOpen g := h4.2
        rwa [hz₀] at h5
  rw [hset]
  exact (P.basicOpen δ ⊔ P.basicOpen δ').isOpen.isClosed_compl

/-- The second chart is affine. -/
private theorem isAffineOpen_of_chart [IsProper f] {U W : Y.Opens} (hU : IsAffineOpen U)
    (hfin : ((U : Set Y)ᶜ).Finite) (g : Γ(Y, U))
    (hg : (eval₂RingHom (scalar f U) g).Finite) (ψ : Γ(Y, W))
    (hW' : Y.basicOpen g ≤ W) (hUW : U ⊔ W = ⊤)
    (h : Y.presheaf.map (homOfLE inf_le_left).op ψ * Y.presheaf.map (homOfLE inf_le_right).op g =
      (1 : Γ(Y, W ⊓ U))) : IsAffineOpen W := by
  let p : Spec (.of k[X]) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom C)
  let μ := toLine f W ψ
  have hμ : W.ι ≫ f = μ ≫ p := (toLine_comp f W ψ).symm
  let ι : W.toScheme ⟶ pullback f p := pullback.lift W.ι μ hμ
  have hι1 : ι ≫ pullback.fst f p = W.ι := pullback.lift_fst _ _ _
  have hι2 : ι ≫ pullback.snd f p = μ := pullback.lift_snd _ _ _
  have : IsImmersion (ι ≫ pullback.fst f p) := by rw [hι1]; infer_instance
  have : IsImmersion ι := IsImmersion.of_comp ι (pullback.fst f p)
  have hrange : IsClosed (Set.range ι) :=
    isClosed_range_graph f (IsPullback.of_hasPullback f p) g ψ hW' hUW h ι hι1 hι2
  have : IsClosedImmersion ι := .of_isPreimmersion ι hrange
  have : IsProper μ := by rw [← hι2]; infer_instance
  let γ := toLine f U g
  have hγ : IsFinite γ := by
    have : IsFinite (Spec.map (CommRingCat.ofHom (eval₂RingHom (scalar f U) g))) := by
      rw [IsFinite.SpecMap_iff]; exact hg
    have : IsIso U.toSpecΓ := by
      rw [← hU.isoSpec_hom]; infer_instance
    change IsFinite (U.toSpecΓ ≫ _)
    infer_instance
  have : LocallyQuasiFinite μ := by
    refine LocallyQuasiFinite.of_finite_preimage_singleton _ fun a => ?_
    have hinj : Function.Injective (fun w : W.toScheme => (w.1 : Y)) := Subtype.val_injective
    refine Set.Finite.of_finite_image (f := fun w : W.toScheme => (w.1 : Y)) ?_ hinj.injOn
    by_cases hne : ∃ w : W.toScheme, μ w = a ∧ w.1 ∈ U
    · obtain ⟨w₀, hw₀, hw₀U⟩ := hne
      have hfib : (γ ⁻¹' {γ ⟨w₀.1, hw₀U⟩}).Finite := γ.finite_preimage_singleton _
      refine (hfin.union (hfib.image (fun w : U.toScheme => (w.1 : Y)))).subset ?_
      rintro _ ⟨w, hw, rfl⟩
      by_cases hwU : w.1 ∈ U
      · refine Or.inr ⟨⟨w.1, hwU⟩, ?_, rfl⟩
        exact toLine_eq_of_inverse f ψ g h ⟨w.2, hwU⟩ ⟨w₀.2, hw₀U⟩ (hw.trans hw₀.symm)
      · exact Or.inl hwU
    · refine hfin.subset ?_
      rintro _ ⟨w, hw, rfl⟩
      exact fun hwU => hne ⟨w, hw, hwU⟩
  have : IsFinite μ := .of_isProper_of_locallyQuasiFinite μ
  exact isAffine_of_isAffineHom μ

end Graph

section Charts

variable {k : Type u} [Field k]

private theorem finite_eval₂_pow {R : Type u} [CommRing R] {c : k →+* R} (hc : c.FiniteType) {g : R}
    (hg : (eval₂RingHom c g).Finite) {N : ℕ} (hN : 0 < N) : (eval₂RingHom c (g ^ N)).Finite := by
  let σ : k[X] →+* k[X] := eval₂RingHom C (X ^ N)
  have hσ : σ.IsIntegral := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => exact RingHom.IsIntegralElem.add σ hp hq
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]
      refine RingHom.IsIntegralElem.mul σ ?_ ?_
      · have : σ (C a) = C a := by simp [σ]
        rw [← this]
        exact RingHom.isIntegralElem_map σ
      · have hX : σ.IsIntegralElem (X : k[X]) := by
          let _ := σ.toAlgebra
          have h1 : IsIntegral k[X] ((X : k[X]) ^ N) := by
            have : (X : k[X]) ^ N = algebraMap k[X] k[X] X := by
              change _ = σ X
              simp [σ]
            rw [this]
            exact isIntegral_algebraMap
          exact h1.of_pow hN
        let _ := σ.toAlgebra
        exact IsIntegral.pow (R := k[X]) hX n
  have hcomp : (eval₂RingHom c g).comp σ = eval₂RingHom c (g ^ N) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · simp [σ]
    · simp [σ]
  have h1 : (eval₂RingHom c (g ^ N)).IsIntegral := by
    rw [← hcomp]
    exact RingHom.IsIntegral.trans _ _ hσ hg.to_isIntegral
  refine h1.to_finite ?_
  refine RingHom.FiniteType.of_comp_finiteType (f := (C : k →+* k[X])) ?_
  convert hc
  ext a
  simp

variable {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k))

private theorem scalar_finiteType [LocallyOfFiniteType f] {U : Y.Opens} (hU : IsAffineOpen U) :
    (scalar f U).FiniteType := by
  have h1 := f.finiteType_appLE (isAffineOpen_top _) hU (le_top : U ≤ f ⁻¹ᵁ ⊤)
  have h2 : scalar f U = (f.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom := rfl
  rw [h2]
  exact h1.comp (RingHom.FiniteType.of_surjective _
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv).2)

private theorem ringKrullDim_le (hdim : topologicalKrullDim Y ≤ 1) {U : Y.Opens}
    (hU : IsAffineOpen U) :
    ringKrullDim Γ(Y, U) ≤ 1 := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (hU.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le).trans hdim

private theorem exists_two_charts [IsProper f] [Nonempty Y] (hdim : topologicalKrullDim Y ≤ 1) :
    ∃ U W : Y.Opens, IsAffineOpen U ∧ IsAffineOpen W ∧ U ⊔ W = ⊤ ∧
      ∃ (n : ℕ) (q : Γ(Y, W ⊓ U) →+ (Fin n → k)),
        (∀ (c : k) (x : Γ(Y, W ⊓ U)), q (scalar f _ c * x) = c • q x) ∧
        ∀ x, q x = 0 → ∃ (w : Γ(Y, W)) (u : Γ(Y, U)),
          x = Y.presheaf.map (homOfLE inf_le_left).op w +
            Y.presheaf.map (homOfLE inf_le_right).op u := by
  have : Y.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian Y := { }
  obtain ⟨U, hU, hdense⟩ := exists_dense_isAffineOpen (Y := Y)
  have hfin := finite_compl_of_dense hdim U.2 hdense
  have hcl : ∀ y ∈ (U : Set Y)ᶜ, IsClosed ({y} : Set Y) := fun y hy =>
    isClosed_singleton_of_dense hdim U.2 hdense hy
  have hne : Nonempty U := by
    obtain ⟨y, hy⟩ := hdense.nonempty
    exact ⟨⟨y, hy⟩⟩
  have : Nontrivial Γ(Y, U) := by
    infer_instance
  have hft := scalar_finiteType f hU
  obtain ⟨g, hg⟩ := exists_finite_eval₂ (scalar f U) hft (ringKrullDim_le hdim hU)
  let W : Y.Opens := ⟨((U : Set Y) \ Y.basicOpen g)ᶜ,
    (isClosed_sdiff_basicOpen f hU g hg).isOpen_compl⟩
  have hWU : W ⊓ U = Y.basicOpen g := by
    ext y
    constructor
    · rintro ⟨h1, h2⟩
      by_contra h3
      exact h1 ⟨h2, h3⟩
    · intro h1
      exact ⟨fun h2 => h2.2 h1, Y.basicOpen_le g h1⟩
  have hUW : U ⊔ W = ⊤ := by
    ext y
    simp only [Opens.coe_sup, Set.mem_union, Opens.coe_top, Set.mem_univ, iff_true]
    by_cases hy : y ∈ U
    · exact Or.inl hy
    · exact Or.inr fun h => hy h.1
  have hext := exists_extend_both f hU hfin hcl g hg.to_isIntegral hWU.le hUW
  let ρU : Γ(Y, U) →+* Γ(Y, W ⊓ U) := (Y.presheaf.map (homOfLE inf_le_right).op).hom
  let ρW : Γ(Y, W) →+* Γ(Y, W ⊓ U) := (Y.presheaf.map (homOfLE inf_le_left).op).hom
  -- the second chart is affine
  have hWaff : IsAffineOpen W := by
    obtain ⟨N₀, hN₀⟩ := hext 1
    obtain ⟨ψ, hψ⟩ := hN₀ (N₀ + 1) (Nat.le_succ _)
    refine isAffineOpen_of_chart f hU hfin (g ^ (N₀ + 1))
      (finite_eval₂_pow hft hg (Nat.succ_pos _)) ψ ?_ hUW ?_
    · rw [Scheme.basicOpen_pow _ _ (Nat.succ_pos _), ← hWU]
      exact inf_le_left
    · rw [map_pow]; exact hψ
  refine ⟨U, W, hU, hWaff, hUW, ?_⟩
  -- the inverse of `g`
  obtain ⟨φ, hφ⟩ : ∃ φ, ρU g * φ = 1 := by
    obtain ⟨N₀, hN₀⟩ := hext 1
    obtain ⟨ψ, hψ⟩ := hN₀ (N₀ + 1) (Nat.le_succ _)
    exact ⟨ρW ψ * ρU g ^ N₀, by rw [← hψ, pow_succ]; change _ = ρW ψ * (ρU g ^ N₀ * ρU g); ring⟩
  have hφpow : ∀ n, ρU g ^ n * φ ^ n = 1 := fun n => by rw [← mul_pow, hφ, one_pow]
  let _ : Module k Γ(Y, W ⊓ U) := Module.compHom _ (scalar f (W ⊓ U))
  have hsmul : ∀ (c : k) (x : Γ(Y, W ⊓ U)), c • x = scalar f _ c * x := fun _ _ => rfl
  have hρUc : ∀ c, ρU (scalar f U c) = scalar f _ c := scalar_res f _
  have hρWc : ∀ c, ρW (scalar f W c) = scalar f _ c := scalar_res f _
  let TU : Submodule k Γ(Y, W ⊓ U) :=
    { carrier := Set.range ρU
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
      zero_mem' := ⟨0, map_zero _⟩
      smul_mem' := by
        rintro c _ ⟨a, rfl⟩
        exact ⟨scalar f U c * a, by rw [map_mul, hρUc]; rfl⟩ }
  let TW : Submodule k Γ(Y, W ⊓ U) :=
    { carrier := Set.range ρW
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
      zero_mem' := ⟨0, map_zero _⟩
      smul_mem' := by
        rintro c _ ⟨a, rfl⟩
        exact ⟨scalar f W c * a, by rw [map_mul, hρWc]; rfl⟩ }
  -- generators over the polynomial ring
  let _ := (eval₂RingHom (scalar f U) g).toAlgebra
  have hMF : Module.Finite k[X] Γ(Y, U) := hg
  obtain ⟨s, hs⟩ := hMF.fg_top
  choose M hM using fun m : Γ(Y, U) => hext (ρU m)
  classical
  let S : Finset Γ(Y, W ⊓ U) :=
    (s ×ˢ Finset.range (s.sup M)).image fun ma => ρU ma.1 * φ ^ ma.2
  let T : Submodule k Γ(Y, W ⊓ U) := (TW ⊔ TU) ⊔ Submodule.span k (S : Set Γ(Y, W ⊓ U))
  have hT : ∀ (r : Γ(Y, U)) (i n : ℕ), ρU (g ^ i * r) * φ ^ n ∈ T := by
    intro r
    have hr : r ∈ Submodule.span k[X] (s : Set Γ(Y, U)) := hs ▸ Submodule.mem_top
    induction hr using Submodule.span_induction with
    | mem m hm =>
      intro i n
      rcases le_or_gt n i with hin | hin
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hin
        refine Submodule.mem_sup_left (Submodule.mem_sup_right ⟨g ^ j * m, ?_⟩)
        rw [map_mul, map_mul, map_pow, map_pow, pow_add]
        calc ρU g ^ j * ρU m = (ρU g ^ n * φ ^ n) * (ρU g ^ j * ρU m) := by rw [hφpow, one_mul]
          _ = _ := by ring
      · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt hin
        have e1 : ρU (g ^ i * m) * φ ^ (i + a + 1) = ρU m * φ ^ (a + 1) := by
          rw [map_mul, map_pow]
          calc ρU g ^ i * ρU m * φ ^ (i + a + 1) = (ρU g ^ i * φ ^ i) * (ρU m * φ ^ (a + 1)) := by
                ring
            _ = _ := by rw [hφpow, one_mul]
        rw [e1]
        by_cases ha : a + 1 < s.sup M
        · refine Submodule.mem_sup_right (Submodule.subset_span ?_)
          exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨(m, a + 1),
            Finset.mem_product.2 ⟨hm, Finset.mem_range.2 ha⟩, rfl⟩)
        · obtain ⟨ψ', hψ'⟩ := hM m (a + 1) ((Finset.le_sup hm).trans (not_lt.1 ha))
          refine Submodule.mem_sup_left (Submodule.mem_sup_left ⟨ψ', ?_⟩)
          rw [← hψ', mul_assoc]
          change ρW ψ' = ρW ψ' * (ρU g ^ (a + 1) * φ ^ (a + 1))
          rw [hφpow, mul_one]
    | zero => intro i n; simp
    | add x y _ _ hx hy =>
      intro i n
      rw [mul_add, map_add, add_mul]
      exact add_mem (hx i n) (hy i n)
    | smul p x _ hx =>
      have e1 : p • x = eval₂ (scalar f U) g p * x := rfl
      rw [e1]
      induction p using Polynomial.induction_on' with
      | add p q hp hq =>
        intro i n
        rw [eval₂_add, add_mul, mul_add, map_add, add_mul]
        exact add_mem (hp rfl i n) (hq rfl i n)
      | monomial j a =>
        intro i n
        have e2 : ρU (g ^ i * (eval₂ (scalar f U) g (monomial j a) * x)) * φ ^ n =
            a • (ρU (g ^ (i + j) * x) * φ ^ n) := by
          rw [eval₂_monomial, hsmul, ← hρUc]
          simp only [map_mul, map_pow]
          ring
        rw [e2]
        exact Submodule.smul_mem _ _ (hx (i + j) n)
  have hTtop : ∀ x, x ∈ T := by
    intro x
    let _ := (Y.presheaf.map (homOfLE (inf_le_right : W ⊓ U ≤ U)).op).hom.toAlgebra
    have := hU.isLocalization_of_eq_basicOpen g (homOfLE inf_le_right) hWU
    obtain ⟨⟨r, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalization.surj (Submonoid.powers g) x
    have hx' : x * ρU (g ^ n) = ρU r := hx
    have : x = ρU (g ^ 0 * r) * φ ^ n := by
      rw [pow_zero, one_mul, ← hx', map_pow, mul_assoc, hφpow, mul_one]
    rw [this]
    exact hT r 0 n
  let Q := Γ(Y, W ⊓ U) ⧸ (TW ⊔ TU)
  have hQ : Module.Finite k Q := by
    refine ⟨S.image (TW ⊔ TU).mkQ, ?_⟩
    rw [Finset.coe_image, ← Submodule.map_span, eq_top_iff]
    rintro y -
    obtain ⟨x, rfl⟩ := (TW ⊔ TU).mkQ_surjective y
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hTtop x)
    refine ⟨b, hb, ?_⟩
    have ha' : (TW ⊔ TU).mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).2 ha
    rw [map_add, ha', zero_add]
  let e := (Module.finBasis k Q).equivFun
  refine ⟨_, (e.toLinearMap ∘ₗ (TW ⊔ TU).mkQ).toAddMonoidHom, fun c x => ?_, fun x hx => ?_⟩
  · exact (e.toLinearMap ∘ₗ (TW ⊔ TU).mkQ).map_smul c x
  · have h1 : (TW ⊔ TU).mkQ x = 0 := e.injective (hx.trans (map_zero e).symm)
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
    obtain ⟨a, ⟨w, rfl⟩, b, ⟨u, rfl⟩, h2⟩ := Submodule.mem_sup.1 h1
    exact ⟨w, u, h2.symm⟩

/-- **Two affine charts on a proper scheme of dimension at most one.** A nonempty scheme `Y` that is
proper over a field `k` and has Krull dimension at most one is the union of two affine open
subschemes `U` and `W`. Moreover there is a `k`-linear map `q` from the functions on `W ⊓ U` to
`kⁿ`, for some `n`, such that every function in the kernel of `q` is the sum of the restrictions of
a function on `W` and a function on `U`. -/
theorem exists_two_affine_charts [IsProper f] [Nonempty Y] (hdim : topologicalKrullDim Y ≤ 1) :
    ∃ U W : Y.Opens, IsAffineOpen U ∧ IsAffineOpen W ∧ U ⊔ W = ⊤ ∧
      ∃ (n : ℕ) (q : Γ(Y, W ⊓ U) →+ (Fin n → k)),
        (∀ (c : k) (x : Γ(Y, W ⊓ U)),
          q (Y.presheaf.map (homOfLE le_top).op (globalScalarMap f c) * x) = c • q x) ∧
        ∀ x, q x = 0 → ∃ (w : Γ(Y, W)) (u : Γ(Y, U)),
          x = Y.presheaf.map (homOfLE inf_le_left).op w +
            Y.presheaf.map (homOfLE inf_le_right).op u :=
  exists_two_charts f hdim

end Charts

end MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
