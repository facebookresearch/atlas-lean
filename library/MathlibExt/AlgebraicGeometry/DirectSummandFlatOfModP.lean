/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.AlgebraicGeometry.DirectSummandPerfectoidDefs
public import MathlibExt.RingTheory.BoundedPrisms
public import MathlibExt.AlgebraicGeometry.DirectSummandPrismEnvelope
public import MathlibExt.RingTheory.DerivedAdicCompleteness
import MathlibExt.AlgebraicGeometry.DirectSummandPerfectPrism
import MathlibExt.AlgebraicGeometry.DirectSummandTelescope
import MathlibExt.AlgebraicGeometry.DirectSummandDeltaFrobenius
import MathlibExt.AlgebraicGeometry.DirectSummandPerfectDelta

/-!
# Flatness from flatness modulo powers

Over a Noetherian ring `R`, an `R`-module `M` that is `x`-adically complete for some `x ∈ R` and
flat modulo every power of `x` is flat.

For a perfectoid ring `P` and an element `g` of `P`, some perfectoid `P`-algebra contains a
compatible system of `p`-power roots of the image of `g` and is flat and faithful over `P` modulo
every power of `p`. If a Noetherian ring has a faithfully flat, `p`-adically complete algebra that
satisfies the perfectoid conditions with a `p`-th root of `p` only up to a unit, then it has a
faithfully flat perfectoid algebra.

Let `P` be a faithfully flat, `p`-adically complete algebra over a Noetherian ring `R`. Then a
`p`-adically complete `P`-algebra that is flat and faithful over `P` modulo every power of `p` is
faithfully flat over `R` (`faithfullyFlat_of_flatModPow`).

Source: B. Bhatt, *Cohen–Macaulayness of absolute integral closures* (arXiv:2008.08070v2, 2021,
Lemma 5.15).

Source: Y. André, *La conjecture du facteur direct* (arXiv:1609.00345v1, 2016, Lemme 1.1.1).

Source: B. Bhatt and P. Scholze, *Prisms and prismatic cohomology* (arXiv:1905.08229v4, 2022,
Theorem 3.10, Proposition 7.11 and Theorem 7.14).
-/

open scoped TensorProduct

namespace DirectSummandAux.Internal

universe u

/-- An element of `J ⊗ M` that dies in `M` lies in `xⁿ (J ⊗ M)` for every `n`, when `R` is
Noetherian and `M` is flat modulo every power of `x`. -/
private theorem mem_pow_smul_of_lid_rTensor_eq_zero (R : Type u) [CommRing R] [IsNoetherianRing R]
    (x : R) (M : Type u) [AddCommGroup M] [Module R M] (h : FlatModPow R x M) (J : Ideal R)
    (t : J ⊗[R] M) (ht : TensorProduct.lid R M (LinearMap.rTensor M J.subtype t) = 0) (n : ℕ) :
    t ∈ (Ideal.span {x}) ^ n • (⊤ : Submodule R (J ⊗[R] M)) := by
  classical
  let I := Ideal.span {x}
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I (J : Submodule R R)
  let m := n + k
  let K : Submodule R J := (I ^ m • (⊤ : Submodule R R)).comap J.subtype
  let ι : (J ⧸ K) →ₗ[R] (R ⧸ (I ^ m • (⊤ : Submodule R R))) :=
    K.mapQ _ J.subtype le_rfl
  have hι : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨j, rfl⟩ := Submodule.Quotient.mk_surjective K q
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact hq
  have hkill : ∀ y : R ⧸ (I ^ m • (⊤ : Submodule R R)), x ^ m • y = 0 := by
    intro y
    obtain ⟨r, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self x) m)
      Submodule.mem_top
  have hinj := h m (J ⧸ K) (R ⧸ (I ^ m • (⊤ : Submodule R R))) ι hι hkill
  have hr : LinearMap.rTensor M J.subtype t = 0 :=
    (TensorProduct.lid R M).injective (by rw [ht, LinearEquiv.map_zero])
  have e : ∀ s : J ⊗[R] M, LinearMap.lTensor M J.subtype (TensorProduct.comm R J M s) =
      TensorProduct.comm R R M (LinearMap.rTensor M J.subtype s) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul j y => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  let t' := TensorProduct.comm R J M t
  have hl : LinearMap.lTensor M J.subtype t' = 0 := by
    rw [e, hr, LinearEquiv.map_zero]
  have hu : LinearMap.lTensor M K.mkQ t' = 0 := by
    apply hinj
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, Submodule.mapQ_mkQ,
      LinearMap.lTensor_comp, LinearMap.comp_apply, hl, map_zero]
  obtain ⟨v, hv⟩ := (lTensor_exact M (LinearMap.exact_subtype_mkQ K)
    (Submodule.mkQ_surjective K) t').mp hu
  have ht' : t = (TensorProduct.comm R J M).symm (LinearMap.lTensor M K.subtype v) := by
    rw [hv, LinearEquiv.symm_apply_apply]
  rw [ht']
  have hK : ∀ κ : K, ((κ : J) : R) ∈ I ^ n • (J : Submodule R R) := by
    intro κ
    have h1 : ((κ : J) : R) ∈ I ^ m • (⊤ : Submodule R R) ⊓ (J : Submodule R R) :=
      ⟨κ.2, (κ : J).2⟩
    rw [hk m (Nat.le_add_left k n)] at h1
    have e : m - k = n := Nat.add_sub_cancel n k
    rw [e] at h1
    exact Submodule.smul_mono le_rfl inf_le_right h1
  have hall : ∀ w : M ⊗[R] K, (TensorProduct.comm R J M).symm (LinearMap.lTensor M K.subtype w) ∈
      I ^ n • (⊤ : Submodule R (J ⊗[R] M)) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul y κ =>
      rw [LinearMap.lTensor_tmul, TensorProduct.comm_symm_tmul]
      have hκ : (κ : J) ∈ I ^ n • (⊤ : Submodule R J) := by
        rw [Submodule.mem_smul_top_iff]
        exact hK κ
      exact Submodule.smul_top_le_comap_smul_top (I ^ n) ((TensorProduct.mk R J M).flip y) hκ
    | add a b ha hb =>
      rw [map_add, map_add]
      exact add_mem ha hb
  exact hall v

/-- Let `F → G → Q → 0` be exact, with `F` adically precomplete and `G` adically separated for an
ideal `I`. If every element of the image of `F` lying in `I ^ (n + c) G` is the image of an element
of `I ^ n F`, then `Q` is adically separated. -/
private theorem isHausdorff_of_exact {R : Type u} [CommRing R] (I : Ideal R) {F G Q : Type u}
    [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G] [AddCommGroup Q] [Module R Q]
    (hF : IsPrecomplete I F) (hG : IsHausdorff I G) (ψ : F →ₗ[R] G) (q : G →ₗ[R] Q)
    (hexact : Function.Exact ψ q) (hq : Function.Surjective q) (c : ℕ)
    (hAR : ∀ (n : ℕ) (g : G), g ∈ LinearMap.range ψ → g ∈ (I ^ (n + c) • ⊤ : Submodule R G) →
      ∃ f ∈ (I ^ n • ⊤ : Submodule R F), ψ f = g) :
    IsHausdorff I Q := by
  refine ⟨fun t ht => ?_⟩
  obtain ⟨m, rfl⟩ := hq t
  have hmapq : ∀ k : ℕ, (I ^ k • ⊤ : Submodule R Q) = (I ^ k • ⊤ : Submodule R G).map q := by
    intro k
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hq]
  have hy : ∀ n, ∃ y ∈ LinearMap.range ψ, m - y ∈ (I ^ (n + c) • ⊤ : Submodule R G) := by
    intro n
    have h1 : q m ∈ (I ^ (n + c) • ⊤ : Submodule R Q) := SModEq.zero.mp (ht (n + c))
    rw [hmapq] at h1
    obtain ⟨g, hg, hgm⟩ := h1
    refine ⟨m - g, (hexact (m - g)).mp (by rw [map_sub, hgm, sub_self]), ?_⟩
    rwa [sub_sub_cancel]
  choose y hyψ hym using hy
  have hd : ∀ n, ∃ f ∈ (I ^ n • ⊤ : Submodule R F), ψ f = y n - y (n + 1) := by
    intro n
    refine hAR n _ (sub_mem (hyψ n) (hyψ (n + 1))) ?_
    have e : y n - y (n + 1) = (m - y (n + 1)) - (m - y n) := by abel
    rw [e]
    refine sub_mem ?_ (hym n)
    exact Submodule.smul_mono_left (Ideal.pow_le_pow_right (by omega)) (hym (n + 1))
  choose f hfI hfψ using hd
  let s : ℕ → F := fun N => ∑ n ∈ Finset.range N, f n
  have hcauchy : ∀ {N N' : ℕ}, N ≤ N' → s N ≡ s N' [SMOD (I ^ N • ⊤ : Submodule R F)] := by
    intro N N' hNN'
    rw [SModEq.sub_mem]
    induction hNN' with
    | refl => simp
    | @step N'' hle ih =>
      have e : s N - s (N'' + 1) = (s N - s N'') - f N'' := by
        simp only [s, Finset.sum_range_succ]
        abel
      rw [e]
      exact sub_mem ih (Submodule.smul_mono_left (Ideal.pow_le_pow_right hle) (hfI N''))
  obtain ⟨L, hL⟩ := hF.prec hcauchy
  have htel : ∀ N, ψ (s N) = y 0 - y N := by
    intro N
    induction N with
    | zero => simp [s]
    | succ N ih =>
      simp only [s, Finset.sum_range_succ, map_add] at ih ⊢
      rw [ih, hfψ]
      abel
  have hz : ∀ N, m - y 0 + ψ L ≡ 0 [SMOD (I ^ N • ⊤ : Submodule R G)] := by
    intro N
    rw [SModEq.zero]
    have e : m - y 0 + ψ L = (m - y N) + ψ (L - s N) := by
      rw [map_sub, htel]
      abel
    rw [e]
    refine add_mem (Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_add_right N c))
      (hym N)) ?_
    have hLs : L - s N ∈ (I ^ N • ⊤ : Submodule R F) := by
      have := (hL N).symm
      rwa [SModEq.sub_mem] at this
    exact Submodule.smul_top_le_comap_smul_top (I ^ N) ψ hLs
  have h0 := hG.haus _ hz
  have hm : m ∈ LinearMap.range ψ := by
    have e : m = y 0 - ψ L := by
      rw [← sub_eq_zero, show m - (y 0 - ψ L) = m - y 0 + ψ L by abel]
      exact h0
    rw [e]
    exact sub_mem (hyψ 0) ⟨L, rfl⟩
  exact (hexact m).mpr hm

private theorem isHausdorff_of_injective {R : Type u} [CommRing R] (I : Ideal R) {X Y : Type u}
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] (hY : IsHausdorff I Y)
    (e : X →ₗ[R] Y) (he : Function.Injective e) : IsHausdorff I X :=
  ⟨fun t ht => he (by
    rw [map_zero]
    exact hY.haus _ fun n => SModEq.zero.mpr
      (Submodule.smul_top_le_comap_smul_top _ e (SModEq.zero.mp (ht n))))⟩

private theorem isHausdorff_pi {R : Type u} [CommRing R] (I : Ideal R) {M : Type u}
    [AddCommGroup M] [Module R M] (hM : IsHausdorff I M) (ι : Type) :
    IsHausdorff I (ι → M) :=
  ⟨fun _ ht => funext fun i => hM.haus _ fun n => SModEq.zero.mpr
    (Submodule.smul_top_le_comap_smul_top _ (LinearMap.proj (R := R) (φ := fun _ : ι => M) i)
      (SModEq.zero.mp (ht n)))⟩

private theorem isPrecomplete_of_linearEquiv {R : Type u} [CommRing R] (I : Ideal R)
    {X Y : Type u} [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (hX : IsPrecomplete I X) (e : X ≃ₗ[R] Y) : IsPrecomplete I Y := by
  refine ⟨fun f hf => ?_⟩
  obtain ⟨L, hL⟩ := hX.prec (f := fun n => e.symm (f n)) (fun {m n} hmn => by
    rw [SModEq.sub_mem, ← map_sub]
    exact Submodule.smul_top_le_comap_smul_top _ e.symm.toLinearMap (SModEq.sub_mem.mp (hf hmn)))
  refine ⟨e L, fun n => ?_⟩
  rw [SModEq.sub_mem]
  have h2 := Submodule.smul_top_le_comap_smul_top (I ^ n) e.toLinearMap
    (SModEq.sub_mem.mp (hL n))
  simpa using h2

private theorem isPrecomplete_pi {R : Type u} [CommRing R] (I : Ideal R) {M : Type u}
    [AddCommGroup M] [Module R M] (hM : IsPrecomplete I M) (ι : Type) [Finite ι] :
    IsPrecomplete I (ι → M) := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun f hf => ?_⟩
  have hc : ∀ i, ∃ L : M, ∀ n, f n i ≡ L [SMOD (I ^ n • ⊤ : Submodule R M)] := fun i =>
    hM.prec (f := fun n => f n i) (fun {m n} hmn => by
      rw [SModEq.sub_mem]
      have h1 := Submodule.smul_top_le_comap_smul_top (I ^ m)
        (LinearMap.proj (R := R) (φ := fun _ : ι => M) i) (SModEq.sub_mem.mp (hf hmn))
      simpa using h1)
  choose L hL using hc
  refine ⟨L, fun n => ?_⟩
  rw [SModEq.sub_mem]
  have e : f n - L = ∑ i, Pi.single i (f n i - L i) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_top_le_comap_smul_top _
    (LinearMap.single R (fun _ : ι => M) i) (SModEq.sub_mem.mp (hL i n))

/-- The Artin–Rees property of `S ⊗ M → E ⊗ M` for a submodule `S` of a finite free module `E`,
when `M` is flat modulo every power of `x`. -/
private theorem exists_mem_pow_smul_of_rTensor (R : Type u) [CommRing R] [IsNoetherianRing R]
    (x : R) (M : Type u) [AddCommGroup M] [Module R M] (h : FlatModPow R x M) (r : ℕ)
    (S : Submodule R (Fin r → R)) :
    ∃ c : ℕ, ∀ (n : ℕ) (w : S ⊗[R] M), LinearMap.rTensor M S.subtype w ∈
      ((Ideal.span {x}) ^ (n + c) • ⊤ : Submodule R ((Fin r → R) ⊗[R] M)) →
        w ∈ ((Ideal.span {x}) ^ n • ⊤ : Submodule R (S ⊗[R] M)) := by
  classical
  let I := Ideal.span {x}
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I S
  refine ⟨k, fun n w hw => ?_⟩
  let m := n + k
  let K : Submodule R S := (I ^ m • (⊤ : Submodule R (Fin r → R))).comap S.subtype
  let ι : (S ⧸ K) →ₗ[R] ((Fin r → R) ⧸ (I ^ m • (⊤ : Submodule R (Fin r → R)))) :=
    K.mapQ _ S.subtype le_rfl
  have hι : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨j, rfl⟩ := Submodule.Quotient.mk_surjective K q
    rw [LinearMap.mem_ker, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact hq
  have hkill : ∀ y : (Fin r → R) ⧸ (I ^ m • (⊤ : Submodule R (Fin r → R))), x ^ m • y = 0 := by
    intro y
    obtain ⟨e, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self x) m)
      Submodule.mem_top
  have hinj := h m (S ⧸ K) _ ι hι hkill
  have e : ∀ s : S ⊗[R] M, LinearMap.lTensor M S.subtype (TensorProduct.comm R S M s) =
      TensorProduct.comm R (Fin r → R) M (LinearMap.rTensor M S.subtype s) := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul j y => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  have hzeroQ : ∀ z : M ⊗[R] ((Fin r → R) ⧸ (I ^ m • (⊤ : Submodule R (Fin r → R)))),
      x ^ m • z = 0 := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a q => rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul, hkill,
        TensorProduct.tmul_zero]
    | add a b ha hb => rw [smul_add, ha, hb, add_zero]
  have hbot : (I ^ m • ⊤ :
      Submodule R (M ⊗[R] ((Fin r → R) ⧸ (I ^ m • (⊤ : Submodule R (Fin r → R)))))) = ⊥ := by
    rw [eq_bot_iff]
    refine Submodule.smul_le.mpr fun a ha z _ => ?_
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at ha
    obtain ⟨c, rfl⟩ := ha
    rw [Submodule.mem_bot, mul_smul, hzeroQ, smul_zero]
  have hmapped : LinearMap.lTensor M (I ^ m • (⊤ : Submodule R (Fin r → R))).mkQ
      (TensorProduct.comm R (Fin r → R) M (LinearMap.rTensor M S.subtype w)) = 0 := by
    have h1 : TensorProduct.comm R (Fin r → R) M (LinearMap.rTensor M S.subtype w) ∈
        (I ^ m • ⊤ : Submodule R (M ⊗[R] (Fin r → R))) :=
      Submodule.smul_top_le_comap_smul_top _ (TensorProduct.comm R (Fin r → R) M).toLinearMap hw
    have h2 := Submodule.smul_top_le_comap_smul_top (I ^ m)
      (LinearMap.lTensor M (I ^ m • (⊤ : Submodule R (Fin r → R))).mkQ) h1
    rw [Submodule.mem_comap, hbot, Submodule.mem_bot] at h2
    exact h2
  have hu : LinearMap.lTensor M K.mkQ (TensorProduct.comm R S M w) = 0 := by
    apply hinj
    rw [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, Submodule.mapQ_mkQ,
      LinearMap.lTensor_comp, LinearMap.comp_apply, e]
    exact hmapped
  have hmem : TensorProduct.comm R S M w ∈ LinearMap.range (LinearMap.lTensor M K.subtype) := by
    rw [← lTensor_mkQ, LinearMap.mem_ker]
    exact hu
  obtain ⟨v, hv⟩ := hmem
  have hw' : w = (TensorProduct.comm R S M).symm (LinearMap.lTensor M K.subtype v) := by
    rw [hv, LinearEquiv.symm_apply_apply]
  rw [hw']
  have hK : ∀ κ : K, ((κ : S) : Fin r → R) ∈ I ^ n • S := by
    intro κ
    have h1 : ((κ : S) : Fin r → R) ∈ I ^ m • (⊤ : Submodule R (Fin r → R)) ⊓ S :=
      ⟨κ.2, (κ : S).2⟩
    rw [hk m (Nat.le_add_left k n)] at h1
    rw [show m - k = n from Nat.add_sub_cancel n k] at h1
    exact Submodule.smul_mono le_rfl inf_le_right h1
  have hall : ∀ v' : M ⊗[R] K, (TensorProduct.comm R S M).symm (LinearMap.lTensor M K.subtype v') ∈
      I ^ n • (⊤ : Submodule R (S ⊗[R] M)) := by
    intro v'
    induction v' using TensorProduct.inductionOn with
    | tmul a κ =>
      rw [LinearMap.lTensor_tmul, TensorProduct.comm_symm_tmul]
      have hκ : (κ : S) ∈ I ^ n • (⊤ : Submodule R S) := by
        rw [Submodule.mem_smul_top_iff]
        exact hK κ
      exact Submodule.smul_top_le_comap_smul_top (I ^ n) ((TensorProduct.mk R S M).flip a) hκ
    | add a b ha hb =>
      rw [map_add, map_add]
      exact add_mem ha hb
  exact hall v

/-- For an ideal `J` of a Noetherian ring `R` and an `x`-adically complete `R`-module `M` that is
flat modulo every power of `x`, the module `J ⊗ M` is `x`-adically separated. -/
private theorem isHausdorff_tensor_of_flatModPow (R : Type u) [CommRing R] [IsNoetherianRing R]
    (x : R) (M : Type u) [AddCommGroup M] [Module R M] (hM : IsAdicComplete (Ideal.span {x}) M)
    (h : FlatModPow R x M) (J : Ideal R) :
    IsHausdorff (Ideal.span {x}) (J ⊗[R] M) := by
  classical
  let I := Ideal.span {x}
  obtain ⟨r, π, hπ⟩ := Module.Finite.exists_fin' R J
  let S := LinearMap.ker π
  obtain ⟨L, σ₀, hσ₀⟩ := Module.Finite.exists_fin' R S
  let σ : (Fin L → R) →ₗ[R] (Fin r → R) := S.subtype ∘ₗ σ₀
  have hexact : Function.Exact σ π := by
    intro e
    constructor
    · intro he
      obtain ⟨a, ha⟩ := hσ₀ ⟨e, he⟩
      exact ⟨a, by simp [σ, ha]⟩
    · rintro ⟨a, rfl⟩
      exact (σ₀ a).2
  let eF : (Fin L → R) ⊗[R] M ≃ₗ[R] (Fin L → M) :=
    TensorProduct.comm R _ M ≪≫ₗ TensorProduct.piScalarRight R R M (Fin L)
  let eG : (Fin r → R) ⊗[R] M ≃ₗ[R] (Fin r → M) :=
    TensorProduct.comm R _ M ≪≫ₗ TensorProduct.piScalarRight R R M (Fin r)
  have hF : IsPrecomplete I ((Fin L → R) ⊗[R] M) :=
    isPrecomplete_of_linearEquiv I (isPrecomplete_pi I hM.toIsPrecomplete (Fin L)) eF.symm
  have hG : IsHausdorff I ((Fin r → R) ⊗[R] M) :=
    isHausdorff_of_injective I (isHausdorff_pi I hM.toIsHausdorff (Fin r)) eG.toLinearMap
      eG.injective
  obtain ⟨c, hc⟩ := exists_mem_pow_smul_of_rTensor R x M h r S
  refine isHausdorff_of_exact I hF hG (LinearMap.rTensor M σ) (LinearMap.rTensor M π)
    (rTensor_exact M hexact hπ) (LinearMap.rTensor_surjective M hπ) c ?_
  rintro n g ⟨f₀, rfl⟩ hg
  have hσ : LinearMap.rTensor M σ = LinearMap.rTensor M S.subtype ∘ₗ LinearMap.rTensor M σ₀ :=
    LinearMap.rTensor_comp M _ _
  rw [hσ, LinearMap.comp_apply] at hg
  have hw := hc n _ hg
  have hsurj : Function.Surjective (LinearMap.rTensor M σ₀) := LinearMap.rTensor_surjective M hσ₀
  have hmap : ((I ^ n • ⊤ : Submodule R ((Fin L → R) ⊗[R] M))).map (LinearMap.rTensor M σ₀) =
      (I ^ n • ⊤ : Submodule R (S ⊗[R] M)) := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hsurj]
  rw [← hmap] at hw
  obtain ⟨f, hf, hfw⟩ := hw
  refine ⟨f, hf, ?_⟩
  rw [hσ, LinearMap.comp_apply, hfw]
  rfl

/-- An `x`-adically complete module over a Noetherian ring that is flat modulo powers of `x` is
flat. -/
private theorem flat_of_flatModPow (R : Type u) [CommRing R] [IsNoetherianRing R] (x : R)
    (M : Type u) [AddCommGroup M] [Module R M] (hM : IsAdicComplete (Ideal.span {x}) M)
    (h : FlatModPow R x M) : Module.Flat R M := by
  rw [Module.Flat.iff_rTensor_injective']
  intro J t₁ t₂ ht
  rw [← sub_eq_zero, ← map_sub] at ht
  rw [← sub_eq_zero]
  generalize t₁ - t₂ = t at ht ⊢
  have hH := isHausdorff_tensor_of_flatModPow R x M hM h J
  have hmem := mem_pow_smul_of_lid_rTensor_eq_zero R x M h J t
    (by rw [ht, LinearEquiv.map_zero])
  exact (IsHausdorff.haus hH t fun n => by
    rw [SModEq.zero]
    exact hmem n)

section BhattScholze

open MathlibExt.RingTheory MathlibExt.RingTheory.BoundedPrisms

attribute [local instance] HasDerivedCategory.standard in
/-- The residue ring of a prism, as a complex concentrated in degree `0`, is derived
`p`-complete. -/
private theorem isComplete_residue (p : ℕ) [Fact p.Prime] (Q : Prism.{u} p) :
    DerivedAdicCompleteness.IsComplete Q.ring (Ideal.span {(p : Q.ring)})
      ((DerivedCategory.singleFunctor (ModuleCat.{u + 1} Q.ring) 0).obj
        (ModuleCat.of Q.ring (ULift.{u + 1} Q.Residue))) := by
  have hfg : Q.ideal.FG := by
    let S : Set Q.ring := {x | (Q.ideal.map (algebraMap Q.ring (Localization.Away x))).FG}
    refine Ideal.fg_of_localizationSpan S ?_ fun g => g.property
    by_contra h
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨x, hx, a, _, ha⟩ := Q.cartier ⟨m, hm.isPrime⟩
    apply hx
    apply hle
    apply Ideal.subset_span
    change (Q.ideal.map (algebraMap Q.ring (Localization.Away x))).FG
    rw [ha]
    exact Submodule.fg_span_singleton _
  exact Telescope.complete_quotient _ Q.ideal hfg
    (DerivedAdicCompleteness.IsComplete.mono Q.ring Q.complete le_sup_left)

/-- If every linear map from `B_x` to an `x`-torsion-free `B`-module `M` vanishes, then `M` is
`x`-adically separated. -/
private theorem isHausdorff_of_forall_linearMap_eq_zero (B : Type u) [CommRing B] (x : B)
    (M : Type u) [AddCommGroup M] [Module B M] (hx : IsSMulRegular M x)
    (h : ∀ g : Localization.Away x →ₗ[B] M, g = 0) : IsHausdorff (Ideal.span {x}) M := by
  classical
  refine ⟨fun m hm => ?_⟩
  have hdiv : ∀ n : ℕ, ∃ y : M, m = x ^ n • y := by
    intro n
    have h1 := SModEq.zero.mp (hm n)
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at h1
    obtain ⟨y, -, hy⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h1
    exact ⟨y, hy.symm⟩
  choose y hy using hdiv
  have hreg : ∀ n : ℕ, IsSMulRegular M (x ^ n) := fun n => hx.pow n
  have hcompat : ∀ n, x • y (n + 1) = y n := by
    intro n
    apply hreg n
    change x ^ n • x • y (n + 1) = x ^ n • y n
    rw [smul_smul, ← pow_succ, ← hy, ← hy]
  let N : Submodule B M := Submodule.span B (Set.range y)
  have hsurj : ∀ z ∈ N, ∃ w ∈ N, x • w = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨n, rfl⟩ := hz
      exact ⟨y (n + 1), Submodule.subset_span ⟨n + 1, rfl⟩, hcompat n⟩
    | zero => exact ⟨0, N.zero_mem, smul_zero x⟩
    | add z₁ z₂ _ _ h₁ h₂ =>
      obtain ⟨w₁, hw₁, e₁⟩ := h₁
      obtain ⟨w₂, hw₂, e₂⟩ := h₂
      exact ⟨w₁ + w₂, N.add_mem hw₁ hw₂, by rw [smul_add, e₁, e₂]⟩
    | smul b z _ hz =>
      obtain ⟨w, hw, e⟩ := hz
      exact ⟨b • w, N.smul_mem b hw, by rw [smul_comm, e]⟩
  have hunit : ∀ s : Submonoid.powers x, IsUnit ((algebraMap B (Module.End B N)) s) := by
    rintro ⟨s, k, rfl⟩
    rw [map_pow]
    refine IsUnit.pow k ?_
    rw [Module.End.isUnit_iff]
    constructor
    · intro a b hab
      apply Subtype.ext
      apply hx
      have := congrArg Subtype.val hab
      simpa [Module.algebraMap_end_apply] using this
    · intro z
      obtain ⟨w, hw, e⟩ := hsurj z z.2
      exact ⟨⟨w, hw⟩, Subtype.ext (by simpa [Module.algebraMap_end_apply] using e)⟩
  let g₀ : B →ₗ[B] N := LinearMap.toSpanSingleton B N ⟨y 0, Submodule.subset_span ⟨0, rfl⟩⟩
  let g := IsLocalizedModule.lift (Submonoid.powers x) (Algebra.linearMap B (Localization.Away x))
    g₀ hunit
  have h0 := LinearMap.congr_fun (h (N.subtype ∘ₗ g)) 1
  rw [LinearMap.comp_apply, LinearMap.zero_apply,
    show (1 : Localization.Away x) = Algebra.linearMap B (Localization.Away x) 1 by simp,
    IsLocalizedModule.lift_apply] at h0
  have h0' : y 0 = 0 := by simpa [g₀] using h0
  rw [hy 0, h0', smul_zero]

/-- If `b n - x b (n + 1) = a n` can be solved for every sequence `a` in a module `M`, then `M` is
`x`-adically precomplete. -/
private theorem isPrecomplete_of_telescope (B : Type u) [CommRing B] (x : B) (M : Type u)
    [AddCommGroup M] [Module B M]
    (h₁ : ∀ a : ℕ → M, ∃ b : ℕ → M, ∀ n, b n - x • b (n + 1) = a n) :
    IsPrecomplete (Ideal.span {x}) M := by
  refine ⟨fun f hf => ?_⟩
  have hdiv : ∀ n, ∃ a : M, f (n + 1) - f n = x ^ n • a := by
    intro n
    have h1 := SModEq.sub_mem.mp (hf (Nat.le_succ n))
    rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul] at h1
    obtain ⟨a, -, ha⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h1
    exact ⟨-a, by rw [smul_neg, ha, neg_sub]⟩
  choose a ha using hdiv
  obtain ⟨b, hb⟩ := h₁ a
  refine ⟨f 0 + b 0, fun n => ?_⟩
  have key : ∀ n, f n = f 0 + b 0 - x ^ n • b n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h2 : f (n + 1) = f n + x ^ n • a n := by rw [← ha n]; abel
      rw [h2, ih, ← hb n, smul_sub, smul_smul, ← pow_succ]
      abel
  rw [SModEq.sub_mem, key n]
  have e : f 0 + b 0 - x ^ n • b n - (f 0 + b 0) = -(x ^ n • b n) := by abel
  rw [e, neg_mem_iff]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self x) n)
    Submodule.mem_top

attribute [local instance] HasDerivedCategory.standard in
open CategoryTheory in
/-- Derived `x`-completeness of a module, as a complex concentrated in degree `0`, kills every
linear map from `B_x`. -/
private theorem forall_linearMap_eq_zero_of_isComplete (B : Type u) [CommRing B] (x : B)
    (M : Type u) [AddCommGroup M] [Module B M]
    (h : DerivedAdicCompleteness.IsComplete B (Ideal.span {x})
      ((DerivedCategory.singleFunctor (ModuleCat.{u + 1} B) 0).obj
        (ModuleCat.of B (ULift.{u + 1} M)))) :
    ∀ g : Localization.Away x →ₗ[B] M, g = 0 := by
  intro g
  let φ : DerivedAdicCompleteness.localizedModule B x ⟶ ModuleCat.of B (ULift.{u + 1} M) :=
    ModuleCat.ofHom
      { toFun := fun z => ULift.up (g z.down)
        map_add' := fun z w => ULift.ext (map_add g z.down w.down)
        map_smul' := fun r z => ULift.ext (map_smul g r z.down) }
  have h0 := h x (Ideal.mem_span_singleton_self x) 0
    ((CategoryTheory.shiftFunctorZero (DerivedCategory (ModuleCat.{u + 1} B)) ℤ).hom.app _ ≫
      (DerivedCategory.singleFunctor (ModuleCat.{u + 1} B) 0).map φ)
  have h0' : (DerivedCategory.singleFunctor (ModuleCat.{u + 1} B) 0).map φ = 0 := by
    have h3 := congrArg (fun k =>
      (shiftFunctorZero (DerivedCategory (ModuleCat.{u + 1} B)) ℤ).inv.app _ ≫ k) h0
    simpa using h3
  have h1 : φ = 0 := (DerivedCategory.singleFunctor (ModuleCat.{u + 1} B) 0).map_injective
    (by rw [h0', Functor.map_zero])
  ext z
  have h2 := congrArg (fun ψ => (ψ.hom (ULift.up z)).down) h1
  simpa [φ] using h2

attribute [local instance] HasDerivedCategory.standard in
/-- Derived `x`-completeness of a module, as a complex concentrated in degree `0`, makes every
equation `b n - x b (n + 1) = a n` solvable (vanishing of `Ext¹` from `B_x`). -/
private theorem telescope_of_isComplete (B : Type u) [CommRing B] (x : B) (M : Type u)
    [AddCommGroup M] [Module B M]
    (h : DerivedAdicCompleteness.IsComplete B (Ideal.span {x})
      ((DerivedCategory.singleFunctor (ModuleCat.{u + 1} B) 0).obj
        (ModuleCat.of B (ULift.{u + 1} M)))) :
    ∀ a : ℕ → M, ∃ b : ℕ → M, ∀ n, b n - x • b (n + 1) = a n := by
  intro a
  obtain ⟨b, hb⟩ := ((Telescope.completeAt_iff_bijective x M).mp
    (h x (Ideal.mem_span_singleton_self x))).surjective a
  exact ⟨b, congrFun hb⟩

attribute [local instance] HasDerivedCategory.standard in
/-- A module without `x`-torsion that is derived `x`-complete, as a complex concentrated in
degree `0`, is `x`-adically complete. -/
private theorem isAdicComplete_of_isComplete (B : Type u) [CommRing B] (x : B) (M : Type u)
    [AddCommGroup M] [Module B M] (hx : IsSMulRegular M x)
    (h : DerivedAdicCompleteness.IsComplete B (Ideal.span {x})
      ((DerivedCategory.singleFunctor (ModuleCat.{u + 1} B) 0).obj
        (ModuleCat.of B (ULift.{u + 1} M)))) :
    IsAdicComplete (Ideal.span {x}) M := by
  have := isHausdorff_of_forall_linearMap_eq_zero B x M hx
    (forall_linearMap_eq_zero_of_isComplete B x M h)
  have := isPrecomplete_of_telescope B x M (telescope_of_isComplete B x M h)
  exact IsAdicComplete.mk

/-- The residue ring of a prism without `p`-torsion is `p`-adically complete. -/
private theorem isAdicComplete_residue (p : ℕ) [Fact p.Prime] (Q : Prism.{u} p)
    (hreg : IsRegular (p : Q.Residue)) :
    IsAdicComplete (Ideal.span {(p : Q.Residue)}) Q.Residue := by
  have hx : IsSMulRegular Q.Residue (p : Q.ring) := fun y z h =>
    hreg.left (by simpa only [Algebra.smul_def, map_natCast] using h)
  have h := isAdicComplete_of_isComplete Q.ring (p : Q.ring) Q.Residue hx (isComplete_residue p Q)
  have h2 := (IsAdicComplete.map_algebraMap_iff (S := Q.Residue)
    (Ideal.span {(p : Q.ring)}) Q.Residue).mpr h
  rwa [Ideal.map_span, Set.image_singleton, map_natCast] at h2

/-- In the residue ring of a perfect prism, Frobenius is surjective modulo `p`. -/
private theorem exists_dvd_sub_pow_residue (p : ℕ) [Fact p.Prime] (Q : Prism.{u} p)
    (hQ : Function.Bijective (DeltaRing.frobenius p Q.ring)) (x : Q.Residue) :
    ∃ y : Q.Residue, (p : Q.Residue) ∣ x - y ^ p := by
  obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y', hy'⟩ := hQ.2 x'
  refine ⟨Ideal.Quotient.mk _ y', ?_⟩
  have h1 := DeltaRing.natCast_dvd_frobenius_sub_pow (p := p) y'
  rw [hy'] at h1
  have h2 := map_dvd (Ideal.Quotient.mk Q.ideal) h1
  simpa only [map_sub, map_pow, map_natCast] using h2

/-- In a ring without `p`-torsion, if some `π₀` with `π₀ ^ p = p u` divides every `x` with
`p ∣ x ^ p`, then so does every `π` with `π ^ p = p`. -/
private theorem dvd_of_dvd_pow_of_root {S : Type*} [CommRing S] (p : ℕ) (hp : p ≠ 0)
    (hreg : IsRegular (p : S)) (π₀ u : S) (h₀ : π₀ ^ p = (p : S) * u)
    (hk : ∀ x : S, (p : S) ∣ x ^ p → π₀ ∣ x) (π x : S) (hπ : π ^ p = (p : S))
    (hx : (p : S) ∣ x ^ p) : π ∣ x := by
  obtain ⟨v, hv⟩ := hk π (by rw [hπ])
  have h1 : (p : S) * 1 = (p : S) * (u * v ^ p) := by
    rw [mul_one]
    calc (p : S) = π ^ p := hπ.symm
      _ = π₀ ^ p * v ^ p := by rw [hv, mul_pow]
      _ = (p : S) * (u * v ^ p) := by rw [h₀, mul_assoc]
  have h2 : u * v ^ p = 1 := (hreg.left h1).symm
  have hvu : IsUnit v := by
    refine IsUnit.of_mul_eq_one (u * v ^ (p - 1)) ?_
    calc v * (u * v ^ (p - 1)) = u * (v * v ^ (p - 1)) := by ring
      _ = u * v ^ p := by rw [mul_pow_sub_one hp]
      _ = 1 := h2
  obtain ⟨y, hy⟩ := hk x hx
  obtain ⟨w, hw⟩ := hvu.exists_right_inv
  refine ⟨w * y, ?_⟩
  rw [hy, hv, mul_assoc, ← mul_assoc v w y, hw, one_mul]

/-- The ideal of a perfect prism is generated by a distinguished element. -/
private theorem exists_distinguished_generator (p : ℕ) [Fact p.Prime] (Q : Prism.{u} p)
    (hQ : Function.Bijective (DeltaRing.frobenius p Q.ring)) :
    ∃ d : Q.ring, Q.ideal = Ideal.span {d} ∧ IsUnit (DeltaRing.delta p d) :=
  exists_distinguished_generator_of_le_jacobson p Q hQ (completionIdeal_le_jacobson p Q)

/-- The residue ring of a perfect prism contains an element `π₀` with `π₀ ^ p = p u`, `u` a unit,
dividing every element whose `p`-th power is divisible by `p`. -/
private theorem exists_root_dvd_residue (p : ℕ) [Fact p.Prime] (Q : Prism.{u} p)
    (hQ : Function.Bijective (DeltaRing.frobenius p Q.ring)) :
    ∃ π₀ u : Q.Residue, IsUnit u ∧ π₀ ^ p = (p : Q.Residue) * u ∧
      ∀ x : Q.Residue, (p : Q.Residue) ∣ x ^ p → π₀ ∣ x := by
  have hp : p.Prime := Fact.out
  obtain ⟨d, hd, hdu⟩ := exists_distinguished_generator p Q hQ
  obtain ⟨e, he⟩ := hQ.2 d
  have hφu : IsUnit (DeltaRing.frobenius p Q.ring (DeltaRing.delta p e)) := by
    rw [← delta_frobenius, he]
    exact hdu
  have heu : IsUnit (DeltaRing.delta p e) :=
    (isUnit_map_iff (RingEquiv.ofBijective _ hQ) (DeltaRing.delta p e)).mp hφu
  have hde : d = e ^ p + p * DeltaRing.delta p e := by
    rw [← he]
    exact DeltaRing.frobenius_apply e
  let mk := Ideal.Quotient.mk Q.ideal
  have h0 : mk d = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (by
    rw [hd]
    exact Ideal.mem_span_singleton_self d)
  rw [hde, map_add, map_mul, map_pow, map_natCast] at h0
  have hpow : mk e ^ p = (p : Q.Residue) * (-mk (DeltaRing.delta p e)) := by
    linear_combination h0
  have hu : IsUnit (-mk (DeltaRing.delta p e)) := (heu.map mk).neg
  refine ⟨mk e, -mk (DeltaRing.delta p e), hu, hpow, fun x hx => ?_⟩
  obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨c, hc⟩ := hx
  obtain ⟨c', rfl⟩ := Ideal.Quotient.mk_surjective c
  have h1 : x' ^ p - p * c' ∈ Q.ideal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_pow, map_natCast]
    rw [hc, sub_self]
  rw [hd, Ideal.mem_span_singleton] at h1
  obtain ⟨b, hb⟩ := h1
  obtain ⟨b', hb'⟩ := hQ.2 b
  have hb2 : b = b' ^ p + p * DeltaRing.delta p b' := by
    rw [← hb']
    exact DeltaRing.frobenius_apply b'
  have hdiv : (p : Q.ring) ∣ (x' - e * b') ^ p := by
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (x' - e * b') (e * b')
    rw [sub_add_cancel] at hr
    refine ⟨c' + DeltaRing.delta p e * b + e ^ p * DeltaRing.delta p b' -
      (x' - e * b') * (e * b') * r, ?_⟩
    linear_combination (-1 : Q.ring) * hr + hb + b * hde + e ^ p * hb2
  obtain ⟨w, hw⟩ := mem_span_of_pow_mem_span p Q.ring hQ _ hdiv
  have hx' : mk x' = mk e * mk b' + (p : Q.Residue) * mk w := by
    have h2 := congrArg mk hw
    rw [map_sub, map_mul, map_mul, map_natCast] at h2
    linear_combination h2
  have hpe : mk e ∣ (p : Q.Residue) := by
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    refine ⟨mk e ^ (p - 1) * v, ?_⟩
    calc (p : Q.Residue) = (p : Q.Residue) * (-mk (DeltaRing.delta p e)) * v := by
          rw [mul_assoc, hv, mul_one]
      _ = mk e ^ p * v := by rw [hpow]
      _ = mk e * (mk e ^ (p - 1) * v) := by rw [← mul_assoc, mul_pow_sub_one hp.ne_zero]
  change mk e ∣ mk x'
  rw [hx']
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left hpe _)

/-- In the residue ring of a perfect prism without `p`-torsion, an element whose `p`-th power is
divisible by `p` is divisible by every `p`-th root of `p`. -/
private theorem dvd_of_dvd_pow_residue (p : ℕ) [Fact p.Prime] (Q : Prism.{u} p)
    (hQ : Function.Bijective (DeltaRing.frobenius p Q.ring)) (hreg : IsRegular (p : Q.Residue))
    (π x : Q.Residue) (hπ : π ^ p = (p : Q.Residue)) (hx : (p : Q.Residue) ∣ x ^ p) : π ∣ x := by
  obtain ⟨π₀, u, -, h₀, hk⟩ := exists_root_dvd_residue p Q hQ
  exact dvd_of_dvd_pow_of_root p (Fact.out : p.Prime).ne_zero hreg π₀ u h₀ hk π x hπ hx

/-- The residue ring of a perfect prism without `p`-torsion is perfectoid, for every compatible
system of `p`-power roots of `p` in it. -/
private theorem perfectoid_residue (p : ℕ) [Fact p.Prime] (Q : Prism.{u} p)
    (hQ : Function.Bijective (DeltaRing.frobenius p Q.ring)) (a : ℕ → Q.Residue)
    (ha : Roots p (p : Q.Residue) a) (hreg : IsRegular (p : Q.Residue)) : Perfectoid p a :=
  ⟨ha, hreg, isAdicComplete_residue p Q hreg, exists_dvd_sub_pow_residue p Q hQ,
    fun x hx => dvd_of_dvd_pow_residue p Q hQ hreg (a 1) x
      (by rw [ha.succ 0, ha.zero]) hx⟩

end BhattScholze

/-- André's flatness lemma in Bhatt–Scholze's form: let `P` be a `p`-adically complete ring
without `p`-torsion, with an element `π` such that `π ^ p` and `p` are associated, Frobenius
surjective modulo `p`, and `π ∣ x` whenever `p ∣ x ^ p` (a perfectoid ring). Then `P` has a
perfectoid extension `A`, with a compatible system of `p`-power roots of `p` and of a given element,
such that `A ⧸ pⁿ A` is faithfully flat over `P ⧸ pⁿ P` for every `n`. -/
private theorem exists_flatModPow_roots_of_associated (P : Type u) [CommRing P] (p : ℕ)
    (hp : p.Prime) (π : P) (hπ : Associated (π ^ p) (p : P)) (hreg : IsRegular (p : P))
    (hc : IsAdicComplete (Ideal.span {(p : P)}) P) (hsurj : ∀ x : P, ∃ y : P, (p : P) ∣ x - y ^ p)
    (hker : ∀ x : P, (p : P) ∣ x ^ p → π ∣ x) (g : P) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra P A) (a b : ℕ → A),
      Perfectoid p a ∧ Roots p (algebraMap P A g) b ∧
        FlatModPow P (p : P) A ∧ FaithfulModPow P (p : P) A := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨Q, hQ, ⟨e⟩⟩ := exists_perfectPrism P p π hπ hreg hc hsurj hker
  obtain ⟨Q', f, a, b, hQ', ha, hb, hreg', hflat⟩ := exists_perfectPrism_roots P p hreg Q hQ e g
  let _ : Algebra P Q'.Residue :=
    ((MathlibExt.RingTheory.BoundedPrisms.Hom.residue p f).comp e.symm.toRingHom).toAlgebra
  exact ⟨Q'.Residue, inferInstance, inferInstance, a, b, perfectoid_residue p Q' hQ' a ha hreg', hb,
    hflat.1, hflat.2⟩

/-- André's flatness lemma (cf. Bhatt and Scholze, arXiv:1905.08229v4, Theorem 7.14). -/
public theorem exists_flatModPow_roots (P : Type u) [CommRing P] (p : ℕ) (hp : p.Prime)
    (a : ℕ → P) (hP : Perfectoid p a) (g : P) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra P A) (b : ℕ → A),
      Perfectoid p (algebraMap P A ∘ a) ∧ Roots p (algebraMap P A g) b ∧
        FlatModPow P (p : P) A ∧ FaithfulModPow P (p : P) A := by
  have h1 : (a 1) ^ p = (p : P) := by rw [hP.roots.succ 0, hP.roots.zero]
  obtain ⟨A, _, _, a', b, hA', hb, hflat, hfaith⟩ :=
    exists_flatModPow_roots_of_associated P p hp (a 1) (h1 ▸ Associated.refl _) hP.regular
      hP.complete hP.surj hP.ker g
  refine ⟨A, inferInstance, inferInstance, b, ?_, hb, hflat, hfaith⟩
  let f := algebraMap P A
  refine ⟨⟨?_, ?_⟩, hA'.regular, hA'.complete, hA'.surj, ?_⟩
  · simp [hP.roots.zero]
  · intro i
    simp only [Function.comp_apply, ← map_pow, hP.roots.succ]
  · intro x hx
    have ha1 : (f (a 1)) ^ p = (p : A) := by rw [← map_pow, h1, map_natCast]
    obtain ⟨u, hu⟩ := hA'.ker _ (by rw [ha1])
    have ha'1 : (a' 1) ^ p = (p : A) := by rw [hA'.roots.succ 0, hA'.roots.zero]
    have hu1 : u ^ p = 1 := by
      apply hA'.regular.left
      change (p : A) * u ^ p = (p : A) * 1
      calc (p : A) * u ^ p = (a' 1 * u) ^ p := by rw [mul_pow, ha'1]
        _ = (p : A) * 1 := by rw [← hu, ha1, mul_one]
    obtain ⟨v, hv⟩ := IsUnit.of_pow_eq_one hu1 hp.ne_zero
    have h2 : f (a 1) ∣ a' 1 := ⟨↑v⁻¹, by rw [hu, ← hv, mul_assoc, Units.mul_inv, mul_one]⟩
    exact h2.trans (hA'.ker x hx)

/-- `A` is faithfully flat over `R` if `P` is, both are complete and `A` is over `P` mod `p ^ n`. -/
public theorem faithfullyFlat_of_flatModPow (R P A : Type u) [CommRing R] [IsNoetherianRing R]
    [CommRing P] [Algebra R P] [Module.FaithfullyFlat R P] [CommRing A] [Algebra P A]
    [Algebra R A] [IsScalarTower R P A] (p : ℕ)
    (hcP : IsAdicComplete (Ideal.span {(p : P)}) P)
    (hcA : IsAdicComplete (Ideal.span {(p : A)}) A)
    (hflat : FlatModPow P (p : P) A) (hfaith : FaithfulModPow P (p : P) A) :
    Module.FaithfullyFlat R A := by
  have hflatR : FlatModPow R (p : R) A := by
    intro n N₁ N₂ _ _ _ _ i hi hN
    let e₁ := TensorProduct.AlgebraTensorModule.cancelBaseChange R P P A N₁
    let e₂ := TensorProduct.AlgebraTensorModule.cancelBaseChange R P P A N₂
    let j : P ⊗[R] N₁ →ₗ[P] P ⊗[R] N₂ := LinearMap.baseChange P i
    have hj : Function.Injective j := Module.Flat.lTensor_preserves_injective_linearMap i hi
    have hkill : ∀ y : P ⊗[R] N₂, ((p : P) ^ n) • y = 0 := by
      intro y
      induction y using TensorProduct.inductionOn with
      | tmul q z =>
        rw [TensorProduct.smul_tmul', ← map_natCast (algebraMap R P), ← map_pow,
          algebraMap_smul, TensorProduct.smul_tmul, hN, TensorProduct.tmul_zero]
      | add y₁ y₂ h₁ h₂ => rw [smul_add, h₁, h₂, add_zero]
    have hA' := hflat n (P ⊗[R] N₁) (P ⊗[R] N₂) j hj hkill
    have key : ∀ t, i.lTensor A (e₁ t) = e₂ (j.lTensor A t) := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul y w =>
        induction w using TensorProduct.inductionOn with
        | tmul q z => simp [e₁, e₂, j]
        | add w₁ w₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
      | add t₁ t₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    intro x y hxy
    have hx := key (e₁.symm x)
    have hy := key (e₁.symm y)
    rw [LinearEquiv.apply_symm_apply] at hx hy
    rw [hx, hy] at hxy
    exact e₁.symm.injective (hA' (e₂.injective hxy))
  have hcomplete : IsAdicComplete (Ideal.span {(p : R)}) A := by
    apply (IsAdicComplete.map_algebraMap_iff (S := A) (Ideal.span {(p : R)}) A).mp
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
    exact hcA
  have : Module.Flat R A := flat_of_flatModPow R (p : R) A hcomplete hflatR
  have hRA : Module.FaithfullyFlat R A := by
    have := hcP
    constructor
    intro m hm htop
    have hpm : (p : R) ∈ m := by
      by_contra hpm
      obtain ⟨y, i, hi, hyi⟩ := hm.exists_inv hpm
      have hu : IsUnit ((p : P) * (-algebraMap R P y) + 1) :=
        Ring.mem_jacobson_iff.mp (IsAdicComplete.le_jacobson _ (Ideal.mem_span_singleton_self _)) _
      have he : (p : P) * (-algebraMap R P y) + 1 = algebraMap R P i := by
        have h1 := congrArg (algebraMap R P) hyi
        rw [map_add, map_mul, map_natCast, map_one] at h1
        linear_combination (-1 : P) * h1
      rw [he] at hu
      apply Module.FaithfullyFlat.submodule_ne_top (R := R) (M := P) hm
      rw [eq_top_iff]
      intro z _
      obtain ⟨v, hv⟩ := hu.exists_left_inv
      have hz : z = i • (v * z) := by
        rw [Algebra.smul_def]
        linear_combination (-z) * hv
      rw [hz]
      exact Submodule.smul_mem_smul hi Submodule.mem_top
    let J := m.map (algebraMap R P)
    have hpJ : (p : P) ∈ J := by simpa using Ideal.mem_map_of_mem (algebraMap R P) hpm
    have hkill : ∀ y : P ⧸ J, ((p : P) ^ 1) • y = 0 := by
      intro y
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [pow_one, Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ hpJ
    have hone : ∀ z ∈ m • (⊤ : Submodule R A), z ⊗ₜ[P] (Ideal.Quotient.mk J 1) = 0 := by
      intro z hz
      refine Submodule.smul_induction_on hz (fun r hr c _ => ?_) (fun x x' hx hx' => ?_)
      · rw [← algebraMap_smul P r c, TensorProduct.smul_tmul, Algebra.smul_def,
          Ideal.Quotient.algebraMap_eq, map_one, mul_one,
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hr), TensorProduct.tmul_zero]
      · rw [TensorProduct.add_tmul, hx, hx', add_zero]
    have hsub : Subsingleton (A ⊗[P] (P ⧸ J)) := by
      refine subsingleton_of_forall_eq 0 fun t => ?_
      induction t using TensorProduct.inductionOn with
      | tmul c y =>
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
        have hmk : (Ideal.Quotient.mk J y : P ⧸ J) = y • (Ideal.Quotient.mk J 1 : P ⧸ J) := by
          rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, map_one, mul_one]
        rw [hmk, ← TensorProduct.smul_tmul]
        exact hone _ (by rw [htop]; exact Submodule.mem_top)
      | add t₁ t₂ h₁ h₂ => rw [h₁, h₂, add_zero]
    have hN := hfaith 1 (P ⧸ J) hkill hsub
    apply Module.FaithfullyFlat.submodule_ne_top (R := R) (M := P) hm
    have hJ : J = ⊤ := Ideal.Quotient.subsingleton_iff.mp hN
    rw [Ideal.smul_top_eq_map]
    change J.restrictScalars R = ⊤
    rw [hJ, Submodule.restrictScalars_top]
  exact hRA

/-- A cover satisfying the perfectoid conditions up to a unit gives a perfectoid cover of `R`. -/
public theorem exists_perfectoid_cover (R P : Type u) [CommRing R] [IsNoetherianRing R]
    [CommRing P] [Algebra R P] [Module.FaithfullyFlat R P] (p : ℕ) (hp : p.Prime) (π : P)
    (hπ : Associated (π ^ p) (p : P)) (hreg : IsRegular (p : P))
    (hc : IsAdicComplete (Ideal.span {(p : P)}) P) (hsurj : ∀ x : P, ∃ y : P, (p : P) ∣ x - y ^ p)
    (hker : ∀ x : P, (p : P) ∣ x ^ p → π ∣ x) :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A) (a : ℕ → A),
      Perfectoid p a ∧ Module.FaithfullyFlat R A := by
  obtain ⟨A, _, _, a, b, hA, hb, hflat, hfaith⟩ :=
    exists_flatModPow_roots_of_associated P p hp π hπ hreg hc hsurj hker 1
  let _ : Algebra R A := ((algebraMap P A).comp (algebraMap R P)).toAlgebra
  have : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨A, inferInstance, inferInstance, a, hA,
    faithfullyFlat_of_flatModPow R P A p hc hA.complete hflat hfaith⟩

end DirectSummandAux.Internal
