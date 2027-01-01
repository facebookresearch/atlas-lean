/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GolodShafarevich.Presentation

/-!
# The relation rank and the second cohomology group
-/

open NumberField Module Finset
open scoped Pointwise ComplexConjugate

namespace GolodShafarevich.Internal

section H2Bridge

open groupCohomology

variable {p : ℕ} [hp : Fact p.Prime] {G : Type} [Group G]

section RelMod

variable {d : ℕ} (x : Fin d → MonoidAlgebra (ZMod p) G)

/- `v ↦ ∑ vᵢ xᵢ`. -/
private noncomputable def relMap :
    (Fin d → MonoidAlgebra (ZMod p) G) →ₗ[ZMod p] MonoidAlgebra (ZMod p) G where
  toFun v := ∑ i, v i * x i
  map_add' v w := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.smul_sum]

private theorem relMap_apply (v : Fin d → MonoidAlgebra (ZMod p) G) :
    relMap x v = ∑ i, v i * x i := rfl

private theorem relMap_smul (a : MonoidAlgebra (ZMod p) G) (v : Fin d → MonoidAlgebra (ZMod p) G) :
    relMap x (a • v) = a * relMap x v := by
  simp [relMap_apply, Finset.mul_sum, mul_assoc]

/- The relation module. -/
private noncomputable abbrev relMod : Submodule (ZMod p) (Fin d → MonoidAlgebra (ZMod p) G) :=
  LinearMap.ker (relMap x)

/- `I · R`. -/
private noncomputable def augRel : Submodule (ZMod p) (Fin d → MonoidAlgebra (ZMod p) G) :=
  Submodule.span (ZMod p) {w | ∃ a ∈ augIdeal p G, ∃ r ∈ relMod x, w = a • r}

private theorem smul_mem_relMod (a : MonoidAlgebra (ZMod p) G) {r : Fin d → MonoidAlgebra
    (ZMod p) G}
    (hr : r ∈ relMod x) : a • r ∈ relMod x := by
  rw [LinearMap.mem_ker, relMap_smul, LinearMap.mem_ker.mp hr, mul_zero]

/- The submodule `I R` of `R`. -/
private noncomputable abbrev augRelIn : Submodule (ZMod p) (relMod x) := (augRel x).comap
    (relMod x).subtype

/- `R / I R`. -/
private noncomputable abbrev relQuot := relMod x ⧸ augRelIn x

/- The quotient map `R → R / I R`. -/
private noncomputable abbrev qmap : relMod x →ₗ[ZMod p] relQuot x := (augRelIn x).mkQ

end RelMod

section Cocycle

variable {d : ℕ} (x : Fin d → MonoidAlgebra (ZMod p) G)
  (u : G → (Fin d → MonoidAlgebra (ZMod p) G))
  (hu : ∀ g, relMap x (u g) = MonoidAlgebra.single g 1 - 1)

/- `w(g, h) = u(gh) - g u(h) - u(g)`. -/
private noncomputable def wv (g h : G) : Fin d → MonoidAlgebra (ZMod p) G :=
  u (g * h) - MonoidAlgebra.single g (1 : ZMod p) • u h - u g

include hu in
private theorem wv_mem (g h : G) : wv u g h ∈ relMod x := by
  rw [LinearMap.mem_ker, wv, map_sub, map_sub, relMap_smul, hu, hu, hu, mul_sub,
    MonoidAlgebra.single_mul_single, mul_one, mul_one]
  abel

private theorem wv_cocycle (g h j : G) :
    wv u (g * h) j + wv u g h =
      MonoidAlgebra.single g (1 : ZMod p) • wv u h j + wv u g (h * j) := by
  simp only [wv, smul_sub, smul_smul, MonoidAlgebra.single_mul_single, mul_one, mul_assoc]
  abel

private theorem mk_smul_eq (g : G) (r : relMod x) :
    qmap x ⟨MonoidAlgebra.single g (1 : ZMod p) • (r : Fin d → MonoidAlgebra (ZMod p) G),
      smul_mem_relMod x (MonoidAlgebra.single g (1 : ZMod p)) r.2⟩ = qmap x r := by
  rw [← sub_eq_zero, ← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub]
  have h1 : MonoidAlgebra.single g (1 : ZMod p) • (r : Fin d → MonoidAlgebra (ZMod p) G) -
      (r : Fin d → MonoidAlgebra (ZMod p) G) =
      (MonoidAlgebra.single g (1 : ZMod p) - 1) • (r : Fin d → _) := by
    rw [sub_smul, one_smul]
  rw [h1]
  refine Submodule.subset_span ⟨_, ?_, r, r.2, rfl⟩
  rw [mem_augIdeal, map_sub, aug_single, map_one, sub_self]

/- The cocycle attached to a functional on `R / I R`. -/
private noncomputable def cocyc (lam : Module.Dual (ZMod p) (relQuot x)) : G × G → ZMod p :=
  fun gh => lam (qmap x ⟨wv u gh.1 gh.2, wv_mem x u hu gh.1 gh.2⟩)

private theorem cocyc_mem (lam : Module.Dual (ZMod p) (relQuot x)) :
    cocyc x u hu lam ∈ cocycles₂ (Rep.trivial (ZMod p) G (ZMod p)) := by
  rw [mem_cocycles₂_iff]
  intro g h j
  simp only [cocyc]
  have hsum : (⟨wv u (g * h) j, wv_mem x u hu _ _⟩ : relMod x) + ⟨wv u g h, wv_mem x u hu _ _⟩ =
      ⟨MonoidAlgebra.single g (1 : ZMod p) • wv u h j, smul_mem_relMod x _ (wv_mem x u hu _ _)⟩ +
        ⟨wv u g (h * j), wv_mem x u hu _ _⟩ :=
    Subtype.ext (wv_cocycle u g h j)
  rw [← map_add, ← map_add, hsum, map_add, map_add, mk_smul_eq x g ⟨wv u h j, wv_mem x u hu _ _⟩]
  rfl

omit [Group G] in
private theorem augHom_comp {V W : Type*} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W]
    [Module (ZMod p) W] (f : V →ₗ[ZMod p] W) (φ : G → V) (z : MonoidAlgebra (ZMod p) G) :
    f (augHom p G φ z) = augHom p G (f ∘ φ) z := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]
  | single g c => rw [augHom_single, augHom_single, map_smul, Function.comp_apply]

include hu in
private theorem relMap_augHom (z : MonoidAlgebra (ZMod p) G) :
    relMap x (augHom p G u z) = z - algebraMap (ZMod p) _ (aug p G z) := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, map_add, map_add]
    abel
  | single g c =>
    rw [augHom_single, map_smul, hu, aug_single, smul_sub, MonoidAlgebra.smul_single,
      smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one]

private theorem smul_augHom (g : G) (z : MonoidAlgebra (ZMod p) G) :
    MonoidAlgebra.single g (1 : ZMod p) • augHom p G u z
      - augHom p G u (MonoidAlgebra.single g 1 * z) =
      -(augHom p G (wv u g) z) - aug p G z • u g := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [mul_add, map_add, map_add, map_add, map_add, smul_add, add_smul]
    linear_combination (norm := abel) ha + hb
  | single h c =>
    rw [MonoidAlgebra.single_mul_single, one_mul, augHom_single, augHom_single, augHom_single,
      aug_single, smul_comm, wv]
    simp only [smul_sub]
    abel

private theorem augHom_cobound (b : G → ZMod p) (g : G) (z : MonoidAlgebra (ZMod p) G) :
    augHom p G (fun h => b h - b (g * h) + b g) z =
      augHom p G b z - augHom p G b (MonoidAlgebra.single g 1 * z) + aug p G z • b g := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a c ha hc =>
    rw [map_add, ha, hc, mul_add, map_add, map_add, map_add, add_smul]
    abel
  | single h c =>
    rw [augHom_single, MonoidAlgebra.single_mul_single, one_mul, augHom_single, augHom_single,
      aug_single]
    simp only [smul_eq_mul]
    ring

private theorem relMap_mem_aug (hx : ∀ i, x i ∈ augIdeal p G) (v : Fin d → MonoidAlgebra
    (ZMod p) G) :
    relMap x v ∈ augIdeal p G := by
  rw [relMap_apply]
  exact Submodule.sum_mem _ fun i _ => augIdeal_mul_left p G (v i) (hx i)

include hu in
private theorem proj_mem (hx : ∀ i, x i ∈ augIdeal p G) (v : Fin d → MonoidAlgebra (ZMod p) G) :
    v - augHom p G u (relMap x v) ∈ relMod x := by
  rw [LinearMap.mem_ker, map_sub, relMap_augHom x u hu,
      (mem_augIdeal p G).mp (relMap_mem_aug x hx v),
    map_zero, sub_zero, sub_self]

/- The projection `v ↦ v - s(Φ v)` onto the relation module. -/
private noncomputable def projR (hx : ∀ i, x i ∈ augIdeal p G) :
    (Fin d → MonoidAlgebra (ZMod p) G) →ₗ[ZMod p] relMod x :=
  LinearMap.codRestrict (relMod x) (LinearMap.id - augHom p G u ∘ₗ relMap x)
    (fun v => by
      rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply]
      exact proj_mem x u hu hx v)

private theorem projR_coe (hx : ∀ i, x i ∈ augIdeal p G) (v : Fin d → MonoidAlgebra (ZMod p) G) :
    (projR x u hu hx v : Fin d → _) = v - augHom p G u (relMap x v) := rfl

/- The extension of a functional. -/
private noncomputable def lamExt (hx : ∀ i, x i ∈ augIdeal p G) (nu : Module.Dual (ZMod p)
    (relQuot x))
    (b : G → ZMod p) : (Fin d → MonoidAlgebra (ZMod p) G) →ₗ[ZMod p] ZMod p :=
  nu ∘ₗ qmap x ∘ₗ projR x u hu hx - augHom p G b ∘ₗ relMap x

private theorem lamExt_apply (hx : ∀ i, x i ∈ augIdeal p G) (nu : Module.Dual (ZMod p) (relQuot x))
    (b : G → ZMod p) (w : Fin d → MonoidAlgebra (ZMod p) G) :
    lamExt x u hu hx nu b w = nu (qmap x (projR x u hu hx w)) - augHom p G b (relMap x w) := rfl

private theorem nu_W (nu : Module.Dual (ZMod p) (relQuot x)) (b : G → ZMod p)
    (hb : ∀ g h, cocyc x u hu nu (g, h) = b h - b (g * h) + b g) (g : G)
    (z : MonoidAlgebra (ZMod p) G) (hz : z ∈ augIdeal p G) :
    ∃ hm : augHom p G (wv u g) z ∈ relMod x,
      nu (qmap x ⟨augHom p G (wv u g) z, hm⟩) =
        augHom p G b z - augHom p G b (MonoidAlgebra.single g 1 * z) := by
  let W' : MonoidAlgebra (ZMod p) G →ₗ[ZMod p] relMod x :=
    augHom p G (fun h => (⟨wv u g h, wv_mem x u hu g h⟩ : relMod x))
  have hcoe : (W' z : Fin d → _) = augHom p G (wv u g) z :=
    augHom_comp (relMod x).subtype (fun h => (⟨wv u g h, wv_mem x u hu g h⟩ : relMod x)) z
  refine ⟨hcoe ▸ (W' z).2, ?_⟩
  have h1 : (⟨augHom p G (wv u g) z, hcoe ▸ (W' z).2⟩ : relMod x) = W' z := Subtype.ext hcoe.symm
  rw [h1]
  have h2 := augHom_comp (nu ∘ₗ qmap x)
    (fun h => (⟨wv u g h, wv_mem x u hu g h⟩ : relMod x)) z
  rw [show nu (qmap x (W' z)) = (nu ∘ₗ qmap x) (W' z) from rfl, h2]
  have h3 : ((nu ∘ₗ qmap x) ∘ fun h => (⟨wv u g h, wv_mem x u hu g h⟩ : relMod x)) =
      fun h => b h - b (g * h) + b g := by
    funext h
    exact hb g h
  rw [h3, augHom_cobound b g z, (mem_augIdeal p G).mp hz, zero_smul, add_zero]

private theorem lamExt_smul_single (hx : ∀ i, x i ∈ augIdeal p G) (nu : Module.Dual (ZMod p)
    (relQuot x))
    (b : G → ZMod p) (hb : ∀ g h, cocyc x u hu nu (g, h) = b h - b (g * h) + b g) (g : G)
    (v : Fin d → MonoidAlgebra (ZMod p) G) :
    lamExt x u hu hx nu b (MonoidAlgebra.single g (1 : ZMod p) • v) = lamExt x u hu hx nu b v := by
  have hzI := relMap_mem_aug x hx v
  obtain ⟨hm, hWz⟩ := nu_W x u hu nu b hb g (relMap x v) hzI
  have hS := smul_augHom u g (relMap x v)
  rw [(mem_augIdeal p G).mp hzI, zero_smul, sub_zero] at hS
  have hsplit : projR x u hu hx (MonoidAlgebra.single g (1 : ZMod p) • v) =
      ⟨MonoidAlgebra.single g (1 : ZMod p) • (projR x u hu hx v : Fin d → MonoidAlgebra (ZMod p) G),
        smul_mem_relMod x (MonoidAlgebra.single g (1 : ZMod p)) (projR x u hu hx v).2⟩ +
      -⟨augHom p G (wv u g) (relMap x v), hm⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_neg, projR_coe, relMap_smul, smul_sub]
    rw [← sub_eq_zero]
    have : MonoidAlgebra.single g (1 : ZMod p) • augHom p G u (relMap x v) -
        augHom p G u (MonoidAlgebra.single g 1 * relMap x v) +
        augHom p G (wv u g) (relMap x v) = 0 := by rw [hS]; abel
    rw [← this]
    abel
  rw [lamExt_apply, lamExt_apply, hsplit, map_add, map_add, mk_smul_eq x g (projR x u hu hx v),
    map_neg, map_neg, hWz, relMap_smul]
  ring

private theorem lamExt_smul (hx : ∀ i, x i ∈ augIdeal p G) (nu : Module.Dual (ZMod p) (relQuot x))
    (b : G → ZMod p) (hb : ∀ g h, cocyc x u hu nu (g, h) = b h - b (g * h) + b g)
    (a : MonoidAlgebra (ZMod p) G) (v : Fin d → MonoidAlgebra (ZMod p) G) :
    lamExt x u hu hx nu b (a • v) = aug p G a • lamExt x u hu hx nu b v := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a c ha hc => rw [add_smul, map_add, ha, hc, map_add, add_smul]
  | single g c =>
    have : MonoidAlgebra.single g c • v = c • (MonoidAlgebra.single g (1 : ZMod p) • v) := by
      rw [← smul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [this, map_smul, lamExt_smul_single x u hu hx nu b hb, aug_single]

private theorem lamExt_rel (hx : ∀ i, x i ∈ augIdeal p G) (nu : Module.Dual (ZMod p) (relQuot x))
    (b : G → ZMod p) (hb : ∀ g h, cocyc x u hu nu (g, h) = b h - b (g * h) + b g)
    (hmin : ∀ v, relMap x v = 0 → ∀ i, v i ∈ augIdeal p G)
    (r : Fin d → MonoidAlgebra (ZMod p) G) (hr : r ∈ relMod x) :
    lamExt x u hu hx nu b r = 0 := by
  classical
  have hri := hmin r hr
  have hr_eq : r = ∑ i, r i • (Pi.single i 1 : Fin d → MonoidAlgebra (ZMod p) G) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hr_eq, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [lamExt_smul x u hu hx nu b hb, (mem_augIdeal p G).mp (hri i), zero_smul]

private theorem lamExt_eq (hx : ∀ i, x i ∈ augIdeal p G) (nu : Module.Dual (ZMod p) (relQuot x))
    (b : G → ZMod p) (r : relMod x) :
    lamExt x u hu hx nu b r = nu (qmap x r) := by
  have h0 : relMap x r = 0 := r.2
  have hpr : projR x u hu hx r = r := Subtype.ext (by rw [projR_coe, h0, map_zero, sub_zero])
  rw [lamExt_apply, hpr, h0, map_zero, sub_zero]

/- A coboundary forces the functional to vanish. -/
private theorem eq_zero_of_coboundary (hx : ∀ i, x i ∈ augIdeal p G)
    (hmin : ∀ v, relMap x v = 0 → ∀ i, v i ∈ augIdeal p G)
    (nu : Module.Dual (ZMod p) (relQuot x)) (b : G → ZMod p)
    (hb : ∀ g h, cocyc x u hu nu (g, h) = b h - b (g * h) + b g) : nu = 0 := by
  apply LinearMap.ext
  intro q
  induction q using Submodule.Quotient.induction_on with
  | H r =>
    rw [LinearMap.zero_apply]
    have h1 := lamExt_eq x u hu hx nu b r
    rw [lamExt_rel x u hu hx nu b hb hmin r r.2] at h1
    exact h1.symm

end Cocycle

section Bound

variable [Finite G]

public theorem finite_H2 : Finite (H2 (Rep.trivial (ZMod p) G (ZMod p))) := by
  have hsurj : Function.Surjective (H2π (Rep.trivial (ZMod p) G (ZMod p))) := by
    intro y
    induction y using H2_induction_on with
    | h c => exact ⟨c, rfl⟩
  have : Finite (cocycles₂ (Rep.trivial (ZMod p) G (ZMod p))) := inferInstance
  exact Finite.of_surjective _ hsurj

/- `dim R / I R ≤ dim H²(G, 𝔽_p)` for a minimal presentation of the augmentation ideal. -/
private theorem finrank_relQuot_le_H2 {d : ℕ} (x : Fin d → MonoidAlgebra (ZMod p) G)
    (hx : ∀ i, x i ∈ augIdeal p G)
    (hgen : ∀ z ∈ augIdeal p G, ∃ c : Fin d → MonoidAlgebra (ZMod p) G, ∑ i, c i * x i = z)
    (hmin : ∀ v, relMap x v = 0 → ∀ i, v i ∈ augIdeal p G) :
    finrank (ZMod p) (relQuot x) ≤ finrank (ZMod p) (H2 (Rep.trivial (ZMod p) G (ZMod p))) := by
  classical
  have hmem : ∀ g : G, MonoidAlgebra.single g (1 : ZMod p) - 1 ∈ augIdeal p G := fun g => by
    rw [mem_augIdeal, map_sub, aug_single, map_one, sub_self]
  choose u hu using fun g : G => hgen _ (hmem g)
  have hu' : ∀ g, relMap x (u g) = MonoidAlgebra.single g 1 - 1 := hu
  let A' := Rep.trivial (ZMod p) G (ZMod p)
  let Ψ : Module.Dual (ZMod p) (relQuot x) → H2 A' := fun lam =>
    H2π A' ⟨cocyc x u hu' lam, cocyc_mem x u hu' lam⟩
  have hinj : Function.Injective Ψ := by
    intro lam mu h
    have h1 := (H2π_eq_iff _ _).mp h
    obtain ⟨b, hb⟩ := h1
    have h2 := eq_zero_of_coboundary x u hu' hx hmin (lam - mu) b (fun g h => by
      have := congrFun hb (g, h)
      change (Rep.trivial (ZMod p) G (ZMod p)).ρ g (b h) - b (g * h) + b g =
        cocyc x u hu' lam (g, h) - cocyc x u hu' mu (g, h) at this
      rw [Rep.trivial_ρ_apply] at this
      rw [this]
      rfl)
    exact sub_eq_zero.mp h2
  have := finite_H2 (p := p) (G := G)
  have hfinH : Module.Finite (ZMod p) (H2 A') := Module.Finite.of_finite
  have hcard := Nat.card_le_card_of_injective Ψ hinj
  have h1 : Nat.card (Module.Dual (ZMod p) (relQuot x)) = p ^ finrank (ZMod p) (relQuot x) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, Subspace.dual_finrank_eq]
  have h2 : Nat.card (H2 A') = p ^ finrank (ZMod p) (H2 A') := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  rw [h1, h2] at hcard
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hcard

/- `I^n · R`. -/
private noncomputable def augPowRel {d : ℕ} (x : Fin d → MonoidAlgebra (ZMod p) G) (n : ℕ) :
    Submodule (ZMod p) (Fin d → MonoidAlgebra (ZMod p) G) :=
  Submodule.span (ZMod p) {w | ∃ a ∈ augIdeal p G ^ n, ∃ r ∈ relMod x, w = a • r}

/- Nakayama for the relation module. -/
private theorem relRank_le_finrank_relQuot (hG : IsPGroup p G)
    (x : Fin (genRank p G) → MonoidAlgebra (ZMod p) G)
    (hx : ∀ i, x i ∈ augIdeal p G)
    (hgen : ∀ z ∈ augIdeal p G, ∃ c : Fin (genRank p G) → MonoidAlgebra (ZMod p) G,
      ∑ i, c i * x i = z)
    (hmin : ∀ v, relMap x v = 0 → ∀ i, v i ∈ augIdeal p G) :
    relRank p G ≤ finrank (ZMod p) (relQuot x) := by
  classical
  set m := finrank (ZMod p) (relQuot x) with hm
  let bq : Basis (Fin m) (ZMod p) (relQuot x) := Module.finBasis (ZMod p) (relQuot x)
  choose r hr using fun j => Submodule.Quotient.mk_surjective (augRelIn x) (bq j)
  -- the span of the lifts
  let Ψ : (Fin m → MonoidAlgebra (ZMod p) G) →ₗ[ZMod p]
      (Fin (genRank p G) → MonoidAlgebra (ZMod p) G) :=
    { toFun := fun c => ∑ j, c j • ((r j : relMod x) : Fin (genRank p G) → _)
      map_add' := fun c c' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun t c => by simp [Finset.smul_sum, smul_assoc] }
  have hΨ : ∀ c, Ψ c = ∑ j, c j • ((r j : relMod x) : Fin (genRank p G) → _) := fun c => rfl
  set N := LinearMap.range Ψ with hN
  have hNleft : ∀ (a : MonoidAlgebra (ZMod p) G) w, w ∈ N → a • w ∈ N := by
    rintro a _ ⟨c, rfl⟩
    refine ⟨fun j => a * c j, ?_⟩
    rw [hΨ, hΨ, Finset.smul_sum]
    simp only [mul_smul]
  -- `R ≤ N ⊔ I R`
  have hstep : relMod x ≤ N ⊔ augPowRel x 1 := by
    intro v hv
    set β := bq.repr (Submodule.Quotient.mk ⟨v, hv⟩) with hβ
    have h1 : (Submodule.Quotient.mk ⟨v, hv⟩ : relQuot x) =
        Submodule.Quotient.mk (∑ j, β j • r j) := by
      change (augRelIn x).mkQ ⟨v, hv⟩ = (augRelIn x).mkQ (∑ j, β j • r j)
      rw [map_sum]
      simp only [map_smul, Submodule.mkQ_apply, hr]
      exact (bq.sum_repr _).symm
    rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.subtype_apply] at h1
    have h2 : v - ∑ j, β j • ((r j : relMod x) : Fin (genRank p G) → _) ∈ augPowRel x 1 := by
      have : augRel x = augPowRel x 1 := by rw [augRel, augPowRel, pow_one]
      rw [← this]
      simpa using h1
    have h3 : ∑ j, β j • ((r j : relMod x) : Fin (genRank p G) → _) ∈ N :=
      ⟨fun j => algebraMap (ZMod p) _ (β j), by
        rw [hΨ]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [algebraMap_smul]⟩
    have : v = ∑ j, β j • ((r j : relMod x) : Fin (genRank p G) → _) +
        (v - ∑ j, β j • ((r j : relMod x) : Fin (genRank p G) → _)) := by abel
    rw [this]
    exact Submodule.add_mem_sup h3 h2
  -- iterate
  have hiter : ∀ n, relMod x ≤ N ⊔ augPowRel x (n + 1) := by
    intro n
    induction n with
    | zero => simpa using hstep
    | succ n ih =>
      refine ih.trans (sup_le le_sup_left ?_)
      rw [augPowRel, Submodule.span_le]
      rintro _ ⟨a, ha, w, hw, rfl⟩
      have hw' := hstep hw
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hw'
      rw [smul_add]
      refine Submodule.add_mem _ (Submodule.mem_sup_left (hNleft a y hy))
        (Submodule.mem_sup_right ?_)
      -- `a • z ∈ I^(n+2) R` for `z ∈ I R`
      refine Submodule.span_induction (p := fun z _ => a • z ∈ augPowRel x (n + 1 + 1))
        ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨a', ha', w', hw', rfl⟩
        rw [smul_smul]
        refine Submodule.subset_span ⟨a * a', ?_, w', hw', rfl⟩
        rw [pow_one] at ha'
        rw [pow_succ]
        exact Submodule.mul_mem_mul ha ha'
      · simp
      · intro u v _ _ hu hv
        rw [smul_add]
        exact Submodule.add_mem _ hu hv
      · intro t u _ hu
        rw [smul_comm]
        exact Submodule.smul_mem _ t hu
  obtain ⟨n0, hn0, hn00⟩ := exists_pow_eq_bot hG
  have hbot : augPowRel x n0 = ⊥ := by
    rw [augPowRel, Submodule.span_eq_bot]
    rintro _ ⟨a, ha, w, hw, rfl⟩
    rw [hn00, Submodule.mem_bot] at ha
    rw [ha, zero_smul]
  have hRN : relMod x ≤ N := by
    have := hiter (n0 - 1)
    rwa [show n0 - 1 + 1 = n0 by omega, hbot, sup_bot_eq] at this
  -- the presentation
  have hpres : IsAugPresentation p G x (fun j => ((r j : relMod x) : Fin (genRank p G) → _)) := by
    refine ⟨hx, hgen, fun j i => hmin _ (r j).2 i, fun v hv => ?_⟩
    obtain ⟨c, hc⟩ := hRN (show v ∈ relMod x from hv)
    refine ⟨c, fun i => ?_⟩
    have := congrFun hc i
    rw [hΨ] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  exact Nat.sInf_le ⟨x, _, hpres⟩

variable (p G) in
omit [Finite G] in
private theorem augHom_mul_hom (φ : Additive G →+ ZMod p) (y z : MonoidAlgebra (ZMod p) G) :
    augHom p G (fun g => φ (Additive.ofMul g)) (y * z) =
      aug p G y • augHom p G (fun g => φ (Additive.ofMul g)) z +
        aug p G z • augHom p G (fun g => φ (Additive.ofMul g)) y := by
  induction y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [add_mul, map_add, hf, hg, map_add, map_add, add_smul, smul_add]; abel
  | single g a =>
    induction z using MonoidAlgebra.induction_linear with
    | zero => simp
    | add f h hf hh => rw [mul_add, map_add, hf, hh, map_add, map_add, smul_add, add_smul]; abel
    | single h b =>
      rw [MonoidAlgebra.single_mul_single, augHom_single, augHom_single, augHom_single, aug_single,
        aug_single, ofMul_mul, map_add]
      simp only [smul_eq_mul]
      ring

variable (p G) in
/- The functional on `I / I²` attached to a homomorphism `G → 𝔽_p`. -/
private noncomputable def homFunctional (φ : Additive G →+ ZMod p) :
    Module.Dual (ZMod p) (augIdeal p G ⧸ augSq p G) :=
  (augSq p G).liftQ (augHom p G (fun g => φ (Additive.ofMul g)) ∘ₗ (augIdeal p G).subtype) (by
    intro z hz
    simp only [augSq, Submodule.mem_comap, Submodule.subtype_apply] at hz
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply]
    refine Submodule.mul_induction_on hz (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · rw [augHom_mul_hom, (mem_augIdeal p G).mp ha, (mem_augIdeal p G).mp hb, zero_smul,
        zero_smul, add_zero]
    · rw [map_add, ha, hb, add_zero])

variable (p G) in
/- `dim H¹(G, 𝔽_p) ≤ genRank`. -/
public theorem finrank_H1_le_genRank :
    finrank (ZMod p) (H1 (Rep.trivial (ZMod p) G (ZMod p))) ≤ genRank p G := by
  classical
  have e := (H1IsoOfIsTrivial (Rep.trivial (ZMod p) G (ZMod p))).toLinearEquiv
  rw [e.finrank_eq]
  have hmem : ∀ g : G, MonoidAlgebra.single g (1 : ZMod p) - 1 ∈ augIdeal p G := fun g => by
    rw [mem_augIdeal, map_sub, aug_single, map_one, sub_self]
  have hinj : Function.Injective (homFunctional p G) := by
    intro φ ψ h
    ext g
    have := congrArg (fun L : Module.Dual (ZMod p) (augIdeal p G ⧸ augSq p G) =>
      L (Submodule.Quotient.mk ⟨_, hmem g⟩)) h
    simp only [homFunctional, Submodule.liftQ_apply, LinearMap.comp_apply,
      Submodule.subtype_apply, map_sub, augHom_single, one_smul, MonoidAlgebra.one_def] at this
    simpa using this
  have hfin1 : Finite (Additive G →+ ZMod p) :=
    Finite.of_injective (fun φ : Additive G →+ ZMod p => fun g : G => φ (Additive.ofMul g))
      (fun φ ψ h => AddMonoidHom.ext fun g => congrFun h (Additive.toMul g))
  have : Module.Finite (ZMod p) (Additive G →+ ZMod p) := Module.Finite.of_finite
  have : Finite (Module.Dual (ZMod p) (augIdeal p G ⧸ augSq p G)) :=
      Module.finite_of_finite (ZMod p)
  have hcard := Nat.card_le_card_of_injective _ hinj
  have h1 : Nat.card (Additive G →+ ZMod p) = p ^ finrank (ZMod p) (Additive G →+ ZMod p) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have h2 : Nat.card (Module.Dual (ZMod p) (augIdeal p G ⧸ augSq p G)) = p ^ genRank p G := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, Subspace.dual_finrank_eq]
    rfl
  rw [h1, h2] at hcard
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp hcard

end Bound

/- The relation rank is at most `dim H²(G, 𝔽_p)`. -/
public theorem relRank_le_finrank_H2 [Finite G] (hG : IsPGroup p G) :
    relRank p G ≤ finrank (ZMod p) (H2 (Rep.trivial (ZMod p) G (ZMod p))) := by
  obtain ⟨x, hx, hgen, hmin⟩ := exists_minimal_generators p G hG
  exact (relRank_le_finrank_relQuot hG x hx hgen (fun v hv => hmin v hv)).trans
    (finrank_relQuot_le_H2 x hx hgen (fun v hv => hmin v hv))

end H2Bridge

end GolodShafarevich.Internal
