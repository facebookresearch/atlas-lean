/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.GolodShafarevich.Inequality

/-!
# Presentations of the augmentation ideal of a finite p-group
-/

@[expose] public section

open NumberField Module Finset
open scoped Pointwise ComplexConjugate

namespace GolodShafarevich.Internal

section GroupAlgebra

variable (p : ℕ) [hp : Fact p.Prime] (G : Type) [Group G]

/- The augmentation `𝔽_p[G] → 𝔽_p`. -/
noncomputable def aug : MonoidAlgebra (ZMod p) G →ₐ[ZMod p] ZMod p :=
  MonoidAlgebra.lift (ZMod p) (ZMod p) G 1

theorem aug_single (g : G) (c : ZMod p) : aug p G (MonoidAlgebra.single g c) = c := by
  simp [aug, MonoidAlgebra.lift_single]

/- The augmentation ideal of `𝔽_p[G]`. -/
noncomputable def augIdeal : Submodule (ZMod p) (MonoidAlgebra (ZMod p) G) :=
  LinearMap.ker (aug p G).toLinearMap

theorem mem_augIdeal {z : MonoidAlgebra (ZMod p) G} : z ∈ augIdeal p G ↔ aug p G z = 0 :=
  Iff.rfl

theorem augIdeal_mul_left (a : MonoidAlgebra (ZMod p) G) {z : MonoidAlgebra (ZMod p) G}
    (hz : z ∈ augIdeal p G) : a * z ∈ augIdeal p G := by
  rw [mem_augIdeal] at hz ⊢
  rw [map_mul, hz, mul_zero]

theorem augIdeal_mul_right (a : MonoidAlgebra (ZMod p) G) {z : MonoidAlgebra (ZMod p) G}
    (hz : z ∈ augIdeal p G) : z * a ∈ augIdeal p G := by
  rw [mem_augIdeal] at hz ⊢
  rw [map_mul, hz, zero_mul]

private theorem sub_aug_mem (a : MonoidAlgebra (ZMod p) G) :
    a - algebraMap (ZMod p) _ (aug p G a) ∈ augIdeal p G := by
  rw [mem_augIdeal, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    sub_self]

theorem finrank_augIdeal_add_one [Finite G] :
    finrank (ZMod p) (augIdeal p G) + 1 = finrank (ZMod p) (MonoidAlgebra (ZMod p) G) := by
  have h := LinearMap.finrank_range_add_finrank_ker (aug p G).toLinearMap
  have hsurj : LinearMap.range (aug p G).toLinearMap = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro c
    exact ⟨MonoidAlgebra.single 1 c, aug_single p G 1 c⟩
  rw [hsurj, finrank_top, finrank_self] at h
  rw [augIdeal]
  omega

variable {p G}

private theorem pow_mul_top_le (n : ℕ) (hn : 1 ≤ n) : augIdeal p G ^ n * ⊤ ≤ augIdeal p G ^ n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Submodule.pow_succ, mul_assoc]
  refine Submodule.mul_le.mpr fun a ha b hb => Submodule.mul_mem_mul ha ?_
  refine Submodule.mul_le.mpr (fun a ha b _ => augIdeal_mul_right p G b ha) hb

private theorem mul_mem_pow {n : ℕ} (hn : 1 ≤ n) {v : MonoidAlgebra (ZMod p) G}
    (hv : v ∈ augIdeal p G ^ n) (z : MonoidAlgebra (ZMod p) G) : v * z ∈ augIdeal p G ^ n :=
  pow_mul_top_le n hn (Submodule.mul_mem_mul hv Submodule.mem_top)

private theorem pow_succ_le (n : ℕ) (hn : 1 ≤ n) : augIdeal p G ^ (n + 1) ≤ augIdeal p G ^ n := by
  rw [Submodule.pow_succ]
  exact Submodule.mul_le.mpr fun a ha b _ => mul_mem_pow hn ha b

private theorem exists_pow_succ_eq [Finite G] :
    ∃ m, 1 ≤ m ∧ augIdeal p G ^ (m + 1) = augIdeal p G ^ m := by
  by_contra h
  push Not at h
  have hlt : ∀ m, 1 ≤ m → finrank (ZMod p) ↥(augIdeal p G ^ (m + 1)) <
      finrank (ZMod p) ↥(augIdeal p G ^ m) := fun m hm =>
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (pow_succ_le m hm) (h m hm))
  have key : ∀ n, finrank (ZMod p) ↥(augIdeal p G ^ (n + 1)) + n ≤
      finrank (ZMod p) ↥(augIdeal p G ^ 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := hlt (n + 1) (by omega)
      omega
  have := key (finrank (ZMod p) ↥(augIdeal p G ^ 1) + 1)
  omega

/- Right multiplication by `z` on a right-closed subspace. -/
noncomputable def rmul (V : Submodule (ZMod p) (MonoidAlgebra (ZMod p) G)) (hV : V * ⊤ ≤ V)
    (z : MonoidAlgebra (ZMod p) G) : V →ₗ[ZMod p] V where
  toFun v := ⟨v * z, hV (Submodule.mul_mem_mul v.2 Submodule.mem_top)⟩
  map_add' v w := by ext; simp [add_mul]
  map_smul' c v := by ext; simp

private theorem rmul_apply (V : Submodule (ZMod p) (MonoidAlgebra (ZMod p) G)) (hV : V * ⊤ ≤ V)
    (z : MonoidAlgebra (ZMod p) G) (v : V) : (rmul V hV z v : MonoidAlgebra (ZMod p) G) = v * z :=
  rfl

/- Fixed points. For a `p`-group, a nonzero right-closed subspace `V` satisfies `V * I ≠ V`. -/
private theorem eq_bot_of_le_mul [Finite G] (hG : IsPGroup p G)
    (V : Submodule (ZMod p) (MonoidAlgebra (ZMod p) G)) (hV : V * ⊤ ≤ V)
    (hVI : V ≤ V * augIdeal p G) : V = ⊥ := by
  by_contra hne
  let D := V →ₗ[ZMod p] ZMod p
  let act : MulAction G D :=
    { smul := fun g l => l ∘ₗ rmul V hV (MonoidAlgebra.single g 1)
      one_smul := fun l => by
        ext v
        change l (rmul V hV (MonoidAlgebra.single 1 1) v) = l v
        congr 1
        ext
        rw [rmul_apply, ← MonoidAlgebra.one_def, mul_one]
      mul_smul := fun g h l => by
        ext v
        change l (rmul V hV (MonoidAlgebra.single (g * h) 1) v) =
          l (rmul V hV (MonoidAlgebra.single h 1) (rmul V hV (MonoidAlgebra.single g 1) v))
        congr 1
        ext
        rw [rmul_apply, rmul_apply, rmul_apply, mul_assoc, MonoidAlgebra.single_mul_single,
          mul_one] }
  have hfin : Finite D := Module.finite_of_finite (ZMod p)
  have hcard : p ∣ Nat.card D := by
    have := Fintype.ofFinite D
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card,
      Subspace.dual_finrank_eq]
    have : 1 ≤ finrank (ZMod p) V := by
      rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
      exact hne
    exact dvd_pow_self p (by omega)
  have h0 : (0 : D) ∈ MulAction.fixedPoints G D := fun g => by
    change (0 : D) ∘ₗ _ = 0
    simp
  obtain ⟨l, hlfix, hl0⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point D hcard h0
  have hfix : ∀ g : G, ∀ v : V, l (rmul V hV (MonoidAlgebra.single g 1) v) = l v := by
    intro g v
    have := congrArg (fun m : D => m v) (hlfix g)
    exact this
  have hR : ∀ z : MonoidAlgebra (ZMod p) G, ∀ v : V, l (rmul V hV z v) = aug p G z • l v := by
    intro z
    induction z using MonoidAlgebra.induction_linear with
    | zero => intro v; simp [show rmul V hV 0 v = 0 from by ext; simp [rmul_apply]]
    | add f g hf hg =>
      intro v
      have : rmul V hV (f + g) v = rmul V hV f v + rmul V hV g v := by
        ext; simp [rmul_apply, mul_add]
      rw [this, map_add, hf, hg, map_add, add_smul]
    | single g c =>
      intro v
      have : rmul V hV (MonoidAlgebra.single g c) v
        = c • rmul V hV (MonoidAlgebra.single g 1) v := by
        ext
        simp only [rmul_apply, Submodule.coe_smul]
        rw [← mul_smul_comm, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [this, map_smul, hfix, aug_single]
  apply hl0
  ext v
  have hv : (v : MonoidAlgebra (ZMod p) G) ∈ V * augIdeal p G := hVI v.2
  have key : ∀ w ∈ V * augIdeal p G, w ∈ V ∧ ∀ hw : w ∈ V, l ⟨w, hw⟩ = 0 := by
    intro w hw
    refine Submodule.mul_induction_on hw (fun m hm n hn => ⟨?_, fun hw => ?_⟩)
      (fun x y hx hy => ⟨V.add_mem hx.1 hy.1, fun hw => ?_⟩)
    · exact hV (Submodule.mul_mem_mul hm Submodule.mem_top)
    · have := hR n ⟨m, hm⟩
      rw [(mem_augIdeal p G).mp hn, zero_smul] at this
      exact this
    · have : (⟨x + y, hw⟩ : V) = ⟨x, hx.1⟩ + ⟨y, hy.1⟩ := rfl
      rw [this, map_add, hx.2, hy.2, add_zero]
  exact ((key v hv).2 v.2).symm

/- The augmentation ideal of a `p`-group algebra is nilpotent. -/
theorem exists_pow_eq_bot [Finite G] (hG : IsPGroup p G) :
    ∃ m, 1 ≤ m ∧ augIdeal p G ^ m = ⊥ := by
  obtain ⟨m, hm, heq⟩ := exists_pow_succ_eq (p := p) (G := G)
  refine ⟨m, hm, eq_bot_of_le_mul hG _ (pow_mul_top_le m hm) ?_⟩
  rw [← Submodule.pow_succ, heq]

variable (p G)

/- `I²` as a subspace of the augmentation ideal `I`. -/
noncomputable def augSq : Submodule (ZMod p) (augIdeal p G) :=
  (augIdeal p G * augIdeal p G).comap (augIdeal p G).subtype

/- The number of generators of the augmentation ideal: `dim I/I²`. -/
noncomputable def genRank : ℕ := finrank (ZMod p) (augIdeal p G ⧸ augSq p G)

/- A presentation of the augmentation ideal as a left module: `x` generates `I` and every relation
among the `x i` is a left combination of the relation vectors `y j`, whose entries lie in `I`. -/
def IsAugPresentation {d r : ℕ} (x : Fin d → MonoidAlgebra (ZMod p) G)
    (y : Fin r → Fin d → MonoidAlgebra (ZMod p) G) : Prop :=
  (∀ i, x i ∈ augIdeal p G) ∧
    (∀ z ∈ augIdeal p G, ∃ c : Fin d → MonoidAlgebra (ZMod p) G, ∑ i, c i * x i = z) ∧
    (∀ j i, y j i ∈ augIdeal p G) ∧
    (∀ v : Fin d → MonoidAlgebra (ZMod p) G, ∑ i, v i * x i = 0 →
      ∃ w : Fin r → MonoidAlgebra (ZMod p) G, ∀ i, v i = ∑ j, w j * y j i)

/- The least number of relations in a presentation of the augmentation ideal with `genRank`
generators. -/
noncomputable def relRank : ℕ :=
  sInf {r | ∃ (x : Fin (genRank p G) → MonoidAlgebra (ZMod p) G)
    (y : Fin r → Fin (genRank p G) → MonoidAlgebra (ZMod p) G), IsAugPresentation p G x y}

/- Minimal generators of the augmentation ideal. For a finite `p`-group `G`, the augmentation
ideal of `𝔽_p[G]` is generated as a left ideal by `genRank p G` elements, and every relation among
them has all its coefficients in the augmentation ideal. -/
theorem exists_minimal_generators [Finite G] (hG : IsPGroup p G) :
    ∃ x : Fin (genRank p G) → MonoidAlgebra (ZMod p) G, (∀ i, x i ∈ augIdeal p G) ∧
      (∀ z ∈ augIdeal p G, ∃ c : Fin (genRank p G) → MonoidAlgebra (ZMod p) G,
        ∑ i, c i * x i = z) ∧
      (∀ v : Fin (genRank p G) → MonoidAlgebra (ZMod p) G, ∑ i, v i * x i = 0 →
        ∀ i, v i ∈ augIdeal p G) := by
  classical
  set d := genRank p G with hd
  let b : Basis (Fin d) (ZMod p) (augIdeal p G ⧸ augSq p G) :=
    Module.finBasis (ZMod p) (augIdeal p G ⧸ augSq p G)
  have hlift : ∀ i, ∃ u : augIdeal p G, Submodule.Quotient.mk u = b i := fun i =>
    Submodule.Quotient.mk_surjective _ (b i)
  choose u hu using hlift
  set x : Fin d → MonoidAlgebra (ZMod p) G := fun i => (u i : MonoidAlgebra (ZMod p) G) with hx
  let Φ : (Fin d → MonoidAlgebra (ZMod p) G) →ₗ[ZMod p] MonoidAlgebra (ZMod p) G :=
    { toFun := fun v => ∑ i, v i * x i
      map_add' := fun v w => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum] }
  have hΦ : ∀ v, Φ v = ∑ i, v i * x i := fun v => rfl
  -- the range of `Φ` is a left ideal
  have hRleft : augIdeal p G * LinearMap.range Φ ≤ LinearMap.range Φ := by
    refine Submodule.mul_le.mpr fun a _ z hz => ?_
    obtain ⟨v, rfl⟩ := hz
    refine ⟨fun i => a * v i, ?_⟩
    rw [hΦ, hΦ, Finset.mul_sum]
    simp only [mul_assoc]
  -- `I ≤ R ⊔ I²`
  have hstep : augIdeal p G ≤ LinearMap.range Φ ⊔ augIdeal p G * augIdeal p G := by
    intro z hz
    set c := b.repr (Submodule.Quotient.mk ⟨z, hz⟩) with hc
    have h1 : Submodule.Quotient.mk (p := augSq p G) ⟨z, hz⟩ =
        Submodule.Quotient.mk (∑ i, c i • u i) := by
      change (augSq p G).mkQ ⟨z, hz⟩ = (augSq p G).mkQ (∑ i, c i • u i)
      rw [map_sum]
      simp only [map_smul, Submodule.mkQ_apply, hu]
      exact (b.sum_repr _).symm
    rw [Submodule.Quotient.eq] at h1
    have h2 : z - ∑ i, c i • x i ∈ augIdeal p G * augIdeal p G := by
      have := h1
      simp only [augSq, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
        Submodule.coe_sum, Submodule.coe_smul] at this
      exact this
    have h3 : ∑ i, c i • x i ∈ LinearMap.range Φ :=
      ⟨fun i => algebraMap (ZMod p) _ (c i), by simp [hΦ, Algebra.smul_def]⟩
    have : z = ∑ i, c i • x i + (z - ∑ i, c i • x i) := by abel
    rw [this]
    exact Submodule.add_mem_sup h3 h2
  -- iterate
  have hiter : ∀ n, augIdeal p G ≤ LinearMap.range Φ ⊔ augIdeal p G ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      refine hstep.trans (sup_le le_sup_left ?_)
      calc augIdeal p G * augIdeal p G
          ≤ augIdeal p G * (LinearMap.range Φ ⊔ augIdeal p G ^ (n + 1)) :=
            Submodule.mul_le.mpr fun a ha b hb => Submodule.mul_mem_mul ha (ih hb)
        _ = augIdeal p G * LinearMap.range Φ ⊔ augIdeal p G * augIdeal p G ^ (n + 1) :=
            Submodule.mul_sup _ _ _
        _ ≤ LinearMap.range Φ ⊔ augIdeal p G ^ (n + 1 + 1) := by
            rw [← Submodule.pow_succ' (augIdeal p G) (n := n + 1) (by omega)]
            exact sup_le_sup_right hRleft _
  obtain ⟨m, hm, hm0⟩ := exists_pow_eq_bot hG
  have hgen : ∀ z ∈ augIdeal p G, ∃ c : Fin d → MonoidAlgebra (ZMod p) G, ∑ i, c i * x i = z := by
    intro z hz
    have := hiter (m - 1) hz
    rw [show m - 1 + 1 = m by omega, hm0, sup_bot_eq] at this
    obtain ⟨v, hv⟩ := this
    exact ⟨v, hv⟩
  -- minimality
  have hmin : ∀ v : Fin d → MonoidAlgebra (ZMod p) G, ∑ i, v i * x i = 0 →
      ∀ i, v i ∈ augIdeal p G := by
    intro v hv
    set c : Fin d → ZMod p := fun i => aug p G (v i) with hc
    have h1 : ∑ i, c i • x i ∈ augIdeal p G * augIdeal p G := by
      have : ∑ i, c i • x i = ∑ i, (algebraMap (ZMod p) _ (c i) - v i) * x i := by
        simp only [sub_mul, Finset.sum_sub_distrib, hv, sub_zero, Algebra.smul_def]
      rw [this]
      refine Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul ?_ (u i).2
      have := sub_aug_mem p G (v i)
      rw [← neg_sub]
      exact (augIdeal p G).neg_mem this
    have h2 : ∑ i, c i • b i = 0 := by
      have : ∑ i, c i • b i = Submodule.Quotient.mk (∑ i, c i • u i) := by
        change _ = (augSq p G).mkQ (∑ i, c i • u i)
        rw [map_sum]
        simp only [map_smul, Submodule.mkQ_apply, hu]
      rw [this, Submodule.Quotient.mk_eq_zero]
      simp only [augSq, Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sum,
        Submodule.coe_smul]
      exact h1
    have h3 := (Fintype.linearIndependent_iff.mp b.linearIndependent) c h2
    intro i
    exact h3 i
  exact ⟨x, fun i => (u i).2, hgen, hmin⟩

/- Minimal presentations of the augmentation ideal. For a finite `p`-group, the augmentation
ideal of `𝔽_p[G]` has a presentation with `genRank` generators. -/
private theorem exists_augPresentation [Finite G] (hG : IsPGroup p G) :
    ∃ (r : ℕ) (x : Fin (genRank p G) → MonoidAlgebra (ZMod p) G)
      (y : Fin r → Fin (genRank p G) → MonoidAlgebra (ZMod p) G), IsAugPresentation p G x y := by
  classical
  obtain ⟨x, hx, hgen, hmin⟩ := exists_minimal_generators p G hG
  let Φ : (Fin (genRank p G) → MonoidAlgebra (ZMod p) G) →ₗ[ZMod p] MonoidAlgebra (ZMod p) G :=
    { toFun := fun v => ∑ i, v i * x i
      map_add' := fun v w => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.smul_sum] }
  -- relations: a basis of the kernel
  let bK := Module.finBasis (ZMod p) (LinearMap.ker Φ)
  refine ⟨finrank (ZMod p) (LinearMap.ker Φ), x,
      fun j => (bK j : Fin (genRank p G) → MonoidAlgebra (ZMod p) G),
    hx, hgen, fun j i => hmin _ (bK j).2 i, fun v hv => ?_⟩
  have hvK : v ∈ LinearMap.ker Φ := hv
  refine ⟨fun j => algebraMap (ZMod p) _ (bK.repr ⟨v, hvK⟩ j), fun i => ?_⟩
  have h1 := congrArg (fun w : LinearMap.ker Φ =>
      (w : Fin (genRank p G) → MonoidAlgebra (ZMod p) G) i)
    (bK.sum_repr ⟨v, hvK⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply] at h1
  rw [← h1]
  simp [Algebra.smul_def]

theorem relRank_mem [Finite G] (hG : IsPGroup p G) :
    ∃ (x : Fin (genRank p G) → MonoidAlgebra (ZMod p) G)
      (y : Fin (relRank p G) → Fin (genRank p G) → MonoidAlgebra (ZMod p) G),
      IsAugPresentation p G x y := by
  obtain ⟨r, x, y, h⟩ := exists_augPresentation p G hG
  exact Nat.sInf_mem (s := {r | ∃ (x : Fin (genRank p G) → MonoidAlgebra (ZMod p) G)
    (y : Fin r → Fin (genRank p G) → MonoidAlgebra (ZMod p) G), IsAugPresentation p G x y})
    ⟨r, x, y, h⟩

/- The linear map `𝔽_p[G] → V` sending `g` to `φ g`. -/
noncomputable def augHom {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (φ : G → V) :
    MonoidAlgebra (ZMod p) G →ₗ[ZMod p] V :=
  (Finsupp.linearCombination (ZMod p) φ) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv (ZMod p)).toLinearMap

omit [Group G] in
theorem augHom_single {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (φ : G → V) (g : G)
    (c : ZMod p) : augHom p G φ (MonoidAlgebra.single g c) = c • φ g := by
  change Finsupp.linearCombination (ZMod p) φ (MonoidAlgebra.single g c).coeff = c • φ g
  rw [MonoidAlgebra.coeff_single, Finsupp.linearCombination_single]

end GroupAlgebra

end GolodShafarevich.Internal
