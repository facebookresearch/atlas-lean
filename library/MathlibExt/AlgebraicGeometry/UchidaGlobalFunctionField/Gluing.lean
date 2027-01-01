/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Uniqueness
public import Mathlib.FieldTheory.Galois.Profinite
public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Gluing inside a decomposition group

Let `K` be a global function field with separable closure `K'` and `ℓ` an odd prime different from
the characteristic. A closed subgroup of `Gal(K'/K)` that contains a nontrivial pro-`ℓ` element of
the inertia group of a nontrivial valuation subring `A` of `K'`, and contains every element of the
decomposition group of `A` conjugating a nontrivial pro-`ℓ` element of the subgroup into the
subgroup, contains the whole decomposition group of `A`.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

open IntermediateField
open scoped Topology Pointwise

private theorem exists_conj_fixed_of_coset {Q : Type*} [Group Q] [Finite Q] {p ℓ : ℕ} (hp : p.Prime)
    (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ) (R : Subgroup Q) (hR : IsPGroup p R) (y σ : Q) {k : ℕ}
    (hσ : σ ^ (ℓ ^ k) = 1) (hstab : ∀ q, y⁻¹ * q ∈ R → y⁻¹ * (σ * q * σ⁻¹) ∈ R) :
    ∃ q, y⁻¹ * q ∈ R ∧ σ * q * σ⁻¹ = q := by
  classical
  have := Fact.mk hp
  have := Fact.mk hℓ
  have : Fintype Q := Fintype.ofFinite Q
  let f : {q : Q // y⁻¹ * q ∈ R} → {q : Q // y⁻¹ * q ∈ R} :=
    fun q => ⟨σ * q.1 * σ⁻¹, hstab q.1 q.2⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    have h' : σ * a.1 * σ⁻¹ = σ * b.1 * σ⁻¹ := congrArg Subtype.val h
    simpa using h'
  let F : Equiv.Perm {q : Q // y⁻¹ * q ∈ R} :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hF : ∀ (n : ℕ) (q : {q : Q // y⁻¹ * q ∈ R}),
      ((F ^ n) q).1 = σ ^ n * q.1 * (σ ^ n)⁻¹ := by
    intro n
    induction n with
    | zero => intro q; simp
    | succ n ih =>
      intro q
      rw [pow_succ', Equiv.Perm.mul_apply]
      change σ * ((F ^ n) q).1 * σ⁻¹ = _
      rw [ih, pow_succ', mul_inv_rev]
      group
  have hFℓ : F ^ (ℓ ^ k) = 1 := by
    ext q
    rw [hF, hσ]
    simp
  have hcard : ¬ ℓ ∣ Fintype.card {q : Q // y⁻¹ * q ∈ R} := by
    have h1 : Fintype.card {q : Q // y⁻¹ * q ∈ R} = Nat.card R := by
      rw [← Nat.card_eq_fintype_card]
      refine Nat.card_congr ⟨fun q => ⟨y⁻¹ * q.1, q.2⟩, fun r => ⟨y * r.1, by simp⟩,
        fun q => ?_, fun r => ?_⟩
      · ext
        simp
      · ext
        simp
    obtain ⟨n, hn⟩ := hR.exists_card_eq
    rw [h1, hn]
    intro hd
    exact hpℓ ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp (hℓ.dvd_of_dvd_pow hd)).symm
  obtain ⟨q, hq⟩ := Equiv.Perm.exists_fixed_point_of_prime hcard hFℓ
  exact ⟨q.1, q.2, congrArg Subtype.val hq⟩

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] [IsSepClosure K K']

omit [IsSepClosure K K'] in
private theorem mem_fixingSubgroup_of_restrictNormalHom_eq_one (E : IntermediateField K K')
    [Normal K E]
    {g : Gal(K'/K)} (hg : AlgEquiv.restrictNormalHom E g = 1) : g ∈ E.fixingSubgroup := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have h := AlgEquiv.restrictNormalHom_apply E g ⟨x, hx⟩
  rw [hg] at h
  simpa using h.symm

omit [IsSepClosure K K'] in
private theorem restrictNormalHom_eq_one_of_mem_fixingSubgroup (E : IntermediateField K K')
    [Normal K E]
    {g : Gal(K'/K)} (hg : g ∈ E.fixingSubgroup) : AlgEquiv.restrictNormalHom E g = 1 := by
  ext x
  rw [AlgEquiv.restrictNormalHom_apply]
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x x.2

-- Powers of a pro-`ℓ` element are pro-`ℓ`.
private theorem IsProPowElement.pow {G : Type*} [Group G] [TopologicalSpace G] {ℓ : ℕ} {s : G}
    (hs : IsProPowElement ℓ s) (n : ℕ) : IsProPowElement ℓ (s ^ n) := by
  intro U hU
  obtain ⟨k, hk⟩ := hs U hU
  refine ⟨k, ?_⟩
  rw [← pow_mul, mul_comm, pow_mul]
  exact U.pow_mem hk n

-- Coprime action. For distinct primes `p` and `ℓ`, a closed subgroup `P` of pro-`p` elements, a
-- pro-`ℓ` element `σ` with `σ P σ⁻¹ ⊆ P` and an open normal subgroup `N` containing `σ`, the
-- element `σ` commutes with some element of the coset `y (P ∩ N)` of every `y ∈ P`.
private theorem exists_mem_coset_commute (P : Subgroup Gal(K'/K)) (hPc : IsClosed
    (P : Set Gal(K'/K)))
    {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ) (hP : ∀ x ∈ P, IsProPowElement p x)
    {σ : Gal(K'/K)} (hσP : ∀ x ∈ P, σ * x * σ⁻¹ ∈ P) (hσ : IsProPowElement ℓ σ)
    (N : Subgroup Gal(K'/K)) (hN : N.Normal) (hNo : IsOpen (N : Set Gal(K'/K))) (hσN : σ ∈ N)
    {y : Gal(K'/K)} (hy : y ∈ P) :
    ∃ z ∈ P, y⁻¹ * z ∈ N ∧ σ * z = z * σ := by
  classical
  let C : {E : IntermediateField K K' // FiniteDimensional K E} → Set Gal(K'/K) := fun E =>
    {z | z ∈ P ∧ y⁻¹ * z ∈ N ∧ σ * z * σ⁻¹ * z⁻¹ ∈ E.1.fixingSubgroup}
  have hcl : ∀ E, IsClosed (C E) := by
    intro E
    have := E.2
    change IsClosed ((P : Set Gal(K'/K)) ∩ ({z | y⁻¹ * z ∈ N} ∩
      {z | σ * z * σ⁻¹ * z⁻¹ ∈ E.1.fixingSubgroup}))
    refine hPc.inter (IsClosed.inter ?_ ?_)
    · exact (Subgroup.isClosed_of_isOpen N hNo).preimage (continuous_const.mul continuous_id)
    · exact (E.1.fixingSubgroup_isClosed).preimage (by fun_prop)
  have hdir : Directed (· ⊇ ·) C := by
    intro E₁ E₂
    have := E₁.2
    have := E₂.2
    refine ⟨⟨E₁.1 ⊔ E₂.1, inferInstance⟩, ?_, ?_⟩
    · rintro z ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fixingSubgroup_antitone le_sup_left h3⟩
    · rintro z ⟨h1, h2, h3⟩
      exact ⟨h1, h2, fixingSubgroup_antitone le_sup_right h3⟩
  have hne : ∀ E, (C E).Nonempty := by
    intro E
    have := E.2
    set E' := normalClosure K E.1 K' with hE'
    let r := AlgEquiv.restrictNormalHom (F := K) (K₁ := K') E'
    let R : Subgroup (E' ≃ₐ[K] E') := (P ⊓ N).map r
    have hR : IsPGroup p R := by
      rintro ⟨x, hx⟩
      obtain ⟨w, hw, rfl⟩ := Subgroup.mem_map.mp hx
      obtain ⟨k, hk⟩ := hP w hw.1 E'.fixingSubgroup E'.fixingSubgroup_isOpen
      refine ⟨k, Subtype.ext ?_⟩
      simp only [Subgroup.coe_pow, OneMemClass.coe_one]
      rw [← map_pow]
      exact restrictNormalHom_eq_one_of_mem_fixingSubgroup E' hk
    obtain ⟨k, hk⟩ := hσ E'.fixingSubgroup E'.fixingSubgroup_isOpen
    have hσk : r σ ^ (ℓ ^ k) = 1 := by
      rw [← map_pow]
      exact restrictNormalHom_eq_one_of_mem_fixingSubgroup E' hk
    have hstab : ∀ q, (r y)⁻¹ * q ∈ R → (r y)⁻¹ * (r σ * q * (r σ)⁻¹) ∈ R := by
      intro q hq
      obtain ⟨w, hw, hwq⟩ := Subgroup.mem_map.mp hq
      have hq' : q = r (y * w) := by rw [map_mul, hwq, mul_inv_cancel_left]
      refine Subgroup.mem_map.mpr ⟨y⁻¹ * (σ * (y * w) * σ⁻¹), ⟨?_, ?_⟩, ?_⟩
      · exact P.mul_mem (P.inv_mem hy) (hσP _ (P.mul_mem hy hw.1))
      · have h1 : y⁻¹ * σ * y ∈ N := by
          have := hN.conj_mem σ hσN y⁻¹
          simpa [mul_assoc] using this
        have h2 : y⁻¹ * (σ * (y * w) * σ⁻¹) = (y⁻¹ * σ * y) * (w * σ⁻¹) := by group
        rw [h2]
        exact N.mul_mem h1 (N.mul_mem hw.2 (N.inv_mem hσN))
      · rw [hq']
        simp only [map_mul, map_inv]
    obtain ⟨q, hq, hfix⟩ := exists_conj_fixed_of_coset hp hℓ hpℓ R hR (r y) (r σ) hσk hstab
    obtain ⟨w, hw, hwq⟩ := Subgroup.mem_map.mp hq
    refine ⟨y * w, P.mul_mem hy hw.1, by simpa using hw.2, ?_⟩
    have hrz : r (y * w) = q := by rw [map_mul, hwq, mul_inv_cancel_left]
    have h1 : r (σ * (y * w) * σ⁻¹ * (y * w)⁻¹) = 1 := by
      rw [map_mul, map_mul, map_mul, map_inv, map_inv, hrz, hfix, mul_inv_cancel]
    exact fixingSubgroup_antitone (le_normalClosure E.1)
      (mem_fixingSubgroup_of_restrictNormalHom_eq_one E' h1)
  have : Nonempty {E : IntermediateField K K' // FiniteDimensional K E} :=
    ⟨⟨⊥, inferInstance⟩⟩
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
    (fun E => (hcl E).isCompact) hcl
  rw [Set.mem_iInter] at hz
  obtain ⟨hzP, hzN, -⟩ := hz ⟨⊥, inferInstance⟩
  refine ⟨z, hzP, hzN, ?_⟩
  have h1 : σ * z * σ⁻¹ * z⁻¹ = 1 := by
    ext x
    have hfd : FiniteDimensional K K⟮x⟯ :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 (hz ⟨K⟮x⟯, hfd⟩).2.2 x
      (mem_adjoin_simple_self K x)
  calc σ * z = (σ * z * σ⁻¹ * z⁻¹) * z * σ := by group
    _ = z * σ := by rw [h1, one_mul]

-- The automorphisms sending a given element into a given set form a closed set.
theorem isClosed_setOf_apply_mem (y : K') (S : Set K') :
    IsClosed {g : Gal(K'/K) | g y ∈ S} := by
  have hopen : ∀ S : Set K', IsOpen {g : Gal(K'/K) | g y ∈ S} := by
    intro S
    rw [isOpen_iff_forall_mem_open]
    intro g hg
    refine ⟨g • (MulAction.stabilizer Gal(K'/K) y : Set Gal(K'/K)), ?_,
      (stabilizer_isOpen_of_isIntegral y).leftCoset g, ⟨1, one_mem _, mul_one g⟩⟩
    rintro _ ⟨u, hu, rfl⟩
    have huy : u y = y := hu
    change (g * u) y ∈ S
    rw [AlgEquiv.mul_apply, huy]
    exact hg
  have : {g : Gal(K'/K) | g y ∈ S} = {g : Gal(K'/K) | g y ∈ Sᶜ}ᶜ := by
    ext g
    simp
  rw [this]
  exact (hopen Sᶜ).isClosed_compl

-- Decomposition groups are closed.
theorem isClosed_decompositionSubgroup (B : ValuationSubring K') :
    IsClosed (B.decompositionSubgroup K : Set Gal(K'/K)) := by
  have h : (B.decompositionSubgroup K : Set Gal(K'/K)) =
      ⋂ x : K', {g : Gal(K'/K) | (g⁻¹ x ∈ B ↔ x ∈ B)} := by
    ext g
    simp only [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      SetLike.ext_iff, ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  rw [h]
  refine isClosed_iInter fun x => ?_
  have hinv : Continuous (fun g : Gal(K'/K) => g⁻¹) := continuous_inv
  by_cases hx : x ∈ B
  · simp only [hx, iff_true]
    exact (isClosed_setOf_apply_mem x (B : Set K')).preimage hinv
  · simp only [hx, iff_false]
    exact (isClosed_setOf_apply_mem x (B : Set K')ᶜ).preimage hinv

-- The elements of the decomposition group of `A` that fix every `ϖ` with `ϖ ^ M` in `K` for some
-- `M ≠ 0` that is a unit of `A`.
private def wildSubgroup (A : ValuationSubring K') : Subgroup Gal(K'/K) where
  carrier := {g | g ∈ A.decompositionSubgroup K ∧ ∀ (ϖ : K') (M : ℕ), M ≠ 0 →
    (M : K') ∉ A.nonunits → ϖ ^ M ∈ (algebraMap K K').range → g ϖ = ϖ}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, fun ϖ M hM hMA hϖ => ?_⟩
    rw [AlgEquiv.mul_apply, hb' ϖ M hM hMA hϖ, ha' ϖ M hM hMA hϖ]
  one_mem' := ⟨one_mem _, fun _ _ _ _ _ => rfl⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨inv_mem ha, fun ϖ M hM hMA hϖ => ?_⟩
    have h := ha' ϖ M hM hMA hϖ
    calc a⁻¹ ϖ = a⁻¹ (a ϖ) := by rw [h]
      _ = ϖ := by rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

private theorem isClosed_wildSubgroup (A : ValuationSubring K') :
    IsClosed (wildSubgroup (K := K) A : Set Gal(K'/K)) := by
  have h : (wildSubgroup (K := K) A : Set Gal(K'/K)) =
      (A.decompositionSubgroup K : Set Gal(K'/K)) ∩ ⋂ (ϖ : K') (M : ℕ) (_ : M ≠ 0)
        (_ : (M : K') ∉ A.nonunits) (_ : ϖ ^ M ∈ (algebraMap K K').range),
        {g : Gal(K'/K) | g ϖ ∈ ({ϖ} : Set K')} := by
    ext g
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      Set.mem_singleton_iff]
    exact Iff.rfl
  rw [h]
  refine (isClosed_decompositionSubgroup A).inter ?_
  exact isClosed_iInter fun ϖ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_setOf_apply_mem ϖ _

omit [IsSepClosure K K'] in
private theorem conj_mem_wildSubgroup (A : ValuationSubring K') {h g : Gal(K'/K)}
    (hh : h ∈ A.decompositionSubgroup K) (hg : g ∈ wildSubgroup (K := K) A) :
    h * g * h⁻¹ ∈ wildSubgroup (K := K) A := by
  obtain ⟨hgD, hg'⟩ := hg
  refine ⟨mul_mem (mul_mem hh hgD) (inv_mem hh), fun ϖ M hM hMA hϖ => ?_⟩
  obtain ⟨a, ha⟩ := hϖ
  have h1 : (h⁻¹ ϖ) ^ M ∈ (algebraMap K K').range :=
    ⟨a, by rw [← map_pow, ← ha, AlgEquiv.commutes]⟩
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg' _ M hM hMA h1, ← AlgEquiv.mul_apply,
    mul_inv_cancel, AlgEquiv.one_apply]

private theorem wildSubgroup_le_inertiaSubgroupIn (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤)
    {g : Gal(K'/K)} (hg : g ∈ wildSubgroup (K := K) A) : g ∈ A.inertiaSubgroupIn K := by
  obtain ⟨hgD, hg'⟩ := hg
  rw [mem_inertiaSubgroupIn_iff_forall_pow_eq_one (F := F) A hA hgD]
  intro ζ n hn hnA hζ
  exact hg' ζ n hn hnA ⟨1, by rw [map_one, hζ]⟩

private theorem isProPowElement_of_mem_wildSubgroup (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤)
    {g : Gal(K'/K)} (hg : g ∈ wildSubgroup (K := K) A) : IsProPowElement (ringChar F) g :=
  exists_pow_pow_mem_of_mem_inertiaSubgroupIn (F := F) A hA
    (wildSubgroup_le_inertiaSubgroupIn F A hA hg) hg.2

-- For a prime `ℓ` different from the characteristic, a pro-`ℓ` element `s` of the inertia group and
-- `h` in the decomposition group, `h⁻¹ * s * h` is an element of the closure of the powers of `s`
-- times an element of `wildSubgroup A`.
private theorem exists_mem_closure_inv_mul_mem_wildSubgroup (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] (A : ValuationSubring K') {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓp : ℓ ≠ ringChar F) {s : Gal(K'/K)}
    (hsI : s ∈ A.inertiaSubgroupIn K) (hsl : IsProPowElement ℓ s) {h : Gal(K'/K)}
    (hh : h ∈ A.decompositionSubgroup K) :
    ∃ c ∈ closure (Subgroup.zpowers s : Set Gal(K'/K)),
      c⁻¹ * (h⁻¹ * s * h) ∈ wildSubgroup (K := K) A := by
  classical
  set p := ringChar F with hpdef
  have hp : p.Prime := CharP.char_is_prime F p
  have : CharP (RatFunc F) p :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc F) K).injective p
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap K K').injective p
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have hpℓ : ¬ p ∣ ℓ := fun hd => hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hd).symm
  have hsD := Subgroup.map_subtype_le _ hsI
  set x := h⁻¹ * s * h with hx
  let tame : K' → Prop := fun ϖ => ∃ M : ℕ, M ≠ 0 ∧ (M : K') ∉ A.nonunits ∧
    ϖ ^ M ∈ (algebraMap K K').range
  let C : Finset K' → Set Gal(K'/K) := fun Φ =>
    closure (Subgroup.zpowers s : Set Gal(K'/K)) ∩
      ⋂ ϖ ∈ Φ, ⋂ (_ : tame ϖ), {c : Gal(K'/K) | c ϖ ∈ ({x ϖ} : Set K')}
  have hcl : ∀ Φ, IsClosed (C Φ) := fun Φ => isClosed_closure.inter
    (isClosed_biInter fun ϖ _ => isClosed_iInter fun _ => isClosed_setOf_apply_mem ϖ _)
  have hdir : Directed (· ⊇ ·) C := by
    intro Φ₁ Φ₂
    refine ⟨Φ₁ ∪ Φ₂, ?_, ?_⟩ <;>
    · intro c hc
      refine ⟨hc.1, ?_⟩
      have h2 := hc.2
      simp only [Set.mem_iInter] at h2 ⊢
      intro ϖ hϖ ht
      exact h2 ϖ (by simp [hϖ]) ht
  have hne : ∀ Φ, (C Φ).Nonempty := by
    intro Φ
    choose kf hkf using fun ϖ : K' => exists_pow_pow_apply_eq hsl ϖ
    have hk : ∀ ϖ ∈ Φ, (s ^ (ℓ ^ Φ.sum kf)) ϖ = ϖ := by
      intro ϖ hϖ
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le
        (Finset.single_le_sum (f := kf) (fun _ _ => Nat.zero_le _) hϖ)
      rw [hm, pow_add, pow_mul]
      exact (MulAction.stabilizer Gal(K'/K) ϖ).pow_mem
        (show s ^ (ℓ ^ kf ϖ) ∈ MulAction.stabilizer Gal(K'/K) ϖ from hkf ϖ) _
    have : NeZero ((ℓ ^ Φ.sum kf : ℕ) : K') := ⟨by
      rw [Nat.cast_pow]
      exact pow_ne_zero _ (fun h0 => hpℓ ((CharP.cast_eq_zero_iff K' p ℓ).mp h0))⟩
    have : NeZero (ℓ ^ Φ.sum kf) := ⟨pow_ne_zero _ hℓ.ne_zero⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K' (ℓ ^ Φ.sum kf)
    have hhζ : (h⁻¹ ζ) ^ (ℓ ^ Φ.sum kf) = 1 := by rw [← map_pow, hζ.pow_eq_one, map_one]
    obtain ⟨e, -, he⟩ := hζ.eq_pow_of_pow_eq_one hhζ
    refine ⟨s ^ e, subset_closure (Subgroup.npow_mem_zpowers s e), ?_⟩
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    intro ϖ hϖΦ htame
    obtain ⟨M, hM, hMA, a, ha⟩ := htame
    by_cases hϖ0 : ϖ = 0
    · simp [hϖ0]
    have hinv : ∀ y : K', h⁻¹ (h y) = y := fun y => by
      rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    have hfixM : ∀ ω : K', ω ^ M = 1 → s ω = ω := fun ω hω =>
      ValuationSubring.apply_eq_self_of_pow_eq_one_of_mem_inertiaSubgroupIn_of_not_mem_nonunits
        hsI hM hMA hω
    have hϖM : ϖ ^ M ≠ 0 := pow_ne_zero _ hϖ0
    obtain ⟨ρ, hsϖ⟩ : ∃ ρ : K', s ϖ = ρ * ϖ := ⟨s ϖ / ϖ, by rw [div_mul_cancel₀ _ hϖ0]⟩
    have hρM : ρ ^ M = 1 := by
      have h1 : s (ϖ ^ M) = ϖ ^ M := by rw [← ha, AlgEquiv.commutes]
      rw [map_pow, hsϖ, mul_pow] at h1
      exact (mul_eq_right₀ hϖM).mp h1
    have hsρ : s ρ = ρ := hfixM ρ hρM
    have hsn : ∀ n : ℕ, (s ^ n) ϖ = ρ ^ n * ϖ := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hsρ, hsϖ, pow_succ]
        ring
    have hρℓ : ρ ^ (ℓ ^ Φ.sum kf) = 1 := by
      have h1 := hk ϖ hϖΦ
      rw [hsn] at h1
      exact (mul_eq_right₀ hϖ0).mp h1
    obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one hρℓ
    have hhρ : h⁻¹ ρ = ρ ^ e := by rw [← hj, map_pow, ← he, ← pow_mul, ← pow_mul, mul_comm]
    obtain ⟨ω, hhϖ⟩ : ∃ ω : K', h ϖ = ω * ϖ := ⟨h ϖ / ϖ, by rw [div_mul_cancel₀ _ hϖ0]⟩
    have hωM : ω ^ M = 1 := by
      have h1 : h (ϖ ^ M) = ϖ ^ M := by rw [← ha, AlgEquiv.commutes]
      rw [map_pow, hhϖ, mul_pow] at h1
      exact (mul_eq_right₀ hϖM).mp h1
    have hsω : s ω = ω := hfixM ω hωM
    rw [hsn, hx, AlgEquiv.mul_apply, AlgEquiv.mul_apply, hhϖ, map_mul, hsω, hsϖ, ← mul_assoc,
      mul_comm ω ρ, mul_assoc, ← hhϖ, map_mul, hinv, hhρ]
  have : Nonempty (Finset K') := ⟨∅⟩
  obtain ⟨c, hc⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hdir hne
    (fun Φ => (hcl Φ).isCompact) hcl
  rw [Set.mem_iInter] at hc
  have hcl' : c ∈ closure (Subgroup.zpowers s : Set Gal(K'/K)) := (hc ∅).1
  have hcD : c ∈ A.decompositionSubgroup K :=
    closure_minimal (Subgroup.zpowers_le.2 hsD) (isClosed_decompositionSubgroup A) hcl'
  refine ⟨c, hcl', mul_mem (inv_mem hcD) ?_, fun ϖ M hM hMA hϖ => ?_⟩
  · exact mul_mem (mul_mem (inv_mem hh) hsD) hh
  · have h1 := (hc {ϖ}).2
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_singleton_iff] at h1
    have h2 : c ϖ = x ϖ := h1 ϖ (Finset.mem_singleton_self ϖ) ⟨M, hM, hMA, hϖ⟩
    rw [AlgEquiv.mul_apply, ← h2, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

-- Gluing. For an odd prime `ℓ` different from the characteristic of the global function field `K`,
-- a closed subgroup `M` that contains a nontrivial pro-`ℓ` element of the inertia group of `A`, and
-- every element of the decomposition group of `A` conjugating a nontrivial pro-`ℓ` element of `M`
-- into `M`, contains the decomposition group of `A`.
theorem decompositionSubgroup_le_of_absorbing (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓp : ℓ ≠ ringChar F) {s : Gal(K'/K)}
    (hsI : s ∈ A.inertiaSubgroupIn K) (hs1 : s ≠ 1) (hsl : IsProPowElement ℓ s)
    (M : Subgroup Gal(K'/K)) (hMc : IsClosed (M : Set Gal(K'/K))) (hsM : s ∈ M)
    (habs : ∀ h ∈ A.decompositionSubgroup K,
      (∃ t ∈ M, t ≠ 1 ∧ IsProPowElement ℓ t ∧ h⁻¹ * t * h ∈ M) → h ∈ M) :
    A.decompositionSubgroup K ≤ M := by
  set p := ringChar F with hpdef
  have hp : p.Prime := CharP.char_is_prime F p
  have : CharP (RatFunc F) p :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc F) K).injective p
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap K K').injective p
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have hpℓ : ¬ p ∣ ℓ := fun hd => hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hd).symm
  have hℓK : (ℓ : K') ≠ 0 := fun h0 => hpℓ ((CharP.cast_eq_zero_iff K' p ℓ).mp h0)
  have : NeZero (ℓ : K') := ⟨hℓK⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K' ℓ
  have hsζ : s ζ = ζ := apply_eq_self_of_isProPowElement hℓ hsl hζ
  have hsD := Subgroup.map_subtype_le _ hsI
  have hcl : closure (Subgroup.zpowers s : Set Gal(K'/K)) ⊆ M :=
    closure_minimal (Subgroup.zpowers_le.2 hsM) hMc
  have hPM : ∀ y ∈ wildSubgroup (K := K) A, y ∈ M := by
    intro y hy
    rw [← SetLike.mem_coe, ← hMc.closure_eq, mem_closure_iff_nhds]
    intro t ht
    have ht' : {g | y * g ∈ t} ∈ 𝓝 (1 : Gal(K'/K)) := by
      have hcont : Continuous fun g : Gal(K'/K) => y * g := continuous_const.mul continuous_id
      have h1 : t ∈ 𝓝 ((fun g : Gal(K'/K) => y * g) 1) := by simpa using ht
      exact hcont.continuousAt.preimage_mem_nhds h1
    obtain ⟨E, hEfin, hEn, hEt⟩ := (krullTopology_mem_nhds_one_iff_of_normal K K' _).1 ht'
    have hN : E.fixingSubgroup.Normal := by
      constructor
      intro g hg h'
      rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
      intro a ha
      have h1 : h'⁻¹ a ∈ E := by
        have h0 := AlgEquiv.restrictNormal_commutes h'⁻¹ E ⟨a, ha⟩
        have h0' : h'⁻¹ a = ((h'⁻¹.restrictNormal E ⟨a, ha⟩ : E) : K') := h0.symm
        rw [h0']
        exact SetLike.coe_mem _
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hg _ h1, ← AlgEquiv.mul_apply,
        mul_inv_cancel, AlgEquiv.one_apply]
    obtain ⟨k, hk⟩ := hsl E.fixingSubgroup E.fixingSubgroup_isOpen
    have hσD : s ^ (ℓ ^ k) ∈ A.decompositionSubgroup K := pow_mem hsD _
    obtain ⟨z, hzP, hzN, hcomm⟩ := exists_mem_coset_commute (wildSubgroup (K := K) A)
      (isClosed_wildSubgroup A) hp hℓ (Ne.symm hℓp)
      (fun g hg => isProPowElement_of_mem_wildSubgroup F A hA hg)
      (fun g hg => conj_mem_wildSubgroup A hσD hg) (IsProPowElement.pow hsl _) E.fixingSubgroup hN
      E.fixingSubgroup_isOpen hk hy
    have hσM : s ^ (ℓ ^ k) ∈ M := M.pow_mem hsM _
    refine ⟨z, by simpa using hEt hzN, ?_⟩
    refine habs z hzP.1 ⟨s ^ (ℓ ^ k), hσM, pow_pow_ne_one hℓ hℓ2 hℓK hζ hsζ hs1 k,
      IsProPowElement.pow hsl _, ?_⟩
    have h2 : z⁻¹ * s ^ (ℓ ^ k) * z = s ^ (ℓ ^ k) := by
      rw [mul_assoc, hcomm, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [h2]
    exact hσM
  intro h hh
  obtain ⟨c, hc, hcw⟩ := exists_mem_closure_inv_mul_mem_wildSubgroup F A hℓ hℓp hsI hsl hh
  refine habs h hh ⟨s, hsM, hs1, hsl, ?_⟩
  have h3 : h⁻¹ * s * h = c * (c⁻¹ * (h⁻¹ * s * h)) := by group
  rw [h3]
  exact M.mul_mem (hcl hc) (hPM _ hcw)

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
