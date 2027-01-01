/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.GroupTheory.FoxCalculus
public import MathlibExt.GroupTheory.FreeGroup.CyclicEnds
public import MathlibExt.GroupTheory.OneRelatorCoherence.Resolution

/-!
# The augmentation ideal of a one-relator group algebra
-/

@[expose] public section

universe u v

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal

open MathlibExt.GroupTheory.FoxCalculus renaming deriv → fox

-- Presentation on a finite alphabet with one defining word.
abbrev OneRel {n : ℕ} (rel : FreeGroup (Fin n)) : Type :=
  PresentedGroup ({rel} : Set (FreeGroup (Fin n)))

open MonoidAlgebra

section Derivatives

variable {K X H : Type*} [Field K] [DecidableEq X] [Group H]

-- The product rule for FoxCalculus.deriv, in terms of single coefficients. This and the next
-- three lemmas are consequences of eq_deriv_iff shared by the files of this folder.
theorem fox_mul (φ : FreeGroup X →* H) (x : X) (a b : FreeGroup X) :
    fox K φ x (a * b) = fox K φ x a + single (φ a) 1 * fox K φ x b :=
  ((FoxCalculus.eq_deriv_iff K φ x _).mp rfl).1 a b

-- The derivative of a generator, from the same characterisation.
theorem fox_of (φ : FreeGroup X →* H) (x y : X) :
    fox K φ x (FreeGroup.of y) = if y = x then 1 else 0 :=
  ((FoxCalculus.eq_deriv_iff K φ x _).mp rfl).2 y

-- The derivative of the identity vanishes.
theorem fox_one (φ : FreeGroup X →* H) (x : X) : fox K φ x 1 = 0 := by
  simpa [← one_def] using fox_mul (K := K) φ x 1 1

-- The inverse rule, expressed with the inverse of the group element in the target.
theorem fox_inv (φ : FreeGroup X →* H) (x : X) (a : FreeGroup X) :
    fox K φ x a⁻¹ = -(single (φ a)⁻¹ 1 * fox K φ x a) := by
  have h := fox_mul (K := K) φ x a⁻¹ a
  rw [inv_mul_cancel, fox_one, map_inv] at h
  exact eq_neg_of_add_eq_zero_left h.symm

end Derivatives

section Aug

variable {K : Type u} [Field K] {X : Type} [Fintype X] {G : Type} [Group G]

-- Generator differences for a finite generating family span the augmentation ideal.
theorem exists_eq_sum_of_mem_augIdeal (π : FreeGroup X →* G) (hπ : Function.Surjective π)
    (y : MonoidAlgebra K G) (hy : y ∈ augIdeal K G) :
    ∃ a : X → MonoidAlgebra K G, y = ∑ x, a x * (single (π (FreeGroup.of x)) (1 : K) - 1) := by
  classical
  let P := Group.Presentation.ofFreeGroupHom π hπ ↑π.ker
    (by rw [Subgroup.normalClosure_eq_self])
  have he := (FoxCalculus.presentation_exact P K).2
  have hl : P.lift = π := by simp [P, Group.Generators.ofFreeGroupHom_lift]
  rw [hl] at he
  change _ = augIdeal K G at he
  rw [← he] at hy
  obtain ⟨a, ha⟩ := LinearMap.mem_range.mp hy
  refine ⟨a, ?_⟩
  simpa only [Fintype.linearCombination_apply, smul_eq_mul, of_apply] using ha.symm

end Aug

section Idem

variable {K : Type u} [Field K] {G : Type} [Group G]

-- The sum of powers of g from 0 to m − 1. When g^m = 1 and m > 0 in characteristic zero,
-- division by m gives an idempotent.
noncomputable def normSum (g : G) (m : ℕ) : MonoidAlgebra K G :=
  ∑ j ∈ Finset.range m, single (g ^ j) (1 : K)

private theorem single_mul_normSum (g : G) (m : ℕ) (hg : g ^ m = 1) :
    single g (1 : K) * normSum g m = normSum g m := by
  rw [normSum, Finset.mul_sum]
  simp only [single_mul_single, mul_one, ← pow_succ']
  rcases m with _ | k
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun j => single (g ^ j) (1 : K)), hg,
      pow_zero]

private theorem normSum_mul_single (g : G) (m : ℕ) (hg : g ^ m = 1) :
    normSum g m * single g (1 : K) = normSum g m := by
  rw [normSum, Finset.sum_mul]
  simp only [single_mul_single, mul_one, ← pow_succ]
  rcases m with _ | k
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ' (fun j => single (g ^ j) (1 : K)), hg,
      pow_zero]

end Idem

section Idem2

variable {K : Type u} [Field K] {G : Type} [Group G]

private theorem normSum_mul_normSum (g : G) (m : ℕ) (hg : g ^ m = 1) :
    normSum (K := K) g m * normSum g m = (m : K) • normSum g m := by
  have hpow : ∀ j : ℕ, single (g ^ j) (1 : K) * normSum g m = normSum g m := by
    intro j
    induction j with
    | zero => rw [pow_zero, ← one_def, one_mul]
    | succ j ih =>
      rw [pow_succ, ← mul_one (1 : K), ← single_mul_single, mul_assoc, single_mul_normSum g m hg,
        ih]
  conv_lhs => arg 1; rw [normSum]
  rw [Finset.sum_mul]
  simp only [hpow, Finset.sum_const, Finset.card_range]
  rw [← Nat.cast_smul_eq_nsmul K]

-- The power sum scaled by the inverse of m in the coefficient field.
noncomputable def idem (g : G) (m : ℕ) : MonoidAlgebra K G := (m : K)⁻¹ • normSum g m

variable [CharZero K]

private theorem idem_mul_idem (g : G) (m : ℕ) (hm : 0 < m) (hg : g ^ m = 1) :
    idem (K := K) g m * idem g m = idem g m := by
  have hm' : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [idem, smul_mul_smul_comm, normSum_mul_normSum g m hg, smul_smul, mul_assoc,
    inv_mul_cancel₀ hm', mul_one]

omit [CharZero K] in
private theorem idem_mul_sub (g : G) (m : ℕ) (hg : g ^ m = 1) :
    idem (K := K) g m * (single g 1 - 1) = 0 := by
  rw [idem, smul_mul_assoc, mul_sub, normSum_mul_single g m hg, mul_one, sub_self, smul_zero]

end Idem2

section FoxPow

variable {K : Type u} [Field K] {X : Type} [DecidableEq X] {H : Type} [Group H]

private theorem fox_pow (φ : FreeGroup X →* H) (x : X) (u : FreeGroup X) (m : ℕ) :
    fox K φ x (u ^ m) = normSum (φ u) m * fox K φ x u := by
  induction m with
  | zero => simp [normSum, fox_one]
  | succ m ih =>
    rw [pow_succ, fox_mul, ih, normSum, normSum, Finset.sum_range_succ, add_mul, map_pow]

end FoxPow

-- Maximal power decomposition of a nonidentity free word.
theorem exists_root {α : Type*} (w : FreeGroup α) (hw : w ≠ 1) :
    ∃ u : FreeGroup α, ∃ m : ℕ, 0 < m ∧ u ^ m = w ∧
      ∀ (v : FreeGroup α) (k : ℕ), v ^ k = u → k ≤ 1 := by
  classical
  set N := w.toWord.length
  let S : ℕ → Prop := fun k => ∃ v : FreeGroup α, v ^ k = w
  have hbound : ∀ k, S k → k ≤ N := by
    rintro k ⟨v, rfl⟩
    have hv : v ≠ 1 := by rintro rfl; exact hw (one_pow k)
    exact_mod_cast FreeGroup.le_norm_pow hv k
  have hS1 : S 1 := ⟨w, pow_one w⟩
  have hN : 1 ≤ N := hbound 1 hS1
  set m := Nat.findGreatest S N with hm
  have hmS : S m := Nat.findGreatest_spec hN hS1
  have hm1 : 1 ≤ m := Nat.le_findGreatest hN hS1
  obtain ⟨u, hu⟩ := hmS
  refine ⟨u, m, hm1, hu, fun v k hvk => ?_⟩
  by_contra hk
  push Not at hk
  have hS' : S (k * m) := ⟨v, by rw [pow_mul, hvk, hu]⟩
  have hle : k * m ≤ m := Nat.le_findGreatest (hbound _ hS') hS'
  nlinarith

section Explicit

variable (K : Type u) [Field K] {n : ℕ}

-- The difference between the i-th generator and the identity in the group algebra.
noncomputable def augGen (rel : FreeGroup (Fin n)) (i : Fin n) : MonoidAlgebra K (OneRel rel) :=
  single (PresentedGroup.of i) 1 - 1

private theorem augGen_mem (rel : FreeGroup (Fin n)) (a : Fin n → MonoidAlgebra K (OneRel rel)) :
    Fintype.linearCombination (MonoidAlgebra K (OneRel rel)) (augGen K rel) a ∈
      augIdeal K (OneRel rel) := by
  apply (mem_augIdeal _).mpr
  rw [Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp [augGen, smul_eq_mul]

-- The free cover of the augmentation ideal, with generators xᵢ − 1.
noncomputable def relP (rel : FreeGroup (Fin n)) :
    (Fin n → MonoidAlgebra K (OneRel rel)) →ₗ[MonoidAlgebra K (OneRel rel)]
      augIdeal K (OneRel rel) :=
  (Fintype.linearCombination (MonoidAlgebra K (OneRel rel)) (augGen K rel)).codRestrict _
    (by exact augGen_mem K rel)

private theorem relP_apply (rel : FreeGroup (Fin n)) (a : Fin n → MonoidAlgebra K (OneRel rel)) :
    (relP K rel a : MonoidAlgebra K (OneRel rel)) = ∑ i, a i * augGen K rel i := by
  simp [relP, Fintype.linearCombination_apply, smul_eq_mul]

-- The generator differences span the augmentation ideal of the presented group.
theorem relP_surjective (rel : FreeGroup (Fin n)) : Function.Surjective (relP K rel) := by
  rintro ⟨y, hy⟩
  obtain ⟨a, ha⟩ := exists_eq_sum_of_mem_augIdeal (K := K)
    (PresentedGroup.mk ({rel} : Set (FreeGroup (Fin n)))) (PresentedGroup.mk_surjective _) y hy
  refine ⟨a, Subtype.ext ?_⟩
  rw [relP_apply]
  exact ha.symm

private theorem relP_ker (rel : FreeGroup (Fin n)) (a : Fin n → MonoidAlgebra K (OneRel rel))
    (ha : relP K rel a = 0) :
    ∃ c, ∀ i, a i = c * fox K (PresentedGroup.mk ({rel} : Set (FreeGroup (Fin n)))) i rel := by
  let π := PresentedGroup.mk ({rel} : Set (FreeGroup (Fin n)))
  let P := Group.Presentation.ofFreeGroupHom π (PresentedGroup.mk_surjective _) {rel}
    (by ext x; exact QuotientGroup.eq_one_iff x)
  have he := (FoxCalculus.presentation_exact P K).1
  have hl : P.lift = π := by simp [P, Group.Generators.ofFreeGroupHom_lift]
  rw [hl] at he
  obtain ⟨c, hc⟩ := (he a).mp (congrArg Subtype.val ha)
  let inst : Unique P.rel := by change Unique (↥({rel} : Set (FreeGroup (Fin n)))); infer_instance
  refine ⟨c default, fun i => ?_⟩
  rw [← hc, Finsupp.linearCombination_apply, Finsupp.sum_unique (by simp)]
  rfl

-- The scaled power sum of the image of u in the presentation with relation u^m.
noncomputable def relE (u : FreeGroup (Fin n)) (m : ℕ) : MonoidAlgebra K (OneRel (u ^ m)) :=
  idem (PresentedGroup.mk ({u ^ m} : Set (FreeGroup (Fin n))) u) m

-- The left ideal generated by the scaled power sum.
noncomputable def relQ₂ (u : FreeGroup (Fin n)) (m : ℕ) :
    Submodule (MonoidAlgebra K (OneRel (u ^ m))) (MonoidAlgebra K (OneRel (u ^ m))) :=
  Submodule.span _ {relE K u m}

-- The map multiplying the vector of derivatives of u on the left by each ideal element.
noncomputable def relD (u : FreeGroup (Fin n)) (m : ℕ) :
    relQ₂ K u m →ₗ[MonoidAlgebra K (OneRel (u ^ m))]
      (Fin n → MonoidAlgebra K (OneRel (u ^ m))) where
  toFun b i := (b : MonoidAlgebra K (OneRel (u ^ m))) *
    fox K (PresentedGroup.mk ({u ^ m} : Set (FreeGroup (Fin n)))) i u
  map_add' _ _ := funext fun _ => add_mul _ _ _
  map_smul' _ _ := funext fun _ => mul_assoc _ _ _

end Explicit

section ExplicitProps

variable (K : Type u) [Field K] [CharZero K] {n : ℕ}

omit [CharZero K] in
private theorem relπ_pow (u : FreeGroup (Fin n)) (m : ℕ) :
    (PresentedGroup.mk ({u ^ m} : Set (FreeGroup (Fin n))) u) ^ m = 1 := by
  rw [← map_pow]
  exact PresentedGroup.one_of_mem (Set.mem_singleton _)

private theorem relE_mul_relE (u : FreeGroup (Fin n)) (m : ℕ) (hm : 0 < m) :
    relE K u m * relE K u m = relE K u m :=
  idem_mul_idem _ m hm (relπ_pow u m)

-- For m > 0 in characteristic zero, the scaled sum acts on its left ideal as a right unit.
theorem mul_relE_of_mem (u : FreeGroup (Fin n)) (m : ℕ) (hm : 0 < m)
    (b : MonoidAlgebra K (OneRel (u ^ m))) (hb : b ∈ relQ₂ K u m) : b * relE K u m = b := by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hb
  rw [smul_eq_mul, mul_assoc, relE_mul_relE K u m hm]

-- Every left multiple of the scaled sum belongs to the ideal it generates.
omit [CharZero K] in
theorem mul_relE_mem (u : FreeGroup (Fin n)) (m : ℕ) (c : MonoidAlgebra K (OneRel (u ^ m))) :
    c * relE K u m ∈ relQ₂ K u m :=
  Submodule.mem_span_singleton.mpr ⟨c, rfl⟩

-- For m > 0 in characteristic zero, the ideal of the scaled sum is projective.
theorem relQ₂_projective (u : FreeGroup (Fin n)) (m : ℕ) (hm : 0 < m) :
    Module.Projective (MonoidAlgebra K (OneRel (u ^ m))) (relQ₂ K u m) := by
  let s : MonoidAlgebra K (OneRel (u ^ m)) →ₗ[MonoidAlgebra K (OneRel (u ^ m))] relQ₂ K u m :=
    { toFun := fun c => ⟨c * relE K u m, mul_relE_mem K u m c⟩
      map_add' := fun c c' => Subtype.ext (add_mul c c' _)
      map_smul' := fun c c' => Subtype.ext (mul_assoc c c' _) }
  exact Module.Projective.of_split (relQ₂ K u m).subtype s
    (LinearMap.ext fun b => Subtype.ext (mul_relE_of_mem K u m hm b.1 b.2))

-- In characteristic zero and for m > 0, exactness at the free module on the letters.
theorem relD_range (u : FreeGroup (Fin n)) (m : ℕ) (hm : 0 < m) :
    LinearMap.range (relD K u m) = LinearMap.ker (relP K (u ^ m)) := by
  set π := PresentedGroup.mk ({u ^ m} : Set (FreeGroup (Fin n)))
  apply le_antisymm
  · rintro _ ⟨b, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    rw [relP_apply]
    simp only [relD, LinearMap.coe_mk, AddHom.coe_mk, mul_assoc, ← Finset.mul_sum, augGen]
    rw [show (∑ i, fox K π i u * (single (PresentedGroup.of i) (1 : K) - 1)) =
        single (π u) 1 - 1 from (FoxCalculus.fundamental (R := K) π u).symm,
      ← mul_relE_of_mem K u m hm b.1 b.2, mul_assoc, relE, idem_mul_sub _ m (relπ_pow u m),
      mul_zero]
    rfl
  · intro a ha
    obtain ⟨c, hc⟩ := relP_ker K (u ^ m) a ha
    refine ⟨⟨(m : K) • (c * relE K u m), (relQ₂ K u m).smul_of_tower_mem _
      (mul_relE_mem K u m c)⟩, funext fun i => ?_⟩
    change (m : K) • (c * relE K u m) * fox K π i u = a i
    rw [hc i, fox_pow, relE, idem, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm.ne'), one_smul, mul_assoc]

end ExplicitProps

section Cyclic

variable (K : Type u) [Field K] [CharZero K]

open scoped TensorProduct

-- With one generator whose m-th power is trivial, m > 0, the group is finite.
omit [CharZero K] in
theorem finite_cyclicOneRel (m : ℕ) (hm : 0 < m) :
    Finite (OneRel ((FreeGroup.of (0 : Fin 1)) ^ m)) := by
  set G := OneRel ((FreeGroup.of (0 : Fin 1)) ^ m)
  set x : G := PresentedGroup.of 0
  have hx : x ^ m = 1 := by
    rw [show x = PresentedGroup.mk _ (FreeGroup.of 0) from rfl, ← map_pow]
    exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  have htop : Subgroup.zpowers x = ⊤ := by
    rw [eq_top_iff]
    intro g _
    clear ‹g ∈ ⊤›
    induction g using PresentedGroup.induction_on with
    | H w =>
      induction w using FreeGroup.induction_on with
      | one => exact Subgroup.one_mem _
      | of i =>
        rw [Fin.fin_one_eq_zero i]
        exact Subgroup.mem_zpowers _
      | inv_of i h => simpa [map_inv] using Subgroup.inv_mem _ h
      | mul a b ha hb => rw [map_mul]; exact Subgroup.mul_mem _ ha hb
  have hfin : IsOfFinOrder x := isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hx⟩
  have := hfin.finite_zpowers
  rw [htop] at this
  exact Finite.of_equiv _ (Equiv.Set.univ G)

end Cyclic

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal
