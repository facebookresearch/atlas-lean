/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.GroupTheory.OneRelatorCoherence.Augmentation
public import MathlibExt.GroupTheory.Internal.Freiheitssatz.Unipotent

/-!
# Crossed homomorphisms and the relation module
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal.RelationModule

open MathlibExt.GroupTheory.FoxCalculus renaming deriv → fox

open MonoidAlgebra

section Schreier

variable {S : Type*} {L : Type*} [Group L] (π : FreeGroup S →* L) (σ : L → FreeGroup S)

private def schr (l : L) (w : FreeGroup S) : FreeGroup S := σ l * w * (σ (l * π w))⁻¹

private theorem schr_mem
    (hσ : ∀ l, π (σ l) = l) (l : L) (w : FreeGroup S) : schr π σ l w ∈ π.ker := by
  simp [schr, MonoidHom.mem_ker, hσ]

private theorem schr_mul (l : L) (w w' : FreeGroup S) :
    schr π σ l (w * w') = schr π σ l w * schr π σ (l * π w) w' := by
  simp only [schr, map_mul, mul_assoc]
  group

private theorem schr_one (l : L) : schr π σ l 1 = 1 := by simp [schr]

end Schreier

section Delta

variable {K : Type*} [Field K] {S : Type*} [DecidableEq S] [Fintype S] {L : Type*} [Group L]
  {M : Type*} [AddCommGroup M] [Module K M] (ρ : Representation K L M)
  (π : FreeGroup S →* L) (σ : L → FreeGroup S) (δ : FreeGroup S → M)

private noncomputable def ev (l : L) (s : S) : MonoidAlgebra K L →ₗ[K] M :=
  Finsupp.linearCombination K (fun g => δ (schr π σ (l * g) (FreeGroup.of s))) ∘ₗ
    (coeffLinearEquiv K).toLinearMap

omit [DecidableEq S] [Fintype S] in
private theorem ev_single (l : L) (s : S) (g : L) (a : K) :
    ev (K := K) π σ δ l s (single g a) = a • δ (schr π σ (l * g) (FreeGroup.of s)) := by
  simp [ev, coeff_single]

omit [DecidableEq S] [Fintype S] in
private theorem ev_single_mul (l : L) (s : S) (h : L) (a : K) (c : MonoidAlgebra K L) :
    ev π σ δ l s (single h a * c) = a • ev π σ δ (l * h) s c := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp
  | add c c' hc hc' => rw [mul_add, map_add, hc, hc', map_add, smul_add]
  | single g b => rw [single_mul_single, ev_single, ev_single, mul_smul, mul_assoc]

private noncomputable def pair (l : L) (c : S → MonoidAlgebra K L) : M := ∑ s, ev π σ δ l s (c s)

omit [DecidableEq S] in
private theorem pair_add (l : L) (c c' : S → MonoidAlgebra K L) :
    pair π σ δ l (c + c') = pair π σ δ l c + pair π σ δ l c' := by
  simp [pair, Finset.sum_add_distrib]

private theorem pair_fox (hσ : ∀ l, π (σ l) = l)
    (hadd : ∀ a ∈ π.ker, ∀ b ∈ π.ker, δ (a * b) = δ a + δ b) (w : FreeGroup S) :
    ∀ l, pair π σ δ l (fun s => fox K π s w) = δ (schr π σ l w) := by
  have h1 : δ 1 = 0 := by
    have := hadd 1 (one_mem _) 1 (one_mem _)
    simpa using this
  have hmul : ∀ a b : FreeGroup S, (∀ l, pair π σ δ l (fun s => fox K π s a) = δ (schr π σ l a)) →
      (∀ l, pair π σ δ l (fun s => fox K π s b) = δ (schr π σ l b)) →
      ∀ l, pair π σ δ l (fun s => fox K π s (a * b)) = δ (schr π σ l (a * b)) := by
    intro a b ha hb l
    rw [schr_mul, hadd _ (schr_mem π σ hσ _ _) _ (schr_mem π σ hσ _ _), ← ha l, ← hb (l * π a)]
    simp only [pair, fox_mul, map_add, ev_single_mul, one_smul, Finset.sum_add_distrib]
  induction w using FreeGroup.induction_on with
  | one =>
    intro l
    simp [pair, fox_one, schr_one, h1]
  | of y =>
    intro l
    simp only [pair, fox_of]
    rw [Finset.sum_eq_single y]
    · simp only [ite_true, one_def, ev_single, one_smul, mul_one]
    · intro s _ hs
      simp [Ne.symm hs]
    · intro h; exact absurd (Finset.mem_univ y) h
  | inv_of y hy =>
    intro l
    have h2 : δ (schr π σ l (FreeGroup.of y)⁻¹) +
        δ (schr π σ (l * π (FreeGroup.of y)⁻¹) (FreeGroup.of y)) = 0 := by
      rw [← hadd _ (schr_mem π σ hσ _ _) _ (schr_mem π σ hσ _ _), ← schr_mul, inv_mul_cancel,
        schr_one, h1]
    rw [eq_neg_of_add_eq_zero_left h2, ← hy]
    simp only [pair, fox_inv, map_neg, ev_single_mul, one_smul, Finset.sum_neg_distrib, map_inv]
  | mul a b ha hb => exact hmul a b ha hb

omit [Fintype S] in
private theorem delta_eq_zero [Finite S] (hσ : ∀ l, π (σ l) = l)
    (hadd : ∀ a ∈ π.ker, ∀ b ∈ π.ker, δ (a * b) = δ a + δ b)
    (hconj : ∀ w, ∀ r ∈ π.ker, δ (w * r * w⁻¹) = ρ (π w) (δ r))
    (T : Set (FreeGroup S)) (hT : ∀ t ∈ T, t ∈ π.ker ∧ δ t = 0) (r : FreeGroup S)
    (hr : r ∈ π.ker)
    (hspan : (fun s => fox K π s r) ∈
      Submodule.span (MonoidAlgebra K L) ((fun t s => fox K π s t) '' T)) : δ r = 0 := by
  have := Fintype.ofFinite S
  have hker : ∀ t ∈ π.ker, ∀ l, pair π σ δ l (fun s => fox K π s t) = ρ l (δ t) := by
    intro t ht l
    rw [pair_fox π σ δ hσ hadd]
    have : schr π σ l t = σ l * t * (σ l)⁻¹ := by
      rw [schr, MonoidHom.mem_ker.mp ht, mul_one]
    rw [this, hconj _ t ht, hσ]
  have key : ∀ c ∈ Submodule.span (MonoidAlgebra K L) ((fun t s => fox K π s t) '' T),
      ∀ l, pair π σ δ l c = 0 := by
    intro c hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨t, ht, rfl⟩ := hc
      intro l
      rw [hker t (hT t ht).1, (hT t ht).2, map_zero]
    | zero => intro l; simp [pair]
    | add c c' _ _ hc hc' => intro l; rw [pair_add, hc l, hc' l, add_zero]
    | smul a c _ hc =>
      induction a using MonoidAlgebra.induction_linear with
      | zero => intro l; simp [pair]
      | add a a' ha ha' => intro l; rw [add_smul, pair_add, ha l, ha' l, add_zero]
      | single g a =>
        intro l
        have h := hc (l * g)
        simp only [pair] at h ⊢
        simp only [Pi.smul_apply, smul_eq_mul, ev_single_mul, ← Finset.smul_sum]
        rw [h, smul_zero]
  have h := key _ hspan 1
  rw [hker r hr 1, map_one] at h
  simpa using h

end Delta

section Filtration

variable (K : Type*) [Field K] (F : Type*) [Group F]

private noncomputable def J : Submodule K (MonoidAlgebra K F) :=
  LinearMap.ker (MonoidAlgebra.lift K K F 1).toLinearMap

variable {K F}

private theorem mem_J
    (x : MonoidAlgebra K F) : x ∈ J K F ↔ MonoidAlgebra.lift K K F 1 x = 0 := Iff.rfl

private theorem single_sub_one_mem_J (g : F) : single g (1 : K) - 1 ∈ J K F := by
  rw [mem_J]; simp

private theorem J_mul_top : J K F * ⊤ ≤ J K F := by
  rw [Submodule.mul_le]
  intro a ha b _
  rw [mem_J] at ha ⊢
  rw [map_mul, ha, zero_mul]

private theorem top_mul_J : ⊤ * J K F ≤ J K F := by
  rw [Submodule.mul_le]
  intro a _ b hb
  rw [mem_J] at hb ⊢
  rw [map_mul, hb, mul_zero]

private theorem pow_mul_top (n : ℕ) : J K F ^ (n + 1) * ⊤ ≤ J K F ^ (n + 1) := by
  rw [pow_succ, mul_assoc]
  exact mul_le_mul' le_rfl J_mul_top

private theorem pow_succ_le (n : ℕ) : J K F ^ (n + 2) ≤ J K F ^ (n + 1) := by
  rw [pow_succ]
  exact (mul_le_mul' le_rfl le_top).trans (pow_mul_top n)

private theorem pow_add_le (n m : ℕ) : J K F ^ (n + 1 + m) ≤ J K F ^ (n + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    refine le_trans ?_ ih
    have := pow_succ_le (K := K) (F := F) (n + m)
    rwa [show n + m + 2 = n + 1 + (m + 1) by ring, show n + m + 1 = n + 1 + m by ring] at this

private theorem mul_sub_one (n : ℕ) (g h : F) (hg : single g (1 : K) - 1 ∈ J K F ^ (n + 1))
    (hh : single h (1 : K) - 1 ∈ J K F ^ (n + 1)) :
    single (g * h) (1 : K) - 1 - ((single g 1 - 1) + (single h 1 - 1)) ∈ J K F ^ (n + 2) := by
  have : single (g * h) (1 : K) - 1 - ((single g 1 - 1) + (single h 1 - 1)) =
      (single g 1 - 1) * (single h 1 - 1) := by
    rw [show single (g * h) (1 : K) = single g 1 * single h 1 by rw [single_mul_single, mul_one]]
    noncomm_ring
  rw [this]
  have h1 := Submodule.mul_mem_mul hg hh
  rw [← pow_add] at h1
  have h2 := pow_add_le (K := K) (F := F) (n + 1) n
  rw [show n + 1 + 1 + n = n + 1 + (n + 1) by ring] at h2
  exact h2 h1

private theorem conj_sub_one (n : ℕ) (g h : F) (hh : single h (1 : K) - 1 ∈ J K F ^ (n + 1)) :
    single (g * h * g⁻¹) (1 : K) - 1 - (single h 1 - 1) ∈ J K F ^ (n + 2) := by
  have : single (g * h * g⁻¹) (1 : K) - 1 - (single h 1 - 1) =
      (single g 1 - 1) * (single h 1 - 1) * single g⁻¹ 1 +
        (single h 1 - 1) * (single g⁻¹ 1 - 1) := by
    have h1 : single (g * h * g⁻¹) (1 : K) = single g 1 * single h 1 * single g⁻¹ 1 := by
      rw [single_mul_single, single_mul_single, mul_one, mul_one]
    have h2 : single g (1 : K) * single g⁻¹ 1 = 1 := by
      rw [single_mul_single, mul_inv_cancel, mul_one, one_def]
    rw [h1]
    have h3 : (single g (1 : K) - 1) * (single h 1 - 1) * single g⁻¹ 1 +
        (single h 1 - 1) * (single g⁻¹ 1 - 1) =
        single g 1 * single h 1 * single g⁻¹ 1 - single g 1 * single g⁻¹ 1 - (single h 1 - 1) := by
      noncomm_ring
    rw [h3, h2]
  rw [this]
  refine Submodule.add_mem _ ?_ ?_
  · have h1 := Submodule.mul_mem_mul (Submodule.mul_mem_mul (single_sub_one_mem_J (K := K) g) hh)
      (Submodule.mem_top (x := single g⁻¹ (1 : K)))
    rw [← pow_succ'] at h1
    exact pow_mul_top (n + 1) h1
  · have h1 := Submodule.mul_mem_mul hh (single_sub_one_mem_J (K := K) g⁻¹)
    rwa [← pow_succ] at h1

end Filtration

open MathlibExt.GroupTheory.Internal.Freiheitssatz.Unipotent

section Upper

variable {K : Type*} [Field K] {N : ℕ}

private def IsSup (d : ℕ) (A : Matrix (Fin N) (Fin N) K) : Prop :=
  ∀ i j : Fin N, (j : ℕ) < i + d → A i j = 0

private theorem IsSup.add
    {d : ℕ} {A B : Matrix (Fin N) (Fin N) K} (hA : IsSup d A) (hB : IsSup d B) :
    IsSup d (A + B) := fun i j h => by simp [hA i j h, hB i j h]

private theorem IsSup.smul {d : ℕ} (c : K) {A : Matrix (Fin N) (Fin N) K} (hA : IsSup d A) :
    IsSup d (c • A) := fun i j h => by simp [hA i j h]

private theorem IsSup.zero (d : ℕ) : IsSup d (0 : Matrix (Fin N) (Fin N) K) := fun _ _ _ => rfl

private theorem IsSup.mul
    {d e : ℕ} {A B : Matrix (Fin N) (Fin N) K} (hA : IsSup d A) (hB : IsSup e B) :
    IsSup (d + e) (A * B) := by
  intro i j h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : (k : ℕ) < i + d
  · rw [hA i k hk, zero_mul]
  · rw [hB k j (by omega), mul_zero]

private theorem IsSup.eq_zero {A : Matrix (Fin N) (Fin N) K} (hA : IsSup N A) : A = 0 := by
  ext i j
  exact hA i j (by omega)

private theorem sylRep_mem {α : Type*} [DecidableEq α] (S : List (α × ℤ))
    (hS : SylDistinct S) (f : FreeGroup α) : IsSup 1 ((sylRep (K := K) S hS f).val - 1) := by
  have h (x : α) (e : ℤ) : IsSup 1 ((sylRep (K := K) S hS (FreeGroup.of x ^ e)).val - 1) := by
    rw [sylRep_syllable, add_sub_cancel_left]
    exact IsSup.smul _ (fun i j hij => sylMat_apply_ne (by omega))
  induction f using FreeGroup.induction_on with
  | one => rw [map_one, Units.val_one, sub_self]; exact IsSup.zero _
  | of x => simpa only [zpow_one] using h x 1
  | inv_of x _ => simpa only [zpow_neg_one] using h x (-1)
  | mul x y hx hy =>
    rw [map_mul, Units.val_mul]
    have hxy := IsSup.mul hx hy
    have hxy' : IsSup 1 ((sylRep (K := K) S hS x).val - 1) := hx
    have hmul : IsSup 1 (((sylRep (K := K) S hS x).val - 1) *
        ((sylRep (K := K) S hS y).val - 1)) := fun i j hij => hxy i j (by omega)
    convert (hmul.add hxy').add hy using 1
    rw [sub_mul, mul_sub, one_mul, mul_one]
    abel

end Upper

section Residual

variable {K : Type*} [Field K] [CharZero K] {E : Type*}

private theorem eq_one_of_forall_mem_pow (w : FreeGroup E)
    (hw : ∀ n : ℕ, single w (1 : K) - 1 ∈ J K (FreeGroup E) ^ (n + 1)) : w = 1 := by
  classical
  obtain ⟨S, hS, hne, rfl⟩ := exists_syllables w
  by_contra hw1
  have hS0 : S ≠ [] := by rintro rfl; exact hw1 (by simp [prodSyl])
  apply sylRep_prodSyl_ne_one (K := K) S hS hne hS0
  set N := S.length + 1
  let Λ : MonoidAlgebra K (FreeGroup E) →ₐ[K] Matrix (Fin N) (Fin N) K :=
    MonoidAlgebra.lift K _ (FreeGroup E) ((Units.coeHom _).comp (sylRep (K := K) S hS))
  have h1 : ∀ x : MonoidAlgebra K (FreeGroup E),
      IsSup 1 (Λ x - (MonoidAlgebra.lift K K (FreeGroup E) 1 x) • 1) := by
    intro x
    induction x using MonoidAlgebra.induction_linear with
    | zero => simpa using IsSup.zero 1
    | add x y hx hy =>
      have := hx.add hy
      rw [map_add, map_add, add_smul]
      convert this using 1
      abel
    | single g a =>
      have := (sylRep_mem (K := K) S hS g : IsSup 1 _).smul a
      simp only [Λ, MonoidAlgebra.lift_single, MonoidHom.comp_apply, Units.coeHom_apply,
        MonoidHom.one_apply, smul_eq_mul, mul_one]
      rwa [smul_sub] at this
  have h2 : ∀ n : ℕ, ∀ x ∈ J K (FreeGroup E) ^ (n + 1), IsSup (n + 1) (Λ x) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      rw [zero_add, pow_one, mem_J] at hx
      have := h1 x
      rwa [hx, zero_smul, sub_zero] at this
    | succ n ih =>
      intro x hx
      rw [pow_succ] at hx
      induction hx using Submodule.mul_induction_on' with
      | mem_mul_mem a ha b hb =>
        rw [map_mul]
        refine (ih a ha).mul ?_
        rw [mem_J] at hb
        have := h1 b
        rwa [hb, zero_smul, sub_zero] at this
      | add a _ b _ ha hb => rw [map_add]; exact ha.add hb
  have h3 : Λ (single (prodSyl S) 1 - 1) = 0 := by
    apply IsSup.eq_zero
    exact h2 S.length _ (hw S.length)
  apply Units.ext
  have h4 : Λ (single (prodSyl S) 1 - 1) = (sylRep (K := K) S hS (prodSyl S)).val - 1 := by
    simp [Λ]
  rw [h4] at h3
  exact sub_eq_zero.mp h3

end Residual

section Crossed

variable {K : Type*} [Field K] {L : Type*} [Group L] {E : Type*} [MulAction L E]

-- Extend the group action on letters to the free group.
def actHom (l : L) : FreeGroup E →* FreeGroup E := FreeGroup.map (l • ·)

-- The identity element fixes all words.
theorem actHom_one : actHom (E := E) (1 : L) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro e
  simp [actHom]

-- The action of a product on words is the composite action.
theorem actHom_mul (l l' : L) : actHom (E := E) (l * l') = (actHom l).comp (actHom l') := by
  apply FreeGroup.ext_hom
  intro e
  simp [actHom, mul_smul]

variable (K) in
private noncomputable def actAlg (l : L) :
    MonoidAlgebra K (FreeGroup E) →ₐ[K] MonoidAlgebra K (FreeGroup E) :=
  MonoidAlgebra.lift K _ _ ((MonoidAlgebra.of K (FreeGroup E)).comp (actHom l))

private theorem actAlg_single (l : L) (g : FreeGroup E) (a : K) :
    actAlg K l (single g a) = single (actHom l g) a := by
  simp [actAlg, MonoidAlgebra.of_apply]

private theorem actAlg_J (l : L) :
    (J K (FreeGroup E)).map (actAlg K l).toLinearMap ≤ J K (FreeGroup E) := by
  rintro _ ⟨x, hx, rfl⟩
  have h : (MonoidAlgebra.lift K K (FreeGroup E) 1).comp (actAlg K l) =
      MonoidAlgebra.lift K K (FreeGroup E) 1 := by
    apply MonoidAlgebra.algHom_ext
    · intro g
      rw [AlgHom.comp_apply, actAlg_single]
      simp
    · exact Subsingleton.elim _ _
  have h' := congrArg (fun f => f x) h
  simp only [AlgHom.comp_apply] at h'
  change MonoidAlgebra.lift K K (FreeGroup E) 1 (actAlg K l x) = 0
  rw [h']
  exact hx

private theorem actAlg_pow (l : L) (n : ℕ) :
    J K (FreeGroup E) ^ n ≤ (J K (FreeGroup E) ^ n).comap (actAlg K l).toLinearMap := by
  rw [← Submodule.map_le_iff_le_comap, Submodule.map_pow]
  exact pow_le_pow_left' (actAlg_J l) n

variable (K E) in
private noncomputable def quotRep (n : ℕ) :
    Representation K L (MonoidAlgebra K (FreeGroup E) ⧸ J K (FreeGroup E) ^ n) where
  toFun l := Submodule.mapQ _ _ (actAlg K l).toLinearMap (actAlg_pow l n)
  map_one' := by
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun x => ?_
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add]
    | single g a =>
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
        AlgHom.toLinearMap_apply, actAlg_single, actHom_one]
      rfl
  map_mul' l l' := by
    apply Submodule.linearMap_qext
    refine LinearMap.ext fun x => ?_
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add, hx, hy, map_add]
    | single g a =>
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
        AlgHom.toLinearMap_apply, actAlg_single, actHom_mul, mul_apply_eq_comp]
      rfl

private theorem quotRep_mk (n : ℕ) (l : L) (x : MonoidAlgebra K (FreeGroup E)) :
    quotRep K E n l (Submodule.Quotient.mk x) = Submodule.Quotient.mk (actAlg K l x) := rfl

variable {S : Type*} [DecidableEq S] [Finite S] (π : FreeGroup S →* L)

-- In characteristic zero on a finite generating alphabet, a crossed homomorphism into a free
-- group trivial on relators whose derivative vectors span those of the kernel is trivial on the
-- kernel.
theorem crossed_eq_one [CharZero K] (hπ : Function.Surjective π)
    (c : FreeGroup S → FreeGroup E) (hc : ∀ a b, c (a * b) = c a * actHom (π a) (c b))
    (T : Set (FreeGroup S)) (hT : ∀ t ∈ T, t ∈ π.ker ∧ c t = 1)
    (hspan : ∀ r ∈ π.ker, (fun s => fox K π s r) ∈
      Submodule.span (MonoidAlgebra K L) ((fun t s => fox K π s t) '' T))
    (r : FreeGroup S) (hr : r ∈ π.ker) : c r = 1 := by
  have hc1 : c 1 = 1 := by
    have h := hc 1 1
    rw [mul_one, map_one, actHom_one, MonoidHom.id_apply] at h
    exact left_eq_mul.mp h
  have hcker : ∀ a ∈ π.ker, ∀ b, c (a * b) = c a * c b := by
    intro a ha b
    rw [hc, MonoidHom.mem_ker.mp ha, actHom_one, MonoidHom.id_apply]
  have hcinv : ∀ w, actHom (π w) (c w⁻¹) = (c w)⁻¹ := by
    intro w
    have h := hc w w⁻¹
    rw [mul_inv_cancel, hc1] at h
    exact (eq_inv_of_mul_eq_one_right h.symm)
  have hcconj : ∀ w, ∀ r ∈ π.ker, c (w * r * w⁻¹) = c w * actHom (π w) (c r) * (c w)⁻¹ := by
    intro w r hr
    rw [hc, hc, map_mul, MonoidHom.mem_ker.mp hr, mul_one, hcinv]
  have key : ∀ n : ℕ, ∀ r ∈ π.ker, single (c r) (1 : K) - 1 ∈ J K (FreeGroup E) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro r _
      rw [zero_add, pow_one]
      exact single_sub_one_mem_J _
    | succ n ih =>
      intro r hr
      let δ : FreeGroup S → MonoidAlgebra K (FreeGroup E) ⧸ J K (FreeGroup E) ^ (n + 2) :=
        fun w => Submodule.Quotient.mk (single (c w) (1 : K) - 1)
      have hadd : ∀ a ∈ π.ker, ∀ b ∈ π.ker, δ (a * b) = δ a + δ b := by
        intro a ha b hb
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ + Submodule.Quotient.mk _
        rw [← Submodule.Quotient.mk_add, Submodule.Quotient.eq, hcker a ha]
        exact mul_sub_one n _ _ (ih a ha) (ih b hb)
      have hconj : ∀ w, ∀ r ∈ π.ker, δ (w * r * w⁻¹) = quotRep K E (n + 2) (π w) (δ r) := by
        intro w r hr
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        rw [Submodule.Quotient.eq, hcconj w r hr]
        change _ - actAlg K (π w) _ ∈ _
        rw [map_sub, map_one, actAlg_single]
        refine conj_sub_one n _ _ ?_
        have h := actAlg_pow (K := K) (π w) (n + 1) (ih r hr)
        rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, map_sub, map_one, actAlg_single] at h
        exact h
      have h := delta_eq_zero (quotRep K E (n + 2)) π (Function.surjInv hπ) δ
        (Function.surjInv_eq hπ) hadd hconj T (fun t ht => ⟨(hT t ht).1, by
          change Submodule.Quotient.mk _ = _
          rw [(hT t ht).2, ← one_def, sub_self]
          exact Submodule.Quotient.mk_zero _⟩) r hr (hspan r hr)
      exact (Submodule.Quotient.mk_eq_zero _).mp h
  exact eq_one_of_forall_mem_pow (K := K) (c r) fun n => key n r hr

end Crossed

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal.RelationModule
