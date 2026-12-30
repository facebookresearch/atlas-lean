/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib
public import MathlibExt.GroupTheory.OneRelatorCoherence.Augmentation

/-!
# A finite generation criterion for coherence of group algebras
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal

-- Finite generation of the relations on every finite family of ring elements.
def KerFG (R : Type*) [Ring R] : Prop :=
  ∀ (n : ℕ) (f : (Fin n → R) →ₗ[R] R), (LinearMap.ker f).FG

-- The relation criterion makes every finitely generated left ideal finitely presented.
theorem finitePresentation_of_kerFG {R : Type*} [Ring R] (h : KerFG R) (I : Ideal R)
    (hI : I.FG) : Module.FinitePresentation R I := by
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hI
  set f : (Fin n → R) →ₗ[R] R := Fintype.linearCombination R s with hf
  have hrange : LinearMap.range f = I := by
    rw [hf, Fintype.range_linearCombination, hs]
  have hmem : ∀ x, f x ∈ I := fun x => hrange ▸ LinearMap.mem_range_self f x
  let g : (Fin n → R) →ₗ[R] I := f.codRestrict I hmem
  have hg : Function.Surjective g := by
    rintro ⟨y, hy⟩
    rw [← hrange] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨x, rfl⟩
  have hker : LinearMap.ker g = LinearMap.ker f := LinearMap.ker_codRestrict _ _ _
  exact Module.finitePresentation_of_surjective g hg (hker ▸ h n f)

-- The relation criterion is preserved by ring isomorphisms.
theorem kerFG_of_ringEquiv {R S : Type*} [Ring R] [Ring S] (e : R ≃+* S) (h : KerFG R) :
    KerFG S := by
  intro n f
  let E : (Fin n → R) →ₛₗ[(e : R →+* S)] (Fin n → S) :=
    { toFun := fun x i => e (x i)
      map_add' := fun x y => by ext i; simp
      map_smul' := fun r x => by ext i; simp }
  let f' : (Fin n → R) →ₗ[R] R :=
    { toFun := fun x => e.symm (f (E x))
      map_add' := fun x y => by simp
      map_smul' := fun r x => by
        have : E (r • x) = e r • E x := by ext i; simp [E]
        simp [this] }
  have hker : LinearMap.ker f = (LinearMap.ker f').map E := by
    ext y
    constructor
    · intro hy
      refine ⟨fun i => e.symm (y i), ?_, ?_⟩
      · have : E (fun i => e.symm (y i)) = y := by ext i; simp [E]
        change e.symm (f (E fun i => e.symm (y i))) = 0
        rw [this, LinearMap.mem_ker.mp hy, map_zero]
      · ext i; simp [E]
    · rintro ⟨x, hx, rfl⟩
      have hx' : e.symm (f (E x)) = 0 := hx
      rw [LinearMap.mem_ker]
      simpa using congrArg e hx'
  rw [hker]
  exact (h n f').map E

namespace SubgroupAlgebra
variable {K G : Type*} [Field K] [Group G] (L : Subgroup G)

private noncomputable def res (x : MonoidAlgebra K G) : MonoidAlgebra K L :=
  MonoidAlgebra.comapDomain (Subtype.val : L → G) Subtype.val_injective x

private noncomputable abbrev inc : MonoidAlgebra K L →+* MonoidAlgebra K G :=
  MonoidAlgebra.mapDomainRingHom K L.subtype

private theorem res_coeff (x : MonoidAlgebra K G) (l : L) : (res L x).coeff l = x.coeff l := by
  simp [res, Finsupp.comapDomain_apply]

private theorem res_add (x y : MonoidAlgebra K G) : res L (x + y) = res L x + res L y := by
  simp [res]

private theorem res_smul (c : K) (x : MonoidAlgebra K G) : res L (c • x) = c • res L x := by
  ext l; simp [res_coeff]

private theorem inc_single (l : L) (r : K) : inc L (MonoidAlgebra.single l r) =
    MonoidAlgebra.single (l : G) r := by
  simp [inc, MonoidAlgebra.mapDomain_single]

private theorem res_mul_inc (x : MonoidAlgebra K G) (b : MonoidAlgebra K L) :
    res L (x * inc L b) = res L x * b := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => ext; simp [res_coeff]
  | add b c hb hc => rw [map_add, mul_add, res_add, hb, hc, mul_add]
  | single l r =>
    ext l'
    rw [inc_single, res_coeff, MonoidAlgebra.coeff_mul_single_apply,
      MonoidAlgebra.coeff_mul_single_apply, res_coeff]
    simp

private theorem res_inc_mul (x : MonoidAlgebra K G) (b : MonoidAlgebra K L) :
    res L (inc L b * x) = b * res L x := by
  induction b using MonoidAlgebra.induction_linear with
  | zero => ext; simp [res_coeff]
  | add b c hb hc => rw [map_add, add_mul, res_add, hb, hc, add_mul]
  | single l r =>
    ext l'
    rw [inc_single, res_coeff, MonoidAlgebra.coeff_single_mul_apply,
      MonoidAlgebra.coeff_single_mul_apply, res_coeff]
    simp

private theorem res_one : res L (1 : MonoidAlgebra K G) = 1 := by
  ext l
  rw [res_coeff, MonoidAlgebra.one_def, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single]
  by_cases h : l = 1
  · subst h; simp
  · have h' : (l : G) ≠ 1 := fun h'' => h (Subtype.ext h'')
    rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne h']

private theorem res_inc (b : MonoidAlgebra K L) : res L (inc L b) = b := by
  have := res_mul_inc L 1 b
  rwa [one_mul, res_one, one_mul] at this

private theorem res_sum {ι : Type*} (s : Finset ι) (x : ι → MonoidAlgebra K G) :
    res L (∑ i ∈ s, x i) = ∑ i ∈ s, res L (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext; simp [res_coeff]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, res_add, ih]

private theorem res_zero : res L (0 : MonoidAlgebra K G) = 0 := by ext; simp [res_coeff]

private theorem lin_formula {R : Type*} [Ring R] {n : ℕ} (f : (Fin n → R) →ₗ[R] R) (c : Fin n → R) :
    f c = ∑ j, c j * f (Pi.single j 1) := by
  classical
  conv_lhs => rw [pi_eq_sum_univ' c]
  simp [map_sum, map_smul, smul_eq_mul]

private theorem kerFG (h : KerFG (MonoidAlgebra K G)) : KerFG (MonoidAlgebra K L) := by
  classical
  intro n f
  set a : Fin n → MonoidAlgebra K L := fun j => f (Pi.single j 1) with ha
  let F : (Fin n → MonoidAlgebra K G) →ₗ[MonoidAlgebra K G] MonoidAlgebra K G :=
    Fintype.linearCombination (MonoidAlgebra K G) (fun j => inc L (a j))
  have hF : ∀ w, F w = ∑ j, w j * inc L (a j) := fun w => by
    simp [F, Fintype.linearCombination_apply, smul_eq_mul]
  obtain ⟨W, hW⟩ := h n F
  let comp : G → (Fin n → MonoidAlgebra K G) → (Fin n → MonoidAlgebra K L) :=
    fun g w j => res L (MonoidAlgebra.single g 1 * w j)
  have hcomp_ker : ∀ g w, w ∈ LinearMap.ker F → comp g w ∈ LinearMap.ker f := by
    intro g w hw
    rw [LinearMap.mem_ker] at hw ⊢
    rw [lin_formula f]
    have : ∑ j, comp g w j * f (Pi.single j 1) =
        res L (MonoidAlgebra.single g 1 * F w) := by
      rw [hF, Finset.mul_sum, res_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, res_mul_inc]
    rw [this, hw, mul_zero, res_zero]
  let supp : (Fin n → MonoidAlgebra K G) → Finset G :=
    fun w => Finset.univ.biUnion fun j => (w j).coeff.support
  let T : Finset (Fin n → MonoidAlgebra K L) :=
    W.biUnion fun w => (supp w).image fun s => comp s⁻¹ w
  have hWker : ∀ w ∈ W, w ∈ LinearMap.ker F := fun w hw => hW ▸ Submodule.subset_span hw
  -- every `comp g w` with `w ∈ W` lies in the span of `T`
  have hcomp_span : ∀ g, ∀ w ∈ W, comp g w ∈ Submodule.span (MonoidAlgebra K L) (T : Set _) := by
    intro g w hw
    by_cases h0 : comp g w = 0
    · rw [h0]; exact Submodule.zero_mem _
    obtain ⟨j, hj⟩ : ∃ j, comp g w j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact h0 (funext hcon)
    obtain ⟨l, hl⟩ : ∃ l, (comp g w j).coeff l ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hj (MonoidAlgebra.coeff_injective (Finsupp.ext hcon))
    have hl' : (w j).coeff (g⁻¹ * l) ≠ 0 := by
      simpa [comp, res_coeff, MonoidAlgebra.coeff_single_mul_apply] using hl
    set s := g⁻¹ * (l : G) with hs
    have hsupp : s ∈ supp w := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finsupp.mem_support_iff.mpr hl'⟩
    have hT : comp s⁻¹ w ∈ T :=
      Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_image.mpr ⟨s, hsupp, rfl⟩⟩
    have heq : comp g w = (MonoidAlgebra.single l (1 : K) : MonoidAlgebra K L) • comp s⁻¹ w := by
      funext k
      change res L (MonoidAlgebra.single g 1 * w k) =
        MonoidAlgebra.single l (1 : K) * res L (MonoidAlgebra.single s⁻¹ 1 * w k)
      rw [← res_inc_mul, inc_single, ← mul_assoc, MonoidAlgebra.single_mul_single, mul_one, hs,
        mul_inv_rev, inv_inv, mul_inv_cancel_left]
    rw [heq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hT)
  refine ⟨T, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro c hc
    obtain ⟨w, hw, hc'⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp hc'
    exact hcomp_ker _ _ (hWker w hw)
  · intro c hc
    rw [LinearMap.mem_ker] at hc
    have hιc : (fun j => inc L (c j)) ∈ LinearMap.ker F := by
      rw [LinearMap.mem_ker, hF]
      have : ∑ j, inc L (c j) * inc L (a j) = inc L (f c) := by
        rw [lin_formula f c, map_sum]
        simp [map_mul, ha]
      rw [this, hc, map_zero]
    rw [← hW] at hιc
    obtain ⟨y, -, hy⟩ := Submodule.mem_span_finset.mp hιc
    have hc_eq : c = ∑ w ∈ W, fun j => res L (y w * w j) := by
      funext j
      have := congrFun hy j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
      rw [Finset.sum_apply, ← res_sum, this, res_inc]
    rw [hc_eq]
    refine Submodule.sum_mem _ fun w hw => ?_
    induction y w using MonoidAlgebra.induction_linear with
    | zero =>
      have : (fun j => res L ((0 : MonoidAlgebra K G) * w j)) = 0 := by
        funext j; simp [res_zero]
      rw [this]; exact Submodule.zero_mem _
    | add p q hp hq =>
      have : (fun j => res L ((p + q) * w j)) =
          (fun j => res L (p * w j)) + (fun j => res L (q * w j)) := by
        funext j; simp [add_mul, res_add]
      rw [this]; exact Submodule.add_mem _ hp hq
    | single g r =>
      have : (fun j => res L (MonoidAlgebra.single g r * w j)) = r • comp g w := by
        funext j
        simp only [comp, Pi.smul_apply]
        rw [← res_smul, ← smul_mul_assoc, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [this]
      exact Submodule.smul_of_tower_mem _ r (hcomp_span g w hw)

end SubgroupAlgebra

-- Restriction of the relation criterion from a group to any subgroup.
theorem kerFG_subgroup {K G : Type*} [Field K] [Group G] (h : KerFG (MonoidAlgebra K G))
    (L : Subgroup G) : KerFG (MonoidAlgebra K L) :=
  SubgroupAlgebra.kerFG L h

open Cardinal in
private theorem countablyGenerated_submodule {K G : Type*} [Field K] [Group G] [Countable G] {m : ℕ}
    (P : Submodule (MonoidAlgebra K G) (Fin m → MonoidAlgebra K G)) :
    ∃ s : Set P, s.Countable ∧ Submodule.span (MonoidAlgebra K G) s = ⊤ := by
  let b := Module.Free.chooseBasis K P
  have hrankR : Module.rank K (MonoidAlgebra K G) ≤ ℵ₀ := by
    rw [(MonoidAlgebra.coeffLinearEquiv K).rank_eq, rank_finsupp_self]
    simp
  have hrank : Module.rank K (Fin m → MonoidAlgebra K G) ≤ ℵ₀ := by
    rw [rank_pi, Cardinal.sum_const]
    simp only [Cardinal.mk_fin, Cardinal.lift_natCast]
    refine (mul_le_mul' (Cardinal.natCast_lt_aleph0 (n := m)).le ?_).trans
      Cardinal.aleph0_mul_aleph0.le
    simpa using hrankR
  have hP : Module.rank K P ≤ ℵ₀ := by
    refine le_trans ?_ hrank
    exact LinearMap.rank_le_of_injective ((P.subtype).restrictScalars K) Subtype.val_injective
  have hι : Countable (Module.Free.ChooseBasisIndex K P) := by
    rw [← Cardinal.mk_le_aleph0_iff]
    have := b.mk_eq_rank''
    rw [this]
    exact hP
  refine ⟨Set.range b, Set.countable_range b, ?_⟩
  refine eq_top_iff.mpr fun x _ => ?_
  have hx : x ∈ Submodule.span K (Set.range b) := by rw [b.span_eq]; trivial
  exact Submodule.span_le_restrictScalars K (MonoidAlgebra K G) _ hx

section OneRelator

universe u

-- The algebra over K of the group presented by a single word on a finite alphabet.
abbrev OneRelAlg (K : Type u) [Field K] {n : ℕ} (rel : FreeGroup (Fin n)) : Type u :=
  MonoidAlgebra K (OneRel rel)

variable (K : Type u) [Field K] [CharZero K] {n : ℕ} (rel : FreeGroup (Fin n))

-- The relations on a finite family are countably generated.
omit [CharZero K] in
theorem countable_ker (m : ℕ)
    (f : (Fin m → OneRelAlg K rel) →ₗ[OneRelAlg K rel] OneRelAlg K rel) :
    ∃ s : Set (LinearMap.ker f), s.Countable ∧ Submodule.span (OneRelAlg K rel) s = ⊤ := by
  have : Countable (OneRel rel) :=
    inferInstanceAs (Countable (FreeGroup (Fin n) ⧸ Subgroup.normalClosure {rel}))
  exact countablyGenerated_submodule _

-- Replace a trivial relation by one killing an extra generator.
omit [CharZero K] in
noncomputable def freeOneRelEquiv (n : ℕ) :
    OneRel (1 : FreeGroup (Fin n)) ≃* OneRel (FreeGroup.of (Fin.last n)) := by
  classical
  let φ : OneRel (1 : FreeGroup (Fin n)) →* OneRel (FreeGroup.of (Fin.last n)) :=
    PresentedGroup.toGroup (f := fun i => PresentedGroup.of (Fin.castSucc i)) (by
      intro r hr
      rw [Set.mem_singleton_iff.mp hr, map_one])
  let ψ : OneRel (FreeGroup.of (Fin.last n)) →* OneRel (1 : FreeGroup (Fin n)) :=
    PresentedGroup.toGroup
      (f := fun j => if h : j = Fin.last n then 1 else PresentedGroup.of (j.castPred h)) (by
      intro r hr
      rw [Set.mem_singleton_iff.mp hr, FreeGroup.lift_apply_of]
      simp)
  have h1 : ψ.comp φ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    simp only [φ, ψ, MonoidHom.comp_apply, PresentedGroup.toGroup.of, MonoidHom.id_apply]
    simp [Fin.castSucc_ne_last i]
  have h2 : φ.comp ψ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro j
    simp only [φ, ψ, MonoidHom.comp_apply, PresentedGroup.toGroup.of, MonoidHom.id_apply]
    by_cases hj : j = Fin.last n
    · subst hj
      simp only [↓reduceDIte, map_one]
      exact (PresentedGroup.one_of_mem (Set.mem_singleton _)).symm
    · simp [hj]
  exact
    { toFun := φ
      invFun := ψ
      left_inv := fun x => by simpa using congrArg (fun F => F x) h1
      right_inv := fun x => by simpa using congrArg (fun F => F x) h2
      map_mul' := φ.map_mul }

-- The augmentation ideal of a finitely generated group is finitely generated.
omit [CharZero K] in
theorem augIdeal_fg {L : Type} [Group L] [Group.FG L] : (augIdeal K L).FG := by
  classical
  obtain ⟨α, _, φ, hφ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.mp
    (inferInstance : Group.FG L)
  have : Fintype α := Fintype.ofFinite α
  refine ⟨Finset.univ.image fun x : α => MonoidAlgebra.single (φ (FreeGroup.of x)) (1 : K) - 1,
    le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro y hy
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
    apply (mem_augIdeal _).mpr
    simp
  · intro y hy
    obtain ⟨a, rfl⟩ := exists_eq_sum_of_mem_augIdeal (K := K) φ hφ y hy
    refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

end OneRelator

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal
