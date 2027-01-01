/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.Nilpotent
public import MathlibExt.GroupTheory.ResiduallyFiniteP
import Mathlib.GroupTheory.PGroup
import MathlibExt.RepresentationTheory.AugmentationSeparation

/-!
# Residually finite `p`-subgroups of abelian-by-nilpotent groups (Kourovka Problem 4.52)

Defines `abelianByNilpotentVirtuallyResiduallyP` and proves
`abelianByNilpotentVirtuallyResiduallyP_holds`: if a finitely generated group without nontrivial
elements of finite order has an abelian normal subgroup with nilpotent quotient, then for all but
finitely many primes `p` some subgroup of finite index is residually a finite `p`-group.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 4.52 (V. N. Remeslennikov)
(not read; unverified).

UnsolvedMath record UM-00700259 (`KOU-4.52`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AbelianByNilpotentResiduallyPKourovka4Problem52Wanted

open MathlibExt.GroupTheory.KourovkaNotebookShared (IsResiduallyFiniteP)
open MathlibExt.RepresentationTheory Subgroup

/-- **Kourovka Problem 4.52 (abelian-by-nilpotent groups).** The statement, posed as a question by
V. N. Remeslennikov, about the finitely generated groups $G$ which have no nontrivial elements of
finite order and have an abelian normal subgroup $A$ with $G/A$ nilpotent: for every such $G$, all
but finitely many primes $p$ admit a subgroup $H$ of finite index in $G$, which may depend on $p$,
that is residually a finite $p$-group. Here $H$ is residually a finite $p$-group if each element
$h \ne 1$ of $H$ lies outside some normal subgroup of $H$ whose index is $p^k$ for some
$k \ge 0$. -/
def abelianByNilpotentVirtuallyResiduallyP : Prop :=
  ∀ (G : Type) [Group G], Group.FG G → (∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) →
    (∃ (A : Subgroup G) (_ : A.Normal), (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      Group.IsNilpotent (G ⧸ A)) →
    {p : ℕ | p.Prime ∧
      ¬ ∃ H : Subgroup G, H.FiniteIndex ∧ IsResiduallyFiniteP p H}.Finite

/-! ### Affine actions -/

/-- Let `H` act on `M` by the affine maps `x ↦ σ (π h) x + δ h`, and suppose that only the identity
acts trivially. If the augmentation filtration of `M`, with scalar a prime `p`, separates points and
has finite quotients, then `H` is residually a finite `p`-group. -/
private theorem isResiduallyFiniteP_of_affine {H R M : Type*} [Group H] [Group R] [AddCommGroup M]
    {σ : Representation ℤ R M} {π : H →* R} {δ : H → M} {p : ℕ} (hp : p.Prime)
    (hδ : ∀ h h', δ (h * h') = σ (π h) (δ h') + δ h)
    (hfaithful : ∀ h, (∀ x, σ (π h) x + δ h = x) → h = 1)
    (hsep : AugmentationSeparated (p : ℤ) σ)
    (hfin : ∀ k, Finite
      (M ⧸ (augmentationFiltration (p : ℤ) (⊤ : Subrepresentation σ) k).toSubmodule)) :
    IsResiduallyFiniteP p H := by
  intro h hh
  obtain ⟨x, hx⟩ : ∃ x, σ (π h) x + δ h ≠ x := by
    by_contra! hall
    exact hh (hfaithful h hall)
  obtain ⟨k, hk⟩ := hsep _ (sub_ne_zero.mpr hx)
  let D := augmentationFiltration (p : ℤ) (⊤ : Subrepresentation σ)
  have hδ₁ : δ 1 = 0 := by simpa using hδ 1 1
  let act : MulAction H (M ⧸ (D k).toSubmodule) :=
    { smul h y := (D k).quotient (π h) y + Submodule.Quotient.mk (δ h)
      one_smul y := by
        change (D k).quotient (π 1) y + Submodule.Quotient.mk (δ 1) = y
        rw [hδ₁, map_one, map_one, one_apply_eq_self, Submodule.Quotient.mk_zero, add_zero]
      mul_smul h h' y := by
        change (D k).quotient (π (h * h')) y + Submodule.Quotient.mk (δ (h * h')) =
          (D k).quotient (π h) ((D k).quotient (π h') y + Submodule.Quotient.mk (δ h')) +
            Submodule.Quotient.mk (δ h)
        rw [hδ, map_mul, map_mul, mul_apply_eq_comp, map_add, Submodule.Quotient.mk_add, add_assoc]
        rfl }
  let α (h : H) (y : M) : M := σ (π h) y + δ h
  have hα (h h' : H) (y : M) : α (h * h') y = α h (α h' y) := by
    simp only [α, hδ, map_mul, mul_apply_eq_comp, map_add, add_assoc]
  -- If `h` moves every point by an element of a term, then `h ^ p` does so for the next term.
  have hstep (j : ℕ) (h : H) (hj : ∀ y, α h y - y ∈ (D j).toSubmodule) (y : M) :
      α (h ^ p) y - y ∈ (D (j + 1)).toSubmodule := by
    have hi (i : ℕ) : α (h ^ i) y - y ∈ (D j).toSubmodule ∧
        α (h ^ i) y - y - (i : ℤ) • (α h y - y) ∈ (D (j + 1)).toSubmodule := by
      induction i with
      | zero => simp [α, hδ₁]
      | succ i ih =>
        have h1 : α (h ^ (i + 1)) y = α h (α (h ^ i) y) := by rw [pow_succ', hα]
        constructor
        · have h2 := add_mem (hj (α (h ^ i) y)) ih.1
          rwa [← h1, sub_add_sub_cancel] at h2
        · have h2 : σ (π h) (α (h ^ i) y - y) - (α (h ^ i) y - y) ∈ (D (j + 1)).toSubmodule := by
            rw [augmentationFiltration_succ]
            exact sub_mem_augmentationStep ih.1 (π h)
          have h3 : α (h ^ (i + 1)) y - y - ((i + 1 : ℕ) : ℤ) • (α h y - y) =
              σ (π h) (α (h ^ i) y - y) - (α (h ^ i) y - y) +
                (α (h ^ i) y - y - (i : ℤ) • (α h y - y)) := by
            rw [h1]
            simp only [α, map_sub, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
            abel
          exact h3 ▸ add_mem h2 ih.2
    have h1 : (p : ℤ) • (α h y - y) ∈ (D (j + 1)).toSubmodule := by
      rw [augmentationFiltration_succ]
      exact smul_mem_augmentationStep (hj y)
    have h2 := add_mem (hi p).2 h1
    rwa [sub_add_cancel] at h2
  have hpow (j : ℕ) (h : H) (y : M) : α (h ^ p ^ j) y - y ∈ (D j).toSubmodule := by
    induction j generalizing y with
    | zero => trivial
    | succ j ih =>
      rw [pow_succ, pow_mul]
      exact hstep j _ ih y
  -- The kernel of the action modulo the `k`-th term has `p`-power index and avoids `h`.
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (M ⧸ (D k).toSubmodule) := hfin k
  refine ⟨(MulAction.toPermHom H (M ⧸ (D k).toSubmodule)).ker, inferInstance, ?_, fun hmem ↦ ?_⟩
  · rw [index_ker]
    apply IsPGroup.iff_card.mp
    rintro ⟨_, g, rfl⟩
    refine ⟨k, Subtype.ext ?_⟩
    change MulAction.toPermHom H _ g ^ p ^ k = 1
    rw [← map_pow]
    ext y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    exact (Submodule.Quotient.eq _).mpr (hpow k g y)
  · have h1 := congrArg (fun e : Equiv.Perm (M ⧸ (D k).toSubmodule) ↦ e (Submodule.Quotient.mk x))
      (MonoidHom.mem_ker.mp hmem)
    exact hk ((Submodule.Quotient.eq _).mp h1)

/-! ### Functions on the quotient group -/

/-- The representation of `Q` on the functions from `Q` to `B` by left translation. -/
private def translation (Q B : Type*) [Group Q] [AddCommGroup B] :
    Representation ℤ Q (Q → B) where
  toFun q := { toFun f x := f (q⁻¹ * x), map_add' _ _ := rfl, map_smul' _ _ := rfl }
  map_one' := by
    ext f x
    simp
  map_mul' q r := by
    ext f x
    simp [mul_assoc]

/-- Finitely many vectors lie in a finitely generated subrepresentation. -/
private theorem exists_subrepresentation_of_finite {Q V : Type*} [Group Q] [AddCommGroup V]
    (ρ : Representation ℤ Q V) {t : Set V} (ht : t.Finite) :
    ∃ M : Subrepresentation ρ, t ⊆ M.toSubmodule ∧
      ∃ S : Submodule ℤ M.toSubmodule, S.FG ∧ ⨆ q : Q, S.map (M.toRepresentation q) = ⊤ := by
  let S := Submodule.span ℤ t
  let M : Subrepresentation ρ :=
    { toSubmodule := ⨆ q : Q, S.map (ρ q)
      apply_mem_toSubmodule g v hv := by
        have hle : ⨆ q : Q, S.map (ρ q) ≤ (⨆ q : Q, S.map (ρ q)).comap (ρ g) := by
          refine iSup_le fun q ↦ ?_
          rintro _ ⟨s, hs, rfl⟩
          refine Submodule.mem_iSup_of_mem (g * q) ⟨s, hs, ?_⟩
          rw [map_mul, mul_apply_eq_comp]
        exact hle hv }
  have hSM : S ≤ M.toSubmodule := fun s hs ↦
    Submodule.mem_iSup_of_mem 1 ⟨s, hs, by rw [map_one, one_apply_eq_self]⟩
  refine ⟨M, fun v hv ↦ hSM (Submodule.subset_span hv), S.comap M.toSubmodule.subtype, ?_, ?_⟩
  · refine Submodule.fg_of_fg_map_injective M.toSubmodule.subtype Subtype.val_injective ?_
    rw [Submodule.map_comap_subtype, inf_eq_right.mpr hSM]
    exact Submodule.fg_span ht
  · refine eq_top_iff.mpr fun v _ ↦ ?_
    have hle : ⨆ q : Q, S.map (ρ q) ≤
        (⨆ q : Q, (S.comap M.toSubmodule.subtype).map (M.toRepresentation q)).map
          M.toSubmodule.subtype := by
      refine iSup_le fun q ↦ ?_
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨M.toRepresentation q ⟨s, hSM hs⟩, Submodule.mem_iSup_of_mem q ⟨_, hs, rfl⟩, rfl⟩
    obtain ⟨w, hw, hwv⟩ := hle v.2
    rwa [← Subtype.ext (a1 := w) (a2 := v) hwv]

/-! ### The theorem -/

/-- The theorem for a group in an arbitrary universe and a given abelian normal subgroup. -/
private theorem finite_setOf_not_exists_finiteIndex {G : Type*} [Group G] [Group.FG G]
    (htf : ∀ g : G, g ≠ 1 → ¬ IsOfFinOrder g) (A : Subgroup G) [A.Normal]
    (hA : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a) [Group.IsNilpotent (G ⧸ A)] :
    {p : ℕ | p.Prime ∧ ¬ ∃ H : Subgroup G, H.FiniteIndex ∧ IsResiduallyFiniteP p H}.Finite := by
  classical
  have : IsMulTorsionFree G := .of_not_isOfFinOrder htf
  let instA : CommGroup A :=
    { (inferInstance : Group A) with mul_comm := fun a b ↦ Subtype.ext (hA a a.2 b b.2) }
  let s : G ⧸ A → G := Quotient.out
  have hs (x : G ⧸ A) : (s x : G ⧸ A) = x := QuotientGroup.out_eq' x
  -- The cocycle `δ` of the section `s`, with values in the functions from `G ⧸ A` to `A × ℤ`.
  let c (g : G) (x : G ⧸ A) : A := ⟨(s x)⁻¹ * g * s ((g : G ⧸ A)⁻¹ * x), by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
      QuotientGroup.mk_inv, hs, hs]
    group⟩
  let δ (g : G) : G ⧸ A → Additive A × ℤ := fun x ↦ (Additive.ofMul (c g x), 0)
  let ρ := translation (G ⧸ A) (Additive A × ℤ)
  have hδ (g h : G) : δ (g * h) = ρ (g : G ⧸ A) (δ h) + δ g := by
    funext x
    refine Prod.ext ?_ (add_zero 0).symm
    change Additive.ofMul (c (g * h) x) =
      Additive.ofMul (c h ((g : G ⧸ A)⁻¹ * x)) + Additive.ofMul (c g x)
    rw [add_comm, ← ofMul_mul]
    refine congrArg _ (Subtype.ext ?_)
    simp only [c, Subgroup.coe_mul, QuotientGroup.mk_mul, mul_inv_rev, mul_assoc]
    group
  -- A finitely generated subrepresentation containing the values of `δ` and an indicator function.
  let ε : G ⧸ A → Additive A × ℤ := fun x ↦ (0, if x = 1 then 1 else 0)
  obtain ⟨_, X, _, hX⟩ := Group.fg_iff'.mp (inferInstance : Group.FG G)
  obtain ⟨M, hM, S, hS, hgen⟩ := exists_subrepresentation_of_finite ρ
    ((X.finite_toSet.image δ).insert ε)
  have hεM : ε ∈ M.toSubmodule := hM (Set.mem_insert _ _)
  have hδM (g : G) : δ g ∈ M.toSubmodule := by
    have hg : g ∈ closure (X : Set G) := hX ▸ mem_top g
    have hδ₁ : δ 1 = 0 := by simpa using hδ 1 1
    induction hg using closure_induction with
    | mem g hg => exact hM (Set.mem_insert_of_mem _ (Set.mem_image_of_mem δ hg))
    | one => rw [hδ₁]; exact zero_mem _
    | mul g h _ _ ihg ihh => rw [hδ]; exact add_mem (M.apply_mem_toSubmodule _ ihh) ihg
    | inv g _ ih =>
      have h := hδ g⁻¹ g
      rw [inv_mul_cancel, hδ₁] at h
      rw [eq_neg_of_add_eq_zero_right h.symm]
      exact neg_mem (M.apply_mem_toSubmodule _ ih)
  have : IsAddTorsionFree M.toSubmodule :=
    inferInstanceAs (IsAddTorsionFree M.toSubmodule.toAddSubgroup)
  obtain ⟨n, hn⟩ := exists_centralChain_bot (G ⧸ A)
  refine (finite_setOf_not_exists_augmentationSeparated hn M.toRepresentation hS hgen).subset
    fun p ⟨hprime, hp⟩ ↦ ⟨hprime, fun ⟨R, hR, hsep⟩ ↦ hp ?_⟩
  -- The preimage of `R` in `G` acts on `M` by affine maps with translation part `δ`.
  refine ⟨R.comap (QuotientGroup.mk' A), inferInstance, isResiduallyFiniteP_of_affine
    (σ := M.toRepresentation.comp R.subtype) (π := (QuotientGroup.mk' A).subgroupComap R)
    (δ := fun h ↦ ⟨δ h, hδM h⟩) hprime (fun h h' ↦ Subtype.ext (hδ h h')) (fun h hh ↦ ?_) hsep
    fun k ↦ finite_quotient_augmentationFiltration hn
      (fun q hq ↦ by rw [mem_bot.mp hq, map_one]) hS hgen R hprime.ne_zero k⟩
  -- An element acting trivially lies in `A`, by its action on `ε`, and is then trivial.
  have h0 : δ h = 0 := by simpa using congrArg Subtype.val (hh 0)
  have hε : ρ ((h : G) : G ⧸ A) ε + δ h = ε := congrArg Subtype.val (hh ⟨ε, hεM⟩)
  have hh1 : ((h : G) : G ⧸ A) = 1 := by
    have h1 : (if ((h : G) : G ⧸ A)⁻¹ * ((h : G) : G ⧸ A) = 1 then (1 : ℤ) else 0) + 0 =
        if ((h : G) : G ⧸ A) = 1 then 1 else 0 :=
      congrArg Prod.snd (congrFun hε ((h : G) : G ⧸ A))
    by_contra hne
    simp [hne] at h1
  have h1 : (s 1)⁻¹ * (h : G) * s (((h : G) : G ⧸ A)⁻¹ * 1) = 1 :=
    congrArg (fun y : Additive A × ℤ ↦ (y.1.toMul : G)) (congrFun h0 1)
  rw [hh1, inv_one, one_mul] at h1
  refine Subtype.ext ?_
  simpa [mul_assoc] using congrArg (fun y ↦ s 1 * y * (s 1)⁻¹) h1

/-- **Finitely generated torsion-free abelian-by-nilpotent groups are virtually residually finite
$p$-groups for almost all primes $p$.** Let $G$ be a finitely generated group which has no
nontrivial elements of finite order, and let $A$ be an abelian normal subgroup of $G$ such that
$G/A$ is nilpotent. Then for all but finitely many primes $p$ there is a subgroup $H$ of finite
index in $G$, depending on $p$, that is residually a finite $p$-group: each element $h \ne 1$ of $H$
lies outside some normal subgroup of $H$ whose index is $p^k$ for some $k \ge 0$. This answers
Kourovka Problem 4.52 (V. N. Remeslennikov) positively; the result is due to G. A. Noskov and to
D. Segal.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026), Archive of Solved Problems, Problem 4.52 (V. N. Remeslennikov)
(not read; unverified); resolution: G. A. Noskov, Almost approximability of finitely generated
AB-groups without torsion with finite p-groups, Algebra and Logic 13 (1974), 388-393; D. Segal, A
residual property of finitely generated abelian-by-nilpotent groups, J. Algebra 32 (1974), 389-399,
https://doi.org/10.1007/BF01462950 (DOI of Segal: 10.1016/0021-8693(74)90147-1). -/
public theorem abelianByNilpotentVirtuallyResiduallyP_holds :
    abelianByNilpotentVirtuallyResiduallyP := by
  rintro G _ hfg htf ⟨A, _, hA, _⟩
  exact finite_setOf_not_exists_finiteIndex htf A hA

end MathlibExt.GroupTheory.AbelianByNilpotentResiduallyPKourovka4Problem52Wanted
