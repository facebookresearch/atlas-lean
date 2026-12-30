/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Abelianized extensions of minimal-plus-one presentations (Kourovka Notebook Problem 5.9)

Kourovka Notebook, Archive of Solved Problems, Problem 5.9 (K. W. Gruenberg): let 1 → Rᵢ → F → G →
1, i = 1, 2, be two exact sequences of groups with G finite and F free of finite rank d(F). If we
assume that d(F) = d(G) + 1 (where d(G) is the minimum number of generators of G), are the
corresponding abelianized extensions isomorphic?
-/

module

public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Rank
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Basic
import MathlibExt.GroupTheory.RelationCover.IntegralMoves
import MathlibExt.GroupTheory.RelationCover.Paths

namespace MathlibExt.GroupTheory.AbelianizedExtensionsIsomorphicKourovka5Problem9Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.9 (K. W.
Gruenberg). UnsolvedMath record UM-00700293 (`KOU-5.9`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`d(G)` is Mathlib's `Group.rank G`, so `F = FreeGroup (Fin (Group.rank G + 1))`, and `Rᵢ = ker πᵢ`
for the two surjections `πᵢ : F →* G`. The abelianized extension of `πᵢ` is `Rᵢ ⧸ [Rᵢ, Rᵢ] ↣ F ⧸
[Rᵢ, Rᵢ] ↠ G`. As usual for extensions of `G`, two extensions are isomorphic when an isomorphism
`θ : F ⧸ [R₁, R₁] ≃* F ⧸ [R₂, R₂]` commutes with the projections to `G`, that is, induces the
identity on `G` (it then maps `R₁ ⧸ [R₁, R₁]` onto `R₂ ⧸ [R₂, R₂]`); the compatibility is stated on
representatives.
-/

/-- Kourovka 5.9 (K. W. Gruenberg): let `G` be finite and `π₁, π₂ : F → G` surjections from a free
group of rank `d(G) + 1`, with kernels `R₁`, `R₂`. Then the abelianized extensions
`R_i ⧸ [R_i, R_i] ↣ F ⧸ [R_i, R_i] ↠ G` are isomorphic: some isomorphism
`θ : F ⧸ [R₁, R₁] ≃* F ⧸ [R₂, R₂]` induces the identity on `G`. -/
@[expose] public def abelianizedExtensionsIsomorphic : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (π₁ π₂ : FreeGroup (Fin (Group.rank G + 1)) →* G),
    Function.Surjective π₁ → Function.Surjective π₂ →
    ∃ θ : FreeGroup (Fin (Group.rank G + 1)) ⧸ ⁅π₁.ker, π₁.ker⁆ ≃*
        FreeGroup (Fin (Group.rank G + 1)) ⧸ ⁅π₂.ker, π₂.ker⁆,
      ∀ w₁ w₂ : FreeGroup (Fin (Group.rank G + 1)),
        θ (QuotientGroup.mk w₁) = QuotientGroup.mk w₂ → π₁ w₁ = π₂ w₂

noncomputable section

open Function Submodule MathlibExt.GroupTheory.RelationCover

variable {G : Type*} [Group G] {n : ℕ}

local notation "A" => MonoidAlgebra ℤ G
local notation "δ" => MonoidAlgebra.of ℤ G

private def augmentation (G : Type*) [Group G] :
    Submodule (MonoidAlgebra ℤ G) (MonoidAlgebra ℤ G) :=
  span _ (Set.range fun g : G => MonoidAlgebra.of ℤ G g - 1)

local notation "I" => augmentation G

private def diff (g : G) : I := ⟨δ g - 1, subset_span (Set.mem_range_self g)⟩

private lemma diff_mul (x y : G) : diff (x * y) = diff x + δ x • diff y := by
  apply Subtype.ext
  change δ (x * y) - 1 = δ x - 1 + δ x * (δ y - 1)
  rw [map_mul, mul_sub, mul_one]
  abel

private lemma diff_one : diff (1 : G) = 0 := by
  apply Subtype.ext
  change δ 1 - 1 = 0
  rw [map_one, sub_self]

private lemma diff_generate {ι : Type*} {s : ι → G} (h : Subgroup.closure (Set.range s) = ⊤)
    (S : Submodule A I) (hs : ∀ i, diff (s i) ∈ S) : S = ⊤ := by
  have hd (g : G) : diff g ∈ S := by
    have hg : g ∈ Subgroup.closure (Set.range s) := h ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem _ hx => obtain ⟨i, rfl⟩ := hx; exact hs i
    | one => rw [diff_one]; exact S.zero_mem
    | mul x y _ _ hx hy => rw [diff_mul]; exact S.add_mem hx (S.smul_mem _ hy)
    | inv x _ hx =>
      have he := diff_mul x⁻¹ x
      rw [inv_mul_cancel, diff_one] at he
      rw [eq_neg_of_add_eq_zero_left he.symm]
      exact S.neg_mem (S.smul_mem _ hx)
  have hle : augmentation G ≤ S.map (augmentation G).subtype := by
    apply span_le.mpr
    rintro _ ⟨g, rfl⟩
    exact ⟨diff g, hd g, rfl⟩
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨y, hy, he⟩ := hle x.property
  exact (show y = x from Subtype.ext he) ▸ hy

private def boundary (s : Fin n → G) : (Fin n → A) →ₗ[A] I :=
  (Pi.basisFun A (Fin n)).constr ℤ fun i => diff (s i)

private lemma boundary_basis (s : Fin n → G) (i : Fin n) :
    boundary s (Pi.basisFun A (Fin n) i) = diff (s i) :=
  Module.Basis.constr_basis ..

private lemma boundary_surjective {s : Fin n → G} (h : Subgroup.closure (Set.range s) = ⊤) :
    Surjective (boundary s) := by
  apply LinearMap.range_eq_top.mp
  exact diff_generate h _ fun i => ⟨_, boundary_basis s i⟩

variable [Finite G]

private lemma minimal_tuple (h : Group.rank G = n) :
    ∃ s : Fin n → G, Subgroup.closure (Set.range s) = ⊤ := by
  obtain ⟨S, hS, htop⟩ := Group.rank_spec G
  let e := Finset.equivFinOfCardEq (hS.trans h)
  refine ⟨fun i => (e.symm i).val, ?_⟩
  have heq : Set.range (fun i => (e.symm i).val) = (S : Set G) := by
    ext g
    exact ⟨by rintro ⟨i, rfl⟩; exact (e.symm i).property,
      fun hg => ⟨e ⟨g, hg⟩, by simp⟩⟩
  rw [heq, htop]

-- Left translation fixes the norm element. The cyclic generator is on the right: the
-- left ideal generated by γ contains the group order times the augmentation ideal.
private lemma cyclic_multiple : ∃ m : ℕ, 0 < m ∧ ∃ γ : I, ∀ x : I, ∃ r : A, m • x = r • γ := by
  let := Fintype.ofFinite G
  let N := ∑ g : G, δ g
  have hN (g : G) : δ g * N = N := by
    unfold N
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun x => (map_mul δ g x).symm
  let m := Fintype.card G
  let γ : I := -∑ g : G, diff g
  have hγ : γ.val = m • (1 : A) - N := by
    change (augmentation G).subtype γ = _
    rw [show γ = -∑ g : G, diff g from rfl, map_neg, map_sum]
    change -(∑ g : G, (δ g - 1)) = _
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, neg_sub]
  refine ⟨m, Fintype.card_pos, γ, ?_⟩
  rintro ⟨x, hx⟩
  have hz : x * N = 0 := by
    induction hx using Submodule.span_induction with
    | mem _ hg => obtain ⟨g, rfl⟩ := hg; rw [sub_mul, hN, one_mul, sub_self]
    | zero => rw [zero_mul]
    | add _ _ _ _ hu hv => rw [add_mul, hu, hv, add_zero]
    | smul _ _ _ hu => rw [smul_eq_mul, mul_assoc, hu, mul_zero]
  refine ⟨x, Subtype.ext ?_⟩
  change m • x = x * γ.val
  rw [hγ, mul_sub, hz, sub_zero, mul_smul_comm, mul_one]

private lemma high_rank {d : ℕ} (hr : Group.rank G = d + 2)
    (s t : Fin (d + 2 + 1) → G) (hs : Surjective (boundary s)) (ht : Surjective (boundary t)) :
    ∃ e : (Fin (d + 2 + 1) → A) ≃ₗ[A] (Fin (d + 2 + 1) → A),
      ∀ z, boundary s (e z) = boundary t z := by
  have : Module.Finite ℤ A := Module.Finite.of_basis (MonoidAlgebra.basis G ℤ)
  obtain ⟨u, hu⟩ := minimal_tuple hr
  have : Module.Finite ℤ I := Module.Finite.of_surjective ((boundary u).restrictScalars ℤ)
    (boundary_surjective hu)
  obtain ⟨m, hm, γ, hγ⟩ := cyclic_multiple (G := G)
  let a := Fin.consLinearEquiv A (fun _ : Fin (d + 2) => A)
  let b := ((LinearEquiv.refl A A).prodCongr a).trans
    (Fin.consLinearEquiv A (fun _ : Fin (d + 2 + 1) => A))
  obtain ⟨e, he⟩ := exists_equiv_of_cyclic_multiple m γ hm hγ
    ((boundary u).comp a.toLinearMap) ((boundary_surjective hu).comp a.surjective)
    (LinearMap.proj 0) (fun _ => 1) rfl ((boundary s).comp b.toLinearMap)
    ((boundary t).comp b.toLinearMap) (hs.comp b.surjective) (ht.comp b.surjective)
  refine ⟨(b.symm.trans e).trans b, fun z => ?_⟩
  change boundary s (b (e (b.symm z))) = _
  exact (he (b.symm z)).trans (congrArg (boundary t) (b.apply_symm_apply z))

-- A pair in a cyclic group can be shortened by subtracting exponents. On the differences
-- this is a shear, since [xy] - 1 = ([x] - 1) + [x]([y] - 1).
omit [Finite G] in
private lemma zero_slot (g : G) (u v : ℕ) (f : A × A →ₗ[A] I)
    (hu : f (1, 0) = diff (g ^ u)) (hv : f (0, 1) = diff (g ^ v)) :
    ∃ e : (A × A) ≃ₗ[A] A × A, f (e (1, 0)) = 0 := by
  induction hn : u + v using Nat.strong_induction_on generalizing u v f with
  | ind n ih =>
    wlog h : v ≤ u generalizing u v f
    · let s := LinearEquiv.prodComm A A A
      obtain ⟨d, hd⟩ := this v u (f.comp s.toLinearMap) hv hu (by omega) (by omega)
      exact ⟨d.trans s, hd⟩
    by_cases hz : v = 0
    · exact ⟨LinearEquiv.prodComm A A A, hv.trans (by rw [hz, pow_zero, diff_one])⟩
    let r := δ (g ^ (u - v))
    let e := (LinearEquiv.refl A A).skewProd (.refl A A) (LinearMap.id.smulRight (-r))
    have he : e (1, 0) = (1, 0) - r • ((0, 1) : A × A) := by
      simp [e, Prod.smul_mk, Prod.mk_sub_mk]
    have he' : e (0, 1) = (0, 1) := by simp [e]
    have hu' : f (e (1, 0)) = diff (g ^ (u - v)) := by
      have hpow : g ^ u = g ^ (u - v) * g ^ v := by rw [← pow_add, Nat.sub_add_cancel h]
      rw [he, map_sub, map_smul, hu, hv, hpow, diff_mul, add_sub_cancel_right]
    obtain ⟨d, hd⟩ := ih (u - v + v) (by omega) (u - v) v (f.comp e.toLinearMap)
      hu' (by change f (e (0, 1)) = _; rw [he', hv]) rfl
    exact ⟨d.trans e, hd⟩

omit [Finite G] in
private lemma pair_eval (f : A × A →ₗ[A] I) (r s : A) :
    f (r, s) = r • f (1, 0) + s • f (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  simp

private lemma cyclic_normal (g : G) (hg : Subgroup.zpowers g = ⊤)
    (s : Fin 2 → G) (hs : Surjective (boundary s)) :
    ∃ e : (A × A) ≃ₗ[A] (Fin 2 → A), ∀ z, boundary s (e z) = z.1 • diff g := by
  have gen (x : G) : ∃ n : ℕ, g ^ n = x := by
    apply (Submonoid.mem_powers_iff x g).mp
    rw [(isOfFinOrder_of_finite g).mem_powers_iff_mem_zpowers, hg]
    trivial
  let a := LinearEquiv.finTwoArrow A A
  let f := (boundary s).comp a.symm.toLinearMap
  obtain ⟨u, hu⟩ := gen (s 0)
  obtain ⟨v, hv⟩ := gen (s 1)
  have h₀ : a.symm (1, 0) = Pi.basisFun A (Fin 2) 0 := by
    apply a.injective
    rw [a.apply_symm_apply]
    simp [a, Pi.basisFun_apply]
  have h₁ : a.symm (0, 1) = Pi.basisFun A (Fin 2) 1 := by
    apply a.injective
    rw [a.apply_symm_apply]
    simp [a, Pi.basisFun_apply]
  obtain ⟨e, he⟩ := zero_slot g u v f
    (by change boundary s (a.symm _) = _; rw [h₀, boundary_basis, hu])
    (by change boundary s (a.symm _) = _; rw [h₁, boundary_basis, hv])
  let p := f.comp e.toLinearMap
  have hp : p (1, 0) = 0 := he
  have hsurj : Surjective p := (hs.comp a.symm.surjective).comp e.surjective
  obtain ⟨⟨r, b⟩, hb⟩ := hsurj (diff g)
  have hbg : b • p (0, 1) = diff g := by
    simpa only [pair_eval p r b, hp, smul_zero, zero_add] using hb
  have htop : A ∙ diff g = ⊤ := by
    refine diff_generate (s := fun _ : Unit => g) ?_ _ (fun _ => mem_span_singleton_self _)
    rw [Set.range_const, ← Subgroup.zpowers_eq_closure, hg]
  obtain ⟨c, hc⟩ := (span_singleton_eq_top_iff A (diff g)).mp htop (p (0, 1))
  let d := (LinearEquiv.refl A A).skewProd (.refl A A) (LinearMap.id.smulRight b)
  let l := LinearEquiv.prodComm A A A
  let k := l.trans (((LinearEquiv.refl A A).skewProd (.refl A A)
    (LinearMap.id.smulRight (-c))).trans l)
  refine ⟨((k.trans d).trans e).trans a.symm, ?_⟩
  rintro ⟨x, y⟩
  change p (x + y * -c, y + (x + y * -c) * b) = x • diff g
  rw [pair_eval, hp, smul_zero, zero_add, add_smul, mul_smul, hbg, add_smul,
    mul_neg, neg_smul, mul_smul, hc]
  abel

private lemma boundary_equiv (hr : Group.rank G = n) (s t : Fin (n + 1) → G)
    (hs : Surjective (boundary s)) (ht : Surjective (boundary t)) :
    ∃ e : (Fin (n + 1) → A) ≃ₗ[A] (Fin (n + 1) → A), ∀ z, boundary s (e z) = boundary t z := by
  match n with
  | 0 =>
    have := Group.rank_eq_zero_iff.mp hr
    have heq : s = t := Subsingleton.elim ..
    subst t
    exact ⟨.refl _ _, fun _ => rfl⟩
  | 1 =>
    obtain ⟨v, hv⟩ := minimal_tuple hr
    have hg : Subgroup.zpowers (v 0) = ⊤ := by
      have heq : v = fun _ => v 0 := funext fun i => congrArg v (Subsingleton.elim i 0)
      rw [heq, Set.range_const, ← Subgroup.zpowers_eq_closure] at hv
      exact hv
    obtain ⟨e, he⟩ := cyclic_normal (v 0) hg s hs
    obtain ⟨d, hd⟩ := cyclic_normal (v 0) hg t ht
    exact ⟨d.symm.trans e, fun z => by rw [LinearEquiv.trans_apply, he, ← hd, d.apply_symm_apply]⟩
  | d + 2 => exact high_rank hr s t hs ht

omit [Finite G] in
private lemma generates (π : FreeGroup (Fin n) →* G) (h : Surjective π) :
    Surjective (boundary (fun i => π (FreeGroup.of i))) := by
  apply boundary_surjective
  rw [← FreeGroup.lift_surjective_iff_closure_range_eq_top]
  have he : FreeGroup.lift (fun i => π (FreeGroup.of i)) = π := by
    apply FreeGroup.ext_hom
    intro i
    rw [FreeGroup.lift_apply_of]
  rwa [he]

end

/--
Resolved true: Kourovka Archive, Problem 5.9, citing Linnell (1981): for a finite
group `G` and two surjections from a free group of rank `d(G) + 1`, the abelianized extensions are
isomorphic. Stated for isomorphism of extensions of `G`: the isomorphism
`F ⧸ [R₁, R₁] ≃* F ⧸ [R₂, R₂]` induces the identity on `G`. Source:
E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook,
21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 5.9 (K. W. Gruenberg);
resolution: P. A. Linnell, Relation modules and augmentation ideals of finite groups, J. Pure Appl.
Algebra 22 (1981), 143-164 (the Archive prints 143-166), Kourovka Archive, Problem 5.9
(Linnell), https://doi.org/10.1016/0022-4049(81)90056-6.
-/
public theorem abelianizedExtensionsIsomorphic_holds : abelianizedExtensionsIsomorphic := by
  intro G _ _ π₁ π₂ h₁ h₂
  let s := fun i => π₁ (FreeGroup.of i)
  let t := fun i => π₂ (FreeGroup.of i)
  obtain ⟨e, he⟩ := boundary_equiv rfl s t (generates π₁ h₁) (generates π₂ h₂)
  let B := Pi.basisFun (MonoidAlgebra ℤ G) (Fin (Group.rank G + 1))
  refine RelationCover.equiv_of_common_boundary π₁ B π₂ (B.map e) h₁ h₂
    ((augmentation G).subtype.comp (boundary s)) ?_ ?_
  · intro i
    rw [LinearMap.comp_apply, boundary_basis]
    rfl
  · intro i
    rw [LinearMap.comp_apply, Module.Basis.map_apply, he, boundary_basis]
    rfl

end MathlibExt.GroupTheory.AbelianizedExtensionsIsomorphicKourovka5Problem9Wanted
