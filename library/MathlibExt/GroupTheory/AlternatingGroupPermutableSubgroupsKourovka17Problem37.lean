/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.GroupTheory.GroupAction.Jordan
import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.GroupTheory.SpecificGroups.Alternating.MaximalSubgroups
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Permutable subgroups of large alternating groups (Kourovka Notebook Problem 17.37)

A subgroup of a group `G` is `G`-permutable if, as a set, it commutes with at least one conjugate of
each subgroup of `G`. Every group is a `G`-permutable subgroup of itself, and so is its trivial
subgroup. We prove that the alternating group on `m` points has no other such subgroup once `m` is
large enough.

## References

* E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook,
  21st issue, arXiv:1401.0300v49 (2026), Problem 17.37 (A. F. Vasil'ev, A. N. Skiba)
  (not read; unverified). UnsolvedMath record UM-00701339 (`KOU-17.37`), dataset
  ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
* N. Yang and A. Galt, Bull. Malays. Math. Sci. Soc. (2) 46 (2023), no. 5, Paper no. 177, as stated
  in S. Zhang, Ordinary G-permutable subgroups of finite simple groups, preprint, arXiv:2610.12329
  (2026), Introduction (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AlternatingGroupPermutableSubgroupsKourovka17Problem37Wanted

open scoped Pointwise

/-- **$G$-permutable subgroups.** A subgroup $A$ of a group $G$ is $G$-permutable if each subgroup
$B$ of $G$ has a conjugate $C = xBx^{-1}$, with $x \in G$, that commutes with $A$ as a set: the
sets of products $AC$ and $CA$ are equal. -/
def IsGPermutable {G : Type*} [Group G] (A : Subgroup G) : Prop :=
  ∀ B : Subgroup G, ∃ x : G,
    (A : Set G) * (B.map (MulAut.conj x).toMonoidHom : Set G) =
      (B.map (MulAut.conj x).toMonoidHom : Set G) * (A : Set G)

/-- **Kourovka Problem 17.37 on permutable subgroups of alternating groups.** The proposition that,
for all $m$ beyond some bound $n$, the alternating group $A_m$ has only the two obvious
$A_m$-permutable subgroups: the trivial one and $A_m$. A subgroup $A$ of a group $G$ is
$G$-permutable if each subgroup $B$ of $G$ has a conjugate $C = xBx^{-1}$, with $x \in G$, for which
the sets of products $AC$ and $CA$ are equal. -/
def alternatingGroupNoProperPermutableSubgroups : Prop :=
  ∃ n : ℕ, ∀ m : ℕ, n < m → ∀ A : Subgroup (alternatingGroup (Fin m)),
    IsGPermutable A → A = ⊥ ∨ A = ⊤

/-! ### Cycles of prime length in primitive groups -/

section PrimeCycle

open Equiv Equiv.Perm MulAction

/-- Elements of order `p` in a finite group whose order is not divisible by `p ^ 2` generate
conjugate subgroups. -/
private theorem exists_conj_mem_zpowers {K : Type*} [Group K] [Finite K] {p : ℕ} (hp : p.Prime)
    (hK : ¬ p ^ 2 ∣ Nat.card K) {x y : K} (hx : orderOf x = p) (hy : orderOf y = p) :
    ∃ k : K, k * y * k⁻¹ ∈ Subgroup.zpowers x := by
  have : Fact p.Prime := ⟨hp⟩
  have hpg : ∀ z : K, orderOf z = p → IsPGroup p (Subgroup.zpowers z) := fun z hz =>
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hz, pow_one])
  obtain ⟨P, hP⟩ := (hpg x hx).exists_le_sylow
  obtain ⟨Q, hQ⟩ := (hpg y hy).exists_le_sylow
  have hPx : (P : Subgroup K) = Subgroup.zpowers x := by
    obtain ⟨n, hn⟩ := (IsPGroup.iff_card).1 P.isPGroup
    have hn1 : n ≤ 1 := by
      by_contra h
      exact hK ((pow_dvd_pow p (by omega : 2 ≤ n)).trans (hn ▸ Subgroup.card_subgroup_dvd_card _))
    refine (Subgroup.eq_of_le_of_card_ge hP ?_).symm
    rw [hn, Nat.card_zpowers, hx]
    calc p ^ n ≤ p ^ 1 := Nat.pow_le_pow_right hp.pos hn1
      _ = p := pow_one p
  obtain ⟨k, hk⟩ := MulAction.exists_smul_eq K Q P
  refine ⟨k, ?_⟩
  rw [← hPx, ← hk]
  have : y ∈ (Q : Subgroup K) := hQ (Subgroup.mem_zpowers y)
  rw [Sylow.coe_subgroup_smul]
  simpa [MulAut.smul_def] using Subgroup.smul_mem_pointwise_smul y (MulAut.conj k) _ this

private theorem apply_mem_iff {α : Type*} [Finite α] (g : Perm α) {s : Set α} (h : ∀ x ∈ s, g x ∈ s)
    (x : α) : g x ∈ s ↔ x ∈ s := by
  refine ⟨fun hx => ?_, h x⟩
  have h1 : g '' s = s := Set.eq_of_subset_of_ncard_le (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)
    (by rw [Set.ncard_image_of_injective _ g.injective]) (Set.toFinite s)
  rw [← h1] at hx
  obtain ⟨y, hy, hyx⟩ := hx
  rwa [← g.injective hyx]

/-- **Jordan's theorem on prime cycles.** A primitive permutation group containing a cycle of prime
length that fixes at least three points contains the alternating group. -/
private theorem alternatingGroup_le_of_isCycle_mem {α : Type*} [Fintype α] [DecidableEq α]
    {G : Subgroup (Perm α)} (hG : IsPreprimitive G α) {p : ℕ} (hp : p.Prime) {c : Perm α}
    (hc : c.IsCycle) (hcp : c.support.card = p) (hcG : c ∈ G)
    (hcard : p + 3 ≤ Fintype.card α) : alternatingGroup α ≤ G := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card α = p + n + 3 := ⟨Fintype.card α - p - 3, by omega⟩
  set Δ : Set α := ((c.support : Set α))ᶜ with hΔ
  have hmemΔ : ∀ x, x ∈ Δ ↔ c x = x := fun x => by simp [hΔ]
  have hs : Δ.ncard = (n + 2) + 1 := by
    have := Set.ncard_add_ncard_compl (c.support : Set α)
    rw [Set.ncard_coe_finset, hcp, Nat.card_eq_fintype_card, hn, ← hΔ] at this
    omega
  have hprim : IsPreprimitive (fixingSubgroup G Δ) (SubMulAction.ofFixingSubgroup G Δ) := by
    have := isPretransitive_of_isCycle_mem hc hcG
    apply IsPreprimitive.of_prime_card
    convert hp
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hcp]
    congr 1
    ext x
    simp [SubMulAction.mem_ofFixingSubgroup_iff, hΔ]
  have hmult : IsMultiplyPreprimitive G α (n + 2 + 2) :=
    hG.isMultiplyPreprimitive hs (by rw [Nat.card_eq_fintype_card, hn]; have := hp.two_le; omega)
      hprim
  have hmt : IsMultiplyPretransitive G α (n + 3) := by
    have := hmult.isMultiplyPretransitive
    exact isMultiplyPretransitive_of_le (n := n + 2 + 2) (by omega)
      (by rw [Nat.card_eq_fintype_card, hn]; have := hp.two_le; omega)
  -- every permutation of the fixed points of `c` is induced by an element of `G`
  have hext : ∀ σ : Perm α, ∃ g ∈ G, ∀ x ∈ Δ, g x = σ x := by
    intro σ
    have hcardΔ : Nat.card Δ = n + 3 := by rw [Nat.card_coe_set_eq, hs]
    let e : Fin (n + 3) ≃ Δ := (Finite.equivFinOfCardEq hcardΔ).symm
    let x : Fin (n + 3) ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
    obtain ⟨g, hg⟩ := hmt.exists_smul_eq x (x.trans σ.toEmbedding)
    refine ⟨g, g.2, fun z hz => ?_⟩
    have h1 := DFunLike.congr_fun hg (e.symm ⟨z, hz⟩)
    simpa [x, Subgroup.smul_def] using h1
  -- the subgroup of `G` fixing every point of `Δ`
  let K : Subgroup (Perm α) := G ⊓ fixingSubgroup (Perm α) Δ
  have hmemK : ∀ k : Perm α, k ∈ K ↔ k ∈ G ∧ ∀ x ∈ Δ, k x = x := fun k => by
    simp [K, Subgroup.mem_inf, mem_fixingSubgroup_iff]
  have hKC : ∀ k ∈ K, ∀ x, k x ∈ c.support ↔ x ∈ c.support := by
    intro k hk x
    have h := apply_mem_iff k (s := Δ) (fun x hx => by rwa [((hmemK k).1 hk).2 x hx]) x
    simpa [hΔ] using not_congr h
  have hKcard : ¬ p ^ 2 ∣ Nat.card K := by
    let f : K →* Perm c.support :=
      { toFun := fun k => (k : Perm α).subtypePerm (fun x => hKC k k.2 x)
        map_one' := by ext; simp
        map_mul' := fun a b => by ext; rfl }
    have hf : Function.Injective f := by
      intro a b hab
      ext x
      by_cases hx : x ∈ c.support
      · simpa [f] using congrArg Subtype.val (Equiv.congr_fun hab ⟨x, hx⟩)
      · have hxΔ : x ∈ Δ := by simpa [hΔ] using hx
        rw [((hmemK a).1 a.2).2 x hxΔ, ((hmemK b).1 b.2).2 x hxΔ]
    intro h
    have h1 := h.trans (Subgroup.card_dvd_of_injective f hf)
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe, hcp,
      ← Nat.mul_factorial_pred hp.ne_zero, pow_two] at h1
    have h2 := (hp.dvd_factorial).1 (Nat.dvd_of_mul_dvd_mul_left hp.pos h1)
    have := hp.pos
    omega
  have hcK : c ∈ K := (hmemK c).2 ⟨hcG, fun x hx => (hmemΔ x).1 hx⟩
  have hordc : orderOf c = p := by rw [hc.orderOf, hcp]
  have hnorm : ∀ σ : Perm α, (∀ x ∈ Δ, σ x ∈ Δ) →
      ∃ g ∈ G, (∀ x ∈ Δ, g x = σ x) ∧ ∃ e : ℤ, g * c * g⁻¹ = c ^ e := by
    intro σ hσ
    obtain ⟨g, hgG, hg⟩ := hext σ
    have hgΔ : ∀ x, g x ∈ Δ ↔ x ∈ Δ := apply_mem_iff g (fun x hx => by rw [hg x hx]; exact hσ x hx)
    have hc'K : g * c * g⁻¹ ∈ K := by
      refine (hmemK _).2 ⟨G.mul_mem (G.mul_mem hgG hcG) (G.inv_mem hgG), fun x hx => ?_⟩
      have h1 : g⁻¹ x ∈ Δ := (hgΔ _).1 (by simpa using hx)
      rw [Perm.mul_apply, Perm.mul_apply, (hmemΔ _).1 h1]
      exact g.apply_symm_apply x
    have hordc' : orderOf (g * c * g⁻¹) = p := by
      rw [← hordc]
      exact (orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective c)
    obtain ⟨k, hk⟩ := exists_conj_mem_zpowers hp hKcard (x := (⟨c, hcK⟩ : K))
      (y := (⟨g * c * g⁻¹, hc'K⟩ : K)) (by rw [Subgroup.orderOf_mk, hordc])
      (by rw [Subgroup.orderOf_mk, hordc'])
    obtain ⟨e, he⟩ := Subgroup.mem_zpowers_iff.1 hk
    refine ⟨k * g, G.mul_mem ((hmemK k).1 k.2).1 hgG, fun x hx => ?_, e, ?_⟩
    · rw [Perm.mul_apply, hg x hx, ((hmemK k).1 k.2).2 _ (hσ x hx)]
    · have := congrArg Subtype.val he
      simp only [Subgroup.coe_zpow, Subgroup.coe_mul, Subgroup.coe_inv] at this
      rw [this]
      group
  -- three fixed points
  obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ :=
    (Set.two_lt_ncard_iff (Set.toFinite Δ)).1 (by rw [hs]; omega)
  have hswap : ∀ u v : α, u ∈ Δ → v ∈ Δ → ∀ x ∈ Δ, swap u v x ∈ Δ := by
    intro u v hu hv x hx
    by_cases h1 : x = u
    · rw [h1, swap_apply_left]; exact hv
    by_cases h2 : x = v
    · rw [h2, swap_apply_right]; exact hu
    rwa [swap_apply_of_ne_of_ne h1 h2]
  obtain ⟨g₁, hg₁G, hg₁, e₁, he₁⟩ := hnorm (swap a b) (hswap a b ha hb)
  obtain ⟨g₂, hg₂G, hg₂, e₂, he₂⟩ := hnorm (swap a d) (hswap a d ha hd)
  set w : Perm α := (g₂ * g₁)⁻¹ * (g₁ * g₂) with hw
  set τ : Perm α := swap a b * swap a d with hτ
  have hwc : Commute w c := by
    have h12 : g₁ * g₂ * c = c ^ (e₁ * e₂) * (g₁ * g₂) := by
      have : g₁ * c ^ e₂ * g₁⁻¹ = c ^ (e₁ * e₂) := by rw [← conj_zpow, he₁, zpow_mul]
      rw [← this, ← he₂]; group
    have h21 : g₂ * g₁ * c = c ^ (e₁ * e₂) * (g₂ * g₁) := by
      have : g₂ * c ^ e₁ * g₂⁻¹ = c ^ (e₁ * e₂) := by
        rw [← conj_zpow, he₂, mul_comm e₁ e₂, zpow_mul]
      rw [← this, ← he₁]; group
    change w * c = c * w
    calc w * c = (g₂ * g₁)⁻¹ * (g₁ * g₂ * c) := by rw [hw]; group
      _ = (g₂ * g₁)⁻¹ * (g₂ * g₁ * c) * (g₂ * g₁)⁻¹ * (g₁ * g₂) := by rw [h12, h21]; group
      _ = c * w := by rw [hw]; group
  have hwΔ : ∀ x ∈ Δ, w x = (τ * τ) x := by
    intro x hx
    have h1 := hswap a d ha hd x hx
    have h2 := hswap a b ha hb _ h1
    have h3 := hswap a d ha hd _ h2
    have h4 := hswap a b ha hb _ h3
    rw [hw, Perm.mul_apply, Perm.inv_eq_iff_eq]
    simp only [hτ, Perm.mul_apply]
    rw [hg₁ _ h4, swap_apply_self, hg₂ _ h3, swap_apply_self, hg₂ x hx, hg₁ _ h1]
  have hwG : w ∈ G := G.mul_mem (G.inv_mem (G.mul_mem hg₂G hg₁G)) (G.mul_mem hg₁G hg₂G)
  obtain ⟨hw', j, hj⟩ := (hc.commute_iff).1 hwc
  change c ^ j = _ at hj
  have hτ3 : (τ * τ).IsThreeCycle := (isThreeCycle_swap_mul_swap_same hab had hbd).isThreeCycle_sq
  have hτG : τ * τ = c ^ (-j) * w := by
    ext x
    rw [Perm.mul_apply (c ^ (-j)) w x]
    by_cases hx : x ∈ Δ
    · rw [hwΔ x hx]
      have h4 : (τ * τ) x ∈ Δ := by
        simp only [hτ, Perm.mul_apply]
        exact hswap a b ha hb _ (hswap a d ha hd _ (hswap a b ha hb _ (hswap a d ha hd x hx)))
      exact (zpow_apply_eq_self_of_apply_eq_self ((hmemΔ _).1 h4) (-j)).symm
    · have hxC : x ∈ c.support := by simpa [hΔ] using hx
      have h1 : w x = (c ^ j) x := by
        rw [hj, ofSubtype_apply_of_mem _ hxC]
        rfl
      have h2 : ∀ u ∈ Δ, x ≠ u := fun u hu h => hx (h ▸ hu)
      rw [h1, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Perm.one_apply]
      simp only [hτ, Perm.mul_apply]
      rw [swap_apply_of_ne_of_ne (h2 a ha) (h2 d hd), swap_apply_of_ne_of_ne (h2 a ha) (h2 b hb),
        swap_apply_of_ne_of_ne (h2 a ha) (h2 d hd), swap_apply_of_ne_of_ne (h2 a ha) (h2 b hb)]
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hG hτ3
    (hτG ▸ G.mul_mem (G.zpow_mem hcG _) hwG)

end PrimeCycle

/-! ### Sets on which a group acts primitively -/

section Primitive

open Equiv Equiv.Perm MulAction

variable {α : Type*}

/-- The elements of `H` that fix every point outside `X` act primitively on `X`: transitively, and
with no block of size at least two other than `X`. -/
private structure PrimOn (H : Subgroup (Perm α)) (X : Set α) : Prop where
  trans : ∀ x ∈ X, ∀ y ∈ X, ∃ g ∈ H, (∀ z ∉ X, g z = z) ∧ g x = y
  block : ∀ D ⊆ X, D.Nontrivial →
    (∀ g ∈ H, (∀ z ∉ X, g z = z) → g '' D = D ∨ Disjoint (g '' D) D) → D = X

private theorem apply_mem_iff_of_fix {X : Set α} {g : Perm α} (hg : ∀ z ∉ X, g z = z) (x : α) :
    g x ∈ X ↔ x ∈ X := by
  constructor
  · intro hx
    by_contra h
    exact h (hg x h ▸ hx)
  · intro hx
    by_contra h
    exact h ((g.injective (hg _ h)).symm ▸ hx)

private theorem image_eq_of_fix {X : Set α} {g : Perm α} (hg : ∀ z ∉ X, g z = z) : g '' X = X := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (apply_mem_iff_of_fix hg x).2 hx
  · intro hy
    exact ⟨g.symm y, (apply_mem_iff_of_fix hg _).1 (by simpa using hy), by simp⟩

private theorem PrimOn.translate {H : Subgroup (Perm α)} {X : Set α} (hX : PrimOn H X) {h : Perm α}
    (hh : h ∈ H) : PrimOn H (h '' X) := by
  have key : ∀ g : Perm α, (∀ z ∉ X, g z = z) → ∀ z ∉ h '' X, (h * g * h⁻¹) z = z := by
    intro g hg z hz
    have : h⁻¹ z ∉ X := fun hz' => hz ⟨h⁻¹ z, hz', by simp⟩
    simp only [Perm.mul_apply]
    rw [hg _ this]; simp
  constructor
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨g, hgH, hg, hgx⟩ := hX.trans x hx y hy
    exact ⟨h * g * h⁻¹, H.mul_mem (H.mul_mem hh hgH) (H.inv_mem hh), key g hg, by simp [hgx]⟩
  · intro D hD hDn hDb
    have h1 : h.symm '' D = X := by
      apply hX.block
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨x, hx, hxy⟩ := hD hy
        rw [← hxy]; simpa using hx
      · exact hDn.image h.symm.injective
      · intro g hgH hg
        have h2 := hDb _ (H.mul_mem (H.mul_mem hh hgH) (H.inv_mem hh)) (key g hg)
        have h3 : (h * g * h⁻¹) '' D = h '' (g '' (h.symm '' D)) := by
          simp only [Set.image_image]; rfl
        rw [h3] at h2
        rcases h2 with h2 | h2
        · left
          apply h.injective.image_injective
          rw [h2, Set.image_image]; simp
        · right
          rw [← Set.disjoint_image_iff h.injective]
          convert h2 using 1
          rw [Set.image_image]; simp
    rw [← h1, Set.image_image]; simp

private theorem PrimOn.union {H : Subgroup (Perm α)} {X Y : Set α} (hX : PrimOn H X)
    (hY : PrimOn H Y) (hXY : (X ∩ Y).Nonempty) : PrimOn H (X ∪ Y) := by
  -- a block meeting one of the two sets in at least two points is everything
  have key : ∀ X Y : Set α, PrimOn H X → PrimOn H Y → (X ∩ Y).Nonempty → ∀ D ⊆ X ∪ Y,
      (∀ g ∈ H, (∀ z ∉ X ∪ Y, g z = z) → g '' D = D ∨ Disjoint (g '' D) D) →
      (D ∩ X).Nontrivial → D = X ∪ Y := by
    intro X Y hX hY hXY D hD hDb hDX
    have hsub : ∀ Z : Set α, Z ⊆ X ∪ Y → PrimOn H Z → (D ∩ Z).Nontrivial → Z ⊆ D := by
      intro Z hZ hZp hDZ
      have : D ∩ Z = Z := by
        apply hZp.block _ Set.inter_subset_right hDZ
        intro g hgH hg
        have h1 := hDb g hgH (fun z hz => hg z (fun h => hz (hZ h)))
        rw [Set.image_inter g.injective, image_eq_of_fix hg]
        rcases h1 with h1 | h1
        · left; rw [h1]
        · right; exact h1.mono Set.inter_subset_left Set.inter_subset_left
      exact this ▸ Set.inter_subset_left
    have hXD : X ⊆ D := hsub X Set.subset_union_left hX hDX
    refine Set.Subset.antisymm hD (Set.union_subset hXD ?_)
    by_cases hDY : (D ∩ Y).Nontrivial
    · exact hsub Y Set.subset_union_right hY hDY
    rw [Set.not_nontrivial_iff] at hDY
    intro y hy
    by_contra hyD
    obtain ⟨z, hzX, hzY⟩ := hXY
    obtain ⟨g, hgH, hg, hgz⟩ := hY.trans z hzY y hy
    obtain ⟨x, hx, hxz⟩ := hDX.exists_ne z
    have hxY : x ∉ Y := fun h => hxz (hDY ⟨hx.1, h⟩ ⟨hXD hzX, hzY⟩)
    rcases hDb g hgH (fun w hw => hg w (fun h => hw (Or.inr h))) with h1 | h1
    · exact hyD (h1 ▸ ⟨z, hXD hzX, hgz⟩)
    · exact Set.disjoint_left.1 h1 ⟨x, hx.1, hg x hxY⟩ hx.1
  constructor
  · intro x hx y hy
    obtain ⟨z, hzX, hzY⟩ := hXY
    have h1 : ∀ u ∈ X ∪ Y, ∃ g ∈ H, (∀ w ∉ X ∪ Y, g w = w) ∧ g u = z := by
      rintro u (hu | hu)
      · obtain ⟨g, hgH, hg, hgu⟩ := hX.trans u hu z hzX
        exact ⟨g, hgH, fun w hw => hg w (fun h => hw (Or.inl h)), hgu⟩
      · obtain ⟨g, hgH, hg, hgu⟩ := hY.trans u hu z hzY
        exact ⟨g, hgH, fun w hw => hg w (fun h => hw (Or.inr h)), hgu⟩
    obtain ⟨g, hgH, hg, hgx⟩ := h1 x hx
    obtain ⟨k, hkH, hk, hky⟩ := h1 y hy
    refine ⟨k⁻¹ * g, H.mul_mem (H.inv_mem hkH) hgH, fun w hw => ?_, ?_⟩
    · rw [Perm.mul_apply, hg w hw, Perm.inv_eq_iff_eq, hk w hw]
    · rw [Perm.mul_apply, hgx, Perm.inv_eq_iff_eq, hky]
  · intro D hD hDn hDb
    obtain ⟨x, hx, y, hy, hxy⟩ := hDn
    have h1 : ∀ u v, u ∈ D → v ∈ D → u ∈ X → v ∈ Y → v ∉ X → D = X ∪ Y := by
      intro u v hu hv huX hvY hvX
      obtain ⟨z, hzX, hzY⟩ := hXY
      obtain ⟨g, hgH, hg, hgu⟩ := hX.trans u huX z hzX
      have hg' : ∀ w ∉ X ∪ Y, g w = w := fun w hw => hg w (fun h => hw (Or.inl h))
      have h2 : g '' D = Y ∪ X := by
        apply key Y X hY hX ⟨z, hzY, hzX⟩
        · rw [Set.union_comm Y X, ← image_eq_of_fix hg']
          exact Set.image_mono hD
        · intro k hkH hk
          have h3 := hDb (g⁻¹ * k * g) (H.mul_mem (H.mul_mem (H.inv_mem hgH) hkH) hgH) (by
            intro w hw
            rw [Perm.mul_apply, Perm.mul_apply, hg' w hw, hk w (by rwa [Set.union_comm]),
              Perm.inv_eq_iff_eq, hg' w hw])
          have h4 : (g⁻¹ * k * g) '' D = g.symm '' (k '' (g '' D)) := by
            simp only [Set.image_image]; rfl
          rw [h4] at h3
          rcases h3 with h3 | h3
          · left
            conv_rhs => rw [← h3]
            simp [Set.image_image]
          · right
            rw [← Set.disjoint_image_iff g.symm.injective]
            convert h3 using 1
            simp [Set.image_image]
        · exact ⟨z, ⟨⟨u, hu, hgu⟩, hzY⟩, v, ⟨⟨v, hv, hg v hvX⟩, hvY⟩, fun h => hvX (h ▸ hzX)⟩
      apply g.injective.image_injective
      rw [h2, image_eq_of_fix hg', Set.union_comm]
    by_cases hxX : x ∈ X
    · by_cases hyX : y ∈ X
      · exact key X Y hX hY hXY D hD hDb ⟨x, ⟨hx, hxX⟩, y, ⟨hy, hyX⟩, hxy⟩
      · exact h1 x y hx hy hxX ((hD hy).resolve_left hyX) hyX
    · by_cases hyX : y ∈ X
      · exact h1 y x hy hx hyX ((hD hx).resolve_left hxX) hxX
      · rw [Set.union_comm]
        exact key Y X hY hX (by rwa [Set.inter_comm]) D (by rwa [Set.union_comm])
          (by simpa only [Set.union_comm] using hDb)
          ⟨x, ⟨hx, (hD hx).resolve_left hxX⟩, y, ⟨hy, (hD hy).resolve_left hyX⟩, hxy⟩

/-- The support of a cycle of prime length is primitive for any group containing the cycle. -/
private theorem PrimOn.of_isCycle [Fintype α] [DecidableEq α] {H : Subgroup (Perm α)} {c : Perm α}
    (hc : c.IsCycle) (hp : c.support.card.Prime) (hcH : c ∈ H) :
    PrimOn H (c.support : Set α) := by
  have hfix : ∀ n : ℕ, ∀ z ∉ (c.support : Set α), (c ^ n) z = z := fun n z hz =>
    pow_apply_eq_self_of_apply_eq_self (by simpa using hz) n
  constructor
  · intro x hx y hy
    obtain ⟨n, hn⟩ := hc.exists_pow_eq (by simpa using hx) (by simpa using hy)
    exact ⟨c ^ n, H.pow_mem hcH n, hfix n, hn⟩
  · intro D hD hDn hDb
    obtain ⟨x, hx, y, hy, hxy⟩ := hDn
    obtain ⟨n, hn⟩ := hc.exists_pow_eq (by simpa using hD hx) (by simpa using hD hy)
    have hD1 : (c ^ n) '' D = D := (hDb _ (H.pow_mem hcH n) (hfix n)).resolve_right
      (fun h => Set.disjoint_left.1 h ⟨x, hx, hn⟩ hy)
    have hcop : n.Coprime (orderOf c) := by
      rw [hc.orderOf, Nat.coprime_comm]
      refine (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => hxy ?_)
      rw [← hc.orderOf] at h
      rw [← hn, orderOf_dvd_iff_pow_eq_one.1 h, Perm.one_apply]
    obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
    have hDn : Set.MapsTo (c ^ n) D D := fun z hz => hD1 ▸ Set.mem_image_of_mem _ hz
    have hDc : Set.MapsTo c D D := hm ▸ hDn.perm_pow m
    refine Set.Subset.antisymm hD (fun z hz => ?_)
    obtain ⟨k, hk⟩ := hc.exists_pow_eq (by simpa using hD hx) (by simpa using hz)
    exact hk ▸ hDc.perm_pow k hx

/-- A set primitive for `H`, read as a primitive permutation group on the set itself. -/
private theorem PrimOn.isPreprimitive {H : Subgroup (Perm α)} {X : Set α} [DecidablePred (· ∈ X)]
    (hX : PrimOn H X) :
    IsPreprimitive (H.comap (ofSubtype : Perm {x // x ∈ X} →* Perm α)) {x // x ∈ X} := by
  have hlift : ∀ g ∈ H, (∀ z ∉ X, g z = z) →
      ∃ g' ∈ H.comap (ofSubtype : Perm {x // x ∈ X} →* Perm α), ∀ x : {x // x ∈ X},
        ((g' x : {x // x ∈ X}) : α) = g x := by
    intro g hgH hg
    refine ⟨g.subtypePerm (apply_mem_iff_of_fix hg), ?_, fun x => rfl⟩
    rw [Subgroup.mem_comap, ofSubtype_subtypePerm]
    · exact hgH
    · intro x hx
      by_contra h
      exact hx (hg x h)
  have htrans : IsPretransitive (H.comap (ofSubtype : Perm {x // x ∈ X} →* Perm α))
      {x // x ∈ X} := by
    constructor
    intro x y
    obtain ⟨g, hgH, hg, hgx⟩ := hX.trans x x.2 y y.2
    obtain ⟨g', hg', h⟩ := hlift g hgH hg
    exact ⟨⟨g', hg'⟩, Subtype.ext ((h x).trans hgx)⟩
  refine { htrans with isTrivialBlock_of_isBlock := ?_ }
  intro B hB
  by_cases hBs : B.Subsingleton
  · exact Or.inl hBs
  right
  have h1 : (Subtype.val '' B : Set α) = X := by
    apply hX.block
    · rintro _ ⟨x, _, rfl⟩; exact x.2
    · exact (Set.not_subsingleton_iff.1 hBs).image Subtype.val_injective
    · intro g hgH hg
      obtain ⟨g', hg', h⟩ := hlift g hgH hg
      have h2 := (isBlock_iff_smul_eq_or_disjoint.1 hB) ⟨g', hg'⟩
      have h3 : g '' (Subtype.val '' B) = Subtype.val '' ((⟨g', hg'⟩ :
          H.comap (ofSubtype : Perm {x // x ∈ X} →* Perm α)) • B) := by
        ext z
        constructor
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨g' x, Set.smul_mem_smul_set hx, h x⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, ⟨x, hx, rfl⟩, (h x).symm⟩
      rw [h3]
      rcases h2 with h2 | h2
      · left; rw [h2]
      · right; exact (Set.disjoint_image_iff Subtype.val_injective).2 h2
  ext x
  simp only [Set.mem_univ, iff_true]
  have : (x : α) ∈ Subtype.val '' B := by rw [h1]; exact x.2
  obtain ⟨y, hy, hyx⟩ := this
  exact Subtype.ext hyx ▸ hy

/-- **Jordan's theorem, local form.** If `H` acts primitively on `X` and contains a cycle of prime
length inside `X` that fixes at least three points of `X`, then `H` contains every even permutation
moving points of `X` only. -/
private theorem PrimOn.mem_of_isCycle [Fintype α] [DecidableEq α] {H : Subgroup (Perm α)}
    {X : Set α} (hX : PrimOn H X) {c : Perm α} (hc : c.IsCycle) (hp : c.support.card.Prime)
    (hcH : c ∈ H) (hcX : (c.support : Set α) ⊆ X) (hcard : c.support.card + 3 ≤ X.ncard)
    {σ : Perm α} (hσ : σ ∈ alternatingGroup α) (hσX : ∀ z ∉ X, σ z = z) : σ ∈ H := by
  classical
  have hcfix : ∀ z ∉ X, c z = z := fun z hz => by
    by_contra h
    exact hz (hcX (by simpa using h))
  have hof : ∀ τ : Perm α, (hτ : ∀ z ∉ X, τ z = z) →
      ofSubtype (τ.subtypePerm (apply_mem_iff_of_fix hτ) : Perm {x // x ∈ X}) = τ := by
    intro τ hτ
    apply ofSubtype_subtypePerm
    intro x hx
    by_contra h
    exact hx (hτ x h)
  have h1 := alternatingGroup_le_of_isCycle_mem hX.isPreprimitive hp
    (c := (c.subtypePerm (apply_mem_iff_of_fix hcfix) : Perm {x // x ∈ X})) ?_ ?_ ?_ ?_
  · have h2 : (σ.subtypePerm (apply_mem_iff_of_fix hσX) : Perm {x // x ∈ X}) ∈
        alternatingGroup _ := by
      rw [mem_alternatingGroup, ← sign_ofSubtype, hof σ hσX]
      exact hσ
    have h3 := h1 h2
    rwa [Subgroup.mem_comap, hof σ hσX] at h3
  · rw [← card_cycleType_eq_one, ← cycleType_ofSubtype, hof c hcfix, card_cycleType_eq_one]
    exact hc
  · rw [← Finset.card_map (Function.Embedding.subtype _), ← support_ofSubtype, hof c hcfix]
  · rw [Subgroup.mem_comap, hof c hcfix]; exact hcH
  · rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hcard

private theorem isCycle_of_cycleType_eq [Fintype α] [DecidableEq α] {c : Perm α} {l : ℕ}
    (hc : c.cycleType = {l}) : c.IsCycle ∧ c.support.card = l :=
  ⟨by rw [← card_cycleType_eq_one, hc, Multiset.card_singleton],
    by rw [← sum_cycleType, hc, Multiset.sum_singleton]⟩

private theorem card_support_le_ncard [Fintype α] [DecidableEq α] {g : Perm α} {X : Set α}
    (h : (g.support : Set α) ⊆ X) : g.support.card ≤ X.ncard := by
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard h (Set.toFinite _)

/-- A set with at least `q ≥ 2` points carries a `q`-cycle. -/
private theorem exists_isCycle_of_le_ncard [Fintype α] [DecidableEq α] {X : Set α} {q : ℕ}
    (hq : 2 ≤ q) (hqX : q ≤ X.ncard) :
    ∃ σ : Perm α, σ.IsCycle ∧ σ.support.card = q ∧ ∀ z ∉ X, σ z = z := by
  classical
  obtain ⟨g, hg⟩ := (exists_with_cycleType_iff {x // x ∈ X} (m := {q})).2
    ⟨by rw [Multiset.sum_singleton, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hqX,
      by simpa using hq⟩
  obtain ⟨h1, h2⟩ := isCycle_of_cycleType_eq (c := ofSubtype g) (by rw [cycleType_ofSubtype, hg])
  exact ⟨ofSubtype g, h1, h2, fun z hz => ofSubtype_apply_of_not_mem g hz⟩

/-- Every primitive set is contained in one that absorbs all primitive sets it meets. -/
private theorem PrimOn.exists_max [Finite α] {H : Subgroup (Perm α)} {X : Set α} (hX : PrimOn H X) :
    ∃ M, PrimOn H M ∧ X ⊆ M ∧
      ∀ Y, PrimOn H Y → (Y ∩ M).Nonempty → Y ⊆ M := by
  obtain ⟨M, hM⟩ := (Set.toFinite {M : Set α | PrimOn H M ∧ X ⊆ M}).exists_maximal ⟨X, hX, le_rfl⟩
  refine ⟨M, hM.prop.1, hM.prop.2, fun Y hY hYM => ?_⟩
  have h1 : Y ∪ M ⊆ M := hM.le_of_ge (y := Y ∪ M)
    ⟨hY.union hM.prop.1 hYM, hM.prop.2.trans Set.subset_union_right⟩ Set.subset_union_right
  exact Set.subset_union_left.trans h1

/-- `H` is the product, in both orders, of `A` and the cyclic group generated by `c`. -/
private structure IsProd (A H : Subgroup (Perm α)) (c : Perm α) : Prop where
  le : A ≤ H
  mem : c ∈ H
  left : ∀ h ∈ H, ∃ a ∈ A, ∃ k : ℤ, h = a * c ^ k
  right : ∀ h ∈ H, ∃ a ∈ A, ∃ k : ℤ, h = c ^ k * a

private theorem exists_pow_eq_zpow {G : Type*} [Group G] [Finite G] (c : G) (k : ℤ) :
    ∃ n : ℕ, c ^ n = c ^ k :=
  (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 ⟨k, rfl⟩)

private theorem mem_orbit_perm {A : Subgroup (Perm α)} {x y : α} :
    y ∈ orbit A x ↔ ∃ a ∈ A, a x = y :=
  ⟨fun ⟨a, h⟩ => ⟨a, a.2, h⟩, fun ⟨a, ha, h⟩ => ⟨⟨a, ha⟩, h⟩⟩

private theorem mem_fixedPoints_perm {A : Subgroup (Perm α)} {x : α} :
    x ∈ fixedPoints A α ↔ ∀ a ∈ A, a x = x :=
  ⟨fun h a ha => h ⟨a, ha⟩, fun h a => h a a.2⟩

private theorem IsProd.exists_apply_eq {A H : Subgroup (Perm α)} {c : Perm α} (hP : IsProd A H c)
    {h : Perm α} (hh : h ∈ H) {x : α} (hx : c x = x) : ∃ a ∈ A, h x = a x := by
  obtain ⟨a, ha, k, rfl⟩ := hP.left h hh
  exact ⟨a, ha, by rw [Perm.mul_apply, zpow_apply_eq_self_of_apply_eq_self hx]⟩

/-- A primitive set of `H` meeting the fixed points of `c` lies in one orbit of `A`. -/
private theorem IsProd.subset_orbit {A H : Subgroup (Perm α)} {c : Perm α} (hP : IsProd A H c)
    {X : Set α} (hX : PrimOn H X) {x : α} (hx : x ∈ X) (hcx : c x = x) : X ⊆ orbit A x := by
  intro y hy
  obtain ⟨g, hgH, _, hgy⟩ := hX.trans x hx y hy
  obtain ⟨a, ha, h⟩ := hP.exists_apply_eq hgH hcx
  exact mem_orbit_perm.2 ⟨a, ha, by rw [← h, hgy]⟩

private theorem IsProd.index_dvd {A H : Subgroup (Perm α)} {c : Perm α}
    (hP : IsProd A H c) : (A.subgroupOf H).index ∣ orderOf c := by
  have htr : IsPretransitive (Subgroup.zpowers (⟨c, hP.mem⟩ : H)) (H ⧸ A.subgroupOf H) := by
    rw [isPretransitive_iff_base ((1 : H) : H ⧸ A.subgroupOf H)]
    intro y
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨a, ha, k, hk⟩ := hP.right h h.2
    refine ⟨⟨(⟨c, hP.mem⟩ : H) ^ k, k, rfl⟩, ?_⟩
    change (((⟨c, hP.mem⟩ : H) ^ k * 1 : H) : H ⧸ A.subgroupOf H) = _
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    simpa [hk] using ha
  rw [Subgroup.index_eq_card, ← index_stabilizer_of_transitive
    (Subgroup.zpowers (⟨c, hP.mem⟩ : H)) ((1 : H) : H ⧸ A.subgroupOf H)]
  refine (Subgroup.index_dvd_card _).trans ?_
  rw [Nat.card_zpowers, Subgroup.orderOf_mk]

/-- An element of `H` of prime order not dividing the order of `c` is conjugate into `A`. -/
private theorem IsProd.exists_conj_mem {A H : Subgroup (Perm α)} {c : Perm α}
    (hP : IsProd A H c) {q : ℕ} (hq : q.Prime) (hqc : ¬ q ∣ orderOf c) {g : Perm α} (hg : g ∈ H)
    (hgo : orderOf g = q) : ∃ h : Perm α, h⁻¹ * g * h ∈ A := by
  have : Fact q.Prime := ⟨hq⟩
  have hpg : IsPGroup q (Subgroup.zpowers (⟨g, hg⟩ : H)) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hgo, pow_one])
  obtain ⟨x, hx⟩ := hpg.nonempty_fixed_point_of_prime_not_dvd_card (H ⧸ A.subgroupOf H)
    (fun h => hqc (h.trans (by rw [← Subgroup.index_eq_card]; exact hP.index_dvd)))
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  have h1 := hx ⟨(⟨g, hg⟩ : H), Subgroup.mem_zpowers _⟩
  change (((⟨g, hg⟩ : H) * h : H) : H ⧸ A.subgroupOf H) = _ at h1
  rw [eq_comm, QuotientGroup.eq, Subgroup.mem_subgroupOf] at h1
  exact ⟨h, by simpa [mul_assoc] using h1⟩

/-- A cycle of `H` of prime length not dividing the order of `c` has a conjugate in `A`. -/
private theorem IsProd.exists_isCycle_mem [Fintype α] [DecidableEq α] {A H : Subgroup (Perm α)}
    {c : Perm α} (hP : IsProd A H c) {q : ℕ} (hq : q.Prime) (hqc : ¬ q ∣ orderOf c) {g : Perm α}
    (hg : g ∈ H) (hgc : g.IsCycle) (hgq : g.support.card = q) :
    ∃ g' ∈ A, g'.IsCycle ∧ g'.support.card = q := by
  obtain ⟨h, hh⟩ := hP.exists_conj_mem hq hqc hg (by rw [hgc.orderOf, hgq])
  refine ⟨_, hh, ?_, ?_⟩
  · have := hgc.conj (g := h⁻¹)
    rwa [inv_inv] at this
  · have := card_support_conj (σ := h⁻¹) (τ := g)
    rw [inv_inv] at this
    rw [this, hgq]

/-- A cycle in `A` moves points of a single orbit. -/
private theorem support_subset_orbit [Fintype α] [DecidableEq α] {A : Subgroup (Perm α)}
    {g : Perm α} (hg : g ∈ A) (hgc : g.IsCycle) {x : α} (hx : x ∈ g.support) :
    (g.support : Set α) ⊆ orbit A x := by
  intro y hy
  obtain ⟨n, hn⟩ := hgc.exists_pow_eq (by simpa using hx) (by simpa using hy)
  exact mem_orbit_perm.2 ⟨g ^ n, A.pow_mem hg n, hn⟩

private theorem exists_le_ncard_orbit [Fintype α] [DecidableEq α] {A : Subgroup (Perm α)}
    {g : Perm α} (hg : g ∈ A) (hgc : g.IsCycle) : ∃ x : α, g.support.card ≤ (orbit A x).ncard := by
  obtain ⟨x, hx⟩ := hgc.nonempty_support
  exact ⟨x, card_support_le_ncard (support_subset_orbit hg hgc hx)⟩

/-- Let `H` be the product of `A` and the cyclic group generated by `c`, and let `q` be an odd prime
that does not divide the order of `c` and is not the length of a cycle in `A`. A primitive set of
`H` that has at least `q` points and contains a cycle of `H` of prime length `p` has at most `p + 2`
points. -/
private theorem IsProd.ncard_le_of_no_cycle [Fintype α] [DecidableEq α] {A H : Subgroup (Perm α)}
    {c : Perm α} (hP : IsProd A H c) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqc : ¬ q ∣ orderOf c)
    (hA : ∀ g ∈ A, g.IsCycle → g.support.card ≠ q) {X : Set α} (hX : PrimOn H X)
    (hqX : q ≤ X.ncard) {d : Perm α} (hd : d.IsCycle) (hp : d.support.card.Prime) (hdH : d ∈ H)
    (hdX : (d.support : Set α) ⊆ X) : X.ncard ≤ d.support.card + 2 := by
  by_contra h
  obtain ⟨σ, hσ, hσq, hσX⟩ := exists_isCycle_of_le_ncard hq.two_le hqX
  have h1 : σ ∈ H := by
    refine hX.mem_of_isCycle hd hp hdH hdX (by omega) ?_ hσX
    rw [mem_alternatingGroup, hσ.sign, hσq, (hq.odd_of_ne_two hq2).neg_one_pow, neg_neg]
  obtain ⟨g, hgA, hgc, hgq⟩ := hP.exists_isCycle_mem hq hqc h1 hσ hσq
  exact hA g hgA hgc hgq

/-- Two subgroups that commute as sets have a product subgroup. -/
private theorem exists_subgroup_of_mul_comm {G : Type*} [Group G] {A Z : Subgroup G}
    (h : (A : Set G) * (Z : Set G) = (Z : Set G) * (A : Set G)) :
    ∃ H : Subgroup G, (H : Set G) = (A : Set G) * (Z : Set G) := by
  refine ⟨{ carrier := (A : Set G) * (Z : Set G)
            mul_mem' := ?_
            one_mem' := ?_
            inv_mem' := ?_ }, rfl⟩
  · intro x y hx hy
    have h1 : x * y ∈ ((A : Set G) * (Z : Set G)) * ((A : Set G) * (Z : Set G)) :=
      Set.mul_mem_mul hx hy
    have h2 : ((A : Set G) * (Z : Set G)) * ((A : Set G) * (Z : Set G)) =
        (A : Set G) * (Z : Set G) := by
      calc ((A : Set G) * (Z : Set G)) * ((A : Set G) * (Z : Set G))
          = (A : Set G) * ((Z : Set G) * (A : Set G)) * (Z : Set G) := by simp only [mul_assoc]
        _ = ((A : Set G) * (A : Set G)) * ((Z : Set G) * (Z : Set G)) := by
          rw [← h]; simp only [mul_assoc]
        _ = (A : Set G) * (Z : Set G) := by rw [coe_mul_coe, coe_mul_coe]
    exact h2 ▸ h1
  · exact ⟨1, A.one_mem, 1, Z.one_mem, one_mul 1⟩
  · rintro _ ⟨a, ha, z, hz, rfl⟩
    rw [h]
    exact ⟨z⁻¹, Z.inv_mem hz, a⁻¹, A.inv_mem ha, by group⟩

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For every even permutation `c`, a permutable subgroup of the alternating group has a product
subgroup with the cyclic group generated by some permutation of the cycle type of `c`. -/
private theorem IsGPermutable.exists_isProd {A : Subgroup (alternatingGroup α)}
    (hA : IsGPermutable A) {c : Perm α} (hc : c ∈ alternatingGroup α) :
    ∃ c' : Perm α, c'.cycleType = c.cycleType ∧
      ∃ H, IsProd (A.map (alternatingGroup α).subtype) H c' := by
  obtain ⟨x, hx⟩ := hA (Subgroup.zpowers ⟨c, hc⟩)
  rw [MonoidHom.map_zpowers] at hx
  set c₁ : alternatingGroup α := (MulAut.conj x).toMonoidHom ⟨c, hc⟩ with hc₁
  obtain ⟨H, hH⟩ := exists_subgroup_of_mul_comm hx
  refine ⟨c₁, ?_, H.map (alternatingGroup α).subtype, ?_⟩
  · have : (c₁ : Perm α) = x * c * (x : Perm α)⁻¹ := by simp [hc₁]
    rw [this, cycleType_conj]
  · have hmem : ∀ h, h ∈ H ↔ h ∈ (A : Set (alternatingGroup α)) * (Subgroup.zpowers c₁ :
        Set (alternatingGroup α)) := fun h => by rw [← hH]; rfl
    constructor
    · refine Subgroup.map_mono (fun a ha => (hmem a).2 ⟨a, ha, 1, Subgroup.one_mem _, mul_one a⟩)
    · exact ⟨c₁, (hmem _).2 ⟨1, A.one_mem, c₁, Subgroup.mem_zpowers c₁, one_mul _⟩, rfl⟩
    · rintro _ ⟨h, hh, rfl⟩
      obtain ⟨a, ha, _, ⟨k, rfl⟩, rfl⟩ := (hmem h).1 hh
      exact ⟨a, ⟨a, ha, rfl⟩, k, by simp⟩
    · rintro _ ⟨h, hh, rfl⟩
      have h1 := (hmem h).1 hh
      rw [hx] at h1
      obtain ⟨_, ⟨k, rfl⟩, a, ha, rfl⟩ := h1
      exact ⟨a, ⟨a, ha, rfl⟩, k, by simp⟩

/-- A permutable subgroup of the alternating group on at least five points that is not transitive
leaves invariant some set of `k` points, for each `k` between `1` and `card α - 2` other than half
of `card α`. -/
private theorem IsGPermutable.exists_invariant {A : Subgroup (alternatingGroup α)}
    (hA : IsGPermutable A) (hα : 5 ≤ Fintype.card α) {k : ℕ} (hk0 : 0 < k)
    (hk : k + 2 ≤ Fintype.card α) (hk2 : Fintype.card α ≠ 2 * k) {u v : α}
    (huv : v ∉ orbit (A.map (alternatingGroup α).subtype) u) :
    ∃ K : Set α, K.ncard = k ∧ ∀ a ∈ A.map (alternatingGroup α).subtype, a '' K = K := by
  classical
  set A' := A.map (alternatingGroup α).subtype
  obtain ⟨K₀, _, hK₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset α)) (n := k)
    (by rw [Finset.card_univ]; omega)
  obtain ⟨x, hx⟩ := hA (stabilizer (alternatingGroup α) (K₀ : Set α))
  rw [← stabilizer_smul_eq_stabilizer_map_conj] at hx
  set K : Set α := x • (K₀ : Set α) with hK
  have hKcard : K.ncard = k := by rw [hK, Set.ncard_smul_set, Set.ncard_coe_finset, hK₀]
  have hco : IsCoatom (stabilizer (alternatingGroup α) K) := by
    apply alternatingGroup.isCoatom_stabilizer
    · rw [← Set.ncard_pos, hKcard]; exact hk0
    · rw [← Set.ncard_pos]
      have := Set.ncard_add_ncard_compl K
      rw [hKcard, Nat.card_eq_fintype_card] at this
      omega
    · rw [hKcard, Nat.card_eq_fintype_card]; exact hk2
  obtain ⟨H, hH⟩ := exists_subgroup_of_mul_comm hx
  have hmem : ∀ h, h ∈ H ↔ h ∈ (A : Set (alternatingGroup α)) * (stabilizer (alternatingGroup α) K :
      Set (alternatingGroup α)) := fun h => by rw [← hH]; rfl
  have hle : stabilizer (alternatingGroup α) K ≤ H := fun b hb =>
    (hmem b).2 ⟨1, A.one_mem, b, hb, one_mul b⟩
  rcases hco.le_iff.1 hle with h | h
  · -- `A` is transitive on the sets with `k` elements
    exfalso
    have htr := Set.powersetCard.isPretransitive_alternatingGroup (α := α) (n := k) (by
      rw [Nat.card_eq_fintype_card]; omega)
    have hall : ∀ L : Finset α, L.card = k → ∃ a ∈ A', a '' K = L := by
      intro L hL
      obtain ⟨g, hg⟩ := htr.exists_smul_eq
        (⟨K.toFinset, by rw [Set.powersetCard.mem_iff, ← Set.ncard_eq_toFinset_card', hKcard]⟩ :
          Set.powersetCard α k) ⟨L, by rw [Set.powersetCard.mem_iff, hL]⟩
      have hg' : (g : Perm α) '' K = L := by
        have h1 : g • K.toFinset = L := congrArg Subtype.val hg
        rw [← h1, Finset.coe_smul_finset, Set.coe_toFinset]
        rfl
      obtain ⟨a, ha, b, hb, rfl⟩ := (hmem g).1 (h ▸ Subgroup.mem_top g)
      refine ⟨a, ⟨a, ha, rfl⟩, ?_⟩
      have hb' : (b : Perm α) '' K = K := mem_stabilizer_iff.1 hb
      rw [← hg', Subgroup.coe_mul, Perm.coe_mul, Set.image_comp, hb']
    have huv' : u ≠ v := fun h => huv (h ▸ mem_orbit_self _)
    obtain ⟨L, hLsub, hLcard⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset α) \ {u, v}) (n := k - 1) (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_pair huv']
        omega)
    have huL : u ∉ L := fun h => by simpa using hLsub h
    have hvL : v ∉ L := fun h => by simpa using hLsub h
    obtain ⟨a, ha, haL⟩ := hall (insert u L) (by rw [Finset.card_insert_of_notMem huL]; omega)
    obtain ⟨b, hb, hbL⟩ := hall (insert v L) (by rw [Finset.card_insert_of_notMem hvL]; omega)
    set O := orbit A' u with hO
    have hOinv : ∀ a ∈ A', a '' (K ∩ O) = a '' K ∩ O := by
      intro a ha
      have h2 : a '' O = O := smul_orbit (⟨a, ha⟩ : A') u
      rw [Set.image_inter a.injective, h2]
    have h1 : (a '' (K ∩ O)).ncard = (b '' (K ∩ O)).ncard := by
      rw [Set.ncard_image_of_injective _ a.injective, Set.ncard_image_of_injective _ b.injective]
    rw [hOinv a ha, hOinv b hb, haL, hbL, Finset.coe_insert, Finset.coe_insert,
      Set.insert_inter_of_mem (mem_orbit_self _), Set.insert_inter_of_notMem huv,
      Set.ncard_insert_of_notMem (fun h => huL (by simpa using h.1))] at h1
    rw [← hO] at h1
    omega
  · refine ⟨K, hKcard, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have h1 : a ∈ H := (hmem a).2 ⟨a, ha, 1, Subgroup.one_mem _, mul_one a⟩
    rw [h, mem_stabilizer_iff] at h1
    exact h1

end Primitive

/-! ### Orbits of a subgroup that forms products with cyclic groups -/

section Cycles

open Finset Equiv Equiv.Perm MulAction

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For each list of odd cycle lengths, all at least three and with sum at most `card α`, some
permutation of that cycle type generates a cyclic group whose product with `A` is a subgroup. -/
private def CycPerm (A : Subgroup (Perm α)) : Prop :=
  ∀ s : Multiset ℕ, (∀ k ∈ s, Odd k ∧ 3 ≤ k) → s.sum ≤ Fintype.card α →
    ∃ c H, c.cycleType = s ∧ IsProd A H c

/-- If the cycle lengths of `c ∈ H` are pairwise distinct primes, each cycle of `c` has one of these
primes as its length and lies in `H`. -/
private theorem mem_of_mem_cycleFactorsFinset {H : Subgroup (Perm α)} {c d : Perm α} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hc : c.cycleType = S.val) (hcH : c ∈ H)
    (hd : d ∈ c.cycleFactorsFinset) : d.IsCycle ∧ d.support.card ∈ S ∧ d ∈ H := by
  have hdc : d.IsCycle := (mem_cycleFactorsFinset_iff.1 hd).1
  have hdS : d.support.card ∈ S := by
    rw [← Finset.mem_val, ← hc, cycleType_def]
    exact Multiset.mem_map_of_mem (Finset.card ∘ support) hd
  refine ⟨hdc, hdS, ?_⟩
  set p := d.support.card with hp
  have hdisj := disjoint_mul_inv_of_mem_cycleFactorsFinset hd
  set r := c * d⁻¹ with hr
  have hrt : r.cycleType = (S.erase p).val := by
    rw [hr, cycleType_mul_inv_mem_cycleFactorsFinset_eq_sub hd, hc, hdc.cycleType,
      Finset.erase_val, Multiset.sub_singleton]
  set N := ∏ q ∈ S.erase p, q
  have hrN : r ^ N = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, hrt]
    exact Multiset.lcm_dvd.2 fun q hq => Finset.dvd_prod_of_mem _ (Finset.mem_def.2 hq)
  have hcN : c ^ N = d ^ N := by
    have : c = r * d := by rw [hr]; group
    rw [this, hdisj.commute.mul_pow, hrN, one_mul]
  have hcop : N.Coprime (orderOf d) := by
    rw [hdc.orderOf, ← hp]
    refine Nat.Coprime.prod_left fun q hq => ?_
    exact (Nat.coprime_primes (hS q (mem_of_mem_erase hq)) (hS p hdS)).2 (ne_of_mem_erase hq)
  obtain ⟨k, hk⟩ := exists_pow_eq_self_of_coprime hcop
  rw [← hk, ← hcN]
  exact H.pow_mem (H.pow_mem hcH _) _

private theorem eq_of_mem_cycleFactorsFinset {c d d' : Perm α} {S : Finset ℕ}
    (hc : c.cycleType = S.val) (hd : d ∈ c.cycleFactorsFinset) (hd' : d' ∈ c.cycleFactorsFinset)
    (h : d.support.card = d'.support.card) : d = d' := by
  have h1 : (c.cycleFactorsFinset.val.map (Finset.card ∘ support)).Nodup := by
    rw [← cycleType_def, hc]; exact S.nodup
  exact Multiset.inj_on_of_nodup_map h1 d hd d' hd' h

private theorem exists_cycleFactor {c : Perm α} {y : α} (hy : c y ≠ y) :
    ∃ d ∈ c.cycleFactorsFinset, y ∈ d.support :=
  ⟨c.cycleOf y, cycleOf_mem_cycleFactorsFinset_iff.2 (mem_support.2 hy),
    by rw [mem_support_cycleOf_iff]; exact ⟨SameCycle.refl _ _, mem_support.2 hy⟩⟩

private theorem not_dvd_orderOf {c : Perm α} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hc : c.cycleType = S.val) {q : ℕ} (hq : q.Prime) (hqS : q ∉ S) : ¬ q ∣ orderOf c := by
  intro h
  rw [← lcm_cycleType, hc] at h
  have h1 : S.val.lcm ∣ ∏ p ∈ S, p :=
    Multiset.lcm_dvd.2 fun p hp => Finset.dvd_prod_of_mem _ (by simpa using hp)
  obtain ⟨p, hp, hqp⟩ := hq.prime.exists_mem_finset_dvd (h.trans h1)
  exact hqS ((Nat.prime_dvd_prime_iff_eq hq (hS p hp)).1 hqp ▸ hp)

/-- A set with more points than `c` has fixed points contains a point moved by `c`. -/
private theorem exists_apply_ne {c : Perm α} {Y : Set α}
    (hY : Fintype.card α < c.cycleType.sum + Y.ncard) : ∃ y ∈ Y, c y ≠ y := by
  by_contra! h
  have h1 : Disjoint (c.support : Set α) Y := by
    rw [Set.disjoint_left]
    intro y hy hyY
    exact (mem_support.1 (Finset.mem_coe.1 hy)) (h y hyY)
  have h2 := Set.ncard_union_eq h1 (Set.toFinite _) (Set.toFinite _)
  have h3 := Set.ncard_le_card (c.support ∪ Y : Set α)
  rw [Set.ncard_coe_finset] at h2
  rw [Nat.card_eq_fintype_card] at h3
  rw [sum_cycleType] at hY
  omega

omit [DecidableEq α] in
private theorem inter_nonempty_of_card_lt {X Y : Set α} (h : Fintype.card α < X.ncard + Y.ncard) :
    (X ∩ Y).Nonempty := by
  rw [← Set.not_disjoint_iff_nonempty_inter]
  intro h1
  have h2 := Set.ncard_union_eq h1 (Set.toFinite _) (Set.toFinite _)
  have h3 := Set.ncard_le_card (X ∪ Y)
  rw [Nat.card_eq_fintype_card] at h3
  omega

/-- A transitive group containing a cycle of prime length `p`, where `p` is more than half the
degree and at most the degree minus three, contains the alternating group. -/
private theorem alternatingGroup_le_of_transitive {K : Subgroup (Perm α)}
    (hK : ∀ x y : α, y ∈ orbit K x) {g : Perm α} (hg : g ∈ K) (hgc : g.IsCycle)
    (hp : g.support.card.Prime) (h2 : Fintype.card α < 2 * g.support.card)
    (h3 : g.support.card + 3 ≤ Fintype.card α) :
    alternatingGroup α ≤ K := by
  obtain ⟨M, hM, hgM, hmax⟩ := (PrimOn.of_isCycle hgc hp hg).exists_max
  have hMcard := card_support_le_ncard hgM
  obtain ⟨x₀, hx₀⟩ := hgc.nonempty_support
  have hMu : M = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨h, hh, rfl⟩ := mem_orbit_perm.1 (hK x₀ x)
    refine hmax _ (hM.translate hh) (inter_nonempty_of_card_lt ?_)
      ⟨x₀, hgM (Finset.mem_coe.2 hx₀), rfl⟩
    rw [Set.ncard_image_of_injective _ h.injective]
    omega
  intro σ hσ
  refine hM.mem_of_isCycle hgc hp hg hgM ?_ hσ (fun z hz => absurd (hMu ▸ Set.mem_univ z) hz)
  rwa [hMu, Set.ncard_univ, Nat.card_eq_fintype_card]

/-- **Transitive case.** A transitive `A` satisfying `CycPerm` contains the alternating group, if
there are two distinct primes larger than half the degree and at most the degree minus three. -/
private theorem CycPerm.alternatingGroup_le {A : Subgroup (Perm α)} (hA : CycPerm A)
    (htr : ∀ x y : α, y ∈ orbit A x) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hp2 : Fintype.card α < 2 * p) (hq2 : Fintype.card α < 2 * q) (hp3 : p + 3 ≤ Fintype.card α)
    (hq3 : q + 3 ≤ Fintype.card α) : alternatingGroup α ≤ A := by
  have odd3 : ∀ r : ℕ, r.Prime → Fintype.card α < 2 * r → r + 3 ≤ Fintype.card α →
      Odd r ∧ 3 ≤ r := by
    intro r hr h1 h2
    exact ⟨hr.odd_of_ne_two (by omega), by omega⟩
  obtain ⟨c, H, hc, hP⟩ := hA {p} (by simpa using odd3 p hp hp2 hp3)
    (by rw [Multiset.sum_singleton]; omega)
  obtain ⟨hcc, hcp⟩ := isCycle_of_cycleType_eq hc
  have h1 : alternatingGroup α ≤ H := alternatingGroup_le_of_transitive
    (fun x y => by
      obtain ⟨a, ha, h⟩ := mem_orbit_perm.1 (htr x y)
      exact mem_orbit_perm.2 ⟨a, hP.le ha, h⟩) hP.mem hcc
    (by rwa [hcp]) (by rwa [hcp]) (by rwa [hcp])
  obtain ⟨σ, hσ, hσq, _⟩ := exists_isCycle_of_le_ncard (α := α) (X := Set.univ) hq.two_le
    (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]; omega)
  obtain ⟨g, hg, hgc, hgq⟩ := hP.exists_isCycle_mem hq
    (not_dvd_orderOf (S := {p}) (by simpa using hp) hc hq (by simpa using hpq.symm))
    (h1 (by rw [mem_alternatingGroup, hσ.sign, hσq, (odd3 q hq hq2 hq3).1.neg_one_pow, neg_neg]))
    hσ hσq
  exact alternatingGroup_le_of_transitive htr hg hgc (by rwa [hgq]) (by rwa [hgq]) (by rwa [hgq])

/-- **No long prime cycles.** Let `A` satisfy `CycPerm` and have orbits of at most `n` points, and
let `p` and `q'` be odd primes with `n < q' < p`, where `p` is at most the degree. Then `A` has no
cycle of prime length `q` if `q + 3 ≤ p` and `p + q` is larger than the degree. -/
private theorem CycPerm.support_card_ne {A : Subgroup (Perm α)} (hA : CycPerm A) {n : ℕ}
    (hn : ∀ x : α, (orbit A x).ncard ≤ n) {p q q' : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq' : q'.Prime) (hnq : n < q') (hqp' : q' < p) (hpm : p ≤ Fintype.card α)
    (hpq : Fintype.card α < p + q)
    (hqp : q + 3 ≤ p) (hq2 : q' ≠ 2) : ∀ g ∈ A, g.IsCycle → g.support.card ≠ q := by
  intro g hg hgc hgq
  obtain ⟨c, H, hc, hP⟩ := hA {p} (by
      have := hq.two_le
      simpa using ⟨hp.odd_of_ne_two (by omega), (by omega : 3 ≤ p)⟩)
    (by rwa [Multiset.sum_singleton])
  obtain ⟨hcc, hcp⟩ := isCycle_of_cycleType_eq hc
  obtain ⟨M, hM, hcM, hmax⟩ := (PrimOn.of_isCycle hcc (by rwa [hcp]) hP.mem).exists_max
  have hMcard : p ≤ M.ncard := hcp ▸ card_support_le_ncard hcM
  have hgM : (g.support : Set α) ⊆ M :=
    hmax _ (PrimOn.of_isCycle hgc (by rwa [hgq]) (hP.le hg)) (inter_nonempty_of_card_lt (by
      rw [Set.ncard_coe_finset, hgq]; omega))
  have := hP.ncard_le_of_no_cycle hq' hq2
    (not_dvd_orderOf (S := {p}) (by simpa using hp) hc hq' (by simpa using hqp'.ne))
    (fun g' hg' hg'c h => by
      obtain ⟨x, hx⟩ := exists_le_ncard_orbit hg' hg'c
      have := hn x
      omega) hM (by omega) hgc (by rwa [hgq]) (hP.le hg) hgM
  omega

/-- **Orbits are small.** Let `H` be the product of `A` and the cyclic group generated by `c`, whose
cycle lengths are primes at least three apart. Suppose each of them is larger than the number of
points fixed by `c` and larger than an odd prime `q` that is not the length of a cycle in `A`. If
`B` is larger than each of them by at least two, all orbits of `A` have at most `B` points. -/
private theorem IsProd.ncard_orbit_le {A H : Subgroup (Perm α)} {c : Perm α} (hP : IsProd A H c)
    {S : Finset ℕ} (hSn : S.Nonempty) (hS : ∀ p ∈ S, p.Prime) (hc : c.cycleType = S.val)
    (hgap : ∀ p ∈ S, ∀ p' ∈ S, p ≤ p' + 2 → p' ≤ p + 2 → p = p')
    (hr : ∀ p ∈ S, Fintype.card α < (∑ p ∈ S, p) + p) {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hqS : ∀ p ∈ S, q < p) (hA : ∀ g ∈ A, g.IsCycle → g.support.card ≠ q) {B : ℕ}
    (hB : ∀ p ∈ S, p + 2 ≤ B) (x : α) : (orbit A x).ncard ≤ B := by
  by_contra! h
  have hqc : ¬ q ∣ orderOf c := not_dvd_orderOf hS hc hq fun h => (hqS q h).false
  have hsum : c.cycleType.sum = ∑ p ∈ S, p := by rw [hc]; exact (Finset.sum_val S)
  obtain ⟨p₀, hp₀⟩ := hSn
  obtain ⟨y, hy, hcy⟩ := exists_apply_ne (c := c) (Y := orbit A x) (by
    rw [hsum]; have := hr p₀ hp₀; have := hB p₀ hp₀; omega)
  obtain ⟨b, hb, hby⟩ := mem_orbit_perm.1 hy
  obtain ⟨d, hd, hyd⟩ := exists_cycleFactor hcy
  -- a maximal primitive set around a cycle of `c` is not much larger than the cycle
  have hbig : ∀ d ∈ c.cycleFactorsFinset, ∀ X, PrimOn H X → (d.support : Set α) ⊆ X →
      d.support.card ≤ X.ncard ∧ X.ncard ≤ d.support.card + 2 := by
    intro d hd X hX hdX
    obtain ⟨hdc, hdS, hdH⟩ := mem_of_mem_cycleFactorsFinset hS hc hP.mem hd
    have h1 := card_support_le_ncard hdX
    exact ⟨h1, hP.ncard_le_of_no_cycle hq hq2 hqc hA hX ((hqS _ hdS).le.trans h1) hdc (hS _ hdS)
      hdH hdX⟩
  obtain ⟨hdc, hdS, hdH⟩ := mem_of_mem_cycleFactorsFinset hS hc hP.mem hd
  obtain ⟨M, hM, hdM, hmax⟩ := (PrimOn.of_isCycle hdc (hS _ hdS) hdH).exists_max
  have hinv : ∀ a ∈ A, a '' M ⊆ M := by
    intro a ha
    by_contra hne
    have hdisj : ¬ ((a '' M) ∩ M).Nonempty := fun h => hne (hmax _ (hM.translate (hP.le ha)) h)
    have hcard : (a '' M).ncard = M.ncard := Set.ncard_image_of_injective _ a.injective
    obtain ⟨z, hz, hcz⟩ := exists_apply_ne (c := c) (Y := a '' M) (by
      rw [hsum, hcard]; have := hr _ hdS; have := (hbig d hd M hM hdM).1; omega)
    obtain ⟨d', hd', hzd'⟩ := exists_cycleFactor hcz
    obtain ⟨hdc', hdS', hdH'⟩ := mem_of_mem_cycleFactorsFinset hS hc hP.mem hd'
    have h1 : (d'.support : Set α) ⊆ a '' M := by
      have h2 := hmax _ ((PrimOn.of_isCycle hdc' (hS _ hdS') hdH').translate
        (H.inv_mem (hP.le ha))) ⟨a⁻¹ z, ⟨z, Finset.mem_coe.2 hzd', rfl⟩, by
          obtain ⟨w, hw, rfl⟩ := hz; simpa using hw⟩
      intro w hw
      exact ⟨a⁻¹ w, h2 ⟨w, hw, rfl⟩, by simp⟩
    have h3 := hbig d hd M hM hdM
    have h4 := hbig d' hd' _ (hM.translate (hP.le ha)) h1
    rw [hcard] at h4
    have h5 := eq_of_mem_cycleFactorsFinset hc hd hd' (hgap _ hdS _ hdS' (by omega) (by omega))
    exact hdisj ⟨z, hz, hdM (by rw [h5]; exact Finset.mem_coe.2 hzd')⟩
  have hsub : orbit A x ⊆ M := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := mem_orbit_perm.1 hz
    refine hinv (a * b⁻¹) (A.mul_mem ha (A.inv_mem hb)) ⟨y, hdM (Finset.mem_coe.2 hyd), ?_⟩
    rw [← hby]; simp
  have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 := (hbig d hd M hM hdM).2
  have h3 := hB _ hdS
  omega

end Cycles

/-! ### Permutations of the residues that preserve a set of differences -/

section Residues

open Polynomial Finset

variable {p : ℕ} [Fact p.Prime]

/-- Coefficients of the sum of the translates of a polynomial by the elements of `U`. -/
private theorem coeff_sum_taylor (U : Finset (ZMod p)) (f : (ZMod p)[X]) (k : ℕ) :
    (∑ u ∈ U, taylor u f).coeff k =
      ∑ i ∈ range (f.natDegree + 1), (i.choose k : ZMod p) * f.coeff i * ∑ u ∈ U, u ^ (i - k) := by
  have h : ∀ u : ZMod p, (hasseDeriv k f).eval u =
      ∑ i ∈ range (f.natDegree + 1), (i.choose k : ZMod p) * f.coeff i * u ^ (i - k) := by
    intro u
    rw [hasseDeriv_apply, sum_over_range' f (by simp) (f.natDegree + 1) (by omega),
      eval_finsetSum]
    exact sum_congr rfl fun i _ => eval_monomial
  rw [finsetSum_coeff]
  simp only [taylor_coeff, h]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm

/-- Some power sum of a nonempty set of nonzero residues, of exponent at most its size, does not
vanish. -/
private theorem exists_sum_pow_ne_zero {U : Finset (ZMod p)} (hU : U.Nonempty) (h0 : 0 ∉ U) :
    ∃ w, 1 ≤ w ∧ w ≤ U.card ∧ ∑ u ∈ U, u ^ w ≠ 0 := by
  classical
  by_contra! h
  obtain ⟨a, ha⟩ := hU
  let Q : (ZMod p)[X] := X * ∏ v ∈ U.erase a, (X - C v)
  have hdeg : Q.natDegree ≤ U.card := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X, natDegree_prod_of_monic _ _ (fun v _ => monic_X_sub_C v)]
    simp only [natDegree_X_sub_C, sum_const, smul_eq_mul, mul_one, card_erase_of_mem ha]
    have := card_pos.2 ⟨a, ha⟩
    omega
  have hQ0 : Q.coeff 0 = 0 := by simp [Q]
  have h1 : ∑ u ∈ U, Q.eval u = 0 := by
    have : ∀ u, Q.eval u = ∑ w ∈ range (U.card + 1), Q.coeff w * u ^ w := fun u =>
      eval_eq_sum_range' (by omega) u
    simp only [this]
    rw [sum_comm]
    refine sum_eq_zero fun w hw => ?_
    rw [← mul_sum]
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · rw [hQ0, zero_mul]
    · rw [h w hw0 (by simpa [Nat.lt_succ_iff] using hw), mul_zero]
  have h2 : ∑ u ∈ U, Q.eval u = Q.eval a := by
    refine sum_eq_single_of_mem a ha fun u hu hua => ?_
    simp only [Q, eval_mul, eval_X, eval_prod, eval_sub, eval_C]
    rw [prod_eq_zero (mem_erase.2 ⟨hua, hu⟩) (sub_self u), mul_zero]
  have h3 : Q.eval a ≠ 0 := by
    simp only [Q, eval_mul, eval_X, eval_prod, eval_sub, eval_C]
    refine mul_ne_zero (fun h => h0 (h ▸ ha)) (prod_ne_zero_iff.2 fun v hv => ?_)
    exact sub_ne_zero.2 (fun h => (mem_erase.1 hv).1 h.symm)
  exact h3 (h2 ▸ h1)

/-- A polynomial of degree less than `p` vanishing at every residue is zero. -/
private theorem eq_zero_of_eval_eq_zero {f : (ZMod p)[X]} (hf : f.natDegree < p)
    (h : ∀ x, f.eval x = 0) : f = 0 := by
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero f Function.injective_id h ?_
  rwa [ZMod.card]

/-- **Permutations preserving a set of differences are affine.** Let `U` be a nonempty set of
nonzero residues modulo a prime `p` with at most `(p - 1) / 2` elements. A permutation `π` of the
residues with `π i - π j ∈ U` whenever `i - j ∈ U` is affine. -/
private theorem affine_of_sub_mem_of_card_le {U : Finset (ZMod p)} (hU : U.Nonempty) (h0 : 0 ∉ U)
    (hcard : 2 * U.card < p) {π : Equiv.Perm (ZMod p)}
    (hπ : ∀ i j, i - j ∈ U → π i - π j ∈ U) : ∃ a b, ∀ z, π z = a * z + b := by
  classical
  have hp : p.Prime := Fact.out
  -- summation over translates commutes with `π`
  have hcomm : ∀ (φ : ZMod p → ZMod p) (x : ZMod p),
      ∑ u ∈ U, φ (π (x + u)) = ∑ u ∈ U, φ (π x + u) := by
    intro φ x
    have himg : U.image (fun u => π (x + u) - π x) = U := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro v hv
        obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
        exact hπ _ _ (by simpa using hu)
      · rw [card_image_of_injective]
        intro u v huv
        simpa using huv
    conv_rhs => rw [← himg]
    rw [sum_image]
    · simp
    · intro u _ v _ huv
      simpa using huv
  obtain ⟨w₁, hw₁, hw₁U, hw₁s⟩ := exists_sum_pow_ne_zero hU h0
  have hex : ∃ w, 1 ≤ w ∧ ∑ u ∈ U, u ^ w ≠ 0 := ⟨w₁, hw₁, hw₁s⟩
  set w := Nat.find hex
  obtain ⟨hw1, hws⟩ := Nat.find_spec hex
  have hwU : w ≤ U.card := (Nat.find_min' hex ⟨hw₁, hw₁s⟩).trans hw₁U
  have hwmin : ∀ j, 1 ≤ j → j < w → ∑ u ∈ U, u ^ j = 0 := fun j hj1 hj => by
    by_contra h
    exact Nat.find_min hex hj ⟨hj1, h⟩
  -- the polynomial interpolating `π`
  obtain ⟨P, hPdeg, hP⟩ : ∃ P : (ZMod p)[X], P.natDegree < p ∧ ∀ x, P.eval x = π x := by
    refine ⟨Lagrange.interpolate univ id π, ?_, fun x => ?_⟩
    · have := Lagrange.degree_interpolate_lt (s := (univ : Finset (ZMod p))) (v := id) π
        (Function.injective_id.injOn)
      rw [card_univ, ZMod.card] at this
      by_cases h : Lagrange.interpolate univ id π = 0
      · rw [h]; simpa using hp.pos
      · exact (natDegree_lt_iff_degree_lt h).2 this
    · exact Lagrange.eval_interpolate_at_node π (Function.injective_id.injOn) (mem_univ x)
  -- the coefficient of the difference operator applied to `f`
  have hcoef : ∀ f : (ZMod p)[X], f.natDegree < p → w ≤ f.natDegree →
      (∑ u ∈ U, taylor u f - C (U.card : ZMod p) * f).coeff (f.natDegree - w) ≠ 0 := by
    intro f hfp hwf
    rw [coeff_sub, coeff_C_mul, coeff_sum_taylor, sum_range_succ,
      sum_eq_single_of_mem (f.natDegree - w) (mem_range.2 (by omega))]
    · simp only [Nat.choose_self, Nat.sub_self, pow_zero, sum_const, nsmul_eq_mul, mul_one,
        Nat.cast_one, one_mul]
      rw [mul_comm (f.coeff (f.natDegree - w)), add_sub_cancel_left, Nat.sub_sub_self hwf]
      refine mul_ne_zero (mul_ne_zero ?_ ?_) hws
      · rw [Ne, ZMod.natCast_eq_zero_iff]
        intro h
        have h1 : p ∣ f.natDegree.factorial := h.trans ⟨_, by
          rw [← mul_assoc]
          exact (Nat.choose_mul_factorial_mul_factorial (Nat.sub_le f.natDegree w)).symm⟩
        have := hp.dvd_factorial.1 h1
        omega
      · rw [coeff_natDegree, Ne, leadingCoeff_eq_zero]
        rintro rfl
        rw [natDegree_zero] at hwf
        omega
    · intro i hi hne
      rcases Nat.lt_or_ge i (f.natDegree - w) with h | h
      · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul, zero_mul]
      · rw [hwmin (i - (f.natDegree - w)) (by omega) (by have := mem_range.1 hi; omega), mul_zero]
  -- the difference operator vanishes in degree less than `w`
  have hzero : ∀ f : (ZMod p)[X], f.natDegree < w →
      ∀ x, ∑ u ∈ U, f.eval (x + u) = U.card * f.eval x := by
    intro f hf x
    have h : ∑ u ∈ U, taylor u f = C (U.card : ZMod p) * f := by
      ext k
      rw [coeff_sum_taylor, coeff_C_mul]
      rcases Nat.lt_or_ge f.natDegree k with hk | hk
      · rw [coeff_eq_zero_of_natDegree_lt hk, mul_zero]
        refine sum_eq_zero fun i hi => ?_
        rw [Nat.choose_eq_zero_of_lt (by have := mem_range.1 hi; omega), Nat.cast_zero, zero_mul,
          zero_mul]
      · rw [sum_eq_single_of_mem k (mem_range.2 (by omega))]
        · simp [mul_comm]
        · intro i hi hne
          rcases Nat.lt_or_ge i k with h | h
          · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul, zero_mul]
          · rw [hwmin (i - k) (by omega) (by have := mem_range.1 hi; omega), mul_zero]
    have h1 := congrArg (eval x) h
    simp only [eval_finsetSum, taylor_eval, eval_mul, eval_C] at h1
    rw [← h1]
  -- hence composition with `π` cannot raise the degree above `w`
  have hdeg : ∀ e, e < w → P.natDegree * e < p → P.natDegree * e < w := by
    intro e he hep
    by_contra! hge
    have h1 : (P ^ e).natDegree = P.natDegree * e := by rw [natDegree_pow, mul_comm]
    refine hcoef (P ^ e) (by rwa [h1]) (by rwa [h1]) ?_
    rw [eq_zero_of_eval_eq_zero (f := ∑ u ∈ U, taylor u (P ^ e) - C (U.card : ZMod p) * P ^ e)]
    · simp
    · refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt ?_ ?_)
      · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := P.natDegree * e)
          fun u _ => ?_) hep
        rw [natDegree_taylor, h1]
      · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rwa [h1])
    · intro x
      have h2 := hzero (X ^ e) (by simpa using he) (π x)
      simp only [eval_pow, eval_X] at h2
      rw [← hcomm (fun z => z ^ e) x] at h2
      simp only [eval_sub, eval_finsetSum, taylor_eval, eval_mul, eval_C, eval_pow, hP]
      rw [sub_eq_zero, ← h2]
  have hP1 : P.natDegree ≤ 1 := by
    by_contra! hn
    rcases Nat.lt_or_ge 1 w with hw2 | hw2
    · have h1 := hdeg 1 hw2 (by omega)
      set n := P.natDegree
      set e := (w - 1) / n
      have he : n * e ≤ w - 1 := Nat.mul_div_le _ _
      have he' : w - 1 < n * (e + 1) := Nat.lt_mul_div_succ _ (by omega)
      have he2 : 2 * e ≤ w - 1 := (Nat.mul_le_mul_right e hn).trans he
      have := hdeg (e + 1) (by omega) (by rw [Nat.mul_succ]; omega)
      omega
    · have hw1' : w = 1 := le_antisymm hw2 hw1
      have h1 := hcoef P hPdeg (by omega)
      rw [hw1'] at h1
      have h2 : ∑ u ∈ U, taylor u P - C (U.card : ZMod p) * P - C (∑ u ∈ U, u) = 0 := by
        apply eq_zero_of_eval_eq_zero
        · refine lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt (lt_of_le_of_lt
            (natDegree_sub_le _ _) (max_lt ?_ ?_)) (by rw [natDegree_C]; exact hp.pos))
          · refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := P.natDegree)
              fun u _ => ?_) hPdeg
            rw [natDegree_taylor]
          · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) hPdeg
        · intro x
          simp only [eval_sub, eval_finsetSum, taylor_eval, eval_mul, eval_C, hP]
          rw [hcomm (fun z => z) x, sum_add_distrib, sum_const, nsmul_eq_mul]
          ring
      apply h1
      rw [sub_eq_zero.1 h2, coeff_C_of_ne_zero (by omega)]
  refine ⟨P.coeff 1, P.coeff 0, fun z => ?_⟩
  rw [← hP z, eval_eq_sum_range' (n := 2) (by omega)]
  simp [sum_range_succ]
  ring

end Residues

/-! ### Fixed points of permutation groups of prime degree -/

section Correlation

open Finset Equiv Equiv.Perm MulAction

variable {p : ℕ} [Fact p.Prime]

/-- Correlation of two functions on the residues modulo `p`. -/
private def corr (f g : ZMod p → ℤ) (d : ZMod p) : ℤ := ∑ s, f (s + d) * g s

/-- The indicator function of a set of residues. -/
private def indic (O : Finset (ZMod p)) (z : ZMod p) : ℤ := if z ∈ O then 1 else 0

private theorem sum_corr (f g : ZMod p → ℤ) : ∑ d, corr f g d = (∑ s, f s) * ∑ s, g s := by
  simp only [corr]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_mul]
  congr 1
  exact Fintype.sum_equiv (Equiv.addLeft s) _ _ fun d => rfl

private theorem sum_corr_sq (f g : ZMod p → ℤ) :
    ∑ d, corr f g d * corr f g d = ∑ e, corr f f e * corr g g e := by
  have h1 : ∑ d, corr f g d * corr f g d =
      ∑ t, ∑ e, ∑ d, f (d + e) * f d * (g (t + e) * g t) := by
    simp only [corr, sum_mul_sum]
    rw [sum_comm]
    calc ∑ s, ∑ d, ∑ t, f (s + d) * g s * (f (t + d) * g t)
        = ∑ s, ∑ t, ∑ d, f (s + d) * g s * (f (t + d) * g t) :=
          sum_congr rfl fun s _ => sum_comm
      _ = ∑ t, ∑ s, ∑ d, f (s + d) * g s * (f (t + d) * g t) := sum_comm
      _ = ∑ t, ∑ e, ∑ d, f (t + e + d) * g (t + e) * (f (t + d) * g t) :=
          sum_congr rfl fun t _ => (Fintype.sum_equiv (Equiv.addLeft t) _ _ fun e => rfl).symm
      _ = ∑ t, ∑ e, ∑ d, f (d + e) * f d * (g (t + e) * g t) := by
          refine sum_congr rfl fun t _ => sum_congr rfl fun e _ => ?_
          refine Fintype.sum_equiv (Equiv.addLeft t) _ _ fun d => ?_
          simp only [Equiv.coe_addLeft]
          rw [show t + e + d = t + d + e by ring]
          ring
  have h2 : ∑ e, corr f f e * corr g g e =
      ∑ t, ∑ e, ∑ d, f (d + e) * f d * (g (t + e) * g t) := by
    simp only [corr, sum_mul_sum]
    calc ∑ e, ∑ d, ∑ t, f (d + e) * f d * (g (t + e) * g t)
        = ∑ e, ∑ t, ∑ d, f (d + e) * f d * (g (t + e) * g t) :=
          sum_congr rfl fun e _ => sum_comm
      _ = _ := sum_comm
  rw [h1, h2]

/-- If the correlations of two disjoint nonempty sets of residues, with each other and with
themselves, are constant away from zero, then the two sets have `p` elements together. -/
private theorem card_add_card_of_corr {O₁ O₂ : Finset (ZMod p)} (h₁ : O₁.Nonempty)
    (h₂ : O₂.Nonempty) (hd : Disjoint O₁ O₂) {l₁₂ l₁₁ l₂₂ : ℤ}
    (h12 : ∀ d ≠ 0, corr (indic O₁) (indic O₂) d = l₁₂)
    (h11 : ∀ d ≠ 0, corr (indic O₁) (indic O₁) d = l₁₁)
    (h22 : ∀ d ≠ 0, corr (indic O₂) (indic O₂) d = l₂₂) :
    O₁.card + O₂.card = p := by
  have hsum : ∀ O : Finset (ZMod p), ∑ z, indic O z = O.card := fun O => by simp [indic]
  have h0 : corr (indic O₁) (indic O₂) 0 = 0 := by
    refine sum_eq_zero fun z _ => ?_
    by_cases hz : z ∈ O₁
    · simp [indic, hz, disjoint_left.1 hd hz]
    · simp [indic, hz]
  have hself : ∀ O : Finset (ZMod p), corr (indic O) (indic O) 0 = O.card := by
    intro O
    rw [← hsum O]
    refine sum_congr rfl fun z _ => ?_
    by_cases hz : z ∈ O <;> simp [indic, hz]
  have hsplit : ∀ F : ZMod p → ℤ, ∀ l : ℤ, (∀ d ≠ 0, F d = l) → ∑ d, F d = F 0 + (p - 1) * l := by
    intro F l hF
    rw [← add_sum_erase univ F (mem_univ 0), sum_congr rfl fun d hd => hF d (ne_of_mem_erase hd),
      sum_const, card_erase_of_mem (mem_univ _), card_univ, ZMod.card, nsmul_eq_mul,
      Nat.cast_sub (Fact.out : p.Prime).pos, Nat.cast_one]
  have e1 := sum_corr (indic O₁) (indic O₂)
  rw [hsplit _ _ h12, h0, hsum, hsum] at e1
  have e2 := sum_corr (indic O₁) (indic O₁)
  rw [hsplit _ _ h11, hself, hsum] at e2
  have e3 := sum_corr (indic O₂) (indic O₂)
  rw [hsplit _ _ h22, hself, hsum] at e3
  have e4 := sum_corr_sq (indic O₁) (indic O₂)
  rw [hsplit _ (l₁₂ * l₁₂) (fun d hd => by rw [h12 d hd]),
    hsplit _ (l₁₁ * l₂₂) (fun d hd => by rw [h11 d hd, h22 d hd]), h0, hself, hself] at e4
  have hu1 : (0 : ℤ) < O₁.card := by exact_mod_cast h₁.card_pos
  have hu2 : (0 : ℤ) < O₂.card := by exact_mod_cast h₂.card_pos
  have h5 : ((O₁.card : ℤ) * O₂.card) * ((O₁.card : ℤ) + O₂.card - p) = 0 := by
    linear_combination (-(O₁.card : ℤ) * O₂.card - (p - 1) * l₁₂) * e1 +
      (O₂.card : ℤ) * (O₂.card - 1) * e2 + (p - 1) * l₁₁ * e3 + (p - 1) * e4
  have h6 := (mul_eq_zero.1 h5).resolve_left (mul_pos hu1 hu2).ne'
  have : (O₁.card : ℤ) + O₂.card = p := by linarith
  exact_mod_cast this

/-- A group of permutations of the residues all of whose orbits have fewer than `p / 2` points
contains no translation other than the identity. -/
private theorem eq_zero_of_addRight_mem {Y : Subgroup (Perm (ZMod p))}
    (hsmall : ∀ z : ZMod p, 2 * (orbit Y z).ncard < p) {t : ZMod p}
    (ht : Equiv.addRight t ∈ Y) : t = 0 := by
  by_contra h
  have h1 : ∀ k : ℕ, (k : ZMod p) * t ∈ orbit Y (0 : ZMod p) := fun k =>
    mem_orbit_perm.2 ⟨Equiv.addRight t ^ k, Y.pow_mem ht k, by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ', Perm.mul_apply, ih]; simp; ring⟩
  have h2 : orbit Y (0 : ZMod p) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => ?_
    have := h1 (z * t⁻¹).val
    rwa [ZMod.natCast_zmod_val, inv_mul_cancel_right₀ h] at this
  have h3 := hsmall 0
  rw [h2, Set.ncard_univ, Nat.card_zmod] at h3
  omega

/-- A group of affine permutations of the residues all of whose orbits have fewer than `p / 2`
points has a fixed point. -/
private theorem exists_fixed_of_affine {Y : Subgroup (Perm (ZMod p))}
    (hsmall : ∀ z : ZMod p, 2 * (orbit Y z).ncard < p)
    (haff : ∀ y ∈ Y, ∃ a b, ∀ z, y z = a * z + b) :
    ∃ z, ∀ y ∈ Y, y z = z := by
  classical
  have hp : p.Prime := Fact.out
  have hcard : ((Nat.card Y : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p h
    have hy' : orderOf (y : Perm (ZMod p)) = p := by rw [Subgroup.orderOf_coe, hy]
    have hc : (y : Perm (ZMod p)).IsCycle := isCycle_of_prime_order' (by rw [hy']; exact hp)
      (by rw [hy', ZMod.card]; have := hp.pos; omega)
    obtain ⟨x, hx⟩ := exists_le_ncard_orbit y.2 hc
    rw [← hc.orderOf, hy'] at hx
    have := hsmall x
    omega
  refine ⟨((Nat.card Y : ℕ) : ZMod p)⁻¹ * ∑ y : Y, (y : Perm (ZMod p)) 0, fun y hy => ?_⟩
  obtain ⟨a, b, hab⟩ := haff y hy
  have h1 : ∑ x : Y, y ((x : Perm (ZMod p)) 0) = ∑ x : Y, (x : Perm (ZMod p)) 0 :=
    Fintype.sum_equiv (Equiv.mulLeft (⟨y, hy⟩ : Y)) _ _ fun x => rfl
  simp only [hab, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at h1
  rw [← Nat.card_eq_fintype_card] at h1
  rw [hab]
  field_simp
  linear_combination h1

/-- **Fixed points of a complement to a regular subgroup of prime degree.** Let `X` be a group of
permutations of the residues modulo a prime `p` that contains the translations, and let `Y` be a
subgroup such that every element of `X` is an element of `Y` followed by a translation. If all
orbits of `Y` have fewer than `p / 2` points, then `Y` has a fixed point. -/
private theorem exists_fixed_point {X Y : Subgroup (Perm (ZMod p))} (hYX : Y ≤ X)
    (hτ : ∀ k : ZMod p, Equiv.addRight k ∈ X)
    (hprod : ∀ x ∈ X, ∃ y ∈ Y, ∃ k : ZMod p, ∀ z, x z = y z + k)
    (hsmall : ∀ z : ZMod p, 2 * (orbit Y z).ncard < p) : ∃ z, ∀ y ∈ Y, y z = z := by
  classical
  have hp : p.Prime := Fact.out
  by_cases h2 : ∀ d ≠ (0 : ZMod p), ∀ d' ≠ (0 : ZMod p), ∃ x ∈ X, x d - x 0 = d'
  · -- the doubly transitive case is impossible
    exfalso
    have hYinj := fun t => eq_zero_of_addRight_mem (t := t) hsmall
    have hle : ∀ S S' : Finset (ZMod p), (∀ y ∈ Y, ∀ z, y z ∈ S ↔ z ∈ S) →
        (∀ y ∈ Y, ∀ z, y z ∈ S' ↔ z ∈ S') → ∀ d ≠ 0, ∀ d' ≠ 0,
        corr (indic S) (indic S') d ≤ corr (indic S) (indic S') d' := by
      intro S S' hS hS' d hd d' hd'
      obtain ⟨x, hx, hxd⟩ := h2 d hd d' hd'
      have hcount : ∀ e : ZMod p,
          corr (indic S) (indic S') e = (S'.filter (fun s => s + e ∈ S)).card := by
        intro e
        simp only [corr, indic, mul_ite, mul_one, mul_zero]
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, card_filter]
        push_cast
        rfl
      rw [hcount, hcount]
      have hex : ∀ s : ZMod p, ∃ y ∈ Y, ∃ j : ZMod p, ∀ z, x (z - s) = y z + j := by
        intro s
        obtain ⟨y, hy, j, hj⟩ := hprod (x * Equiv.addRight (-s)) (X.mul_mem hx (hτ _))
        exact ⟨y, hy, j, fun z => by rw [← hj]; simp [sub_eq_add_neg]⟩
      choose y hyY j hj using hex
      have hy1 : ∀ s, y s s = x 0 - j s := fun s => by
        have := hj s s
        rw [sub_self] at this
        rw [this]; ring
      have hy2 : ∀ s, y s (s + d) = y s s + d' := fun s => by
        have := hj s (s + d)
        rw [add_sub_cancel_left] at this
        rw [hy1, ← hxd, this]; ring
      exact_mod_cast card_le_card_of_injOn (fun s => y s s) (by
        intro s hs
        simp only [coe_filter, Set.mem_ofPred_eq] at hs ⊢
        exact ⟨(hS' _ (hyY s) s).2 hs.1, by rw [← hy2]; exact (hS _ (hyY s) _).2 hs.2⟩) (by
        intro s _ s' _ hss
        have hss' : j s = j s' := by
          have h3 : y s s = y s' s' := hss
          rw [hy1, hy1] at h3
          exact sub_right_injective h3
        have h4 : Equiv.addRight (s - s') = (y s)⁻¹ * y s' := by
          ext z
          rw [Perm.mul_apply, eq_comm, Perm.inv_eq_iff_eq, Equiv.coe_addRight]
          have h5 := hj s' z
          have h6 := hj s (z + (s - s'))
          rw [show z + (s - s') - s = z - s' by ring, h5, hss'] at h6
          exact add_right_cancel h6
        have := hYinj (s - s') (h4 ▸ Y.mul_mem (Y.inv_mem (hyY s)) (hyY s'))
        exact sub_eq_zero.1 this)
    have hinv : ∀ w, ∀ y ∈ Y, ∀ z, y z ∈ (orbit Y w).toFinset ↔ z ∈ (orbit Y w).toFinset := by
      intro w y hy z
      rw [Set.mem_toFinset, Set.mem_toFinset, mem_orbit_perm, mem_orbit_perm]
      constructor
      · rintro ⟨u, hu, huz⟩
        exact ⟨y⁻¹ * u, Y.mul_mem (Y.inv_mem hy) hu, by rw [Perm.mul_apply, huz]; simp⟩
      · rintro ⟨u, hu, rfl⟩
        exact ⟨y * u, Y.mul_mem hy hu, rfl⟩
    have hc : ∀ w : ZMod p, 2 * (orbit Y w).toFinset.card < p := fun w => by
      rw [← Set.ncard_eq_toFinset_card']; exact hsmall w
    obtain ⟨w, hw⟩ : ∃ w : ZMod p, w ∉ orbit Y (0 : ZMod p) := by
      by_contra! h
      have := hsmall 0
      rw [Set.eq_univ_of_forall h, Set.ncard_univ, Nat.card_zmod] at this
      omega
    have hdisj : Disjoint (orbit Y (0 : ZMod p)).toFinset (orbit Y w).toFinset := by
      rw [Set.disjoint_toFinset, Set.disjoint_left]
      intro z hz hz'
      obtain ⟨u, hu, huz⟩ := mem_orbit_perm.1 hz
      obtain ⟨v, hv, hvz⟩ := mem_orbit_perm.1 hz'
      exact hw (mem_orbit_perm.2 ⟨v⁻¹ * u, Y.mul_mem (Y.inv_mem hv) hu, by
        rw [Perm.mul_apply, huz, ← hvz]; simp⟩)
    have hconst : ∀ w w', ∀ d ≠ 0,
        corr (indic (orbit Y w).toFinset) (indic (orbit Y w').toFinset) d =
          corr (indic (orbit Y w).toFinset) (indic (orbit Y w').toFinset) 1 := fun w w' d hd =>
      le_antisymm (hle _ _ (hinv w) (hinv w') d hd 1 one_ne_zero)
        (hle _ _ (hinv w) (hinv w') 1 one_ne_zero d hd)
    have hne : ∀ w : ZMod p, (orbit Y w).toFinset.Nonempty := fun w =>
      ⟨w, Set.mem_toFinset.2 (mem_orbit_self w)⟩
    have h3 := card_add_card_of_corr (hne 0) (hne w) hdisj (hconst 0 w) (hconst 0 0) (hconst w w)
    have h4 := hc 0
    have h5 := hc w
    omega
  · -- otherwise all elements of `X` are affine
    push Not at h2
    obtain ⟨d, hd, d', hd', h2⟩ := h2
    refine exists_fixed_of_affine hsmall fun y hy => ?_
    let U : Finset (ZMod p) := univ.filter fun u => ∃ x ∈ X, x d - x 0 = u
    have hUmem : ∀ u, u ∈ U ↔ ∃ x ∈ X, x d - x 0 = u := fun u => by simp [U]
    have hUX : ∀ x ∈ X, ∀ i j, i - j ∈ U → x i - x j ∈ U := by
      intro x hx i j hij
      obtain ⟨x', hx', h⟩ := (hUmem _).1 hij
      refine (hUmem _).2 ⟨x * Equiv.addRight (j - x' 0) * x',
        X.mul_mem (X.mul_mem hx (hτ _)) hx', ?_⟩
      simp only [Perm.mul_apply, Equiv.coe_addRight]
      rw [show x' d + (j - x' 0) = i by linear_combination h, show x' 0 + (j - x' 0) = j by ring]
    have hU0 : (0 : ZMod p) ∉ U := by
      rw [hUmem]
      rintro ⟨x, _, hx⟩
      exact hd (x.injective (sub_eq_zero.1 hx))
    have hU : d ∈ U := (hUmem d).2 ⟨1, X.one_mem, by simp⟩
    have hUd' : d' ∉ U := fun h => by
      obtain ⟨x, hx, h⟩ := (hUmem _).1 h
      exact h2 x hx h
    rcases Nat.lt_or_ge (2 * U.card) p with hlt | hge
    · exact affine_of_sub_mem_of_card_le ⟨d, hU⟩ hU0 hlt (hUX y (hYX hy))
    · have hVcard : ((univ.erase 0) \ U).card = p - 1 - U.card := by
        rw [card_sdiff_of_subset (fun u hu => mem_erase.2
          ⟨fun h : u = 0 => hU0 (h ▸ hu), mem_univ u⟩),
          card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
      refine affine_of_sub_mem_of_card_le (U := (univ.erase 0) \ U) ⟨d', ?_⟩ ?_ ?_ ?_
      · simp [hd', hUd']
      · simp
      · rw [hVcard]; have := hp.pos; omega
      · intro i j hij
        simp only [mem_sdiff, mem_erase, mem_univ, and_true] at hij ⊢
        refine ⟨fun h => hij.1 ?_, fun h => hij.2 ?_⟩
        · rw [sub_eq_zero] at h ⊢; exact y.injective h
        · simpa using hUX y⁻¹ (X.inv_mem (hYX hy)) _ _ h

end Correlation

/-! ### Fixed points on the cycles -/

section Orbits

open Finset Equiv Equiv.Perm MulAction

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A permutation acts on the support of one of its cycles as that cycle. -/
private theorem pow_eq_of_mem_support {c d : Perm α} (hd : d ∈ c.cycleFactorsFinset) {y : α}
    (hy : y ∈ d.support) (n : ℕ) : (c ^ n) y = (d ^ n) y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
    exact ((mem_cycleFactorsFinset_iff.1 hd).2 _ (by rwa [pow_apply_mem_support])).symm

/-- Let `H` be the product of `A` and the cyclic group generated by `c`, whose cycle lengths are
distinct primes. If all orbits of `A` have at most `n` points and there is an odd prime larger than
`n` and smaller than all these lengths, the support of each cycle of `c` is invariant under `H`. -/
private theorem IsProd.apply_mem_support {A H : Subgroup (Perm α)} {c : Perm α} (hP : IsProd A H c)
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hc : c.cycleType = S.val) {n q : ℕ}
    (hn : ∀ x : α, (orbit A x).ncard ≤ n) (hq : q.Prime) (hq2 : q ≠ 2) (hnq : n < q)
    (hqS : ∀ p ∈ S, q < p) {d : Perm α} (hd : d ∈ c.cycleFactorsFinset) {h : Perm α} (hh : h ∈ H)
    {x : α} (hx : x ∈ d.support) : h x ∈ d.support := by
  have hqc : ¬ q ∣ orderOf c := not_dvd_orderOf hS hc hq fun h => (hqS q h).false
  have hA : ∀ g ∈ A, g.IsCycle → g.support.card ≠ q := fun g hg hgc h => by
    obtain ⟨x, hx⟩ := exists_le_ncard_orbit hg hgc
    have := hn x
    omega
  have hprim : ∀ d ∈ c.cycleFactorsFinset, PrimOn H (d.support : Set α) := fun d hd => by
    obtain ⟨hdc, hdS, hdH⟩ := mem_of_mem_cycleFactorsFinset hS hc hP.mem hd
    exact PrimOn.of_isCycle hdc (hS _ hdS) hdH
  have hbig : ∀ d ∈ c.cycleFactorsFinset, ∀ X, PrimOn H X → (d.support : Set α) ⊆ X →
      q < X.ncard ∧ X.ncard ≤ d.support.card + 2 := by
    intro d hd X hX hdX
    obtain ⟨hdc, hdS, hdH⟩ := mem_of_mem_cycleFactorsFinset hS hc hP.mem hd
    have h1 := card_support_le_ncard hdX
    have h2 := (hqS _ hdS).trans_le h1
    exact ⟨h2, hP.ncard_le_of_no_cycle hq hq2 hqc hA hX h2.le hdc (hS _ hdS) hdH hdX⟩
  -- a primitive set around a cycle of `c` is the support of that cycle
  have heq : ∀ d ∈ c.cycleFactorsFinset, ∀ X, PrimOn H X → (d.support : Set α) ⊆ X →
      X ⊆ d.support := by
    intro d hd X hX hdX y hy
    by_contra hyd
    by_cases hcy : c y = y
    · have h1 := Set.ncard_le_ncard (hP.subset_orbit hX hy hcy) (Set.toFinite _)
      have h2 := (hbig d hd X hX hdX).1
      have h3 := hn y
      omega
    · obtain ⟨d', hd', hyd'⟩ := exists_cycleFactor hcy
      have h1 := (hbig d hd _ (hX.union (hprim d' hd') ⟨y, hy, hyd'⟩)
        (hdX.trans Set.subset_union_left)).2
      have hne : d ≠ d' := fun h => hyd (h ▸ hyd')
      have h2 : Disjoint (d.support : Set α) d'.support := by
        rw [Finset.disjoint_coe, ← disjoint_iff_disjoint_support]
        exact cycleFactorsFinset_pairwise_disjoint c hd hd' hne
      have h3 := Set.ncard_union_eq h2 (Set.toFinite _) (Set.toFinite _)
      have h4 := Set.ncard_le_ncard (Set.union_subset_union_left (d'.support : Set α) hdX)
        (Set.toFinite _)
      rw [Set.ncard_coe_finset, Set.ncard_coe_finset] at h3
      have h5 := hqS _ (mem_of_mem_cycleFactorsFinset hS hc hP.mem hd').2.1
      have := hq.two_le
      omega
  have hY := (hprim d hd).translate hh
  have hcard : (h '' (d.support : Set α)).ncard = d.support.card := by
    rw [Set.ncard_image_of_injective _ h.injective, Set.ncard_coe_finset]
  have hhx : h x ∈ h '' (d.support : Set α) := ⟨x, hx, rfl⟩
  by_cases hcx : c (h x) = h x
  · exfalso
    have h1 := Set.ncard_le_ncard (hP.subset_orbit hY hhx hcx) (Set.toFinite _)
    have h2 := hqS _ (mem_of_mem_cycleFactorsFinset hS hc hP.mem hd).2.1
    have h3 := hn (h x)
    omega
  · obtain ⟨d', hd', hxd'⟩ := exists_cycleFactor hcx
    have h1 := heq d' hd' _ (hY.union (hprim d' hd') ⟨h x, hhx, hxd'⟩) Set.subset_union_right
    have h2 := heq d hd _ (((hprim d' hd').translate (H.inv_mem hh)).union (hprim d hd)
      ⟨x, ⟨h x, hxd', by simp⟩, hx⟩) Set.subset_union_right
    have h3 := Set.ncard_le_ncard (Set.subset_union_left.trans h1) (Set.toFinite _)
    have h4 := Set.ncard_le_ncard (Set.subset_union_left.trans h2) (Set.toFinite _)
    rw [hcard, Set.ncard_coe_finset] at h3
    rw [Set.ncard_image_of_injective _ h⁻¹.injective, Set.ncard_coe_finset,
      Set.ncard_coe_finset] at h4
    have := eq_of_mem_cycleFactorsFinset hc hd hd' (le_antisymm h3 h4)
    rw [this]
    exact h1 (Or.inl hhx)

/-- **A fixed point on each cycle.** Let `d ∈ H` be a cycle of `c` of prime length whose support is
invariant under `H`. If this length is more than twice the size of every orbit of `A`, then `A`
fixes a point moved by `d`. -/
private theorem IsProd.exists_fixed_mem_support {A H : Subgroup (Perm α)} {c : Perm α}
    (hP : IsProd A H c) {n : ℕ} (hn : ∀ x : α, (orbit A x).ncard ≤ n) {d : Perm α} (hdH : d ∈ H)
    (hd : d ∈ c.cycleFactorsFinset) (hp : d.support.card.Prime) (hnp : 2 * n < d.support.card)
    (hinv : ∀ h ∈ H, ∀ x ∈ d.support, h x ∈ d.support) : ∃ x ∈ d.support, x ∈ fixedPoints A α := by
  have hdc : d.IsCycle := (mem_cycleFactorsFinset_iff.1 hd).1
  set p := d.support.card
  have : Fact p.Prime := ⟨hp⟩
  have hord : orderOf d = p := hdc.orderOf
  obtain ⟨x₀, hx₀⟩ := hdc.nonempty_support
  let e : ZMod p → α := fun i => (d ^ i.val) x₀
  have hen : ∀ k : ℕ, e k = (d ^ k) x₀ := fun k => by
    simp only [e]
    rw [ZMod.val_natCast, ← hord, pow_mod_orderOf]
  have headd : ∀ i : ZMod p, ∀ k : ℕ, e (i + k) = (d ^ k) (e i) := by
    intro i k
    rw [← ZMod.natCast_zmod_val i, ← Nat.cast_add, hen, hen, add_comm, pow_add, Perm.mul_apply]
  have hesupp : ∀ i, e i ∈ d.support := fun i => by
    simp only [e]; rwa [pow_apply_mem_support]
  have hesurj : ∀ y ∈ d.support, ∃ i, e i = y := by
    intro y hy
    obtain ⟨k, hk⟩ := hdc.exists_pow_eq (mem_support.1 hx₀) (mem_support.1 hy)
    exact ⟨k, by rw [hen, hk]⟩
  have heinj : Function.Injective e := by
    have h1 : univ.image e = d.support := by
      ext y
      constructor
      · intro hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
        exact hesupp i
      · intro hy
        obtain ⟨i, rfl⟩ := hesurj y hy
        exact Finset.mem_image_of_mem _ (mem_univ i)
    rw [← Set.injOn_univ, ← Finset.coe_univ, ← Finset.card_image_iff, h1, card_univ, ZMod.card]
  -- the action of a subgroup on the support, read on residues
  let pull : Subgroup (Perm α) → Subgroup (Perm (ZMod p)) := fun K =>
    { carrier := {σ | ∃ h ∈ K, ∀ i, e (σ i) = h (e i)}
      mul_mem' := by
        rintro σ τ ⟨h, hh, hσ⟩ ⟨k, hk, hτ⟩
        exact ⟨h * k, K.mul_mem hh hk, fun i => by rw [Perm.mul_apply, hσ, hτ, Perm.mul_apply]⟩
      one_mem' := ⟨1, K.one_mem, fun i => rfl⟩
      inv_mem' := by
        rintro σ ⟨h, hh, hσ⟩
        refine ⟨h⁻¹, K.inv_mem hh, fun i => ?_⟩
        rw [eq_comm, Perm.inv_eq_iff_eq, ← hσ]
        simp }
  have hlift : ∀ K : Subgroup (Perm α), K ≤ H → ∀ h ∈ K, ∃ σ ∈ pull K, ∀ i, e (σ i) = h (e i) := by
    intro K hK h hh
    have h1 : ∀ i, ∃ j, e j = h (e i) := fun i => hesurj _ (hinv h (hK hh) _ (hesupp i))
    choose f hf using h1
    have hfinj : Function.Injective f := fun i j hij =>
      heinj (h.injective (by rw [← hf, ← hf, hij]))
    let σ : Perm (ZMod p) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hfinj)
    exact ⟨σ, ⟨h, hh, hf⟩, hf⟩
  obtain ⟨z, hz⟩ := exists_fixed_point (X := pull H) (Y := pull A)
    (by
      rintro σ ⟨h, hh, hσ⟩
      exact ⟨h, hP.le hh, hσ⟩)
    (fun k => ⟨d ^ k.val, H.pow_mem hdH _, fun i => by
      rw [← headd, ZMod.natCast_zmod_val]; rfl⟩)
    (by
      rintro x ⟨h, hh, hx⟩
      obtain ⟨a, ha, k, hk⟩ := hP.right h hh
      obtain ⟨σ, hσ, hσa⟩ := hlift A hP.le a ha
      obtain ⟨n, hn⟩ := exists_pow_eq_zpow c k
      refine ⟨σ, hσ, n, fun i => heinj ?_⟩
      rw [hx, headd, hσa, hk, Perm.mul_apply, ← hn, ← hσa]
      exact pow_eq_of_mem_support hd (hesupp _) n)
    (fun z => by
      have h1 : e '' (orbit (pull A) z) ⊆ orbit A (e z) := by
        rintro _ ⟨y, hy, rfl⟩
        obtain ⟨σ, ⟨a, ha, hσ⟩, rfl⟩ := mem_orbit_perm.1 hy
        exact mem_orbit_perm.2 ⟨a, ha, (hσ z).symm⟩
      have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
      rw [Set.ncard_image_of_injective _ heinj] at h2
      have h3 := hn (e z)
      omega)
  refine ⟨e z, hesupp z, mem_fixedPoints_perm.2 fun a ha => ?_⟩
  obtain ⟨σ, hσ, hσa⟩ := hlift A hP.le a ha
  rw [← hσa, hz σ hσ]

private theorem ncard_compl_support_add (c : Perm α) :
    ((c.support : Set α)ᶜ).ncard + c.support.card = Fintype.card α := by
  rw [← Set.ncard_coe_finset, add_comm, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card]

/-- The number of fixed points of `A` on a cycle of `c` is zero or divides the length of the
cycle. -/
private theorem IsProd.ncard_fixedPoints_inter_dvd {A H : Subgroup (Perm α)} {c : Perm α}
    (hP : IsProd A H c) {d : Perm α} (hd : d ∈ c.cycleFactorsFinset) :
    fixedPoints A α ∩ d.support = ∅ ∨ (fixedPoints A α ∩ d.support).ncard ∣ d.support.card := by
  rcases Set.eq_empty_or_nonempty (fixedPoints A α ∩ (d.support : Set α)) with h | ⟨x₀, hx₀, hx₀d⟩
  · exact Or.inl h
  right
  have hdc : d.IsCycle := (mem_cycleFactorsFinset_iff.1 hd).1
  set Fd : Set α := fixedPoints A α ∩ (d.support : Set α)
  have hx₀' : d x₀ ≠ x₀ := mem_support.1 (Finset.mem_coe.1 hx₀d)
  have key : ∀ k : ℕ, (d ^ k) x₀ ∈ fixedPoints A α → ∀ x ∈ Fd, (d ^ k) x ∈ Fd := by
    rintro k hk x ⟨hxA, hxd⟩
    refine ⟨mem_fixedPoints_perm.2 fun a ha => ?_,
      Finset.mem_coe.2 (pow_apply_mem_support.2 (Finset.mem_coe.1 hxd))⟩
    obtain ⟨a', ha', j, hj⟩ := hP.right ((c ^ k)⁻¹ * a * c ^ k)
      (H.mul_mem (H.mul_mem (H.inv_mem (H.pow_mem hP.mem k)) (hP.le ha)) (H.pow_mem hP.mem k))
    obtain ⟨n, hn⟩ := exists_pow_eq_zpow c j
    rw [← hn] at hj
    have h1 : ((c ^ k)⁻¹ * a * c ^ k) x₀ = x₀ := by
      rw [Perm.mul_apply, Perm.mul_apply, pow_eq_of_mem_support hd (Finset.mem_coe.1 hx₀d),
        mem_fixedPoints_perm.1 hk a ha, ← pow_eq_of_mem_support hd (Finset.mem_coe.1 hx₀d)]
      simp
    rw [hj, Perm.mul_apply, mem_fixedPoints_perm.1 hx₀ a' ha',
      pow_eq_of_mem_support hd (Finset.mem_coe.1 hx₀d)] at h1
    have h2 : d ^ n = 1 := hdc.pow_eq_one_iff.2 ⟨x₀, hx₀', h1⟩
    have h3 : ((c ^ k)⁻¹ * a * c ^ k) x = x := by
      rw [hj, Perm.mul_apply, mem_fixedPoints_perm.1 hxA a' ha',
        pow_eq_of_mem_support hd (Finset.mem_coe.1 hxd), h2, Perm.one_apply]
    rw [Perm.mul_apply, Perm.mul_apply, Perm.inv_eq_iff_eq,
      pow_eq_of_mem_support hd (Finset.mem_coe.1 hxd)] at h3
    exact h3
  let J : Subgroup (Perm α) := Subgroup.zpowers d ⊓ MulAction.stabilizer (Perm α) Fd
  have hJ : (fun g : Perm α => g x₀) '' (J : Set (Perm α)) = Fd := by
    ext x
    constructor
    · rintro ⟨g, ⟨_, hg⟩, rfl⟩
      have h1 : g '' Fd = Fd := hg
      exact h1 ▸ Set.mem_image_of_mem g ⟨hx₀, hx₀d⟩
    · intro hx
      obtain ⟨k, hk⟩ := hdc.exists_pow_eq hx₀' (mem_support.1 (Finset.mem_coe.1 hx.2))
      refine ⟨d ^ k, ⟨⟨k, by simp⟩, ?_⟩, hk⟩
      change (d ^ k) '' Fd = Fd
      refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
      · rintro _ ⟨y, hy, rfl⟩
        exact key k (hk ▸ hx.1) y hy
      · rw [Set.ncard_image_of_injective _ (d ^ k).injective]
  have hinj : Set.InjOn (fun g : Perm α => g x₀) (J : Set (Perm α)) := by
    rintro g ⟨hg, _⟩ g' ⟨hg', _⟩ hgg
    obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2
      ((Subgroup.zpowers d).mul_mem ((Subgroup.zpowers d).inv_mem hg) hg'))
    have h1 : d ^ n = 1 := hdc.pow_eq_one_iff.2 ⟨x₀, hx₀', by
      rw [hn, Perm.mul_apply, Perm.inv_eq_iff_eq]; exact hgg.symm⟩
    rw [h1] at hn
    exact (inv_mul_eq_one.1 hn.symm)
  rw [← hJ, hinj.ncard_image, ← hdc.orderOf, ← Nat.card_zpowers,
    ← Nat.card_coe_set_eq]
  exact Subgroup.card_dvd_of_le inf_le_left

/-- A nontrivial `A` satisfying `CycPerm` fixes at most `card α / 3 + 1` points, if `card α` or
`card α - 1` is an odd number that is at least three. -/
private theorem CycPerm.three_mul_ncard_fixedPoints_le {A : Subgroup (Perm α)} (hA : CycPerm A)
    (hA1 : A ≠ ⊥) {l : ℕ} (hl : Odd l) (hl3 : 3 ≤ l) (hlm : l ≤ Fintype.card α)
    (hml : Fintype.card α ≤ l + 1) :
    3 * (fixedPoints A α).ncard ≤ Fintype.card α + 3 := by
  obtain ⟨c, H, hc, hP⟩ := hA {l} (by simpa using ⟨hl, hl3⟩) (by rwa [Multiset.sum_singleton])
  obtain ⟨hcc, hcl⟩ := isCycle_of_cycleType_eq hc
  have hcm : c ∈ c.cycleFactorsFinset := mem_cycleFactorsFinset_iff.2 ⟨hcc, fun _ _ => rfl⟩
  have hcompl := ncard_compl_support_add c
  have hsplit : (fixedPoints A α).ncard ≤ (fixedPoints A α ∩ (c.support : Set α)).ncard + 1 := by
    have h1 : fixedPoints A α ⊆
        (fixedPoints A α ∩ (c.support : Set α)) ∪ (c.support : Set α)ᶜ := fun x hx => by
      by_cases h : x ∈ (c.support : Set α)
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr h
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    have h3 := Set.ncard_union_le (fixedPoints A α ∩ (c.support : Set α)) (c.support : Set α)ᶜ
    omega
  rcases hP.ncard_fixedPoints_inter_dvd hcm with h | ⟨k, hk⟩
  · rw [h, Set.ncard_empty] at hsplit
    omega
  · rw [hcl] at hk
    have hk1 : k ≠ 1 := by
      rintro rfl
      apply hA1
      rw [Subgroup.eq_bot_iff_forall]
      intro a ha
      have h1 : (c.support : Set α) ⊆ fixedPoints A α := by
        have h2 : fixedPoints A α ∩ (c.support : Set α) = c.support := by
          refine Set.eq_of_subset_of_ncard_le Set.inter_subset_right ?_ (Set.toFinite _)
          rw [Set.ncard_coe_finset, hcl, hk, mul_one]
        rw [← h2]; exact Set.inter_subset_left
      by_contra hne
      have h2 : a.support.card ≤ 1 := by
        rw [← Set.ncard_coe_finset]
        refine le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
          (by omega : ((c.support : Set α)ᶜ).ncard ≤ 1)
        intro x hx hxc
        exact (mem_support.1 (Finset.mem_coe.1 hx)) (mem_fixedPoints_perm.1 (h1 hxc) a ha)
      have h3 := two_le_card_support_of_ne_one hne
      omega
    have hk0 : k ≠ 0 := by rintro rfl; omega
    have hk2 : k ≠ 2 := by
      rintro rfl
      rw [hk] at hl
      exact (Nat.not_odd_iff_even.2 (even_two.mul_left _)) hl
    have : (fixedPoints A α ∩ (c.support : Set α)).ncard * 3 ≤ l := by
      rw [hk]; exact Nat.mul_le_mul_left _ (by omega)
    omega

/-- Let `A` satisfy `CycPerm` and have at least three fixed points, and let `q` be a prime larger
than their number `f`. If `l ≥ 3` is odd and `q + l` is the degree or one less, then `l` has a
divisor between `f - 2` and `f`. -/
private theorem CycPerm.exists_dvd {A : Subgroup (Perm α)} (hA : CycPerm A) {q l : ℕ} (hq : q.Prime)
    (hl : Odd l) (hl3 : 3 ≤ l) (hle : q + l ≤ Fintype.card α)
    (hge : Fintype.card α ≤ q + l + 1) (hfq : (fixedPoints A α).ncard < q)
    (hf : 3 ≤ (fixedPoints A α).ncard) :
    ∃ g, g ∣ l ∧ g ≤ (fixedPoints A α).ncard ∧ (fixedPoints A α).ncard ≤ g + 2 := by
  obtain ⟨c, H, hc, hP⟩ := hA (q ::ₘ {l})
    (by
      intro k hk
      rcases Multiset.mem_cons.1 hk with rfl | hk
      · exact ⟨hq.odd_of_ne_two (by omega), by omega⟩
      · rw [Multiset.mem_singleton.1 hk]; exact ⟨hl, hl3⟩)
    (by rwa [Multiset.sum_cons, Multiset.sum_singleton])
  obtain ⟨d, hd, hdq⟩ : ∃ d ∈ c.cycleFactorsFinset, d.support.card = q := by
    have h1 : q ∈ c.cycleType := by rw [hc]; exact Multiset.mem_cons_self _ _
    rw [cycleType_def] at h1
    obtain ⟨d, hd, h⟩ := Multiset.mem_map.1 h1
    exact ⟨d, hd, h⟩
  have hdc : d.IsCycle := (mem_cycleFactorsFinset_iff.1 hd).1
  set r := c * d⁻¹ with hr
  have hrt : r.cycleType = {l} := by
    rw [hr, cycleType_mul_inv_mem_cycleFactorsFinset_eq_sub hd, hc, hdc.cycleType, hdq,
      Multiset.sub_singleton, Multiset.erase_cons_head]
  obtain ⟨hrc, hrl⟩ := isCycle_of_cycleType_eq hrt
  have hdisj := disjoint_mul_inv_of_mem_cycleFactorsFinset hd
  have hrm : r ∈ c.cycleFactorsFinset := by
    have h1 : r ∈ r.cycleFactorsFinset := mem_cycleFactorsFinset_iff.2 ⟨hrc, fun _ _ => rfl⟩
    rw [hr, cycleFactorsFinset_mul_inv_mem_eq_sdiff hd] at h1
    exact (Finset.mem_sdiff.1 h1).1
  have hsupp : c.support = d.support ∪ r.support := by
    have : c = r * d := by rw [hr]; group
    rw [this, hdisj.support_mul, Finset.union_comm]
  have hcsupp : c.support.card = q + l := by
    rw [← sum_cycleType, hc, Multiset.sum_cons, Multiset.sum_singleton]
  have hcompl := ncard_compl_support_add c
  have hsplit : (fixedPoints A α).ncard ≤ (fixedPoints A α ∩ (d.support : Set α)).ncard +
      (fixedPoints A α ∩ (r.support : Set α)).ncard + 1 := by
    have h1 : fixedPoints A α ⊆ ((fixedPoints A α ∩ (d.support : Set α)) ∪
        (fixedPoints A α ∩ (r.support : Set α))) ∪ (c.support : Set α)ᶜ := fun x hx => by
      by_cases h : x ∈ c.support
      · rw [hsupp, Finset.mem_union] at h
        rcases h with h | h
        · exact Or.inl (Or.inl ⟨hx, h⟩)
        · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inr h
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    have h3 := Set.ncard_union_le ((fixedPoints A α ∩ (d.support : Set α)) ∪
      (fixedPoints A α ∩ (r.support : Set α))) (c.support : Set α)ᶜ
    have h4 := Set.ncard_union_le (fixedPoints A α ∩ (d.support : Set α))
      (fixedPoints A α ∩ (r.support : Set α))
    omega
  have hd1 : (fixedPoints A α ∩ (d.support : Set α)).ncard ≤ 1 := by
    rcases hP.ncard_fixedPoints_inter_dvd hd with h | h
    · rw [h, Set.ncard_empty]; exact zero_le_one
    · rw [hdq] at h
      rcases (Nat.dvd_prime hq).1 h with h | h
      · exact h.le
      · have := Set.ncard_le_ncard
          (Set.inter_subset_left (s := fixedPoints A α) (t := (d.support : Set α))) (Set.toFinite _)
        omega
  rcases hP.ncard_fixedPoints_inter_dvd hrm with h | h
  · rw [h, Set.ncard_empty] at hsplit
    omega
  · rw [hrl] at h
    exact ⟨_, h, Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _), by omega⟩

/-- **Few fixed points.** If `A` satisfies `CycPerm` and has `f ≥ 3` fixed points, there are no
three primes strictly between `f` and `2 * f` that are at most the degree minus four. -/
private theorem CycPerm.false_of_three_primes {A : Subgroup (Perm α)} (hA : CycPerm A)
    {q₁ q₂ q₃ : ℕ} (h₁ : q₁.Prime) (h₂ : q₂.Prime) (h₃ : q₃.Prime) (h₁₂ : q₁ < q₂) (h₂₃ : q₂ < q₃)
    (hf₁ : (fixedPoints A α).ncard < q₁) (hf₃ : q₃ < 2 * (fixedPoints A α).ncard)
    (hf : 3 ≤ (fixedPoints A α).ncard) (hm : q₃ + 4 ≤ Fintype.card α) : False := by
  have hodd : ∀ q : ℕ, q.Prime → (fixedPoints A α).ncard < q → q % 2 = 1 := fun q hq h =>
    Nat.odd_iff.1 (hq.odd_of_ne_two (by omega))
  have o₁ := hodd q₁ h₁ hf₁
  have o₂ := hodd q₂ h₂ (by omega)
  have o₃ := hodd q₃ h₃ (by omega)
  set f := (fixedPoints A α).ncard
  set M := Fintype.card α - Fintype.card α % 2 with hM
  have key : ∀ q : ℕ, q.Prime → f < q → q % 2 = 1 → q ≤ q₃ →
      ∃ g, g ∣ M - q ∧ g ≤ f ∧ f ≤ g + 2 ∧ g % 2 = 1 := by
    intro q hq hfq hqo hqq
    obtain ⟨g, hg, h1, h2⟩ := hA.exists_dvd hq (l := M - q)
      (Nat.odd_iff.2 (by omega)) (by omega) (by omega) (by omega) hfq hf
    refine ⟨g, hg, h1, h2, Nat.odd_iff.1 (Odd.of_dvd_nat (Nat.odd_iff.2 ?_) hg)⟩
    omega
  -- two primes with the same divisor are far apart
  have far : ∀ q q' g : ℕ, q < q' → q' ≤ q₃ → f < q → q % 2 = 1 → q' % 2 = 1 → g ∣ M - q →
      g ∣ M - q' → f ≤ g + 2 → g % 2 = 1 → False := by
    intro q q' g hqq hq' hfq ho ho' hg hg' hfg hgo
    have h1 : g ∣ q' - q := by
      have := Nat.dvd_sub hg hg'
      rwa [show M - q - (M - q') = q' - q by omega] at this
    have h2 : 2 * g ∣ q' - q := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (Nat.coprime_two_left.2 (Nat.odd_iff.2 hgo)) (by omega) h1
    have h3 := Nat.le_of_dvd (by omega) h2
    omega
  obtain ⟨g₁, d₁, l₁, u₁, p₁⟩ := key q₁ h₁ hf₁ o₁ (by omega)
  obtain ⟨g₂, d₂, l₂, u₂, p₂⟩ := key q₂ h₂ (by omega) o₂ (by omega)
  obtain ⟨g₃, d₃, l₃, u₃, p₃⟩ := key q₃ h₃ (by omega) o₃ le_rfl
  by_cases e₁₂ : g₁ = g₂
  · subst e₁₂
    exact far q₁ q₂ g₁ h₁₂ (by omega) hf₁ o₁ o₂ d₁ d₂ u₁ p₁
  by_cases e₂₃ : g₂ = g₃
  · subst e₂₃
    exact far q₂ q₃ g₂ h₂₃ le_rfl (by omega) o₂ o₃ d₂ d₃ u₂ p₂
  have e₁₃ : g₁ = g₃ := by omega
  subst e₁₃
  exact far q₁ q₃ g₁ (by omega) le_rfl hf₁ o₁ o₃ d₁ d₃ u₁ p₁

end Orbits

/-! ### Primes in intervals -/

section Primes

open Filter

/-- For fixed `0 < a < b` there is a prime strictly between `a * m` and `b * m` for all large
`m`. -/
private theorem eventually_exists_prime {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ m : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ a * m < p ∧ (p : ℝ) < b * m := by
  have hε : 0 < (b - a) / (2 * a) := div_pos (sub_pos.2 hab) (by positivity)
  have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ha
  filter_upwards [h1.eventually (Nat.eventually_exists_prime_mem_Ioc hε), eventually_gt_atTop 0]
    with m ⟨p, hp, hlo, hhi⟩ hm
  refine ⟨p, hp, hlo, hhi.trans_lt ?_⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (1 + (b - a) / (2 * a)) * (a * m) = (a + b) / 2 * m := by field_simp; ring
  rw [h2]
  exact mul_lt_mul_of_pos_right (by linarith) hm'

/-- For fixed `0 < a < b` and `t`, once `m` is large there are `t` primes strictly between `a * m`
and `b * m`, any two of which differ by at least three. -/
private theorem eventually_exists_primes (t : ℕ) : ∀ {a b : ℝ}, 0 < a → a < b →
    ∀ᶠ m : ℕ in atTop, ∃ S : Finset ℕ, S.card = t ∧
      (∀ p ∈ S, p.Prime ∧ a * m < p ∧ (p : ℝ) < b * m) ∧
      ∀ p ∈ S, ∀ p' ∈ S, p ≤ p' + 2 → p' ≤ p + 2 → p = p' := by
  induction t with
  | zero => intro a b _ _; exact Eventually.of_forall fun m => ⟨∅, by simp⟩
  | succ t ih =>
    intro a b ha hab
    have h3 : ∀ᶠ m : ℕ in atTop, 2 < (b - a) / 3 * (m : ℝ) :=
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop
        (by linarith : 0 < (b - a) / 3)).eventually_gt_atTop 2
    filter_upwards [ih ha (by linarith : a < (2 * a + b) / 3),
      eventually_exists_prime (by linarith : 0 < (a + 2 * b) / 3)
        (by linarith : (a + 2 * b) / 3 < b), h3] with m ⟨S, hSt, hS, hgap⟩ ⟨q, hq, hqa, hqb⟩ hm
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hfar : ∀ p ∈ S, p + 2 < q := by
      intro p hp
      have h4 := (hS p hp).2.2
      have : ((p + 2 : ℕ) : ℝ) < q := by push_cast; nlinarith
      exact_mod_cast this
    refine ⟨insert q S, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem (fun h => by have := hfar q h; omega), hSt]
    · intro p hp
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact ⟨hq, by nlinarith, hqb⟩
      · obtain ⟨h5, h6, h7⟩ := hS p hp
        exact ⟨h5, h6, h7.trans_le (by nlinarith)⟩
    · intro p hp p' hp' h5 h6
      rcases Finset.mem_insert.1 hp with h | hpS
      · rcases Finset.mem_insert.1 hp' with h' | hpS'
        · rw [h, h']
        · have := hfar p' hpS'; omega
      · rcases Finset.mem_insert.1 hp' with h' | hpS'
        · have := hfar p hpS; omega
        · exact hgap p hpS p' hpS' h5 h6

end Primes

/-! ### The theorem -/

section Assembly

open Finset Equiv Equiv.Perm Filter MulAction

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem even_sum_add_card {s : Multiset ℕ} (hs : ∀ k ∈ s, Odd k ∧ 3 ≤ k) :
    Even (s.sum + Multiset.card s) := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have h1 := ih fun k hk => hs k (Multiset.mem_cons_of_mem hk)
    have h2 := (hs a (Multiset.mem_cons_self a s)).1
    rw [Multiset.sum_cons, Multiset.card_cons]
    rw [Nat.even_iff] at h1 ⊢
    rw [Nat.odd_iff] at h2
    omega

private theorem IsGPermutable.cycPerm {A : Subgroup (alternatingGroup α)} (hA : IsGPermutable A) :
    CycPerm (A.map (alternatingGroup α).subtype) := by
  intro s hs hsum
  obtain ⟨c, hc⟩ := (exists_with_cycleType_iff α (m := s)).2
    ⟨hsum, fun k hk => by have := (hs k hk).2; omega⟩
  obtain ⟨c', hc', H, hP⟩ := hA.exists_isProd (c := c) (by
    rw [mem_alternatingGroup, sign_of_cycleType, hc, (even_sum_add_card hs).neg_one_pow])
  exact ⟨c', H, hc'.trans hc, hP⟩

/-- If every cycle of `c` contains a fixed point of `A`, then `A` has at least as many fixed points
as `c` has cycles. -/
private theorem card_le_ncard_fixedPoints {A : Subgroup (Perm α)} {c : Perm α} {S : Finset ℕ}
    (hc : c.cycleType = S.val)
    (h : ∀ d ∈ c.cycleFactorsFinset, ∃ x ∈ d.support, x ∈ fixedPoints A α) :
    S.card ≤ (fixedPoints A α).ncard := by
  classical
  have h1 : S.card = c.cycleFactorsFinset.card := by
    have := congrArg Multiset.card hc
    rw [cycleType_def, Multiset.card_map] at this
    exact this.symm
  rw [h1]
  rcases c.cycleFactorsFinset.eq_empty_or_nonempty with h0 | ⟨d₀, hd₀⟩
  · rw [h0]; exact Nat.zero_le _
  have : Nonempty α := ⟨(h d₀ hd₀).choose⟩
  choose! f hf hfA using h
  have h2 : Set.InjOn f (c.cycleFactorsFinset : Set (Perm α)) := by
    intro d hd d' hd' hdd
    by_contra hne
    have h3 := (cycleFactorsFinset_pairwise_disjoint c hd hd' hne).disjoint_support
    exact Finset.disjoint_left.1 h3 (hf d hd) (hdd ▸ hf d' hd')
  rw [← Finset.card_image_of_injOn h2, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  intro x hx
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
  exact hfA d hd

omit [DecidableEq α] in
/-- If a set of `k ≤ card α / 2` points is invariant under `A`, all orbits of `A` have at most
`card α - k` points. -/
private theorem ncard_orbit_le_of_invariant {A : Subgroup (Perm α)} {K : Set α}
    (hK : ∀ a ∈ A, a '' K = K) {k : ℕ} (hk : K.ncard = k) (hk2 : 2 * k ≤ Fintype.card α) (x : α) :
    (orbit A x).ncard ≤ Fintype.card α - k := by
  have h1 := Set.ncard_add_ncard_compl K
  rw [Nat.card_eq_fintype_card, hk] at h1
  by_cases hx : x ∈ K
  · have h2 : orbit A x ⊆ K := by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := mem_orbit_perm.1 hy
      exact hK a ha ▸ Set.mem_image_of_mem a hx
    have := Set.ncard_le_ncard h2 (Set.toFinite _)
    omega
  · have h2 : orbit A x ⊆ Kᶜ := by
      intro y hy h
      obtain ⟨a, ha, rfl⟩ := mem_orbit_perm.1 hy
      rw [← hK a ha] at h
      obtain ⟨y, hy, hyx⟩ := h
      exact hx (a.injective hyx ▸ hy)
    have := Set.ncard_le_ncard h2 (Set.toFinite _)
    omega

/-- **Permutable subgroups of large alternating groups are trivial or the whole group.** There is a
natural number $n$ such that, for all $m > n$, a subgroup of the alternating group $A_m$ is
$A_m$-permutable only if it is trivial or equal to $A_m$. A subgroup $A$ of a group $G$ is
$G$-permutable if each subgroup $B$ of $G$ has a conjugate $C = xBx^{-1}$, with $x \in G$, for which
the sets of products $AC$ and $CA$ are equal.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Problem 17.37 (A. F. Vasil'ev, A. N. Skiba)
(not read; unverified); resolution: N. Yang and A. Galt, Bull. Malays. Math. Sci. Soc. (2) 46
(2023), no. 5, Paper no. 177, as stated in S. Zhang, Ordinary G-permutable subgroups of finite
simple groups, preprint, arXiv:2610.12329 (2026), Introduction (not read; unverified). -/
public theorem alternatingGroupNoProperPermutableSubgroups_holds :
    alternatingGroupNoProperPermutableSubgroups := by
  -- three primes between `f` and `2 * f`
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1
    ((eventually_exists_prime (a := 1.1) (b := 1.3) (by norm_num) (by norm_num)).and
    ((eventually_exists_prime (a := 1.4) (b := 1.6) (by norm_num) (by norm_num)).and
    (eventually_exists_prime (a := 1.7) (b := 1.9) (by norm_num) (by norm_num))))
  set t : ℕ := K₀ + 3 with ht
  set T : ℕ := 4 * t with hT
  have hT12 : (12 : ℝ) ≤ T := by
    have : 12 ≤ T := by omega
    exact_mod_cast this
  have hT0 : (0 : ℝ) < T := by linarith
  have hTt : (T : ℝ) = 4 * t := by rw [hT]; push_cast; ring
  have ht0 : (0 : ℝ) < t := by linarith
  set a₀ : ℝ := 1 / (4 * (T + 1)) with ha₀
  have ha₀0 : 0 < a₀ := by positivity
  have ha₀1 : a₀ < 1 / 50 := by
    rw [ha₀, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hbig : ∀ C : ℝ, ∀ᶠ m : ℕ in atTop, C < (m : ℝ) := fun C =>
    tendsto_natCast_atTop_atTop.eventually_gt_atTop C
  have hev : ∀ᶠ m : ℕ in atTop, ∀ A : Subgroup (alternatingGroup (Fin m)),
      IsGPermutable A → A = ⊥ ∨ A = ⊤ := by
    filter_upwards [hbig 1000, hbig (100 * T),
      eventually_exists_prime (a := 0.6) (b := 0.7) (by norm_num) (by norm_num),
      eventually_exists_prime (a := 0.8) (b := 0.9) (by norm_num) (by norm_num),
      eventually_exists_prime (a := 0.7) (b := 0.8) (by norm_num) (by norm_num),
      eventually_exists_prime (a := 1 - a₀) (b := 1) (by linarith) (by linarith),
      eventually_exists_prime (a := a₀) (b := 2 * a₀) ha₀0 (by linarith),
      eventually_exists_primes T (a := 1 / (T + 1)) (b := 1 / T) (by positivity)
        (one_div_lt_one_div_of_lt hT0 (by linarith)),
      eventually_exists_primes t (a := 3 / T) (b := 4 / T) (by positivity) (by gcongr; norm_num),
      eventually_exists_prime (a := 1.5 / T) (b := 2 / T) (by positivity) (by gcongr; norm_num)]
      with m hm hmT ⟨p₁, hp₁, hp₁a, hp₁b⟩ ⟨p₂, hp₂, hp₂a, hp₂b⟩ ⟨p₃, hp₃, hp₃a, hp₃b⟩
        ⟨p₄, hp₄, hp₄a, hp₄b⟩ ⟨q₀, hq₀, hq₀a, hq₀b⟩ ⟨S, hSt, hS, hSgap⟩ ⟨S', hS't, hS', _⟩
        ⟨q₁, hq₁, hq₁a, hq₁b⟩
    intro A hA
    by_contra! hAne
    obtain ⟨hA1, hA2⟩ := hAne
    set A' := A.map (alternatingGroup (Fin m)).subtype with hA'
    have hcyc : CycPerm A' := hA.cycPerm
    have hcard : Fintype.card (Fin m) = m := Fintype.card_fin m
    have hm1000 : 1000 < m := by exact_mod_cast hm
    -- `A` is intransitive
    obtain ⟨u, v, huv⟩ : ∃ u v : Fin m, v ∉ orbit A' u := by
      by_contra! htr
      have h1 := hcyc.alternatingGroup_le htr hp₁ hp₂ (by
          rintro rfl; linarith) (by
          rw [hcard]; exact_mod_cast (by push_cast; linarith : (m : ℝ) < (2 * p₁ : ℕ))) (by
          rw [hcard]; exact_mod_cast (by push_cast; linarith : (m : ℝ) < (2 * p₂ : ℕ))) (by
          rw [hcard]; exact_mod_cast (by push_cast; linarith : ((p₁ + 3 : ℕ) : ℝ) ≤ m)) (by
          rw [hcard]; exact_mod_cast (by push_cast; linarith : ((p₂ + 3 : ℕ) : ℝ) ≤ m))
      apply hA2
      rw [eq_top_iff]
      intro g _
      obtain ⟨a, ha, hag⟩ := h1 g.2
      have : a = g := Subtype.ext hag
      exact this ▸ ha
    -- all orbits have at most about two thirds of the points
    obtain ⟨K, hKk, hK⟩ := hA.exists_invariant (k := m / 3) (by omega) (by omega) (by omega)
      (by omega) huv
    have hn₂ : ∀ x : Fin m, (orbit A' x).ncard ≤ m - m / 3 := fun x => by
      have := ncard_orbit_le_of_invariant hK hKk (by omega) x
      rwa [hcard] at this
    have h3a : 7 * m < 10 * p₃ := by
      exact_mod_cast (by push_cast; linarith : ((7 * m : ℕ) : ℝ) < (10 * p₃ : ℕ))
    have h3b : 10 * p₃ < 8 * m := by
      exact_mod_cast (by push_cast; linarith : ((10 * p₃ : ℕ) : ℝ) < (8 * m : ℕ))
    have hm0 : (0 : ℝ) < m := by linarith
    have ham : a₀ * m < 1 / 50 * m := mul_lt_mul_of_pos_right ha₀1 hm0
    have h4a : 98 * m < 100 * p₄ := by
      exact_mod_cast (by push_cast; linarith : ((98 * m : ℕ) : ℝ) < (100 * p₄ : ℕ))
    have h4b : p₄ < m := by exact_mod_cast (by linarith : (p₄ : ℝ) < m)
    have h4c : m < p₄ + q₀ := by
      exact_mod_cast (by push_cast; linarith : (m : ℝ) < (p₄ + q₀ : ℕ))
    have h0b : 25 * q₀ < m := by
      exact_mod_cast (by push_cast; linarith : ((25 * q₀ : ℕ) : ℝ) < m)
    have hq₀2 : q₀ ≠ 2 := by
      rintro rfl
      have : a₀ * (4 * (T + 1)) = 1 := by rw [ha₀]; field_simp
      have h1 : a₀ * m > 2 := by
        have h2 : (4 * (T + 1) : ℝ) * 2 < m := by linarith
        nlinarith
      push_cast at hq₀a
      linarith
    -- no `q₀`-cycles in `A`
    have hnocyc := hcyc.support_card_ne hn₂ hp₄ hq₀ hp₃ (by omega) (by omega)
      (by rw [hcard]; omega) (by rw [hcard]; exact h4c) (by omega) (by omega)
    -- all orbits are small
    have hSsum : ∑ p ∈ S, p ≤ m := by
      have h1 : ∑ p ∈ S, (p : ℝ) ≤ S.card • (1 / (T : ℝ) * m) :=
        Finset.sum_le_card_nsmul _ _ _ fun p hp => (hS p hp).2.2.le
      rw [hSt, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hT0.ne', one_mul] at h1
      exact_mod_cast (by push_cast; exact h1 : ((∑ p ∈ S, p : ℕ) : ℝ) ≤ m)
    have hSr : ∀ p ∈ S, m < (∑ p ∈ S, p) + p := by
      intro p hp
      have h1 : S.card • (1 / ((T : ℝ) + 1) * m) ≤ ∑ p ∈ S, (p : ℝ) :=
        Finset.card_nsmul_le_sum _ _ _ fun p hp => (hS p hp).2.1.le
      rw [hSt, nsmul_eq_mul] at h1
      have h2 := (hS p hp).2.1
      have h3 : (T : ℝ) * (1 / ((T : ℝ) + 1) * m) + 1 / ((T : ℝ) + 1) * m = m := by
        field_simp
      exact_mod_cast (by push_cast; linarith : (m : ℝ) < (((∑ p ∈ S, p) + p : ℕ) : ℝ))
    have hSq : ∀ p ∈ S, q₀ < p := by
      intro p hp
      have h1 := (hS p hp).2.1
      have h2 : 2 * a₀ * m ≤ 1 / ((T : ℝ) + 1) * m := by
        have : 2 * a₀ = 1 / 2 * (1 / ((T : ℝ) + 1)) := by rw [ha₀]; field_simp; norm_num
        rw [this]
        have : 0 ≤ 1 / ((T : ℝ) + 1) * m := by positivity
        linarith
      exact_mod_cast (by linarith : (q₀ : ℝ) < p)
    obtain ⟨c, H, hc, hP⟩ := hcyc S.val (fun p hp => by
        have h1 := hSq p hp
        have h2 := hq₀.two_le
        exact ⟨(hS p hp).1.odd_of_ne_two (by omega), by omega⟩)
      (by rw [hcard, Finset.sum_val]; exact hSsum)
    have hn₁ : ∀ x : Fin m, (orbit A' x).ncard ≤ m / T + 2 :=
      hP.ncard_orbit_le (S := S) (Finset.card_pos.1 (by omega)) (fun p hp => (hS p hp).1) hc hSgap
        (fun p hp => by rw [hcard]; exact hSr p hp) hq₀ hq₀2 hSq hnocyc
        (fun p hp => by
          have h1 : p * T ≤ m := by
            have h2 := (hS p hp).2.2
            rw [one_div_mul_eq_div, lt_div_iff₀ hT0] at h2
            exact_mod_cast h2.le
          have := (Nat.le_div_iff_mul_le (by omega)).2 h1
          omega)
    -- `A` has few fixed points
    have hft : (fixedPoints A' (Fin m)).ncard < t := by
      by_contra! hf
      obtain ⟨⟨r₁, hr₁, hr₁a, hr₁b⟩, ⟨r₂, hr₂, hr₂a, hr₂b⟩, ⟨r₃, hr₃, hr₃a, hr₃b⟩⟩ :=
        hK₀ (fixedPoints A' (Fin m)).ncard (by omega)
      have hf0 : (0 : ℝ) < (fixedPoints A' (Fin m)).ncard := by
        exact_mod_cast (by omega : 0 < (fixedPoints A' (Fin m)).ncard)
      have h3f : 3 * (fixedPoints A' (Fin m)).ncard ≤ m + 3 := by
        have := hcyc.three_mul_ncard_fixedPoints_le
          (by rwa [hA', Ne, Subgroup.map_eq_bot_iff_of_injective _ Subtype.val_injective])
          (l := m - (m + 1) % 2) (Nat.odd_iff.2 (by omega)) (by omega) (by rw [hcard]; omega)
          (by rw [hcard]; omega)
        rwa [hcard] at this
      have h1 : (fixedPoints A' (Fin m)).ncard < r₁ := by
        exact_mod_cast (by linarith : ((fixedPoints A' (Fin m)).ncard : ℝ) < r₁)
      have h2 : r₁ < r₂ := by exact_mod_cast (by linarith : (r₁ : ℝ) < r₂)
      have h3 : r₂ < r₃ := by exact_mod_cast (by linarith : (r₂ : ℝ) < r₃)
      have h4 : r₃ < 2 * (fixedPoints A' (Fin m)).ncard := by
        exact_mod_cast
          (by push_cast; linarith : (r₃ : ℝ) < (2 * (fixedPoints A' (Fin m)).ncard : ℕ))
      exact hcyc.false_of_three_primes hr₁ hr₂ hr₃ h2 h3 h1 h4 (by omega) (by rw [hcard]; omega)
    -- but a permutation with `t` long cycles gives `t` fixed points
    have hmT' : ((m / T : ℕ) : ℝ) ≤ m / T := Nat.cast_div_le
    have hmT2 : 100 < (m : ℝ) / T := by rwa [lt_div_iff₀ hT0]
    have hform : ∀ x : ℝ, x / T * m = x * (m / T) := fun x => by ring
    simp only [hform] at hS' hq₁a hq₁b
    have hS'q : ∀ p ∈ S', q₁ < p := fun p hp => by
      have h1 := (hS' p hp).2.1
      exact_mod_cast (by linarith : (q₁ : ℝ) < p)
    have hq₁3 : m / T + 2 < q₁ := by
      exact_mod_cast (by push_cast; linarith : ((m / T + 2 : ℕ) : ℝ) < q₁)
    have hq₁2 : 2 < q₁ := (Nat.le_add_left 2 _).trans_lt hq₁3
    have hS'2 : ∀ p ∈ S', 2 * (m / T + 2) < p := fun p hp => by
      have h1 := (hS' p hp).2.1
      exact_mod_cast (by push_cast; linarith : ((2 * (m / T + 2) : ℕ) : ℝ) < p)
    have hS'sum : ∑ p ∈ S', p ≤ m := by
      have h1 : ∑ p ∈ S', (p : ℝ) ≤ S'.card • (4 * ((m : ℝ) / T)) :=
        Finset.sum_le_card_nsmul _ _ _ fun p hp => (hS' p hp).2.2.le
      rw [hS't, nsmul_eq_mul, show (t : ℝ) * (4 * ((m : ℝ) / T)) = m by
        rw [hTt]; field_simp] at h1
      exact_mod_cast (by push_cast; exact h1 : ((∑ p ∈ S', p : ℕ) : ℝ) ≤ m)
    obtain ⟨c', H', hc', hP'⟩ := hcyc S'.val (fun p hp => by
        have h1 := hS'q p hp
        exact ⟨(hS' p hp).1.odd_of_ne_two (by omega), by omega⟩)
      (by rw [hcard, Finset.sum_val]; exact hS'sum)
    have hS'p : ∀ p ∈ S', p.Prime := fun p hp => (hS' p hp).1
    have := card_le_ncard_fixedPoints hc' fun d hd => by
      obtain ⟨_, hdS, hdH⟩ := mem_of_mem_cycleFactorsFinset hS'p hc' hP'.mem hd
      exact hP'.exists_fixed_mem_support hn₁ hdH hd (hS'p _ hdS) (hS'2 _ hdS)
        fun h hh x hx => hP'.apply_mem_support hS'p hc' hn₁ hq₁ hq₁2.ne' hq₁3 hS'q hd hh hx
    omega
  obtain ⟨n, hn⟩ := eventually_atTop.1 hev
  exact ⟨n, fun m hm => hn m hm.le⟩

end Assembly

end MathlibExt.GroupTheory.AlternatingGroupPermutableSubgroupsKourovka17Problem37Wanted
