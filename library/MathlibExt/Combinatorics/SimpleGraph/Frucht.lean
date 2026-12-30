/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section

namespace SimpleGraph

/-- Composition of graph automorphisms, matching permutation order:
`(a * b) x = a (b x)`. -/
instance {V : Type*} {G : SimpleGraph V} : Mul (G ≃g G) := ⟨fun a b => b.trans a⟩

/-- Identity automorphism. -/
instance {V : Type*} {G : SimpleGraph V} : One (G ≃g G) := ⟨RelIso.refl _⟩

/-- Inverse automorphism. -/
instance {V : Type*} {G : SimpleGraph V} : Inv (G ≃g G) := ⟨fun a => a.symm⟩

/-- Automorphisms of a graph form a group under composition. -/
instance instGroupIsoSelf {V : Type*} {G : SimpleGraph V} : Group (G ≃g G) where
  mul_assoc a b c := RelIso.ext fun x => rfl
  one_mul a := RelIso.ext fun x => rfl
  mul_one a := RelIso.ext fun x => rfl
  inv_mul_cancel a := RelIso.ext fun x => RelIso.symm_apply_apply a x

end SimpleGraph

section
namespace MathlibExt.Combinatorics.SimpleGraph.FruchtWanted

private def fruchtAdj (N : ℕ) {G : Type*} [Group G] [DecidableEq G] (e : G ≃ Fin N) :
    (G ⊕ (G × Fin N)) → (G ⊕ (G × Fin N)) → Prop
  | .inl x, .inl y => x ≠ y
  | .inl x, .inr (g, j) => e (g⁻¹ * x) ≤ j
  | .inr (g, j), .inl x => e (g⁻¹ * x) ≤ j
  | .inr (g, i), .inr (h, j) => g = h ∧ i ≠ j

private noncomputable def fruchtGraph (N : ℕ) {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) : SimpleGraph (G ⊕ (G × Fin N)) where
  Adj := fruchtAdj N e
  symm := Std.Symm.mk (fun a b h => by
    cases a with
    | inl x =>
      cases b with
      | inl y => exact Ne.symm h
      | inr p => obtain ⟨g, j⟩ := p; exact h
    | inr p =>
      obtain ⟨g, i⟩ := p
      cases b with
      | inl y => exact h
      | inr q => obtain ⟨h2, j⟩ := q; exact ⟨Eq.symm h.1, Ne.symm h.2⟩)
  loopless := Std.Irrefl.mk (fun a h => by
    cases a with
    | inl x => exact absurd rfl h
    | inr p => obtain ⟨g, j⟩ := p; exact absurd rfl h.2)

private noncomputable instance fruchtGraphDec (N : ℕ) {G : Type*} [Group G] [DecidableEq G]
    [Fintype G] (e : G ≃ Fin N) : DecidableRel (fruchtGraph N e).Adj :=
  Classical.decRel _

private theorem fruchtGraph_adj_inl_inl (N : ℕ) {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (x y : G) :
    (fruchtGraph N e).Adj (.inl x) (.inl y) ↔ x ≠ y := Iff.rfl

private theorem fruchtGraph_adj_inl_inr (N : ℕ) {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (x g : G) (j : Fin N) :
    (fruchtGraph N e).Adj (.inl x) (.inr (g, j)) ↔ e (g⁻¹ * x) ≤ j := Iff.rfl

private theorem fruchtGraph_adj_inr_inl (N : ℕ) {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (g x : G) (j : Fin N) :
    (fruchtGraph N e).Adj (.inr (g, j)) (.inl x) ↔ e (g⁻¹ * x) ≤ j := Iff.rfl

private theorem fruchtGraph_adj_inr_inr (N : ℕ) {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (g h : G) (i j : Fin N) :
    (fruchtGraph N e).Adj (.inr (g, i)) (.inr (h, j)) ↔ g = h ∧ i ≠ j := Iff.rfl

private def fruchtShift (N : ℕ) {G : Type*} [Group G] (a : G) :
    Equiv.Perm (G ⊕ (G × Fin N)) :=
  Equiv.sumCongr (Equiv.mulLeft a) (Equiv.prodCongr (Equiv.mulLeft a) (Equiv.refl (Fin N)))

private theorem fruchtShift_inl (N : ℕ) {G : Type*} [Group G] (a x : G) :
    fruchtShift N a (.inl x : G ⊕ (G × Fin N)) = .inl (a * x) := rfl

private theorem fruchtShift_inr (N : ℕ) {G : Type*} [Group G] (a g : G) (j : Fin N) :
    fruchtShift N a (.inr (g, j) : G ⊕ (G × Fin N)) = .inr (a * g, j) := rfl

private theorem fruchtShift_mul (N : ℕ) {G : Type*} [Group G] (a b : G) :
    fruchtShift N (a * b) = fruchtShift N a * fruchtShift N b := by
  apply Equiv.Perm.ext
  intro v
  cases v with
  | inl x =>
    change (.inl ((a * b) * x) : G ⊕ (G × Fin N)) = (fruchtShift N a * fruchtShift N b) _
    rw [Equiv.Perm.mul_apply, fruchtShift_inl, fruchtShift_inl, mul_assoc]
  | inr p =>
    obtain ⟨g, j⟩ := p
    change (.inr ((a * b) * g, j) : G ⊕ (G × Fin N)) = (fruchtShift N a * fruchtShift N b) _
    rw [Equiv.Perm.mul_apply, fruchtShift_inr, fruchtShift_inr, mul_assoc]

private theorem fruchtShift_adj (N : ℕ) {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (a : G) (v w : G ⊕ (G × Fin N)) :
    (fruchtGraph N e).Adj v w ↔
      (fruchtGraph N e).Adj (fruchtShift N a v) (fruchtShift N a w) := by
  rcases v with x | ⟨g, i⟩ <;> rcases w with y | ⟨h, j⟩ <;>
    simp [fruchtShift_inl, fruchtShift_inr, fruchtGraph_adj_inl_inl, fruchtGraph_adj_inl_inr,
      fruchtGraph_adj_inr_inl, fruchtGraph_adj_inr_inr, mul_inv_rev, mul_assoc]

private noncomputable def fruchtShiftIso (N : ℕ) {G : Type*} [Group G] [DecidableEq G]
    [Fintype G] (e : G ≃ Fin N) (a : G) :
    fruchtGraph N e ≃g fruchtGraph N e :=
  RelIso.mk (fruchtShift N a) (fun {v w} => (fruchtShift_adj N e a v w).symm)

private theorem card_filter_colour_le (N : ℕ) {G : Type*} [Group G] [Fintype G]
    (e : G ≃ Fin N) (g : G) (j : Fin N) :
    (Finset.univ.filter (fun x => e (g⁻¹ * x) ≤ j)).card = (j.val + 1) := by
  rw [← Fin.card_Iic j]
  exact Finset.card_equiv ((Equiv.mulLeft g⁻¹).trans e) fun x => by simp

private theorem fruchtGraph_degree_inr (N : ℕ) {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (g : G) (j : Fin N) :
    (fruchtGraph N e).degree (.inr (g, j)) = N + j.val := by
  have hneighbors : (fruchtGraph N e).neighborFinset (.inr (g, j)) =
      (Finset.univ.filter (fun x => e (g⁻¹ * x) ≤ j)).disjSum ({g} ×ˢ Finset.univ.erase j) := by
    ext (x | ⟨h, i⟩)
    · simp [fruchtGraph_adj_inr_inl]
    · simp only [SimpleGraph.mem_neighborFinset, fruchtGraph_adj_inr_inr, Finset.inr_mem_disjSum,
        Finset.mem_product, Finset.mem_singleton, Finset.mem_erase, Finset.mem_univ, and_true]
      exact and_congr eq_comm ne_comm
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hneighbors, Finset.card_disjSum,
    card_filter_colour_le, Finset.card_product, Finset.card_singleton, one_mul,
    Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  omega

private theorem fruchtGraph_degree_inl_ge (N : ℕ) {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (hN : 2 ≤ N) (x : G) :
    2 * N ≤ (fruchtGraph N e).degree (.inl x) := by
  have : NeZero N := (e x).neZero
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  -- Count all other left vertices and the top vertex of each right clique.
  let s := (Finset.univ.erase x).disjSum ((Finset.univ : Finset G) ×ˢ {(⊤ : Fin N)})
  have hsub : s ⊆ (fruchtGraph N e).neighborFinset (.inl x) := by
    rintro (y | ⟨g, j⟩)
    · simp [s, fruchtGraph_adj_inl_inl, ne_comm]
    · simp only [s, Finset.inr_mem_disjSum, Finset.mem_product, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset, fruchtGraph_adj_inl_inr]
      rintro ⟨_, rfl⟩
      exact le_top
  -- One clique also contributes its bottom vertex, distinct from its top since N ≥ 2.
  have hlt : s ⊂ (fruchtGraph N e).neighborFinset (.inl x) := by
    refine (Finset.ssubset_iff_of_subset hsub).mpr ⟨.inr (x * (e.symm ⊥)⁻¹, ⊥), ?_, ?_⟩
    · simp [fruchtGraph_adj_inl_inr, mul_inv_rev, mul_assoc]
    · simp [s]
  have h := Finset.card_lt_card hlt
  simp [s, Finset.card_erase_of_mem, Fintype.card_congr e] at h
  omega

/-- Let `G` be a group with a `Fintype` instance and decidable equality, and let `e : G ≃ Fin N`.
If `2 ≤ N`, then for all `g x : G` and `j : Fin N`, the vertex `.inr (g, j)` of `fruchtGraph N e`
has strictly smaller degree than `.inl x`. -/
private theorem fruchtGraph_degree_inr_lt_inl (N : ℕ) {G : Type*} [Group G] [DecidableEq G]
    [Fintype G] (e : G ≃ Fin N) (hN : 2 ≤ N) (g : G) (j : Fin N) (x : G) :
    (fruchtGraph N e).degree (.inr (g, j)) < (fruchtGraph N e).degree (.inl x) := by
  rw [fruchtGraph_degree_inr N e g j]
  have hle := fruchtGraph_degree_inl_ge N e hN x
  have hj : j.val < N := Fin.is_lt j
  omega

private theorem fruchtAut_maps_inl (N : ℕ) {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (hN : 2 ≤ N) (σ : fruchtGraph N e ≃g fruchtGraph N e) (x : G) :
    ∃ y : G, σ (.inl x) = .inl y := by
  cases hσ : σ (.inl x : G ⊕ (G × Fin N)) with
  | inl y => exact ⟨y, rfl⟩
  | inr p =>
    obtain ⟨h, j'⟩ := p
    have hdeg := SimpleGraph.Iso.degree_eq σ (.inl x)
    rw [hσ] at hdeg
    exact absurd hdeg (ne_of_lt (fruchtGraph_degree_inr_lt_inl N e hN h j' x))
private theorem fruchtAut_maps_inr (N : ℕ) {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (hN : 2 ≤ N) (σ : fruchtGraph N e ≃g fruchtGraph N e) (g : G) (j : Fin N) :
    ∃ h : G, σ (.inr (g, j)) = .inr (h, j) := by
  cases hσ : σ (.inr (g, j) : G ⊕ (G × Fin N)) with
  | inl y =>
    have hdeg := SimpleGraph.Iso.degree_eq σ (.inr (g, j))
    rw [hσ] at hdeg
    exact absurd hdeg (ne_of_gt (fruchtGraph_degree_inr_lt_inl N e hN g j y))
  | inr p =>
    obtain ⟨h, j'⟩ := p
    have hdeg := SimpleGraph.Iso.degree_eq σ (.inr (g, j))
    rw [hσ, fruchtGraph_degree_inr N e g j, fruchtGraph_degree_inr N e h j'] at hdeg
    have hjj : j' = j := by
      apply Fin.ext
      omega
    exact ⟨h, by rw [hjj]⟩

private theorem fruchtAut_inr_uniform (N : ℕ) {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (hN : 2 ≤ N) (σ : fruchtGraph N e ≃g fruchtGraph N e) (g : G) :
    ∃ h : G, ∀ j : Fin N, σ (.inr (g, j)) = .inr (h, j) := by
  have hN1 : 1 ≤ N := by omega
  let j0 : Fin N := ⟨0, by omega⟩
  obtain ⟨h, hh0⟩ := fruchtAut_maps_inr N e hN σ g j0
  refine ⟨h, fun j => ?_⟩
  obtain ⟨h', hhj⟩ := fruchtAut_maps_inr N e hN σ g j
  by_cases hjj : j = j0
  · subst hjj
    have heq : (Sum.inr (h, j0) : G ⊕ (G × Fin N)) = Sum.inr (h', j0) := by
      rw [← hh0, hhj]
    have hpair : (h, j0) = (h', j0) := Sum.inr_injective heq
    have hhh2 : h = h' := (Prod.mk.inj hpair).1
    rw [hhj, hhh2]
  · have hadj : (fruchtGraph N e).Adj (.inr (g, j0)) (.inr (g, j)) :=
      ⟨rfl, Ne.symm hjj⟩
    have himg := (σ.map_adj_iff (v := (.inr (g, j0) : G ⊕ (G × Fin N)))
      (w := (.inr (g, j) : G ⊕ (G × Fin N)))).symm.mp hadj
    rw [hh0, hhj] at himg
    have hhh : h = h' := himg.1
    rw [hhj, hhh]

private theorem fruchtAut_eq_shift (N : ℕ) {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (hN : 2 ≤ N) (σ : fruchtGraph N e ≃g fruchtGraph N e) :
    ∃ a : G, σ = fruchtShiftIso N e a := by
  have hτ_ex : ∀ x : G, ∃ y : G, σ (.inl x : G ⊕ (G × Fin N)) = .inl y :=
    fun x => fruchtAut_maps_inl N e hN σ x
  choose τ hτ using hτ_ex
  have hH_ex : ∀ g : G, ∃ h : G, ∀ j : Fin N,
      σ (.inr (g, j) : G ⊕ (G × Fin N)) = .inr (h, j) :=
    fun g => fruchtAut_inr_uniform N e hN σ g
  choose H hH using hH_ex
  have key : ∀ g x : G, g⁻¹ * x = (H g)⁻¹ * τ x := by
    intro g x
    apply e.injective
    apply eq_of_forall_ge_iff
    intro j
    have hiff := (σ.map_adj_iff (v := (.inl x : G ⊕ (G × Fin N)))
      (w := (.inr (g, j) : G ⊕ (G × Fin N)))).symm
    rw [hτ x, hH g j] at hiff
    exact hiff
  have hτ_eq : ∀ x : G, τ x = H 1 * x := by
    intro x
    have h1 := key 1 x
    rw [inv_one, one_mul] at h1
    -- h1 : x = (H 1)⁻¹ * τ x
    have h2 : (H 1)⁻¹ * τ x = x := h1.symm
    exact eq_mul_of_inv_mul_eq h2
  have hH_eq : ∀ g : G, H g = H 1 * g := by
    intro g
    have hg := key g g
    rw [inv_mul_cancel] at hg
    -- hg : 1 = (H g)⁻¹ * τ g
    have h1 : (H g)⁻¹ * τ g = 1 := hg.symm
    have hHT : H g = τ g := inv_mul_eq_one.mp h1
    rw [hHT, hτ_eq]
  refine ⟨H 1, ?_⟩
  apply RelIso.ext
  intro v
  cases v with
  | inl x =>
    rw [hτ x, hτ_eq x]
    rfl
  | inr p =>
    obtain ⟨g, j⟩ := p
    rw [hH g j, hH_eq g]
    rfl

private noncomputable def fruchtPhi (N : ℕ) {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) : G → fruchtGraph N e ≃g fruchtGraph N e :=
  fun a => fruchtShiftIso N e a
private noncomputable def fruchtHom (N : ℕ) {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) : G →* fruchtGraph N e ≃g fruchtGraph N e :=
  MonoidHom.mk' (fruchtPhi N e) (fun a b => RelIso.ext fun x =>
    congrArg (fun p : Equiv.Perm (G ⊕ (G × Fin N)) => p x) (fruchtShift_mul N a b))
private noncomputable def fruchtMulEquiv (N : ℕ) {G : Type*} [Group G] [DecidableEq G] [Fintype G]
    (e : G ≃ Fin N) (hN : 2 ≤ N) : G ≃* fruchtGraph N e ≃g fruchtGraph N e := by
  refine MulEquiv.ofBijective (fruchtHom N e) ?_
  constructor
  · intro a b hab
    have hval2 : fruchtShift N a = fruchtShift N b := congrArg RelIso.toEquiv hab
    have h1 := congrArg (fun p : Equiv.Perm (G ⊕ (G × Fin N)) => p (.inl 1)) hval2
    simp only [fruchtShift_inl, mul_one] at h1
    exact Sum.inl_injective h1
  · intro σ
    obtain ⟨a, ha⟩ := fruchtAut_eq_shift N e hN σ
    exact ⟨a, ha.symm⟩

private theorem graphAutComapForward_adj {V1 : Type*} {W1 : Type*} (f : V1 ≃ W1)
    (Γ : SimpleGraph W1) (σ : (Γ.comap ⇑f) ≃g (Γ.comap ⇑f)) (a b : W1) :
    Γ.Adj a b ↔
      Γ.Adj ((f.permCongr σ.toEquiv) a) ((f.permCongr σ.toEquiv) b) := by
  -- `f.permCongr σ` is `σ` conjugated by the graph isomorphism `i : Γ.comap f ≃g Γ`.
  let i := SimpleGraph.Iso.comap f Γ
  exact (SimpleGraph.Iso.map_adj_iff ((i.symm.trans σ).trans i : Γ ≃g Γ)).symm

private theorem graphAutComapBackward_adj {V1 : Type*} {W1 : Type*} (f : V1 ≃ W1)
    (Γ : SimpleGraph W1) (τ : Γ ≃g Γ) (a b : V1) :
    (Γ.comap ⇑f).Adj a b ↔
      (Γ.comap ⇑f).Adj ((f.symm.permCongr τ.toEquiv) a)
        ((f.symm.permCongr τ.toEquiv) b) := by
  -- `f.symm.permCongr τ` is `τ` conjugated by the graph isomorphism `i : Γ.comap f ≃g Γ`.
  let i := SimpleGraph.Iso.comap f Γ
  exact (SimpleGraph.Iso.map_adj_iff ((i.trans τ).trans i.symm : Γ.comap ⇑f ≃g Γ.comap ⇑f)).symm

private noncomputable def graphAutComapToFun {V1 : Type*} {W1 : Type*} (f : V1 ≃ W1)
    (Γ : SimpleGraph W1) : ((Γ.comap ⇑f) ≃g (Γ.comap ⇑f)) → Γ ≃g Γ :=
  fun σ => RelIso.mk (f.permCongr σ.toEquiv)
    (fun {a b} => (graphAutComapForward_adj f Γ σ a b).symm)
private noncomputable def graphAutComapInvFun {V1 : Type*} {W1 : Type*} (f : V1 ≃ W1)
    (Γ : SimpleGraph W1) : (Γ ≃g Γ) → (Γ.comap ⇑f) ≃g (Γ.comap ⇑f) :=
  fun τ => RelIso.mk (f.symm.permCongr τ.toEquiv)
    (fun {a b} => (graphAutComapBackward_adj f Γ τ a b).symm)
private theorem permCongr_roundtrip_left {V1 : Type*} {W1 : Type*} (f : V1 ≃ W1)
    (p : Equiv.Perm V1) :
    f.symm.permCongr (f.permCongr p) = p := by
  apply Equiv.ext
  intro x
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
private theorem permCongr_roundtrip_right {V1 : Type*} {W1 : Type*} (f : V1 ≃ W1)
    (q : Equiv.Perm W1) :
    f.permCongr (f.symm.permCongr q) = q := by
  apply Equiv.ext
  intro x
  simp only [Equiv.permCongr_apply, Equiv.apply_symm_apply, Equiv.symm_symm]
private noncomputable def graphAutComapEquiv {V1 : Type*} {W1 : Type*} (f : V1 ≃ W1)
    (Γ : SimpleGraph W1) : ((Γ.comap ⇑f) ≃g (Γ.comap ⇑f)) ≃* (Γ ≃g Γ) where
  toFun := graphAutComapToFun f Γ
  invFun := graphAutComapInvFun f Γ
  left_inv := by
    intro σ
    apply RelIso.ext
    intro x
    have h := congrArg (fun p : Equiv.Perm V1 => p x)
      (permCongr_roundtrip_left f σ.toEquiv)
    exact h
  right_inv := by
    intro τ
    apply RelIso.ext
    intro x
    have h := congrArg (fun p : Equiv.Perm W1 => p x)
      (permCongr_roundtrip_right f τ.toEquiv)
    exact h
  map_mul' := by
    intro a b
    apply RelIso.ext
    intro x
    have htrans : (a * b).toEquiv = a.toEquiv * b.toEquiv := by
      apply Equiv.ext
      intro y
      rfl
    show (f.permCongr (a * b).toEquiv) x = _
    rw [htrans, Equiv.permCongr_mul, Equiv.Perm.mul_apply]
    rfl

private theorem frucht_of_card_le_one {G : Type*} [Group G] [Fintype G]
    (h : Fintype.card G ≤ 1) :
    ∃ (n : ℕ) (Γ : SimpleGraph (Fin n)), Nonempty (G ≃* (Γ ≃g Γ)) := by
  refine ⟨1, ⊥, ?_⟩
  have hsubG : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp h
  have huniqG : Unique G := @uniqueOfSubsingleton G hsubG 1
  have hsubP : Subsingleton ((⊥ : SimpleGraph (Fin 1)) ≃g (⊥ : SimpleGraph (Fin 1))) := by
    constructor
    intro a b
    apply RelIso.ext
    intro x
    exact Subsingleton.elim _ _
  have huniqP : Unique ((⊥ : SimpleGraph (Fin 1)) ≃g (⊥ : SimpleGraph (Fin 1))) :=
    @uniqueOfSubsingleton _ hsubP 1
  refine ⟨?_⟩
  haveI := huniqG
  haveI := huniqP
  exact MulEquiv.ofUnique

/--
**Frucht's theorem.** Every finite group is isomorphic to the automorphism group of a finite simple
graph.

Proves `Wanted` entry `frucht`.

Source: R. Frucht, Compositio Math. 6 (1939), 239-250.
-/
theorem frucht
    {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    ∃ (n : ℕ) (Γ : SimpleGraph (Fin n)), Nonempty (G ≃* (Γ ≃g Γ)) := by
  by_cases h : Fintype.card G ≤ 1
  · exact frucht_of_card_le_one h
  · have hN : 2 ≤ Fintype.card G := by omega
    let N := Fintype.card G
    let e : G ≃ Fin N := Fintype.equivFin G
    let V := G ⊕ (G × Fin N)
    let f : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    refine ⟨Fintype.card V, (fruchtGraph N e).comap ⇑(f.symm), ?_⟩
    have h1 : G ≃* fruchtGraph N e ≃g fruchtGraph N e := fruchtMulEquiv N e hN
    have h2 : ((fruchtGraph N e).comap ⇑(f.symm)) ≃g ((fruchtGraph N e).comap ⇑(f.symm))
        ≃* fruchtGraph N e ≃g fruchtGraph N e :=
      graphAutComapEquiv (f.symm) (fruchtGraph N e)
    exact ⟨h1.trans h2.symm⟩

end MathlibExt.Combinatorics.SimpleGraph.FruchtWanted
end
