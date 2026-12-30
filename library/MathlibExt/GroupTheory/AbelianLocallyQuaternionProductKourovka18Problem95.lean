/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Commensurable
import Mathlib.Order.Filter.Cofinite
import Mathlib.Tactic.Group

/-!
# Products of abelian and locally quaternion groups (Kourovka Notebook Problem 18.95)

A group that is the product of an abelian subgroup and a locally quaternion subgroup is soluble
(`abelianLocallyQuaternionProductSoluble_holds`). This gives a positive solution of a problem of
A. I. Sozutov in the Kourovka Notebook. The module also holds the definitions
`IsLocallyQuaternion` and `abelianLocallyQuaternionProductSoluble` used to state the result.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 18.95 (A. I.
Sozutov) (not read; unverified). UnsolvedMath record UM-00701524 (`KOU-18.95`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The generalized quaternion groups are `QuaternionGroup (2 ^ k)` with `k ≥ 1`, of order
`2 ^ (k + 2) ≥ 8`. A locally quaternion subgroup is the supremum of a strictly increasing sequence
of them, so it is infinite: finite generalized quaternion groups are not covered. The factorization
`G = AB` is the equality of sets `AB = G`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AbelianLocallyQuaternionProductKourovka18Problem95Wanted

open scoped Pointwise

/-- **Locally quaternion subgroup.** The predicate that a subgroup $B$ of a group $G$ is the
supremum of some sequence $C_0 < C_1 < C_2 < \cdots$ of subgroups of $G$ in which every $C_i$ is
isomorphic to the generalized quaternion group $Q_{2^{k+2}}$ of order $2^{k+2}$ for some $k \ge 1$,
which may depend on $i$. The supremum of such a sequence is its union, and it is infinite. -/
def IsLocallyQuaternion {G : Type} [Group G] (B : Subgroup G) : Prop :=
  ∃ Q : ℕ → Subgroup G, StrictMono Q ∧
    (∀ i, ∃ k : ℕ, 1 ≤ k ∧ Nonempty (Q i ≃* QuaternionGroup (2 ^ k))) ∧ B = ⨆ i, Q i

/-- **Kourovka Problem 18.95 (Sozutov).** The statement that a group $G$ is soluble as soon as it
has an abelian subgroup $A$ and a locally quaternion subgroup $B$ with $AB = G$, meaning that each
element of $G$ has the form $ab$ for some $a \in A$ and $b \in B$. -/
def abelianLocallyQuaternionProductSoluble : Prop :=
  ∀ (G : Type) [Group G] (A B : Subgroup G), (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) →
    IsLocallyQuaternion B → (A : Set G) * (B : Set G) = Set.univ → Group.IsSolvable G

open Subgroup
open scoped commutatorElement

universe u

variable {G : Type u} [Group G]

/-! ### Solubility criteria -/

-- A subgroup whose commutators lie in a commutative subgroup is soluble.
private lemma isSolvable_of_commutator_mem {N Z : Subgroup G}
    (hZ : ∀ x ∈ Z, ∀ y ∈ Z, x * y = y * x)
    (h : ∀ x ∈ N, ∀ y ∈ N, x * y * x⁻¹ * y⁻¹ ∈ Z) : Group.IsSolvable N := by
  rw [← Group.isSolvable_commutator_iff]
  have hle : commutator N ≤ Z.subgroupOf N := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _
    exact h x x.2 y y.2
  refine Group.isSolvable_of_comm fun x y => ?_
  apply Subtype.ext
  apply Subtype.ext
  exact hZ _ (hle x.2) _ (hle y.2)

private lemma isSolvable_of_subgroup_comm {N : Subgroup G}
    (hN : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x) : Group.IsSolvable N :=
  Group.isSolvable_of_comm fun x y => Subtype.ext (hN x x.2 y y.2)

private lemma isSolvable_of_top (h : Group.IsSolvable (⊤ : Subgroup G)) : Group.IsSolvable G :=
  Group.isSolvable_of_surjective (f := (⊤ : Subgroup G).subtype) fun g => ⟨⟨g, trivial⟩, rfl⟩

-- If a soluble subgroup `H` of `K` has at most two cosets in `K`, then `K` is soluble.
private lemma isSolvable_of_two_cosets {H K : Subgroup G} (hHK : H ≤ K) (hH : Group.IsSolvable H)
    (h : ∀ x ∈ K, ∀ y ∈ K, x ∉ H → y ∉ H → x * y⁻¹ ∈ H) : Group.IsSolvable K := by
  have hconj : ∀ g ∈ K, ∀ x ∈ H, g * x * g⁻¹ ∈ H := by
    intro g hg x hx
    by_cases hgH : g ∈ H
    · exact H.mul_mem (H.mul_mem hgH hx) (H.inv_mem hgH)
    · exact h _ (K.mul_mem hg (hHK hx)) _ hg (fun h' => hgH ((H.mul_mem_cancel_right hx).1 h')) hgH
  have : (H.subgroupOf K).Normal := ⟨fun n hn g => hconj g g.2 n hn⟩
  have : Group.IsSolvable (H.subgroupOf K) :=
    Group.isSolvable_of_isSolvable_injective (f := (Subgroup.subgroupOfEquivOfLe hHK).toMonoidHom)
      (Subgroup.subgroupOfEquivOfLe hHK).injective
  have : Group.IsSolvable (K ⧸ H.subgroupOf K) := by
    refine Group.isSolvable_of_comm fun x y => ?_
    induction x using QuotientGroup.induction_on with | H x => ?_
    induction y using QuotientGroup.induction_on with | H y => ?_
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
    change ((x : G) * y)⁻¹ * (y * x) ∈ H
    by_cases hx : (x : G) ∈ H
    · have h1 := H.mul_mem (hconj _ (K.inv_mem y.2) _ (H.inv_mem hx)) hx
      convert h1 using 1; group
    · by_cases hy : (y : G) ∈ H
      · have h1 := H.mul_mem (H.inv_mem hy) (hconj _ (K.inv_mem x.2) _ hy)
        convert h1 using 1; group
      · have h1 : (y : G)⁻¹ * (x : G) ∈ H := by
          simpa using h _ (K.inv_mem y.2) _ (K.inv_mem x.2) (fun h' => hy (by simpa using h'))
            (fun h' => hx (by simpa using h'))
        have h2 := H.mul_mem (H.inv_mem (hconj _ (K.inv_mem y.2) _ h1)) h1
        convert h2 using 1; group
  exact Group.isSolvable_of_subgroup_quotient (H.subgroupOf K)

-- Conjugation by `g` preserves the closure of a set if it maps the set into the closure.
private lemma conj_mem_closure {S : Set G} {g : G} (h : ∀ s ∈ S, g * s * g⁻¹ ∈ closure S) :
    ∀ n ∈ closure S, g * n * g⁻¹ ∈ closure S := by
  intro n hn
  have hle : closure S ≤ (closure S).comap (MulAut.conj g).toMonoidHom := by
    rw [closure_le]
    exact fun s hs => h s hs
  exact hle hn

private lemma closure_comm {S : Set G} (h : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) :
    ∀ x ∈ closure S, ∀ y ∈ closure S, x * y = y * x := by
  intro x hx y hy
  have := isMulCommutative_closure (k := S) fun a ha b hb _ => h a ha b hb
  exact congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : closure S) ⟨y, hy⟩)

/-! ### Itô's computation -/

-- Conjugation of a commutator by an element commuting with its second entry.
private lemma conj_commutator {t x y w v : G} (h : t * x * t⁻¹ = w * v) (hy : Commute t y)
    (hv : Commute v y) : t * ⁅x, y⁆ * t⁻¹ = ⁅w, y⁆ := by
  rw [conjugate_commutatorElement, h, hy.eq, mul_inv_cancel_right, commutatorElement_def,
    mul_assoc w, hv.eq, commutatorElement_def]
  group

-- Itô's computation: under the stated factorizations of two conjugates, the commutator of `a` and
-- `c` commutes with that of `a₁⁻¹` and `c₁⁻¹`.
private lemma ito_commute {a a₁ a₂ a₃ c c₁ c₂ c₃ : G} (h1 : a₁ * c * a₁⁻¹ = c₂ * a₂)
    (h2 : c₁ * a * c₁⁻¹ = a₃ * c₃) (ha1 : Commute a₁ a) (ha2 : Commute a₂ a) (ha3 : Commute a₁ a₃)
    (ha4 : Commute a₂ a₃) (hc1 : Commute c₁ c) (hc3 : Commute c₃ c) (hc2 : Commute c₁ c₂)
    (hc4 : Commute c₃ c₂) : Commute ⁅a, c⁆ ⁅a₁⁻¹, c₁⁻¹⁆ := by
  have conj_inv : ∀ {t x y : G}, t * ⁅x, y⁆ * t⁻¹ = (t * ⁅y, x⁆ * t⁻¹)⁻¹ := by
    intro t x y
    rw [← commutatorElement_inv y x]
    group
  have e : a₁ * (c₁ * ⁅a, c⁆ * c₁⁻¹) * a₁⁻¹ = c₁ * (a₁ * ⁅a, c⁆ * a₁⁻¹) * c₁⁻¹ := by
    rw [conj_commutator h2 hc1 hc3, conj_inv, conj_commutator h1 ha3 ha4, commutatorElement_inv,
      conj_inv (y := c), conj_commutator h1 ha1 ha2, commutatorElement_inv,
      conj_commutator h2 hc2 hc4]
  generalize ⁅a, c⁆ = w at e
  have e' : w = ⁅a₁⁻¹, c₁⁻¹⁆ * w * ⁅a₁⁻¹, c₁⁻¹⁆⁻¹ := by
    calc w = a₁⁻¹ * c₁⁻¹ * (c₁ * (a₁ * w * a₁⁻¹) * c₁⁻¹) * c₁ * a₁ := by group
      _ = a₁⁻¹ * c₁⁻¹ * (a₁ * (c₁ * w * c₁⁻¹) * a₁⁻¹) * c₁ * a₁ := by rw [e]
      _ = _ := by rw [commutatorElement_def]; group
  exact eq_mul_inv_iff_mul_eq.1 e'

private lemma normal_of_fac {A B N : Subgroup G} (hfac : ∀ g : G, ∃ a ∈ A, ∃ x ∈ B, g = a * x)
    (hA : ∀ a ∈ A, ∀ n ∈ N, a * n * a⁻¹ ∈ N) (hB : ∀ x ∈ B, ∀ n ∈ N, x * n * x⁻¹ ∈ N) :
    N.Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨a, ha, x, hx, rfl⟩ := hfac g
  have := hA a ha _ (hB x hx n hn)
  convert this using 1; group

-- The factors can be taken in the other order.
private lemma fac_swap {A B : Subgroup G} (hfac : ∀ g : G, ∃ a ∈ A, ∃ x ∈ B, g = a * x) (g : G) :
    ∃ x ∈ B, ∃ a ∈ A, g = x * a := by
  obtain ⟨a, ha, x, hx, h⟩ := hfac g⁻¹
  exact ⟨x⁻¹, B.inv_mem hx, a⁻¹, A.inv_mem ha, by rw [← mul_inv_rev, ← h, inv_inv]⟩

-- Itô's theorem: a product of two abelian subgroups is soluble (it is even metabelian).
private lemma isSolvable_of_fac {A C : Subgroup G} (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hC : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x) (hfac : ∀ g : G, ∃ a ∈ A, ∃ c ∈ C, g = a * c) :
    Group.IsSolvable G := by
  let S : Set G := {w | ∃ a ∈ A, ∃ c ∈ C, w = ⁅a, c⁆}
  have hS : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by
    rintro _ ⟨a, ha, c, hc, rfl⟩ _ ⟨a₁, ha₁, c₁, hc₁, rfl⟩
    obtain ⟨c₂, hc₂, a₂, ha₂, h1⟩ := fac_swap hfac (a₁⁻¹ * c * a₁⁻¹⁻¹)
    obtain ⟨a₃, ha₃, c₃, hc₃, h2⟩ := hfac (c₁⁻¹ * a * c₁⁻¹⁻¹)
    simpa using (ito_commute h1 h2 (hA _ (A.inv_mem ha₁) _ ha) (hA _ ha₂ _ ha)
      (hA _ (A.inv_mem ha₁) _ ha₃) (hA _ ha₂ _ ha₃) (hC _ (C.inv_mem hc₁) _ hc) (hC _ hc₃ _ hc)
      (hC _ (C.inv_mem hc₁) _ hc₂) (hC _ hc₃ _ hc₂)).eq
  have hSA : ∀ a ∈ A, ∀ n ∈ closure S, a * n * a⁻¹ ∈ closure S := by
    intro a₁ ha₁
    refine conj_mem_closure ?_
    rintro _ ⟨a, ha, c, hc, rfl⟩
    have h1 : a₁ * ⁅a, c⁆ * a₁⁻¹ = ⁅a₁ * a, c⁆ * ⁅a₁, c⁆⁻¹ := by
      simp only [commutatorElement_def]; group
    rw [h1]
    exact mul_mem (subset_closure ⟨_, A.mul_mem ha₁ ha, c, hc, rfl⟩)
      (inv_mem (subset_closure ⟨_, ha₁, c, hc, rfl⟩))
  have hSC : ∀ c ∈ C, ∀ n ∈ closure S, c * n * c⁻¹ ∈ closure S := by
    intro c₁ hc₁
    refine conj_mem_closure ?_
    rintro _ ⟨a, ha, c, hc, rfl⟩
    have h1 : c₁ * ⁅a, c⁆ * c₁⁻¹ = ⁅a, c₁⁆⁻¹ * ⁅a, c₁ * c⁆ := by
      simp only [commutatorElement_def]; group
    rw [h1]
    exact mul_mem (inv_mem (subset_closure ⟨a, ha, _, hc₁, rfl⟩))
      (subset_closure ⟨a, ha, _, C.mul_mem hc₁ hc, rfl⟩)
  have hN : (closure S).Normal := normal_of_fac hfac hSA hSC
  have := isSolvable_of_subgroup_comm (closure_comm hS)
  have : Group.IsSolvable (G ⧸ closure S) := by
    have hq : ∀ a ∈ A, ∀ c ∈ C, Commute (a : G ⧸ closure S) (c : G ⧸ closure S) := by
      intro a ha c hc
      have h1 : ⁅QuotientGroup.mk' (closure S) a, QuotientGroup.mk' (closure S) c⁆ = 1 := by
        rw [← map_commutatorElement]
        exact (QuotientGroup.eq_one_iff _).2 (subset_closure ⟨a, ha, c, hc, rfl⟩)
      exact commutatorElement_eq_one_iff_commute.1 h1
    refine Group.isSolvable_of_comm fun x y => ?_
    induction x using QuotientGroup.induction_on with | H x => ?_
    induction y using QuotientGroup.induction_on with | H y => ?_
    obtain ⟨a, ha, c, hc, rfl⟩ := hfac x
    obtain ⟨a', ha', c', hc', rfl⟩ := hfac y
    have h1 : Commute (a : G ⧸ closure S) (a' : G ⧸ closure S) :=
      congrArg (QuotientGroup.mk' (closure S)) (hA a ha a' ha')
    have h2 : Commute (c : G ⧸ closure S) (c' : G ⧸ closure S) :=
      congrArg (QuotientGroup.mk' (closure S)) (hC c hc c' hc')
    exact ((h1.mul_right (hq a ha c' hc')).mul_left ((hq a' ha' c hc).symm.mul_right h2)).eq
  exact Group.isSolvable_of_subgroup_quotient (closure S)

-- Itô's theorem for a subgroup `H` with `H = AC`.
private lemma isSolvable_subgroup_of_fac {A C H : Subgroup G}
    (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x) (hC : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x) (hAH : A ≤ H)
    (hCH : C ≤ H) (hfac : ∀ h ∈ H, ∃ a ∈ A, ∃ c ∈ C, h = a * c) : Group.IsSolvable H := by
  refine isSolvable_of_fac (A := A.subgroupOf H) (C := C.subgroupOf H)
    (fun x hx y hy => Subtype.ext (hA x hx y hy)) (fun x hx y hy => Subtype.ext (hC x hx y hy))
    fun h => ?_
  obtain ⟨a, ha, c, hc, e⟩ := hfac h h.2
  exact ⟨⟨a, hAH ha⟩, ha, ⟨c, hCH hc⟩, hc, Subtype.ext e⟩

/-! ### Finite conjugacy classes -/

-- An element with finitely many conjugates has a centralizer of finite index.
private lemma index_centralizer_ne_zero {x : G} (h : (conjugatesOf x).Finite) :
    (centralizer {x}).index ≠ 0 := by
  rw [index_centralizer_eq_ncard]
  exact (Set.ncard_pos h).2 ⟨x, mem_conjugatesOf_self⟩ |>.ne'

/-! ### The factorized groups -/

-- The factorized groups `G = AB` treated below: `A` is abelian and `C` is an infinite abelian
-- subgroup of index at most `2` in `B`, contained in every infinite subgroup of `B` and inverted by
-- the elements of `B` outside `C`, whose squares are all equal to `z`. These hypotheses hold when
-- `B` is locally quaternion (`exists_setup`) and pass to quotients (`Setup.quotient`), where `z`
-- can become trivial.
private structure Setup (A B C : Subgroup G) (z : G) : Prop where
  commA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x
  commC : ∀ x ∈ C, ∀ y ∈ C, x * y = y * x
  le : C ≤ B
  fac : ∀ g : G, ∃ a ∈ A, ∃ x ∈ B, g = a * x
  inf : Infinite C
  min : ∀ H : Subgroup G, H ≤ B → Infinite H → C ≤ H
  tors : ∀ x ∈ B, IsOfFinOrder x
  out : ∀ s ∈ B, s ∉ C → ∀ c ∈ C, s * c * s⁻¹ = c⁻¹
  two : ∀ s ∈ B, s ∉ C → ∀ t ∈ B, t ∉ C → s * t⁻¹ ∈ C
  sq : ∀ s ∈ B, s ∉ C → s * s = z
  zC : z ∈ C
  zz : z * z = 1
  uni : ∀ x ∈ B, x ≠ 1 → z ∈ zpowers x

namespace Setup

variable {A B C : Subgroup G} {z : G}

-- A subgroup meeting `C` in a subgroup of finite index contains `C`.
private lemma le_of_relIndex (S : Setup A B C z) {H : Subgroup G} (h : H.relIndex C ≠ 0) :
    C ≤ H := by
  have := S.inf
  have h1 : Infinite (H ⊓ C : Subgroup G) := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have h2 := relIndex_mul_card H C
    have h3 : Nat.card C ≠ 0 := by
      rw [← h2]
      exact mul_ne_zero h Nat.card_pos.ne'
    exact h3 Nat.card_eq_zero_of_infinite
  exact (S.min _ (inf_le_right.trans S.le) h1).trans inf_le_left

private lemma le_of_index (S : Setup A B C z) {H : Subgroup G} (h : H.index ≠ 0) : C ≤ H :=
  S.le_of_relIndex fun h0 => h (index_eq_zero_of_relIndex_eq_zero h0)

private lemma conj_mem (S : Setup A B C z) {x : G} (hx : x ∈ B) {c : G} (hc : c ∈ C) :
    x * c * x⁻¹ ∈ C := by
  by_cases h : x ∈ C
  · exact C.mul_mem (C.mul_mem h hc) (C.inv_mem h)
  · rw [S.out x hx h c hc]
    exact C.inv_mem hc

-- The involution `z` is central in `B`.
private lemma z_comm (S : Setup A B C z) {x : G} (hx : x ∈ B) : x * z = z * x := by
  by_cases h : x ∈ C
  · exact S.commC x h z S.zC
  · rw [← S.sq x hx h, mul_assoc]

-- If `C` lies in a soluble normal subgroup, then `G` is soluble.
private lemma isSolvable_of_le (S : Setup A B C z) {N : Subgroup G} [N.Normal]
    (hN : Group.IsSolvable N) (hC : C ≤ N) : Group.IsSolvable G := by
  have : Group.IsSolvable (G ⧸ N) := by
    have hA : Group.IsSolvable (A.map (QuotientGroup.mk' N)) := by
      refine isSolvable_of_subgroup_comm ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [← map_mul, ← map_mul, S.commA x hx y hy]
    refine isSolvable_of_top (isSolvable_of_two_cosets le_top hA ?_)
    intro x _ y _ hx hy
    induction x using QuotientGroup.induction_on with | H x => ?_
    induction y using QuotientGroup.induction_on with | H y => ?_
    obtain ⟨a, ha, s, hs, rfl⟩ := S.fac x
    obtain ⟨a', ha', t, ht, rfl⟩ := S.fac y
    have key : ∀ a ∈ A, ∀ c ∈ C,
        ((a * c : G) : G ⧸ N) ∈ A.map (QuotientGroup.mk' N) := by
      intro a ha c hc
      refine ⟨a, ha, ?_⟩
      change (a : G ⧸ N) = _
      rw [QuotientGroup.eq]
      convert hC hc using 1; group
    have hsC : s ∉ C := fun h => hx (key a ha s h)
    have htC : t ∉ C := fun h => hy (key a' ha' t h)
    refine ⟨a * a'⁻¹, A.mul_mem ha (A.inv_mem ha'), ?_⟩
    change ((a * a'⁻¹ : G) : G ⧸ N) = ((a * s * (a' * t)⁻¹ : G) : G ⧸ N)
    rw [QuotientGroup.eq]
    have h1 := ‹N.Normal›.conj_mem _ (hC (S.two s hs hsC t ht htC)) a'
    convert h1 using 1; group
  exact Group.isSolvable_of_subgroup_quotient N

-- If a subgroup `H ≥ A` satisfies `H ∩ B = C`, then `H = AC` has index at most `2`, and `G` is
-- soluble.
private lemma isSolvable_of_inf_eq (S : Setup A B C z) {H : Subgroup G} (hAH : A ≤ H)
    (hH : H ⊓ B = C) : Group.IsSolvable G := by
  have hCH : C ≤ H := hH ▸ inf_le_left
  have hmem : ∀ a ∈ A, ∀ x ∈ B, a * x ∈ H → x ∈ C := by
    intro a ha x hx h
    rw [← hH]
    exact ⟨(H.mul_mem_cancel_left (hAH ha)).1 h, hx⟩
  have hHs : Group.IsSolvable H := by
    refine isSolvable_subgroup_of_fac S.commA S.commC hAH hCH fun h hh => ?_
    obtain ⟨a, ha, x, hx, rfl⟩ := S.fac h
    exact ⟨a, ha, x, hmem a ha x hx hh, rfl⟩
  refine isSolvable_of_top (isSolvable_of_two_cosets le_top hHs ?_)
  intro x _ y _ hx hy
  obtain ⟨a, ha, s, hs, rfl⟩ := S.fac x
  obtain ⟨a', ha', t, ht, rfl⟩ := S.fac y
  have hsC : s ∉ C := fun h => hx (H.mul_mem (hAH ha) (hCH h))
  have htC : t ∉ C := fun h => hy (H.mul_mem (hAH ha') (hCH h))
  have h1 := H.mul_mem (H.mul_mem (hAH ha) (hCH (S.two s hs hsC t ht htC))) (hAH (A.inv_mem ha'))
  convert h1 using 1; group

-- A subgroup containing `A` meets `B` in a finite group or is all of `G`, unless `G` is soluble.
private lemma finite_or_top (S : Setup A B C z) (hG : ¬ Group.IsSolvable G) {H : Subgroup G}
    (hAH : A ≤ H) : Finite (H ⊓ B : Subgroup G) ∨ H = ⊤ := by
  by_cases hfin : Finite (H ⊓ B : Subgroup G)
  · exact Or.inl hfin
  refine Or.inr ?_
  have hC : C ≤ H ⊓ B := S.min _ inf_le_right (not_finite_iff_infinite.1 hfin)
  by_cases hs : ∃ s ∈ H ⊓ B, s ∉ C
  · obtain ⟨s, hs, hsC⟩ := hs
    rw [eq_top_iff]
    intro g _
    obtain ⟨a, ha, x, hx, rfl⟩ := S.fac g
    refine H.mul_mem (hAH ha) ?_
    by_cases hxC : x ∈ C
    · exact (hC hxC).1
    · have := H.mul_mem (hC (S.two x hx hxC s hs.2 hsC)).1 hs.1
      simpa using this
  · push Not at hs
    exact absurd (S.isSolvable_of_inf_eq hAH (le_antisymm hs hC)) hG

-- A subgroup containing `A` and meeting `B` in a finite group contains `A` with finite index.
private lemma relIndex_ne_zero (S : Setup A B C z) {H : Subgroup G} (hAH : A ≤ H)
    (hfin : Finite (H ⊓ B : Subgroup G)) : A.relIndex H ≠ 0 := by
  have : Finite (H ⧸ A.subgroupOf H) := by
    refine Finite.of_surjective (fun x : (H ⊓ B : Subgroup G) =>
      (QuotientGroup.mk (⟨x, x.2.1⟩ : H) : H ⧸ A.subgroupOf H)) ?_
    intro q
    induction q using QuotientGroup.induction_on with | H h => ?_
    obtain ⟨x, hx, a, ha, e⟩ := fac_swap S.fac (h : G)
    have hxH : x ∈ H := by
      have : x = h * a⁻¹ := by rw [e]; group
      rw [this]
      exact H.mul_mem h.2 (H.inv_mem (hAH ha))
    refine ⟨⟨x, hxH, hx⟩, ?_⟩
    rw [QuotientGroup.eq]
    change x⁻¹ * (h : G) ∈ A
    rw [e]
    simpa using ha
  exact index_ne_zero_of_finite

-- The hypotheses pass to the quotient by a normal subgroup not containing `C`.
private lemma quotient (S : Setup A B C z) {N : Subgroup G} [N.Normal] (hCN : ¬ C ≤ N) :
    Setup (A.map (QuotientGroup.mk' N)) (B.map (QuotientGroup.mk' N))
      (C.map (QuotientGroup.mk' N)) (QuotientGroup.mk' N z) where
  commA := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, S.commA x hx y hy]
  commC := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, S.commC x hx y hy]
  le := map_mono S.le
  fac := by
    intro g
    induction g using QuotientGroup.induction_on with | H g => ?_
    obtain ⟨a, ha, x, hx, rfl⟩ := S.fac g
    exact ⟨_, mem_map_of_mem _ ha, _, mem_map_of_mem _ hx, rfl⟩
  inf := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    refine hCN (S.le_of_relIndex ?_)
    have h1 := relIndex_ker (K := C) (QuotientGroup.mk' N)
    rw [QuotientGroup.ker_mk'] at h1
    rw [h1]
    exact Nat.card_pos.ne'
  min := by
    intro H hH hinf
    have h1 : Infinite (H.comap (QuotientGroup.mk' N) ⊓ B : Subgroup G) := by
      by_contra hfin
      rw [not_infinite_iff_finite] at hfin
      refine not_finite_iff_infinite.2 hinf ?_
      refine Finite.of_surjective
        (fun x : (H.comap (QuotientGroup.mk' N) ⊓ B : Subgroup G) =>
          (⟨QuotientGroup.mk' N x, x.2.1⟩ : H)) ?_
      rintro ⟨q, hq⟩
      obtain ⟨x, hx, rfl⟩ := hH hq
      exact ⟨⟨x, hq, hx⟩, rfl⟩
    exact map_le_iff_le_comap.2 ((S.min _ inf_le_right h1).trans inf_le_left)
  tors := by
    rintro _ ⟨x, hx, rfl⟩
    exact MonoidHom.isOfFinOrder _ (S.tors x hx)
  out := by
    rintro _ ⟨s, hs, rfl⟩ hsC _ ⟨c, hc, rfl⟩
    rw [← map_mul, ← map_inv, ← map_mul, S.out s hs (fun h => hsC (mem_map_of_mem _ h)) c hc,
      map_inv]
  two := by
    rintro _ ⟨s, hs, rfl⟩ hsC _ ⟨t, ht, rfl⟩ htC
    rw [← map_inv, ← map_mul]
    exact mem_map_of_mem _ (S.two s hs (fun h => hsC (mem_map_of_mem _ h)) t ht
      (fun h => htC (mem_map_of_mem _ h)))
  sq := by
    rintro _ ⟨s, hs, rfl⟩ hsC
    rw [← map_mul, S.sq s hs (fun h => hsC (mem_map_of_mem _ h))]
  zC := mem_map_of_mem _ S.zC
  zz := by rw [← map_mul, S.zz, map_one]
  uni := by
    rintro _ ⟨x, hx, rfl⟩ hx1
    obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (S.uni x hx (fun h => hx1 (by rw [h, map_one])))
    exact mem_zpowers_iff.2 ⟨k, by rw [← map_zpow, hk]⟩

-- If every element of `C` centralizes a subgroup of finite index in `A`, then the normal closure of
-- `C` is abelian, and `G` is soluble.
private lemma isSolvable_of_centralizer (S : Setup A B C z)
    (h : ∀ c ∈ C, (centralizer {c}).relIndex A ≠ 0) : Group.IsSolvable G := by
  have hfin : ∀ c ∈ C, (centralizer {c}).index ≠ 0 := by
    intro c hc
    refine index_centralizer_ne_zero ?_
    have hAfin : {w | ∃ a ∈ A, w = a * c * a⁻¹}.Finite := by
      have : Finite (A ⧸ (centralizer {c}).subgroupOf A) := by
        have : ((centralizer {c}).subgroupOf A).FiniteIndex := ⟨h c hc⟩
        exact finite_quotient_of_finiteIndex
      refine (Set.finite_range fun q : A ⧸ (centralizer {c}).subgroupOf A =>
        (q.out : G) * c * (q.out : G)⁻¹).subset ?_
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul ((centralizer {c}).subgroupOf A) ⟨a, ha⟩
      refine ⟨QuotientGroup.mk ⟨a, ha⟩, ?_⟩
      have h1 : Commute ((k : A) : G) c := mem_centralizer_singleton_iff.1 k.2
      change ((QuotientGroup.mk (⟨a, ha⟩ : A) : A ⧸ (centralizer {c}).subgroupOf A).out : G) * c *
        ((QuotientGroup.mk (⟨a, ha⟩ : A) : A ⧸ (centralizer {c}).subgroupOf A).out : G)⁻¹ = _
      rw [hk]
      change (a * ((k : A) : G)) * c * (a * ((k : A) : G))⁻¹ = _
      rw [mul_assoc a, h1.eq]
      group
    refine (hAfin.union hAfin.inv).subset ?_
    intro w hw
    obtain ⟨g, rfl⟩ := isConj_iff.1 (show IsConj c w from hw)
    obtain ⟨a, ha, x, hx, rfl⟩ := S.fac g
    by_cases hxC : x ∈ C
    · refine Or.inl ⟨a, ha, ?_⟩
      have : a * x * c * (a * x)⁻¹ = a * (x * c * x⁻¹) * a⁻¹ := by group
      rw [this, S.commC x hxC c hc, mul_inv_cancel_right]
    · refine Or.inr ⟨a, ha, ?_⟩
      have : a * x * c * (a * x)⁻¹ = a * (x * c * x⁻¹) * a⁻¹ := by group
      rw [this, S.out x hx hxC c hc]
      group
  have hcomm : ∀ c ∈ C, ∀ d ∈ C, ∀ g : G, Commute (g * d * g⁻¹) c := by
    intro c hc d hd g
    have : (centralizer {c}).FiniteIndex := ⟨hfin c hc⟩
    have h1 : C ≤ (centralizer {c}).normalCore := S.le_of_index FiniteIndex.index_ne_zero
    exact mem_centralizer_singleton_iff.1 (h1 hd g)
  let T : Set G := {w | ∃ g : G, ∃ c ∈ C, w = g * c * g⁻¹}
  have hT : ∀ x ∈ T, ∀ y ∈ T, x * y = y * x := by
    rintro _ ⟨g, c, hc, rfl⟩ _ ⟨k, d, hd, rfl⟩
    have h1 := (hcomm c hc d hd (g⁻¹ * k)).eq
    have h2 := congrArg (fun w => g * w * g⁻¹) h1
    calc g * c * g⁻¹ * (k * d * k⁻¹) =
        g * (c * (g⁻¹ * k * d * (g⁻¹ * k)⁻¹)) * g⁻¹ := by group
      _ = g * (g⁻¹ * k * d * (g⁻¹ * k)⁻¹ * c) * g⁻¹ := h2.symm
      _ = _ := by group
  have hN : (closure T).Normal := by
    refine ⟨fun n hn g => conj_mem_closure ?_ n hn⟩
    rintro _ ⟨k, c, hc, rfl⟩
    exact subset_closure ⟨g * k, c, hc, by group⟩
  exact S.isSolvable_of_le (isSolvable_of_subgroup_comm (closure_comm hT))
    fun c hc => subset_closure ⟨1, c, hc, by group⟩

-- If `A` is commensurable with all its conjugates, then `G` is soluble.
private lemma isSolvable_of_commensurator (S : Setup A B C z)
    (h : Commensurable.commensurator A = ⊤) : Group.IsSolvable G := by
  by_contra hG
  -- the elements centralizing a subgroup of finite index in `A`
  let F : Subgroup G :=
    { carrier := {x | (centralizer {x}).relIndex A ≠ 0}
      one_mem' := by
        have : centralizer {(1 : G)} = ⊤ := by
          ext y; simp [mem_centralizer_singleton_iff]
        simp [this]
      mul_mem' := by
        intro x y hx hy
        refine ne_zero_of_dvd_ne_zero (relIndex_inf_ne_zero hx hy) (relIndex_dvd_of_le_left _ ?_)
        intro w hw
        exact mem_centralizer_singleton_iff.2 ((mem_centralizer_singleton_iff.1 hw.1).mul_right
          (mem_centralizer_singleton_iff.1 hw.2))
      inv_mem' := by
        intro x hx
        refine ne_zero_of_dvd_ne_zero hx (relIndex_dvd_of_le_left _ ?_)
        intro w hw
        exact mem_centralizer_singleton_iff.2 (mem_centralizer_singleton_iff.1 hw).inv_right }
  have hF : ∀ x, x ∈ F ↔ (centralizer {x}).relIndex A ≠ 0 := fun x => Iff.rfl
  have hAF : A ≤ F := by
    intro a ha
    rw [hF, relIndex_eq_one.2]
    · exact one_ne_zero
    · exact fun b hb => mem_centralizer_singleton_iff.2 (S.commA b hb a ha)
  rcases S.finite_or_top hG hAF with hfin | htop
  swap
  · exact hG (S.isSolvable_of_centralizer fun c _ => (hF c).1 (htop ▸ mem_top c))
  have hFn : F.Normal := by
    refine ⟨fun x hx g => ?_⟩
    rw [hF] at hx ⊢
    have h1 : g ∈ Commensurable.commensurator A := h ▸ mem_top g
    have h2 := h1.1.relIndex_ne_zero
    have h3 : (MulAut.conj g • centralizer {x}).relIndex (MulAut.conj g • A) ≠ 0 := by
      rwa [relIndex_pointwise_smul]
    refine ne_zero_of_dvd_ne_zero (relIndex_ne_zero_trans h3 h2) (relIndex_dvd_of_le_left _ ?_)
    intro w hw
    obtain ⟨k, hk, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 hw
    have h4 := (mem_centralizer_singleton_iff.1 hk).eq
    refine mem_centralizer_singleton_iff.2 ?_
    change g * k * g⁻¹ * (g * x * g⁻¹) = g * x * g⁻¹ * (g * k * g⁻¹)
    calc g * k * g⁻¹ * (g * x * g⁻¹) = g * (k * x) * g⁻¹ := by group
      _ = g * (x * k) * g⁻¹ := by rw [h4]
      _ = _ := by group
  -- `F` is a finite extension of its centre `Z`
  let Z : Subgroup G := centralizer (F : Set G) ⊓ F
  have hZn : Z.Normal := inferInstance
  have hZF : ∀ x ∈ Z, ∀ f ∈ F, x * f = f * x := fun x hx f hf =>
    (mem_centralizer_iff.1 hx.1 f hf).symm
  have hZfin : Z.relIndex F ≠ 0 := by
    have h1 : (⨅ e : (F ⊓ B : Subgroup G), centralizer {(e : G)}).relIndex A ≠ 0 :=
      relIndex_iInf_ne_zero fun e => (hF _).1 e.2.1
    rw [← inf_relIndex_right] at h1
    have h2 := relIndex_ne_zero_trans h1 (S.relIndex_ne_zero hAF hfin)
    rw [inf_relIndex_right]
    refine ne_zero_of_dvd_ne_zero h2 (relIndex_dvd_of_le_left _ ?_)
    intro w hw
    refine mem_centralizer_iff.2 fun f hf => ?_
    obtain ⟨a, ha, x, hx, rfl⟩ := S.fac f
    have h3 : w * x = x * w := (mem_centralizer_singleton_iff.1 (mem_iInf.1 hw.1
      ⟨x, (F.mul_mem_cancel_left (hAF ha)).1 hf, hx⟩)).eq
    rw [mul_assoc, ← h3, ← mul_assoc, ← mul_assoc, S.commA a ha w hw.2]
  -- `C` acts trivially on the finite group `F / Z`
  have hCF : ∀ c ∈ C, ∀ f ∈ F, c * f * c⁻¹ * f⁻¹ ∈ Z := by
    intro c hc f hf
    have h1 : (conjugatesOf (QuotientGroup.mk' Z f)).Finite := by
      have h2 := relIndex_ker (K := F) (QuotientGroup.mk' Z)
      rw [QuotientGroup.ker_mk'] at h2
      have h3 : Finite (F.map (QuotientGroup.mk' Z)) :=
        Nat.finite_of_card_ne_zero (h2 ▸ hZfin)
      refine (Set.toFinite (F.map (QuotientGroup.mk' Z) : Set (G ⧸ Z))).subset ?_
      intro w hw
      obtain ⟨g, rfl⟩ := isConj_iff.1 (show IsConj (QuotientGroup.mk' Z f) w from hw)
      induction g using QuotientGroup.induction_on with | H g => ?_
      exact ⟨g * f * g⁻¹, hFn.conj_mem f hf g, by simp⟩
    have h2 := index_centralizer_ne_zero h1
    rw [← index_comap_of_surjective _ (QuotientGroup.mk'_surjective Z)] at h2
    have h3 := (mem_centralizer_singleton_iff.1 (S.le_of_index h2 hc)).eq
    rw [← map_mul, ← map_mul] at h3
    have h4 := hZn.conj_mem _ (QuotientGroup.eq.1 h3.symm) (f * c)
    convert h4 using 1
    group
  -- so `CZ` is a soluble normal subgroup
  have hN : (C ⊔ Z).Normal := by
    refine normal_of_fac S.fac ?_ ?_
    · intro a ha n hn
      obtain ⟨c, hc, w, hw, rfl⟩ := mem_sup_of_normal_right.1 hn
      have h1 := Z.mul_mem (Z.inv_mem (hCF c hc a (hAF ha))) (hZn.conj_mem w hw (c * a))
      have h2 : a * (c * w) * a⁻¹ = c * (c⁻¹ * ((c * a * c⁻¹ * a⁻¹)⁻¹ *
          (c * a * w * (c * a)⁻¹)) * c⁻¹⁻¹) := by group
      rw [h2]
      exact (C ⊔ Z).mul_mem (mem_sup_left hc) (mem_sup_right (hZn.conj_mem _ h1 c⁻¹))
    · intro x hx n hn
      obtain ⟨c, hc, w, hw, rfl⟩ := mem_sup_of_normal_right.1 hn
      have h2 : x * (c * w) * x⁻¹ = (x * c * x⁻¹) * (x * w * x⁻¹) := by group
      rw [h2]
      exact (C ⊔ Z).mul_mem (mem_sup_left (S.conj_mem hx hc)) (mem_sup_right (hZn.conj_mem w hw x))
  refine hG (S.isSolvable_of_le (N := C ⊔ Z) (isSolvable_of_commutator_mem (Z := Z)
    (fun x hx y hy => hZF x hx y hy.2) ?_) le_sup_left)
  intro x hx y hy
  obtain ⟨c, hc, w, hw, rfl⟩ := mem_sup_of_normal_right.1 hx
  obtain ⟨d, hd, v, hv, rfl⟩ := mem_sup_of_normal_right.1 hy
  rw [← QuotientGroup.eq_one_iff]
  have hw' : (w : G ⧸ Z) = 1 := (QuotientGroup.eq_one_iff w).2 hw
  have hv' : (v : G ⧸ Z) = 1 := (QuotientGroup.eq_one_iff v).2 hv
  have hcd : (c : G ⧸ Z) * d = d * c := congrArg (QuotientGroup.mk' Z) (S.commC c hc d hd)
  simp [hw', hv', hcd]

private lemma mem_commensurator (S : Setup A B C z) {x : G} (hx : x ∈ B)
    (h : A.relIndex (MulAut.conj x • A) ≠ 0) : x ∈ Commensurable.commensurator A := by
  have hpow : ∀ n : ℕ, A.relIndex (MulAut.conj (x ^ n) • A) ≠ 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, mul_smul]
      refine relIndex_ne_zero_trans h ?_
      rwa [relIndex_pointwise_smul]
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.1 (S.tors x hx)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h1 : x ^ m = x⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hxn])
  have h2 := hpow m
  rw [h1, ← relIndex_pointwise_smul (MulAut.conj x), ← mul_smul, ← map_mul, mul_inv_cancel,
    map_one, one_smul] at h2
  exact ⟨isFiniteRelIndex_iff_relIndex_ne_zero.2 h2, isFiniteRelIndex_iff_relIndex_ne_zero.2 h⟩

-- Reduction to a quotient in which `A` meets its conjugate by `x` trivially, for all elements `x`
-- of `B` outside a finite subgroup.
private lemma reduction (S : Setup A B C z) (hG : ¬ Group.IsSolvable G) :
    ∃ (K : Subgroup G) (_ : K.Normal), Group.IsSolvable K ∧ ¬ C ≤ K ∧
      ∃ M : Subgroup (G ⧸ K), A.map (QuotientGroup.mk' K) ≤ M ∧
        Finite (M ⊓ B.map (QuotientGroup.mk' K) : Subgroup (G ⧸ K)) ∧
        ∀ x ∈ B.map (QuotientGroup.mk' K), x ∉ M → ∀ a ∈ A.map (QuotientGroup.mk' K),
          x * a * x⁻¹ ∈ A.map (QuotientGroup.mk' K) → a = 1 := by
  set M := Commensurable.commensurator A with hM
  have hAM : A ≤ M := by
    intro a ha
    rw [hM, Commensurable.commensurator_mem_iff, conj_smul_eq_self_of_mem ha]
  have hfin : Finite (M ⊓ B : Subgroup G) := (S.finite_or_top hG hAM).resolve_right
    fun h => hG (S.isSolvable_of_commensurator h)
  have hcen : ∀ x ∈ B, x ∉ M → ∀ a ∈ A, x * a * x⁻¹ ∈ A → a ∈ center G := by
    intro x hx hxM a ha hxa
    have hH : A ⊔ MulAut.conj x⁻¹ • A = ⊤ := by
      refine (S.finite_or_top hG le_sup_left).resolve_left fun h => ?_
      refine hxM ((M.inv_mem_iff).1 (S.mem_commensurator (B.inv_mem hx) fun h0 => ?_))
      exact S.relIndex_ne_zero le_sup_left h (relIndex_eq_zero_of_le_right le_sup_right h0)
    have h1 : A ⊔ MulAut.conj x⁻¹ • A ≤ centralizer {a} := by
      refine sup_le (fun b hb => mem_centralizer_singleton_iff.2 (S.commA b hb a ha)) ?_
      intro w hw
      obtain ⟨b, hb, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 hw
      refine mem_centralizer_singleton_iff.2 ?_
      change x⁻¹ * b * x⁻¹⁻¹ * a = a * (x⁻¹ * b * x⁻¹⁻¹)
      calc x⁻¹ * b * x⁻¹⁻¹ * a = x⁻¹ * (b * (x * a * x⁻¹)) * x := by group
        _ = x⁻¹ * ((x * a * x⁻¹) * b) * x := by rw [S.commA b hb _ hxa]
        _ = _ := by group
    rw [hH, top_le_iff] at h1
    rw [mem_center_iff]
    exact fun g => (mem_centralizer_singleton_iff.1 (h1 ▸ mem_top g)).eq
  have hK : (A ⊓ center G).Normal := ⟨fun n hn g => by
    rw [(mem_center_iff.1 hn.2 g), mul_inv_cancel_right]; exact hn⟩
  have hKs : Group.IsSolvable (A ⊓ center G : Subgroup G) :=
    isSolvable_of_subgroup_comm fun x hx y hy => S.commA x hx.1 y hy.1
  refine ⟨A ⊓ center G, hK, hKs, fun h => hG (S.isSolvable_of_le hKs h),
    M.map (QuotientGroup.mk' _), map_mono hAM, ?_, ?_⟩
  · refine Finite.of_surjective (fun x : (M ⊓ B : Subgroup G) =>
      (⟨QuotientGroup.mk' (A ⊓ center G) x, mem_map_of_mem _ x.2.1, mem_map_of_mem _ x.2.2⟩ :
        (M.map (QuotientGroup.mk' (A ⊓ center G)) ⊓ B.map (QuotientGroup.mk' (A ⊓ center G)) :
          Subgroup (G ⧸ (A ⊓ center G))))) ?_
    rintro ⟨_, ⟨m, hm, rfl⟩, ⟨x, hx, hxm⟩⟩
    refine ⟨⟨x, ?_, hx⟩, Subtype.ext hxm⟩
    have h1 := hAM (QuotientGroup.eq.1 hxm).1
    have h2 := M.mul_mem hm (M.inv_mem h1)
    simpa using h2
  · rintro _ ⟨x, hx, rfl⟩ hxM _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    refine (QuotientGroup.eq_one_iff a).2
      ⟨ha, hcen x hx (fun h => hxM (mem_map_of_mem _ h)) a ha ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul] at hab
    have h1 := A.mul_mem hb (QuotientGroup.eq.1 hab).1
    simpa using h1

-- The normalizer of `C`.
private def nor (S : Setup A B C z) : Subgroup G where
  carrier := {g | ∀ c ∈ C, g * c * g⁻¹ ∈ C}
  one_mem' := by simp
  mul_mem' := by
    intro g k hg hk c hc
    have := hg _ (hk c hc)
    convert this using 1; group
  inv_mem' := by
    intro g hg c hc
    have := S.inf
    have h1 : Infinite (MulAut.conj g • C : Subgroup G) :=
      (Subgroup.equivSMul (MulAut.conj g) C).toEquiv.infinite_iff.1 this
    have h2 : MulAut.conj g • C ≤ B := by
      intro w hw
      obtain ⟨d, hd, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 hw
      exact S.le (hg d hd)
    obtain ⟨d, hd, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 (S.min _ h2 h1 hc)
    change g⁻¹ * (g * d * g⁻¹) * g⁻¹⁻¹ ∈ C
    convert hd using 1; group

private lemma le_nor (S : Setup A B C z) : B ≤ S.nor := fun _ hx _ hc => S.conj_mem hx hc

-- The normalizer of `C` is soluble.
private lemma isSolvable_nor (S : Setup A B C z) : Group.IsSolvable S.nor := by
  let W : Subgroup G :=
    { carrier := {g | ∃ a ∈ A, a ∈ S.nor ∧ ∃ c ∈ C, g = a * c}
      one_mem' := ⟨1, A.one_mem, one_mem _, 1, C.one_mem, by group⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, haN, c, hc, rfl⟩ ⟨a', ha', haN', c', hc', rfl⟩
        exact ⟨a * a', A.mul_mem ha ha', mul_mem haN haN', a'⁻¹ * c * a'⁻¹⁻¹ * c',
          C.mul_mem (inv_mem haN' c hc) hc', by group⟩
      inv_mem' := by
        rintro _ ⟨a, ha, haN, c, hc, rfl⟩
        exact ⟨a⁻¹, A.inv_mem ha, inv_mem haN, a * c⁻¹ * a⁻¹, haN _ (C.inv_mem hc), by group⟩ }
  have hWN : W ≤ S.nor := by
    rintro _ ⟨a, _, haN, c, hc, rfl⟩
    exact mul_mem haN (S.le_nor (S.le hc))
  have hW : Group.IsSolvable W := by
    refine isSolvable_of_commutator_mem S.commC ?_
    rintro _ ⟨a, ha, haN, c, hc, rfl⟩ _ ⟨a', ha', haN', c', hc', rfl⟩
    have h1 : a * c * (a' * c') * (a * c)⁻¹ * (a' * c')⁻¹ = (a * c * a⁻¹) *
        ((a * a') * (c' * c⁻¹) * (a * a')⁻¹) * ((a * a' * a⁻¹) * c'⁻¹ * a'⁻¹) := by group
    rw [h1, S.commA a ha a' ha', mul_inv_cancel_right]
    exact C.mul_mem (C.mul_mem (haN c hc) (mul_mem haN' haN _ (C.mul_mem hc' (C.inv_mem hc))))
      (haN' _ (C.inv_mem hc'))
  refine isSolvable_of_two_cosets hWN hW fun x hx y hy hxW hyW => ?_
  obtain ⟨a, ha, s, hs, rfl⟩ := S.fac x
  obtain ⟨a', ha', t, ht, rfl⟩ := S.fac y
  have haN : a ∈ S.nor := (S.nor.mul_mem_cancel_right (S.le_nor hs)).1 hx
  have haN' : a' ∈ S.nor := (S.nor.mul_mem_cancel_right (S.le_nor ht)).1 hy
  have hsC : s ∉ C := fun h => hxW ⟨a, ha, haN, s, h, rfl⟩
  have htC : t ∉ C := fun h => hyW ⟨a', ha', haN', t, h, rfl⟩
  exact ⟨a * a'⁻¹, A.mul_mem ha (A.inv_mem ha'), mul_mem haN (inv_mem haN'), a' * (s * t⁻¹) * a'⁻¹,
    haN' _ (S.two s hs hsC t ht htC), by group⟩

-- The dihedral case, when `A` meets its conjugates by the elements of `B` outside a finite subgroup
-- trivially.
private lemma isSolvable_dihedral_aux (S : Setup A B C 1) {M : Subgroup G} (hAM : A ≤ M)
    (hfin : Finite (M ⊓ B : Subgroup G))
    (hM : ∀ x ∈ B, x ∉ M → ∀ a ∈ A, x * a * x⁻¹ ∈ A → a = 1) : Group.IsSolvable G := by
  by_contra hG
  obtain ⟨b, hb, hbC⟩ : ∃ b ∈ B, b ∉ C := by
    by_contra hcon
    push Not at hcon
    exact hG (S.isSolvable_of_inf_eq (H := ⊤) le_top
      (by rw [top_inf_eq]; exact le_antisymm hcon S.le))
  have hAC : ∀ s ∈ B, s ∈ A → s ∈ C := by
    intro s hs hsA
    by_contra hsC
    refine hG (isSolvable_of_fac S.commA S.commC fun g => ?_)
    obtain ⟨a, ha, x, hx, rfl⟩ := S.fac g
    by_cases hxC : x ∈ C
    · exact ⟨a, ha, x, hxC, rfl⟩
    · refine ⟨a * s, A.mul_mem ha hsA, s⁻¹ * x, ?_, by group⟩
      simpa using S.two s⁻¹ (B.inv_mem hs) (fun h => hsC (by simpa using h)) x⁻¹ (B.inv_mem hx)
        (fun h => hxC (by simpa using h))
  -- the `C`-orbit of the base point of `G ⧸ A`
  let V : Set (G ⧸ A) := {q | ∃ c ∈ C, (c : G ⧸ A) = q}
  have hVx : ∀ x ∈ B, ((x : G ⧸ A) ∈ V ↔ x ∈ C) := by
    intro x hx
    refine ⟨?_, fun h => ⟨x, h, rfl⟩⟩
    rintro ⟨c, hc, h⟩
    have h1 := C.mul_mem hc (hAC _ (B.mul_mem (B.inv_mem (S.le hc)) hx) (QuotientGroup.eq.1 h))
    simpa using h1
  have hcov : ∀ q : G ⧸ A, ∃ x ∈ B, (x : G ⧸ A) = q := by
    intro q
    induction q using QuotientGroup.induction_on with | H g => ?_
    obtain ⟨x, hx, a, ha, rfl⟩ := fac_swap S.fac g
    exact ⟨x, hx, QuotientGroup.eq.2 (by simpa using ha)⟩
  have hV1 : ∀ c ∈ C, ∀ q : G ⧸ A, c • q ∈ V ↔ q ∈ V := by
    intro c hc q
    obtain ⟨x, hx, rfl⟩ := hcov q
    change ((c * x : G) : G ⧸ A) ∈ V ↔ _
    rw [hVx _ (B.mul_mem (S.le hc) hx), hVx x hx, C.mul_mem_cancel_left hc]
  have hV2 : ∀ s ∈ B, s ∉ C → ∀ q : G ⧸ A, s • q ∈ V ↔ q ∉ V := by
    intro s hs hsC q
    obtain ⟨x, hx, rfl⟩ := hcov q
    change ((s * x : G) : G ⧸ A) ∈ V ↔ _
    rw [hVx _ (B.mul_mem hs hx), hVx x hx]
    refine ⟨fun h hxC => hsC ((C.mul_mem_cancel_right hxC).1 h), fun h => ?_⟩
    simpa using S.two s hs hsC x⁻¹ (B.inv_mem hx) (fun h' => h (by simpa using h'))
  have hVinf : V.Infinite := by
    intro hVf
    have : Finite V := hVf
    let f : C ⧸ A.subgroupOf C → V :=
      Quotient.lift (fun c : C => ⟨((c : G) : G ⧸ A), c, c.2, rfl⟩) fun c d hcd => by
        have h : c⁻¹ * d ∈ A.subgroupOf C := QuotientGroup.leftRel_apply.1 hcd
        exact Subtype.ext (QuotientGroup.eq.2 h)
    have hf : Function.Injective f := by
      intro q r
      induction q using QuotientGroup.induction_on with | H c => ?_
      induction r using QuotientGroup.induction_on with | H d => ?_
      intro hqr
      have h2 : ((c : G) : G ⧸ A) = ((d : G) : G ⧸ A) := congrArg Subtype.val hqr
      have h3 : (c : G)⁻¹ * d ∈ A := QuotientGroup.eq.1 h2
      exact QuotientGroup.eq.2 (show c⁻¹ * d ∈ A.subgroupOf C from h3)
    have := Finite.of_injective f hf
    have h2 : C ≤ M ⊓ B :=
      le_inf ((S.le_of_relIndex (H := A) index_ne_zero_of_finite).trans hAM) S.le
    exact not_finite_iff_infinite.2 S.inf (Finite.of_injective _ (Subgroup.inclusion_injective h2))
  have hVc : ¬ ∀ᶠ q in Filter.cofinite, q ∈ V := by
    intro h
    have h1 := (MulAction.injective b).tendsto_cofinite.eventually h
    refine hVinf ?_
    rw [Filter.eventually_cofinite] at h1
    refine h1.subset fun q hq => ?_
    change ¬ b • q ∈ V
    rw [hV2 b hb hbC, not_not]
    exact hq
  -- an element of `A` not normalizing `C` moves almost all points outside `V` into `V`
  have hdich : ∀ a ∈ A, a ∉ S.nor → ∀ᶠ q in Filter.cofinite, q ∉ V → a • q ∈ V := by
    intro a ha haN
    let P : Set G := {t | t ∈ B ∧ t ∉ C ∧ a * t * a⁻¹ ∈ B ∧ a * t * a⁻¹ ∉ C}
    have hP : P.Finite := by
      by_contra hP
      obtain ⟨t₀, ht₀⟩ := Set.Infinite.nonempty hP
      have : Infinite P := Set.infinite_coe_iff.2 hP
      have h1 : Infinite (C ⊓ C.comap (MulAut.conj a).toMonoidHom : Subgroup G) := by
        refine Infinite.of_injective (fun t : P => ⟨(t : G) * t₀⁻¹, ?_, ?_⟩) ?_
        · exact S.two t t.2.1 t.2.2.1 t₀ ht₀.1 ht₀.2.1
        · change a * (t * t₀⁻¹) * a⁻¹ ∈ C
          have h2 := S.two _ t.2.2.2.1 t.2.2.2.2 _ ht₀.2.2.1 ht₀.2.2.2
          convert h2 using 1; group
        · intro t t' h
          exact Subtype.ext (mul_right_cancel (congrArg Subtype.val h))
      exact haN fun c hc => (S.min _ (inf_le_left.trans S.le) h1 hc).2
    rw [Filter.eventually_cofinite]
    have hE : (((M ⊓ B : Subgroup G) : Set G)).Finite := Set.toFinite _
    refine ((hP.image fun t : G => (t : G ⧸ A)).union
      (hE.image fun s : G => a⁻¹ • (s : G ⧸ A))).subset ?_
    intro q hq
    change ¬ (q ∉ V → a • q ∈ V) at hq
    push Not at hq
    obtain ⟨hqV, haq⟩ := hq
    obtain ⟨t, ht, rfl⟩ := hcov q
    rw [hVx t ht] at hqV
    obtain ⟨s, hs, a', ha', hsa⟩ := fac_swap S.fac (a * t)
    have h1 : a • (t : G ⧸ A) = (s : G ⧸ A) := by
      change ((a * t : G) : G ⧸ A) = _
      rw [hsa]
      exact QuotientGroup.eq.2 (by simpa using ha')
    rw [h1, hVx s hs] at haq
    by_cases hsM : s ∈ M
    · exact Or.inr ⟨s, ⟨hsM, hs⟩, by change a⁻¹ • (s : G ⧸ A) = _; rw [← h1, inv_smul_smul]⟩
    · refine Or.inl ⟨t, ?_, rfl⟩
      have h2 : a * t * a⁻¹ = s * (a' * a⁻¹) := by rw [hsa, mul_assoc]
      have h3 : a' * a⁻¹ = 1 := by
        refine hM s hs hsM _ (A.mul_mem ha' (A.inv_mem ha)) ?_
        have hss := S.sq s hs haq
        have h4 : s * (a' * a⁻¹) * (s * (a' * a⁻¹)) = 1 := by
          rw [← h2]
          calc a * t * a⁻¹ * (a * t * a⁻¹) = a * (t * t) * a⁻¹ := by group
            _ = 1 := by rw [S.sq t ht hqV]; group
        have h5 : s * (a' * a⁻¹) * s⁻¹ = (a' * a⁻¹)⁻¹ := by
          rw [inv_eq_of_mul_eq_one_left hss]
          exact eq_inv_of_mul_eq_one_left (by rw [mul_assoc]; exact h4)
        rw [h5]
        exact A.inv_mem (A.mul_mem ha' (A.inv_mem ha))
      rw [h3, mul_one] at h2
      exact ⟨ht, hqV, by rwa [h2], by rwa [h2]⟩
  obtain ⟨a₀, ha₀, ha₀N⟩ : ∃ a ∈ A, a ∉ S.nor := by
    by_contra hcon
    push Not at hcon
    have : C.Normal := normal_of_fac S.fac (fun a ha => hcon a ha) fun x hx => S.le_nor hx
    exact hG (S.isSolvable_of_le (isSolvable_of_subgroup_comm S.commC) le_rfl)
  -- some `a'` in `A` moves almost all points of `V` out of `V`
  obtain ⟨a', ha', ha'V⟩ : ∃ a' ∈ A, ∀ᶠ q in Filter.cofinite, q ∈ V → a' • q ∉ V := by
    obtain ⟨a', ha', x, hx, he⟩ := S.fac (b * a₀)
    have ha'N : a' ∉ S.nor := by
      intro h
      have h1 : a₀ = b⁻¹ * (a' * x) := by rw [← he]; group
      exact ha₀N (h1 ▸ mul_mem (inv_mem (S.le_nor hb)) (mul_mem h (S.le_nor hx)))
    have h1 : ∀ᶠ q in Filter.cofinite, x⁻¹ • q ∉ V → a' • q ∉ V := by
      have h2 := (MulAction.injective x⁻¹).tendsto_cofinite.eventually (hdich a₀ ha₀ ha₀N)
      filter_upwards [h2] with q hq hqV
      have h3 : a' • q = b • a₀ • x⁻¹ • q := by
        rw [← mul_smul, ← mul_smul, he, mul_inv_cancel_right]
      rw [h3, hV2 b hb hbC, not_not]
      exact hq hqV
    by_cases hxC : x ∈ C
    · refine absurd ?_ hVc
      filter_upwards [h1, hdich a' ha' ha'N] with q hq hq'
      by_contra hqV
      exact hq (by rwa [hV1 _ (C.inv_mem hxC)]) (hq' hqV)
    · refine ⟨a', ha', ?_⟩
      filter_upwards [h1] with q hq hqV
      exact hq (by rwa [hV2 _ (B.inv_mem hx) (fun h => hxC (by simpa using h)), not_not])
  -- hence the normalizer of `C` has index at most `2` in `G`
  have hind : ∀ a ∈ A, a ∉ S.nor → a * a' ∈ S.nor := by
    intro a ha haN
    by_contra hcon
    refine hVc ?_
    have h1 : ∀ᶠ q in Filter.cofinite, (a * a') • q ∈ V := by
      have h2 := (MulAction.injective a').tendsto_cofinite.eventually (hdich a ha haN)
      filter_upwards [hdich _ (A.mul_mem ha ha') hcon, h2, ha'V] with q hq hq1 hq2
      by_cases hqV : q ∈ V
      · rw [mul_smul]
        exact hq1 (hq2 hqV)
      · exact hq hqV
    have h3 := (MulAction.injective (a * a')⁻¹).tendsto_cofinite.eventually h1
    filter_upwards [h3] with q hq
    rwa [smul_inv_smul] at hq
  refine hG (isSolvable_of_top (isSolvable_of_two_cosets le_top S.isSolvable_nor ?_))
  intro x _ y _ hx hy
  obtain ⟨s, hs, a, ha, rfl⟩ := fac_swap S.fac x
  obtain ⟨t, ht, d, hd, rfl⟩ := fac_swap S.fac y
  have haN : a ∉ S.nor := fun h => hx (mul_mem (S.le_nor hs) h)
  have hdN : d ∉ S.nor := fun h => hy (mul_mem (S.le_nor ht) h)
  have h1 : s * a * (t * d)⁻¹ = s * (a * a' * (d * a')⁻¹) * t⁻¹ := by group
  rw [h1]
  exact mul_mem (mul_mem (S.le_nor hs) (mul_mem (hind a ha haN) (inv_mem (hind d hd hdN))))
    (inv_mem (S.le_nor ht))

-- The case of a trivial involution `z`, where the elements of `B` outside `C` are involutions.
private lemma isSolvable_dihedral (S : Setup A B C 1) : Group.IsSolvable G := by
  by_contra hG
  obtain ⟨K, hK, hKs, hCK, M, hAM, hfin, hM⟩ := S.reduction hG
  have h1 := S.quotient hCK
  rw [map_one] at h1
  have := h1.isSolvable_dihedral_aux hAM hfin hM
  exact hG (Group.isSolvable_of_subgroup_quotient K)

-- The subgroup generated by the conjugates of `z` is normal.
private lemma normal_closure_conj_z (S : Setup A B C z) :
    (closure {w | ∃ a ∈ A, w = a * z * a⁻¹}).Normal := by
  refine normal_of_fac S.fac (fun a ha => conj_mem_closure ?_) fun x hx => conj_mem_closure ?_
  · rintro _ ⟨d, hd, rfl⟩
    exact subset_closure ⟨a * d, A.mul_mem ha hd, by group⟩
  · rintro _ ⟨d, hd, rfl⟩
    obtain ⟨a, ha, y, hy, he⟩ := S.fac (x * d)
    refine subset_closure ⟨a, ha, ?_⟩
    calc x * (d * z * d⁻¹) * x⁻¹ = (x * d) * z * (x * d)⁻¹ := by group
      _ = a * (y * z * y⁻¹) * a⁻¹ := by rw [he]; group
      _ = _ := by rw [S.z_comm hy, mul_inv_cancel_right]

-- If `z` has a conjugate `a₁⁻¹ z a₁` in `A (B \ C)`, then `z` is conjugate to an element of `A`.
private lemma conj_of_mul_eq {a₁ φ s : G} (hz : z * z = 1) (hs : s * s = z)
    (hc : φ * a₁ = a₁ * φ) (h : a₁⁻¹ * z * a₁ = φ * s) :
    z = (s * z * a₁)⁻¹ * (φ * φ) * (s * z * a₁) := by
  have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_left hz
  have h1 : φ * s * (φ * s) = 1 := by
    rw [← h]
    calc a₁⁻¹ * z * a₁ * (a₁⁻¹ * z * a₁) = a₁⁻¹ * (z * z) * a₁ := by group
      _ = 1 := by rw [hz]; group
  have hA : s⁻¹ * φ * s = z * φ⁻¹ := by
    have h2 : s * φ * s = φ⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← h1]; group)
    calc s⁻¹ * φ * s = (s * s)⁻¹ * (s * φ * s) := by group
      _ = _ := by rw [hs, h2, hzi]
  have hB : φ⁻¹ * z * (φ⁻¹ * z) = a₁ * z * a₁⁻¹ := by
    have h2 : s = a₁⁻¹ * (φ⁻¹ * z) * a₁ := by
      calc s = φ⁻¹ * (φ * s) := by group
        _ = φ⁻¹ * a₁⁻¹ * z * a₁ := by rw [← h]; group
        _ = (a₁ * φ)⁻¹ * z * a₁ := by group
        _ = _ := by rw [← hc]; group
    calc φ⁻¹ * z * (φ⁻¹ * z) =
        a₁ * ((a₁⁻¹ * (φ⁻¹ * z) * a₁) * (a₁⁻¹ * (φ⁻¹ * z) * a₁)) * a₁⁻¹ := by group
      _ = _ := by rw [← h2, hs]
  have hC : s⁻¹ * (φ * φ) * s = z * (a₁ * z * a₁⁻¹) * z := by
    calc s⁻¹ * (φ * φ) * s = (s⁻¹ * φ * s) * (s⁻¹ * φ * s) := by group
      _ = z * φ⁻¹ * (z * φ⁻¹) * (z * z) := by rw [hA, hz, mul_one]
      _ = z * (φ⁻¹ * z * (φ⁻¹ * z)) * z := by group
      _ = _ := by rw [hB]
  calc z = a₁⁻¹ * (z * z) * a₁ * z * a₁⁻¹ * (z * z) * a₁ := by rw [hz]; group
    _ = a₁⁻¹ * z * (z * (a₁ * z * a₁⁻¹) * z) * z * a₁ := by group
    _ = a₁⁻¹ * z⁻¹ * (s⁻¹ * (φ * φ) * s) * z * a₁ := by rw [hC, hzi]
    _ = _ := by group

-- If `A` meets its conjugates by the elements of `B` outside a finite subgroup trivially, then `z`
-- lies in a soluble normal subgroup.
private lemma exists_normal_aux (S : Setup A B C z) (hz : z ≠ 1) {M : Subgroup G}
    (hAM : A ≤ M) (hfin : Finite (M ⊓ B : Subgroup G))
    (hM : ∀ x ∈ B, x ∉ M → ∀ a ∈ A, x * a * x⁻¹ ∈ A → a = 1) :
    ∃ N : Subgroup G, N.Normal ∧ Group.IsSolvable N ∧ z ∈ N := by
  have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_left S.zz
  set N := closure {w | ∃ a ∈ A, w = a * z * a⁻¹} with hN
  have hNn : N.Normal := S.normal_closure_conj_z
  have hzN : z ∈ N := subset_closure ⟨1, A.one_mem, by group⟩
  refine ⟨N, hNn, ?_, hzN⟩
  by_cases hzM : z ∈ M
  · -- `z` has finitely many conjugates
    have hNM : N ≤ M := by
      rw [hN, closure_le]
      rintro _ ⟨a, ha, rfl⟩
      exact M.mul_mem (M.mul_mem (hAM ha) hzM) (M.inv_mem (hAM ha))
    have h1 : A.relIndex N ≠ 0 := fun h =>
      S.relIndex_ne_zero hAM hfin (relIndex_eq_zero_of_le_right hNM h)
    obtain ⟨x, hx, hxM⟩ : ∃ x ∈ B, x ∉ M := by
      by_contra hcon
      push Not at hcon
      exact not_finite_iff_infinite.2 S.inf
        (Finite.of_injective _ (inclusion_injective (le_inf (S.le.trans hcon) S.le)))
    have h2 : (MulAut.conj x • A).relIndex N ≠ 0 := by
      have h3 : MulAut.conj x • N = N := hNn.conj_smul_eq_self x
      rw [← h3, relIndex_pointwise_smul]
      exact h1
    have h3 : A ⊓ MulAut.conj x • A = ⊥ := by
      rw [eq_bot_iff]
      rintro w ⟨hw, hw'⟩
      obtain ⟨a, ha, rfl⟩ := (mem_smul_pointwise_iff_exists _ _ _).1 hw'
      have h4 : a = 1 := hM x hx hxM a ha hw
      rw [h4, smul_one]
      exact one_mem _
    have h4 := relIndex_inf_ne_zero h1 h2
    rw [h3, relIndex_bot_left] at h4
    have hNfin : Finite N := Nat.finite_of_card_ne_zero h4
    refine isSolvable_of_subgroup_comm (closure_comm ?_)
    rintro _ ⟨a, ha, rfl⟩ _ ⟨d, hd, rfl⟩
    have h5 : (centralizer {d * z * d⁻¹}).FiniteIndex := by
      refine ⟨index_centralizer_ne_zero ((Set.toFinite (N : Set G)).subset ?_)⟩
      intro w hw
      obtain ⟨g, rfl⟩ := isConj_iff.1 (show IsConj _ w from hw)
      exact hNn.conj_mem _ (hNn.conj_mem _ hzN d) g
    have h6 : C ≤ (centralizer {d * z * d⁻¹}).normalCore := S.le_of_index FiniteIndex.index_ne_zero
    exact (mem_centralizer_singleton_iff.1 (h6 S.zC a)).eq
  -- now `A` is malnormal
  have hxM : ∀ x ∈ B, x ≠ 1 → x ∉ M := fun x hx hx1 h =>
    hzM ((zpowers_le.2 h) (S.uni x hx hx1))
  have hself : ∀ a ∈ A, a ≠ 1 → ∀ g, g * a = a * g → g ∈ A := by
    intro a ha ha1 g hg
    obtain ⟨x, hx, d, hd, rfl⟩ := fac_swap S.fac g
    by_cases hx1 : x = 1
    · rw [hx1, one_mul]
      exact hd
    · refine absurd (hM x hx (hxM x hx hx1) a ha ?_) ha1
      have h1 : x * a * x⁻¹ = a := by
        calc x * a * x⁻¹ = x * (a * d) * d⁻¹ * x⁻¹ := by group
          _ = (x * d * a) * (x * d)⁻¹ := by rw [S.commA a ha d hd]; group
          _ = a := by rw [hg]; group
      rwa [h1]
  by_cases hcase : ∀ a ∈ A, ∃ φ ∈ A, ∃ c ∈ C, a⁻¹ * z * a = φ * c
  · -- the commutators of `z` with `A` commute pairwise
    let W : Set G := {w | ∃ a ∈ A, w = ⁅a, z⁆}
    have hW : ∀ x ∈ W, ∀ y ∈ W, x * y = y * x := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨a₁, ha₁, rfl⟩
      obtain ⟨φ, hφ, c, hc, h1⟩ := hcase a₁ ha₁
      obtain ⟨ψ, hψ, d, hd, h2⟩ := hcase a ha
      have h1' : a₁⁻¹ * z * a₁⁻¹⁻¹ = c⁻¹ * φ⁻¹ := by
        rw [← mul_inv_rev, ← h1, mul_inv_rev, mul_inv_rev, inv_inv, hzi]
        group
      have h2' : z * a * z⁻¹ = (a * ψ) * (d * z⁻¹) := by
        calc z * a * z⁻¹ = a * (a⁻¹ * z * a) * z⁻¹ := by group
          _ = _ := by rw [h2]; group
      have hd' := C.mul_mem hd (C.inv_mem S.zC)
      have := ito_commute h1' h2' (S.commA _ (A.inv_mem ha₁) _ ha) (S.commA _ (A.inv_mem hφ) _ ha)
        (S.commA _ (A.inv_mem ha₁) _ (A.mul_mem ha hψ)) (S.commA _ (A.inv_mem hφ) _
        (A.mul_mem ha hψ)) rfl (S.commC _ hd' _ S.zC) (S.commC _ S.zC _ (C.inv_mem hc))
        (S.commC _ hd' _ (C.inv_mem hc))
      rw [inv_inv, hzi] at this
      exact this.eq
    have hWn : (closure W).Normal := by
      refine normal_of_fac S.fac (fun a ha => conj_mem_closure ?_) fun x hx => conj_mem_closure ?_
      · rintro _ ⟨d, hd, rfl⟩
        have h1 : a * ⁅d, z⁆ * a⁻¹ = ⁅a * d, z⁆ * ⁅a, z⁆⁻¹ := by
          simp only [commutatorElement_def]; group
        rw [h1]
        exact mul_mem (subset_closure ⟨a * d, A.mul_mem ha hd, rfl⟩)
          (inv_mem (subset_closure ⟨a, ha, rfl⟩))
      · rintro _ ⟨d, hd, rfl⟩
        obtain ⟨a, ha, y, hy, he⟩ := S.fac (x * d)
        refine subset_closure ⟨a, ha, ?_⟩
        exact conj_commutator (by rw [he, mul_assoc]) (S.z_comm hx)
          (S.z_comm (B.mul_mem hy (B.inv_mem hx)))
    refine isSolvable_of_commutator_mem (closure_comm hW) fun x hx y hy => ?_
    have h1 : N ≤ (zpowers (QuotientGroup.mk' (closure W) z)).comap
        (QuotientGroup.mk' (closure W)) := by
      rw [hN, closure_le]
      rintro _ ⟨a, ha, rfl⟩
      have h2 : QuotientGroup.mk' (closure W) (a * z * a⁻¹) = QuotientGroup.mk' (closure W) z := by
        rw [← mul_inv_eq_one, ← map_inv, ← map_mul]
        exact (QuotientGroup.eq_one_iff _).2 (subset_closure ⟨a, ha, rfl⟩)
      change _ ∈ zpowers _
      rw [h2]
      exact mem_zpowers _
    obtain ⟨m, hm⟩ := mem_zpowers_iff.1 (h1 hx)
    obtain ⟨n, hn⟩ := mem_zpowers_iff.1 (h1 hy)
    refine (QuotientGroup.eq_one_iff _).1 ?_
    change QuotientGroup.mk' (closure W) _ = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← hm, ← hn]
    group
  -- otherwise a conjugate of `z` lies in `A`, so `B` is abelian, which is impossible
  exfalso
  push Not at hcase
  obtain ⟨a₁, ha₁, h1⟩ := hcase
  obtain ⟨φ, hφ, s, hs, h2⟩ := S.fac (a₁⁻¹ * z * a₁)
  have hsC : s ∉ C := fun h => h1 φ hφ s h h2
  have h3 := conj_of_mul_eq S.zz (S.sq s hs hsC) (S.commA φ hφ a₁ ha₁) h2
  have h4 : φ * φ ≠ 1 := fun h => hz (by rw [h3, h]; group)
  have h5 : ∀ y ∈ B, s * z * a₁ * y * (s * z * a₁)⁻¹ ∈ A := by
    intro y hy
    refine hself _ (A.mul_mem hφ hφ) h4 _ ?_
    calc s * z * a₁ * y * (s * z * a₁)⁻¹ * (φ * φ) =
        s * z * a₁ * (y * ((s * z * a₁)⁻¹ * (φ * φ) * (s * z * a₁))) * (s * z * a₁)⁻¹ := by group
      _ = s * z * a₁ * (z * y) * (s * z * a₁)⁻¹ := by rw [← h3, S.z_comm hy]
      _ = s * z * a₁ * ((s * z * a₁)⁻¹ * (φ * φ) * (s * z * a₁) * y) * (s * z * a₁)⁻¹ := by
        rw [← h3]
      _ = _ := by group
  have h6 : ∀ c ∈ C, c * c = 1 := by
    intro c hc
    have h7 := S.commA _ (h5 s hs) _ (h5 c (S.le hc))
    have h8 : s * c = c * s := by
      generalize s * z * a₁ = g at h7
      calc s * c = g⁻¹ * (g * s * g⁻¹ * (g * c * g⁻¹)) * g := by group
        _ = c * s := by rw [h7]; group
    have h9 := S.out s hs hsC c hc
    rw [h8, mul_inv_cancel_right] at h9
    exact mul_eq_one_iff_eq_inv.2 h9
  have h7 : (C : Set G) ⊆ {1, z} := by
    intro c hc
    by_cases hc1 : c = 1
    · exact Or.inl hc1
    · refine Or.inr ?_
      obtain ⟨k, hk⟩ := mem_zpowers_iff.1 (S.uni c (S.le hc) hc1)
      have h8 : c ^ (2 : ℤ) = 1 := by rw [zpow_two, h6 c hc]
      obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
      · exact absurd (by rw [← hk, zpow_mul, h8, one_zpow]) hz
      · rw [Set.mem_singleton_iff, ← hk, zpow_add, zpow_mul, h8, one_zpow, one_mul, zpow_one]
  exact not_finite_iff_infinite.2 S.inf (Set.Finite.subset (Set.toFinite {1, z}) h7)

-- A factorized group as above is soluble.
private lemma isSolvable (S : Setup A B C z) : Group.IsSolvable G := by
  by_contra hG
  obtain ⟨K, hK, hKs, hCK, M, hAM, hfin, hM⟩ := S.reduction hG
  refine hG ?_
  have S' := S.quotient hCK
  have : Group.IsSolvable (G ⧸ K) := by
    by_contra hG'
    by_cases hz : QuotientGroup.mk' K z = 1
    · rw [hz] at S'
      exact hG' S'.isSolvable_dihedral
    · obtain ⟨N, hN, hNs, hzN⟩ := S'.exists_normal_aux hz hAM hfin hM
      by_cases hCN : C.map (QuotientGroup.mk' K) ≤ N
      · exact hG' (S'.isSolvable_of_le hNs hCN)
      · have S'' := S'.quotient hCN
        rw [show QuotientGroup.mk' N (QuotientGroup.mk' K z) = 1 from
          (QuotientGroup.eq_one_iff _).2 hzN] at S''
        have := S''.isSolvable_dihedral
        exact hG' (Group.isSolvable_of_subgroup_quotient N)
  exact Group.isSolvable_of_subgroup_quotient K

end Setup

/-! ### Locally quaternion groups -/

private lemma quaternion_a_ne_one {n : ℕ} [NeZero n] :
    (QuaternionGroup.a n : QuaternionGroup n) ≠ 1 := by
  rw [QuaternionGroup.one_def, Ne, QuaternionGroup.a.injEq, ZMod.natCast_eq_zero_iff]
  intro h
  have h1 := Nat.le_of_dvd (NeZero.pos n) h
  have := NeZero.pos n
  omega

private lemma quaternion_a_mul_a {n : ℕ} :
    (QuaternionGroup.a n : QuaternionGroup n) * QuaternionGroup.a n = 1 := by
  rw [QuaternionGroup.a_mul_a, ← Nat.cast_add, ← two_mul, ZMod.natCast_self, QuaternionGroup.a_zero]

-- A generalized quaternion group has a unique involution.
private lemma quaternion_eq_of_sq {n : ℕ} [NeZero n] {w : QuaternionGroup n} (hw : w * w = 1)
    (hw1 : w ≠ 1) : w = QuaternionGroup.a n := by
  cases w with
  | a j =>
    rw [QuaternionGroup.a_mul_a, QuaternionGroup.one_def, QuaternionGroup.a.injEq] at hw
    have h1 : 2 * n ∣ j.val + j.val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, ZMod.natCast_zmod_val, hw]
    have h2 := ZMod.val_lt j
    obtain ⟨m, hm⟩ := h1
    have h3 : j.val = n * m := by rw [mul_assoc] at hm; omega
    have h4 : m < 2 := by
      by_contra hcon
      have : n * 2 ≤ n * m := Nat.mul_le_mul_left n (not_lt.1 hcon)
      omega
    have h5 : m ≠ 0 := by
      rintro rfl
      apply hw1
      rw [QuaternionGroup.one_def, QuaternionGroup.a.injEq, ← ZMod.val_eq_zero, h3, mul_zero]
    have h6 : m = 1 := by omega
    rw [QuaternionGroup.a.injEq, ← ZMod.natCast_zmod_val j, h3, h6, mul_one]
  | xa j =>
    rw [QuaternionGroup.xa_mul_xa, add_sub_cancel_right] at hw
    exact absurd hw quaternion_a_ne_one

-- Two elements of a cyclic group of prime power order: one is a power of the other.
private lemma zpowers_le_total {g x y : G} {p r : ℕ} (hp : p.Prime) (hg : orderOf g = p ^ r)
    (hx : x ∈ zpowers g) (hy : y ∈ zpowers g) : zpowers x ≤ zpowers y ∨ zpowers y ≤ zpowers x := by
  obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 hx
  obtain ⟨j, rfl⟩ := mem_zpowers_iff.1 hy
  rw [zpowers_le_zpowers_iff, zpowers_le_zpowers_iff, hg]
  obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow hp).1 (Int.gcd_dvd_natAbs_right i ((p ^ r : ℕ) : ℤ))
  obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow hp).1 (Int.gcd_dvd_natAbs_right j ((p ^ r : ℕ) : ℤ))
  rw [hu, hv]
  exact (le_total v u).imp (pow_dvd_pow p) (pow_dvd_pow p)

-- An infinite chain of generalized quaternion subgroups, given by injective homomorphisms.
private lemma exists_chain {B : Subgroup G} {Q : ℕ → Subgroup G} (hQ : StrictMono Q)
    (hQk : ∀ i, ∃ k : ℕ, 1 ≤ k ∧ Nonempty (Q i ≃* QuaternionGroup (2 ^ k))) (hB : B = ⨆ i, Q i) :
    ∃ (m : ℕ → ℕ) (ψ : ∀ i, QuaternionGroup (2 ^ m i) →* G), (∀ i, i + 2 ≤ m i) ∧
      (∀ i, Function.Injective (ψ i)) ∧ Monotone (fun i => (ψ i).range) ∧
      ∀ x, x ∈ B ↔ ∃ i, x ∈ (ψ i).range := by
  choose k hk e using hQk
  have hcard : ∀ i, Nat.card (Q i) = 4 * 2 ^ k i := by
    intro i
    rw [Nat.card_congr (e i).some.toEquiv, Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hkm : ∀ i, k i < k (i + 1) := by
    intro i
    by_contra hcon
    have hfin : Finite (Q (i + 1)) := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
    have h1 : Q i = Q (i + 1) := by
      refine eq_of_le_of_card_ge (hQ.monotone (Nat.le_succ i)) ?_
      rw [hcard, hcard]
      exact Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right two_pos (not_lt.1 hcon))
    exact (hQ (Nat.lt_succ_self i)).ne h1
  have hki : ∀ i, i + 1 ≤ k i := by
    intro i
    induction i with
    | zero => exact hk 0
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (hkm i))
  let ψ : ∀ i, QuaternionGroup (2 ^ k i) →* G := fun i =>
    (Q i).subtype.comp (e i).some.symm.toMonoidHom
  have hr : ∀ i, (ψ i).range = Q i := by
    intro i
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 (e i).some.symm.surjective,
      ← MonoidHom.range_eq_map, range_subtype]
  refine ⟨fun i => k (i + 1), fun i => ψ (i + 1), fun i => hki (i + 1),
    fun i => (Q (i + 1)).subtype_injective.comp (e (i + 1)).some.symm.injective, ?_, ?_⟩
  · intro i j hij
    simp only [hr]
    exact hQ.monotone (Nat.succ_le_succ hij)
  · intro x
    simp only [hr]
    rw [hB, ← hQ.monotone.iSup_nat_add 1]
    exact mem_iSup_of_directed (Monotone.directed_le fun i j hij =>
      hQ.monotone (Nat.succ_le_succ hij))

-- A chain of generalized quaternion subgroups with union `B` provides the data of `Setup`: `C` is
-- the union of the cyclic subgroups of index `2`, and `z` is the unique involution of `B`.
private lemma exists_setup {A B : Subgroup G} (hA : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x)
    (hAB : ∀ g : G, ∃ a ∈ A, ∃ x ∈ B, g = a * x) {m : ℕ → ℕ}
    {ψ : ∀ i, QuaternionGroup (2 ^ m i) →* G} (hm : ∀ i, i + 2 ≤ m i)
    (hinj : ∀ i, Function.Injective (ψ i)) (hmono : Monotone fun i => (ψ i).range)
    (hB : ∀ x, x ∈ B ↔ ∃ i, x ∈ (ψ i).range) : ∃ C z, Setup A B C z := by
  have ho : ∀ i, orderOf (ψ i (QuaternionGroup.a 1)) = 2 ^ (m i + 1) := by
    intro i
    rw [orderOf_injective _ (hinj i), QuaternionGroup.orderOf_a_one, pow_succ']
  have hfo : ∀ i, IsOfFinOrder (ψ i (QuaternionGroup.a 1)) := fun i =>
    orderOf_pos_iff.1 (by rw [ho]; positivity)
  have ha : ∀ i j, ψ i (QuaternionGroup.a j) ∈ zpowers (ψ i (QuaternionGroup.a 1)) := by
    intro i j
    refine mem_zpowers_iff.2 ⟨j.val, ?_⟩
    rw [zpow_natCast, ← map_pow, QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val]
  have ha' : ∀ i, ∀ x ∈ zpowers (ψ i (QuaternionGroup.a 1)),
      ∃ j, ψ i (QuaternionGroup.a j) = x := by
    intro i x hx
    obtain ⟨k, hk⟩ := (hfo i).mem_powers_iff_mem_zpowers.2 hx
    exact ⟨k, by rw [← QuaternionGroup.a_one_pow, map_pow]; exact hk⟩
  have hcm : Monotone fun i => zpowers (ψ i (QuaternionGroup.a 1)) := by
    refine monotone_nat_of_le_succ fun i => ?_
    rw [zpowers_le]
    obtain ⟨w, hw⟩ := hmono (Nat.le_succ i) ⟨QuaternionGroup.a 1, rfl⟩
    cases w with
    | a j => exact hw ▸ ha (i + 1) j
    | xa j =>
      exfalso
      have h1 := ho i
      rw [← hw, orderOf_injective _ (hinj (i + 1)), QuaternionGroup.orderOf_xa] at h1
      have h2 : 2 ^ (2 + 1) ≤ 2 ^ (m i + 1) :=
        Nat.pow_le_pow_right two_pos (Nat.succ_le_succ ((Nat.le_add_left 2 i).trans (hm i)))
      omega
  set C : Subgroup G := ⨆ i, zpowers (ψ i (QuaternionGroup.a 1)) with hC
  have hmC : ∀ x, x ∈ C ↔ ∃ i, x ∈ zpowers (ψ i (QuaternionGroup.a 1)) := fun x =>
    mem_iSup_of_directed hcm.directed_le
  set z : G := ψ 0 (QuaternionGroup.a ((2 ^ m 0 : ℕ) : ZMod (2 * 2 ^ m 0))) with hz
  have hzB : ∀ i, z ∈ (ψ i).range := fun i => hmono (Nat.zero_le i) ⟨_, rfl⟩
  have hzz : z * z = 1 := by
    rw [hz, ← map_mul, quaternion_a_mul_a, map_one]
  have hz1 : z ≠ 1 := fun h => quaternion_a_ne_one (hinj 0 (by rw [map_one]; exact h))
  have hzu : ∀ i w, w * w = 1 → w ≠ 1 → ψ i w = z := by
    intro i w hw hw1
    obtain ⟨v, hv⟩ := hzB i
    have h1 : v * v = 1 := hinj i (by rw [map_mul, hv, hzz, map_one])
    have h2 : v ≠ 1 := fun h => hz1 (by rw [← hv, h, map_one])
    rw [quaternion_eq_of_sq hw hw1, ← hv, quaternion_eq_of_sq h1 h2]
  have hout : ∀ s ∈ B, s ∉ C → ∀ i₀, ∃ i, i₀ ≤ i ∧ ∃ j, ψ i (QuaternionGroup.xa j) = s := by
    intro s hs hsC i₀
    obtain ⟨i, hi⟩ := (hB s).1 hs
    obtain ⟨w, hw⟩ := hmono (le_max_right i₀ i) hi
    refine ⟨max i₀ i, le_max_left _ _, ?_⟩
    cases w with
    | a j => exact absurd ((hmC s).2 ⟨_, hw ▸ ha _ j⟩) hsC
    | xa j => exact ⟨j, hw⟩
  have hCB : C ≤ B := by
    intro x hx
    obtain ⟨i, hi⟩ := (hmC x).1 hx
    obtain ⟨j, hj⟩ := ha' i x hi
    exact (hB x).2 ⟨i, _, hj⟩
  have htwo : ∀ s ∈ B, s ∉ C → ∀ t ∈ B, t ∉ C → s * t⁻¹ ∈ C := by
    intro s hs hsC t ht htC
    obtain ⟨i₀, _, j₀, hj₀⟩ := hout s hs hsC 0
    obtain ⟨i, hi, l, hl⟩ := hout t ht htC i₀
    obtain ⟨w, hw⟩ := hmono hi ⟨_, hj₀⟩
    cases w with
    | a j => exact absurd ((hmC s).2 ⟨_, hw ▸ ha _ j⟩) hsC
    | xa j =>
      refine (hmC _).2 ⟨i, ?_⟩
      have h1 : s * t⁻¹ = ψ i (QuaternionGroup.a (l - j)) := by
        rw [mul_inv_eq_iff_eq_mul, ← hl, ← map_mul, QuaternionGroup.a_mul_xa, sub_sub_cancel]
        exact hw.symm
      rw [h1]
      exact ha i _
  have hord : ∀ i (x : QuaternionGroup (2 ^ m i)), ∃ r, orderOf x = 2 ^ r := by
    intro i x
    have h1 : orderOf x ∣ 2 ^ (m i + 2) := by
      have h2 := orderOf_dvd_card (x := x)
      rw [QuaternionGroup.card] at h2
      rwa [pow_add, mul_comm]
    obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h1
    exact ⟨r, hr⟩
  have hCinf : Infinite C := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    have h1 : zpowers (ψ (Nat.card C) (QuaternionGroup.a 1)) ≤ C := fun x hx => (hmC x).2 ⟨_, hx⟩
    have h2 := Nat.card_le_card_of_injective _ (inclusion_injective h1)
    rw [Nat.card_zpowers, ho] at h2
    have h3 : 2 ^ Nat.card C ≤ 2 ^ (m (Nat.card C) + 1) :=
      Nat.pow_le_pow_right two_pos (by have := hm (Nat.card C); omega)
    exact absurd (Nat.lt_two_pow_self (n := Nat.card C)) (not_lt.2 (h3.trans h2))
  have hCmin : ∀ H : Subgroup G, H ≤ B → Infinite H → C ≤ H := by
    intro H hH hHinf
    have h1 : ¬ ((H ⊓ C : Subgroup G) : Set G).Finite := by
      intro h1
      refine not_finite_iff_infinite.2 hHinf ?_
      by_cases hs : ∃ s ∈ H, s ∉ C
      · obtain ⟨s, hs, hsC⟩ := hs
        refine (h1.union (h1.image fun x => x * s)).subset fun t ht => ?_
        by_cases htC : t ∈ C
        · exact Or.inl ⟨ht, htC⟩
        · exact Or.inr ⟨t * s⁻¹, ⟨H.mul_mem ht (H.inv_mem hs), htwo t (hH ht) htC s (hH hs) hsC⟩,
            inv_mul_cancel_right t s⟩
      · push Not at hs
        exact h1.subset fun t ht => ⟨ht, hs t ht⟩
    intro x hx
    obtain ⟨i, hi⟩ := (hmC x).1 hx
    refine zpowers_le.2 ?_ hi
    obtain ⟨y, hy, hyi⟩ : ∃ y ∈ H ⊓ C, y ∉ zpowers (ψ i (QuaternionGroup.a 1)) := by
      by_contra hcon
      push Not at hcon
      have h2 : Finite (zpowers (ψ i (QuaternionGroup.a 1))) :=
        Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers, ho]; positivity)
      exact h1 ((Set.toFinite (zpowers (ψ i (QuaternionGroup.a 1)) : Set G)).subset hcon)
    obtain ⟨j, hj⟩ := (hmC y).1 hy.2
    rcases zpowers_le_total Nat.prime_two (ho (max i j))
      (hcm (le_max_left i j) (mem_zpowers _)) (hcm (le_max_right i j) hj) with h2 | h2
    · exact zpowers_le.2 hy.1 (h2 (mem_zpowers _))
    · exact absurd (h2 (mem_zpowers y)) hyi
  refine ⟨C, z, hA, ?_, hCB, hAB, hCinf, hCmin, ?_, ?_, htwo, ?_, ?_, hzz, ?_⟩
  · intro x hx y hy
    obtain ⟨i, hi⟩ := (hmC x).1 hx
    obtain ⟨j, hj⟩ := (hmC y).1 hy
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 (hcm (le_max_left i j) hi)
    obtain ⟨l, rfl⟩ := mem_zpowers_iff.1 (hcm (le_max_right i j) hj)
    exact (Commute.zpow_zpow_self _ k l).eq
  · intro x hx
    obtain ⟨i, w, rfl⟩ := (hB x).1 hx
    exact MonoidHom.isOfFinOrder _ (isOfFinOrder_of_finite w)
  · intro s hs hsC c hc
    obtain ⟨i₀, hi₀⟩ := (hmC c).1 hc
    obtain ⟨i, hi, j, rfl⟩ := hout s hs hsC i₀
    obtain ⟨l, rfl⟩ := ha' i c (hcm hi hi₀)
    rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq, ← map_mul, ← map_mul,
      QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa, add_sub_cancel_right]
  · intro s hs hsC
    obtain ⟨i, _, j, rfl⟩ := hout s hs hsC 0
    rw [← map_mul, QuaternionGroup.xa_mul_xa, add_sub_cancel_right]
    exact hzu i _ quaternion_a_mul_a quaternion_a_ne_one
  · exact (hmC z).2 ⟨0, ha 0 _⟩
  · intro x hx hx1
    obtain ⟨i, w, rfl⟩ := (hB x).1 hx
    obtain ⟨r, hr⟩ := hord i w
    have hw1 : w ≠ 1 := fun h => hx1 (by rw [h, map_one])
    have hr0 : r ≠ 0 := by
      rintro rfl
      exact hw1 (orderOf_eq_one_iff.1 (by rw [hr, pow_zero]))
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
    refine mem_zpowers_iff.2 ⟨(2 ^ t : ℕ), ?_⟩
    rw [zpow_natCast, ← map_pow]
    refine hzu i _ ?_ ?_
    · rw [← pow_add, ← two_mul, ← pow_succ', ← Nat.succ_eq_add_one, ← hr, pow_orderOf_eq_one]
    · refine pow_ne_one_of_lt_orderOf (by positivity) ?_
      rw [hr]
      exact Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self t)

/--
**Products of abelian and locally quaternion groups are soluble.** Suppose that a group $G$ has an
abelian subgroup $A$ and a locally quaternion subgroup $B$ such that each element of $G$ can be
written as $ab$ with $a \in A$ and $b \in B$. Then $G$ is soluble.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 18.95 (A. I.
Sozutov) (not read; unverified); resolution: B. Amberg and Ya. Sysak, On products of groups with
abelian subgroups of small index, J. Group Theory 20 (2017), no. 6, 1061-1072, Corollary 1.2
(arXiv:1611.10093); their bound of 3 for the derived length (Theorem 1.1) is not proved here.
-/
public theorem abelianLocallyQuaternionProductSoluble_holds :
    abelianLocallyQuaternionProductSoluble := by
  rintro G _ A B hA ⟨Q, hQ, hQk, hB⟩ hAB
  obtain ⟨m, ψ, hm, hinj, hmono, hBψ⟩ := exists_chain hQ hQk hB
  have hfac : ∀ g : G, ∃ a ∈ A, ∃ x ∈ B, g = a * x := by
    intro g
    obtain ⟨a, ha, x, hx, h⟩ := Set.mem_mul.1 (hAB ▸ Set.mem_univ g)
    exact ⟨a, ha, x, hx, h.symm⟩
  obtain ⟨C, z, S⟩ := exists_setup hA hfac hm hinj hmono hBψ
  exact S.isSolvable

end MathlibExt.GroupTheory.AbelianLocallyQuaternionProductKourovka18Problem95Wanted
