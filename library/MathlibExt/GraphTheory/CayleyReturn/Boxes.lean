/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.CayleyReturn.CommutingPowers
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group

/-!
# Independent powers along a chain with abelian factors

For a finite set `A ⊆ P` with `NoBox P`, let `H = spanSteps A`. If `⁅H, H⁆ ≤ K ≤ H` and
`LowRank P K` holds, the same low-rank alternative holds for `H`. Its infinite cases record
witnesses in `P ∩ H`.
-/

@[expose] public section

open Subgroup
open scoped Pointwise commutatorElement

namespace MathlibExt.GraphTheory.CayleyReturn

variable {G : Type*} [Group G] {H K : Subgroup G} {a b : G} {P : Set G}

/-- Ordered products of nonnegative powers of `a` and `b` are all distinct. -/
def Plane (a b : G) : Prop := Function.Injective fun p : ℕ × ℕ ↦ a ^ p.1 * b ^ p.2

/-- No triple from `P` has distinct ordered products of nonnegative powers. -/
def NoBox (P : Set G) : Prop := ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P,
  ¬Function.Injective fun p : ℕ × ℕ × ℕ ↦ a ^ p.1 * (b ^ p.2.1 * c ^ p.2.2)

/-- Either `H` is finite, or some `a ∈ P ∩ H` has distinct integer powers and generates a
subgroup of finite index in `H`, or `PairCover H` holds and there exist `a, b ∈ P ∩ H` with
`Plane a b`. The plane need not use the elements witnessing the cover. -/
def LowRank (P : Set G) (H : Subgroup G) : Prop :=
  (H : Set G).Finite ∨
  (∃ a ∈ P, a ∈ H ∧ (Function.Injective fun n : ℤ ↦ a ^ n) ∧ Covered (H : Set G) (zpowers a)) ∨
  (PairCover H ∧ ∃ a ∈ P, a ∈ H ∧ ∃ b ∈ P, b ∈ H ∧ Plane a b)

/-- **Lifting a cyclic product cover.** Suppose finitely many right translates of a product of
two commuting cyclic subgroups cover `K`. If finitely many right cosets of `K` cover `H`, then
`H` also admits such a product cover. -/
theorem PairCover.lift (hp : PairCover K) (h : Covered (H : Set G) K) : PairCover H := by
  obtain ⟨x,y,hc,hf⟩ := hp
  exact ⟨x,y,hc,h.trans hf⟩

private theorem LowRank.lift (hp : LowRank P K) (hk : K ≤ H) (h : Covered (H : Set G) K) :
    LowRank P H := by
  rcases hp with hf | ⟨a,ha,ha',hi,hf⟩ | ⟨hc,a,ha,ha',b,hb,hb',hi⟩
  · exact Or.inl (h.finite hf)
  · exact Or.inr (Or.inl ⟨a,ha,hk ha',hi,h.trans hf⟩)
  · exact Or.inr (Or.inr ⟨hc.lift h,a,ha,hk ha',b,hb,hk hb',hi⟩)

/-- **Cover from low rank.** If `LowRank P H` holds, finitely many right translates of a product
of two commuting cyclic subgroups cover `H`. -/
theorem LowRank.pair (hp : LowRank P H) : PairCover H := by
  rcases hp with hf | ⟨a,_,_,_,hf⟩ | ⟨hc,_⟩
  · refine ⟨1,1,Commute.refl _, H,hf, ?_⟩
    intro x hx
    exact ⟨1,⟨1,one_mem _,1,one_mem _,one_mul _⟩,x,hx,one_mul _⟩
  · refine ⟨a,a,Commute.refl _,hf.trans (Covered.of_subset ?_)⟩
    exact fun x hx ↦ ⟨x,hx,1,one_mem _,mul_one x⟩
  · exact hc

private theorem peel (ha : IndependentMod K a) {i j : ℕ} {x y : G} (hx : x ∈ K) (hy : y ∈ K)
    (he : a ^ i * x = a ^ j * y) : i = j ∧ x = y := by
  have aux {i j : ℕ} {x y : G} (hx : x ∈ K) (hy : y ∈ K) (he : a ^ i * x = a ^ j * y)
      (hlt : j < i) : False := by
    apply ha (i-j) (by omega)
    rw [show i = j + (i-j) by omega, pow_add, mul_assoc] at he
    exact (K.mul_mem_cancel_right hx).mp ((mul_left_cancel he).symm ▸ hy)
  have hi : i = j := le_antisymm (not_lt.mp (aux hx hy he)) (not_lt.mp (aux hy hx he.symm))
  subst j
  exact ⟨rfl,mul_left_cancel he⟩

private theorem independent_zpow (ha : IndependentMod K a) :
    Function.Injective fun n : ℤ ↦ a ^ n := by
  apply injective_zpow_iff_not_isOfFinOrder.mpr
  apply orderOf_eq_zero_iff.mp
  exact orderOf_eq_zero_iff'.mpr fun n hn he ↦ ha n hn (he.symm ▸ K.one_mem)

private theorem independent_plane (ha : IndependentMod K a) (hb : b ∈ K)
    (hi : Function.Injective fun n : ℤ ↦ b ^ n) : Plane a b := by
  rintro ⟨i,j⟩ ⟨k,l⟩ he
  obtain ⟨h₁,h₂⟩ := peel ha (K.pow_mem hb j) (K.pow_mem hb l) he
  have hj := hi (show b ^ (j : ℤ) = b ^ (l : ℤ) by simpa using h₂)
  exact Prod.ext h₁ (Int.ofNat_inj.mp hj)

private theorem cover_of_plane {A : Finset G} (h : NoBox P) (hs : (A : Set G) ⊆ P)
    (hk : K ≤ spanSteps A) (hc : ⁅spanSteps A, spanSteps A⁆ ≤ K)
    (ha : a ∈ P) (ha' : a ∈ K) (hb : b ∈ P) (hb' : b ∈ K) (hi : Plane a b) :
    Covered (spanSteps A : Set G) K := by
  rcases covered_or_letter hk hc with hcov | ⟨s,hs',he⟩
  · exact hcov
  exfalso
  apply h s (hs hs') a ha b hb
  rintro ⟨i,j,k⟩ ⟨l,m,n⟩ hEq
  obtain ⟨h₁,h₂⟩ := peel he (K.mul_mem (K.pow_mem ha' j) (K.pow_mem hb' k))
    (K.mul_mem (K.pow_mem ha' m) (K.pow_mem hb' n)) hEq
  exact Prod.ext h₁ (hi (a₁ := (j,k)) (a₂ := (m,n)) h₂)

/-- Suppose `NoBox P`, `A` is a finite subset of `P`, and `H = spanSteps A`. If `⁅H, H⁆ ≤ K ≤ H`
and `LowRank P K` holds, then `LowRank P H` holds. -/
theorem LowRank.ascend {A : Finset G} (h : NoBox P) (hs : (A : Set G) ⊆ P)
    (hk : K ≤ spanSteps A) (hc : ⁅spanSteps A, spanSteps A⁆ ≤ K) (hr : LowRank P K) :
    LowRank P (spanSteps A) := by
  rcases covered_or_letter hk hc with hcov | ⟨x,hx,hxi⟩
  · exact hr.lift hk hcov
  let J := zpowers x ⊔ K
  have hx' : x ∈ spanSteps A := in_span hx
  have hxJ : x ∈ J := mem_sup_left (mem_zpowers _)
  have hJ : J ≤ spanSteps A := sup_le (zpowers_le.mpr hx') hk
  have hcJ : ⁅spanSteps A, spanSteps A⁆ ≤ J := hc.trans le_sup_right
  rcases hr with hf | ⟨b,hb,hb',hi,hcov⟩ | ⟨_,a,ha,ha',b,hb,hb',hi⟩
  · rcases covered_or_letter hJ hcJ with hcov | ⟨y,hy,hyi⟩
    · have h1 : Covered (J : Set G) (zpowers x) := by
        unfold J
        rw [coe_mul_of_left_le_normalizer_right _ _ (zpowers_le.mpr (normalizes hk hc hx'))]
        exact ⟨K,hf,fun _ he ↦ he⟩
      exact Or.inr (Or.inl ⟨x,hs hx,hx',independent_zpow hxi,hcov.trans h1⟩)
    · have hy' : y ∈ spanSteps A := in_span hy
      have hpair := pair_of_finite_kernel hk hc hf hx' hy'
      have hpl := independent_plane hyi hxJ (independent_zpow hxi)
      have h2 := cover_of_plane h hs (sup_le (zpowers_le.mpr hy') hJ)
        (hcJ.trans le_sup_right) (hs hy) (mem_sup_left (mem_zpowers y)) (hs hx)
        (mem_sup_right hxJ) hpl
      exact Or.inr (Or.inr ⟨hpair.lift h2,y,hs hy,hy',x,hs hx,hx',hpl⟩)
  · have hpair := pair_of_cyclic_kernel hk hc hx' hb' hi hcov
    have hpl := independent_plane hxi hb' hi
    have h2 := cover_of_plane h hs hJ hcJ (hs hx) hxJ hb (mem_sup_right hb') hpl
    exact Or.inr (Or.inr ⟨hpair.lift h2,x,hs hx,hx',b,hb,hk hb',hpl⟩)
  · have h2 := cover_of_plane h hs hk hc ha ha' hb hb' hi
    obtain ⟨d,hd,hpow⟩ := h2.common_power
    exact (hxi d hd (hpow x hx')).elim

end MathlibExt.GraphTheory.CayleyReturn
