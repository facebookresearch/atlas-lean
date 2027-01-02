/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Order.Hom.Basic
import MathlibExt.GroupTheory.FreeGroup.AffineCylinder
import MathlibExt.GroupTheory.FreeGroup.RealizedCodes
import MathlibExt.GroupTheory.OrderedFreeGroupLocalTranslations

/-!
# An order type not carried by an abelian group

Some group with a bi-invariant linear order is not order-isomorphic to any linearly ordered
abelian group. Each increasing permutation of the uncountable ordered counterexample agrees on
some nonempty open interval with a two-sided translation in free coordinates.

The problem statement credits the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`KOU-3.19`, UM-00700173), CC BY 4.0.

## References

* [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
  (Theorems 1.1 and 2.5, pp. 385–394)][hollandMeklerShelah1985].
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderTypeAbelianRealizationKourovka3Problem19Wanted

open PiNat (cylinder)

/-- Kourovka 3.19 (A. I. Mal'cev; A. I. Kokorin): for every linearly ordered group `G` (with a
bi-invariant linear order) there is a linearly ordered abelian group with the same order type,
i.e. whose underlying order is isomorphic to that of `G`. -/
def orderTypeRealizedByAbelianGroup : Prop :=
  ∀ (G : Type) [Group G] [LinearOrder G] [MulLeftMono G] [MulRightMono G],
    ∃ (A : Type) (_ : CommGroup A) (_ : LinearOrder A) (_ : IsOrderedMonoid A), Nonempty (G ≃o A)

open FreeGroupOrderCarrier Filter Set Cardinal

private theorem positive_interval (o : LinearOrder Carrier) (hbi : IsBiInvariantOrder o)
    (E : FreeGroup Visit →* Carrier) (hE : Function.Injective E) (W : Subgroup Carrier)
    (embed : W → FreeGroup Visit) (retr : ∀ x : W, E (embed x) = x.val)
    (d : ℕ → Carrier) (hd : ∀ a b : Carrier, a < b → ∃ n, d n ∈ Ioo a b) (mem : ∀ n, d n ∈ W)
    (outer : ∀ m p, ∃ a b : Carrier, a < p ∧ p < b ∧ ∀ q, a < q → q < b → q ∈ cylinder p m)
    (t : W ≃o W) (F : Carrier → Option Carrier) (ht : ∀ x : W, F x.val = some (t x).val)
    (n : ℕ) (p : Carrier) (a b : FreeGroup Visit) (m : ℤ) (hm : m = 1 ∨ m = -1)
    (h : ∀ x ∈ W, x ∈ cylinder p n → F x = some (E a * x ^ m * E b)) :
    ∃ u v : W, u < v ∧ ∃ c d : FreeGroup Visit,
      ∀ x ∈ Ioo u v, embed (t x) = c * embed x * d := by
  obtain ⟨leftMono,rightMono⟩ := (isBiInvariantOrder_iff_mulLeftMono_mulRightMono o).mp hbi
  obtain ⟨l,r,hl,hr,inside⟩ := outer n p
  obtain ⟨i,hli,hip⟩ := hd l p hl
  obtain ⟨j,hpj,hjr⟩ := hd p r hr
  let u : W := ⟨d i,mem i⟩
  let v : W := ⟨d j,mem j⟩
  have huv : u < v := hip.trans hpj
  have eqn (x : W) (hx : x ∈ Icc u v) : (t x).val = E a * x.val ^ m * E b :=
    Option.some_injective _ ((ht x).symm.trans (h x x.property (inside x
      (hli.trans_le hx.1) ((show x.val ≤ d j from hx.2).trans_lt hjr))))
  rcases hm with rfl | rfl
  · refine ⟨u,v,huv,a,b,fun x hx ↦ hE ?_⟩
    rw [map_mul,map_mul,retr,retr,eqn x ⟨hx.1.le,hx.2.le⟩,zpow_one]
  · have flip : (t v).val < (t u).val := by
      rw [eqn v ⟨huv.le,le_rfl⟩,eqn u ⟨le_rfl,huv.le⟩,zpow_neg_one,zpow_neg_one]
      have h := inv_lt_inv_iff.mpr (show u.val < v.val from huv)
      exact mul_lt_mul_left (mul_lt_mul_right h _) _
    exact (flip.not_ge (t.strictMono huv).le).elim

/--
Resolved false: the Kourovka Archive answers 3.19 "No", citing Holland, Mekler and Shelah (Order 1
(1985)): some linearly ordered group has an order type realized by no linearly ordered abelian
group. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.19
(A. I. Mal'cev; A. I. Kokorin); resolution: W. C. Holland, A. H. Mekler and S. Shelah, Order 1
(1985), 383-397, Kourovka Archive, Problem 3.19: No, https://arxiv.org/abs/1401.0300v49.
-/
public theorem orderTypeRealizedByAbelianGroup_refuted : ¬ orderTypeRealizedByAbelianGroup := by
  classical
  intro allGroups
  let U := hyperfilter ℕ
  have hU : (U : Filter ℕ) ≤ cofinite := hyperfilter_le_cofinite
  obtain ⟨v,hg,hs,hvisit⟩ := exists_branch_basis hU
  obtain ⟨seed,hseed⟩ := exists_dense_visits hU v hvisit
  obtain ⟨o,hbi,cyl,outer,inner⟩ := exists_prefix_order
  let E := FreeGroup.lift v
  have hE : Function.Injective E := lift_injective v hg hs
  let d (n : ℕ) := v (seed n)
  have hd (a b : Carrier) (hab : a < b) : ∃ n, d n ∈ Ioo a b := by
    obtain ⟨m,p,hp⟩ := cyl a b hab
    obtain ⟨n,hn⟩ := hseed m p
    exact ⟨n,hp _ hn⟩
  let codes (f : ℕ → Carrier) := pull E (OrderCutCode.value d f)
  obtain ⟨G,hG,hbig,hdiag⟩ := FreeGroupDiagonal.exists_diagonal_subgroup
    code_cardinalities.1 code_cardinalities.2 seed codes
  let W := G.map E
  have mem (n : ℕ) : d n ∈ W := ⟨FreeGroup.of (seed n), hG n, FreeGroup.lift_apply_of⟩
  let D (n : ℕ) : W := ⟨d n, mem n⟩
  have hD (a b : W) (hab : a < b) : ∃ n, D n ∈ Ioo a b := hd a.val b.val hab
  let incl (x : G) : W := ⟨E x.val, Subgroup.mem_map_of_mem E x.property⟩
  have hincl : Function.Injective incl := fun x y he ↦ Subtype.ext (hE (congrArg Subtype.val he))
  have huge : Uncountable W := aleph0_lt_mk_iff.mp
    ((aleph0_lt_continuum.trans_le hbig).trans_le (mk_le_of_injective hincl))
  obtain ⟨leftMono,rightMono⟩ := (isBiInvariantOrder_iff_mulLeftMono_mulRightMono o).mp hbi
  have leftW : MulLeftMono W := ⟨fun c a b hab ↦
    mul_le_mul_right (show a.val ≤ b.val from hab) c.val⟩
  have rightW : MulRightMono W := ⟨fun c a b hab ↦
    mul_le_mul_left (show a.val ≤ b.val from hab) c.val⟩
  let embed (x : W) := Function.invFun E x.val
  have retr (x : W) : E (embed x) = x.val := by
    obtain ⟨w,_,he⟩ := x.property
    exact Function.invFun_eq ⟨w,he⟩
  have hinj : Function.Injective embed := fun x y he ↦
    Subtype.ext ((retr x).symm.trans ((congrArg E he).trans (retr y)))
  obtain ⟨A,gA,oA,hA,iso⟩ := allGroups W
  apply LocalTranslations.not_orderIso_commGroup_of_embedded_affine embed hinj D hD _ iso
  intro t
  obtain ⟨f,hf,hcode,hpres⟩ := represents_automorphism E hE G d hd mem t
  obtain ⟨R,hR,hpt⟩ := hdiag f hpres
  let F := OrderCutCode.value d f
  have pt (i : Visit) (hi : i ∉ R) : ∃ a ∈ Subgroup.closure (FreeGroup.of '' R),
      ∃ b ∈ Subgroup.closure (FreeGroup.of '' R), F (v i) = some (E a * v i * E b) ∨
        F (v i) = some (E a * (v i)⁻¹ * E b) := by
    obtain ⟨a,ha,b,hb,h⟩ := hpt i hi
    refine ⟨a,ha,b,hb,?_⟩
    rcases h with h | h
    · exact Or.inl (by simpa [E] using (pull_spec (f := F) hE).mp h)
    · exact Or.inr (by simpa [E] using (pull_spec (f := F) hE).mp h)
  obtain ⟨n,p,a,b,m,hm,haff⟩ := exists_affine_cylinder hU v hg hs hvisit F
    (code_coordinate_control o hf outer inner) R hR pt W (fun x hx ↦ ⟨_,hcode ⟨x,hx⟩⟩)
  exact positive_interval o hbi E hE W embed retr d hd mem outer t F hcode n p a b m hm haff

end MathlibExt.GroupTheory.OrderTypeAbelianRealizationKourovka3Problem19Wanted
