/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import MathlibExt.GroupTheory.SQUniversalShared
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.RegularWreathProduct
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.GroupTheory.HNNEmbedding

/-!
# SQ-universality of groups of deficiency at least two (Kourovka Notebook Problem 4.39)

For `m + 2 ≤ r`, divide the free group on `r` letters by the normal closure of `m` of its elements.
`twoMoreGeneratorsThanRelatorsSQUniversal_holds` proves that the resulting group is SQ-universal in
the sense of `SQUniversalShared.IsSQUniversal`: every countable group embeds in one of its
quotients.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.39 (A. M.
Macbeath, P. M. Neumann) (not read; unverified). UnsolvedMath record UM-00700247 (`KOU-4.39`),
dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.TwoMoreGeneratorsSQUniversalKourovka4Problem39Wanted

open MathlibExt.GroupTheory.SQUniversalShared

/-- **SQ-universality in deficiency at least two.** The proposition that, whenever `m + 2 ≤ r`, the
quotient of the free group on `r` letters by the normal closure of any `m` elements is SQ-universal.
Whether this holds is the question of Problem 4.39 of the Kourovka Notebook.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.39 (A. M.
Macbeath, P. M. Neumann) (not read; unverified). -/
def twoMoreGeneratorsThanRelatorsSQUniversal : Prop :=
  ∀ (r m : ℕ) (R : Fin m → FreeGroup (Fin r)), m + 2 ≤ r →
    IsSQUniversal (FreeGroup (Fin r) ⧸ Subgroup.normalClosure (Set.range R))

/-- Every nontrivial normal subgroup of `G` contains a copy of `C`, the image of an injective
homomorphism. -/
private def CopyInEveryNormal (C G : Type*) [Group C] [Group G] : Prop :=
  ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → ∃ f : C →* G, Function.Injective f ∧ ∀ c, f c ∈ N

/-! ### Countable groups with a copy of a given group in every nontrivial normal subgroup -/

section Cylinder

open Equiv
open scoped commutatorElement

variable {Y : Type*}

open Classical in
/-- The permutations of `Y`, acting on the `k`-th coordinate of the sequences in `Y` that start with
`w` and fixing all other sequences. -/
private noncomputable def onCylinder (k : ℕ) (w : Fin k → Y) : Perm Y →* Perm (ℕ → Y) :=
  MonoidHom.toHomPerm
    { toFun := fun p x => if ∀ i : Fin k, x i = w i then Function.update x k (p (x k)) else x
      map_one' := by funext x; simp [Function.End.one_def]
      map_mul' := fun p q => by
        funext x
        refine Eq.trans ?_ (Function.comp_apply (x := x)).symm
        by_cases h : ∀ i : Fin k, x i = w i
        · have h' : ∀ i : Fin k, Function.update x k (q (x k)) i = w i := fun i => by
            rw [Function.update_of_ne (ne_of_lt i.2), h i]
          simp [h, h']
        · simp [h] }

open Classical in
private theorem onCylinder_apply (k : ℕ) (w : Fin k → Y) (p : Perm Y) (x : ℕ → Y) :
    onCylinder k w p x = if ∀ i : Fin k, x i = w i then Function.update x k (p (x k)) else x :=
  rfl

private theorem onCylinder_injective (k : ℕ) (w : Fin k → Y) :
    Function.Injective (onCylinder k w) := by
  intro p q h
  ext y
  let x : ℕ → Y := fun i => if h : i < k then w ⟨i, h⟩ else y
  have hx : ∀ i : Fin k, x i = w i := fun i => by simp [x]
  have hk : x k = y := by simp [x]
  simpa [onCylinder_apply, hx, hk] using congrArg (fun g : Perm (ℕ → Y) => g x k) h

/-- The permutations of the sequences in `Y` that, for every `m`, preserve and reflect the relation
of having the same first `m` coordinates. -/
private def treeAut (Y : Type*) : Subgroup (Perm (ℕ → Y)) where
  carrier := {g | ∀ (m : ℕ) (x y : ℕ → Y), (∀ i < m, g x i = g y i) ↔ ∀ i < m, x i = y i}
  mul_mem' := fun ha hb m _ _ => (ha m _ _).trans (hb m _ _)
  one_mem' := fun _ _ _ => Iff.rfl
  inv_mem' := fun {g} hg m x y => by simpa using (hg m (g⁻¹ x) (g⁻¹ y)).symm

private theorem onCylinder_mem_treeAut (k : ℕ) (w : Fin k → Y) (p : Perm Y) :
    onCylinder k w p ∈ treeAut Y := by
  have key : ∀ (p : Perm Y) (m : ℕ) (x y : ℕ → Y), (∀ i < m, x i = y i) →
      ∀ i < m, onCylinder k w p x i = onCylinder k w p y i := by
    intro p m x y h i hi
    rcases ne_or_eq i k with hik | rfl
    · have hne : ∀ z : ℕ → Y, onCylinder k w p z i = z i := fun z => by
        rw [onCylinder_apply]
        split_ifs
        exacts [Function.update_of_ne hik _ _, rfl]
      rw [hne, hne, h i hi]
    · have hxy : (∀ j : Fin i, x j = w j) ↔ ∀ j : Fin i, y j = w j :=
        forall_congr' fun j => by rw [h j (j.2.trans hi)]
      by_cases hx : ∀ j : Fin i, x j = w j
      · simp [onCylinder_apply, hx, hxy.mp hx, h i hi]
      · simp [onCylinder_apply, hx, mt hxy.mpr hx, h i hi]
  refine fun m x y => ⟨fun h => ?_, key p m x y⟩
  simpa [← Perm.mul_apply, ← map_mul] using key p⁻¹ m _ _ h

/-- A nontrivial element of `treeAut Y` sends, for some `k` and `w`, every sequence that starts with
`w` to a sequence that does not. -/
private theorem exists_cylinder_disjoint {g : Perm (ℕ → Y)} (hg : g ∈ treeAut Y) (hne : g ≠ 1) :
    ∃ (k : ℕ) (w : Fin k → Y),
      ∀ y : ℕ → Y, (∀ i : Fin k, y i = w i) → ¬ ∀ i : Fin k, g y i = w i := by
  obtain ⟨x, hx⟩ : ∃ x, g x ≠ x := by
    by_contra! h
    exact hne (Equiv.ext h)
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
  refine ⟨k + 1, fun i => x i, fun y hy hgy => hk ?_⟩
  exact ((hg (k + 1) y x).mpr (fun i hi => hy ⟨i, hi⟩) k k.lt_succ_self).symm.trans
    (hgy ⟨k, k.lt_succ_self⟩)

/-- If `a` and `b` move only points of `B` and `g` moves `B` off itself, then the commutator of
`⁅g, a⁆` and `b` is that of `a⁻¹` and `b`. -/
private theorem commutator_eq_of_disjoint {X : Type*} {g a b : Perm X} (B : Set X)
    (ha : ∀ x ∉ B, a x = x) (hb : ∀ x ∉ B, b x = x) (hg : ∀ x ∈ B, g x ∉ B) :
    ⁅⁅g, a⁆, b⁆ = ⁅a⁻¹, b⁆ := by
  have key : ∀ c : Perm X, (∀ x ∉ B, c x = x) → Commute (g * a * g⁻¹) c := by
    refine fun c hc => Perm.Disjoint.commute fun x => ?_
    by_cases hx : x ∈ B
    · have : g⁻¹ x ∉ B := fun h => hg _ h (by simpa using hx)
      left
      rw [Perm.mul_apply, Perm.mul_apply, ha _ this, ← Perm.mul_apply, mul_inv_cancel,
        Perm.one_apply]
    · exact Or.inr (hc x hx)
  have h : Commute (g * a * g⁻¹) (a⁻¹ * b * a) :=
    ((key a ha).inv_right.mul_right (key b hb)).mul_right (key a ha)
  calc ⁅⁅g, a⁆, b⁆ = (g * a * g⁻¹) * (a⁻¹ * b * a) * (g * a * g⁻¹)⁻¹ * b⁻¹ := by
        simp only [commutatorElement_def]; group
    _ = ⁅a⁻¹, b⁆ := by rw [h.eq, mul_inv_cancel_right, commutatorElement_def, inv_inv]

variable {C : Type*} [Group C]

open Classical in
/-- The group `C`, acting on `ℤ × C` by left multiplication on the fibres over the integers in `A`
and fixing all other points. -/
private noncomputable def onFibres (A : Set ℤ) : C →* Perm (ℤ × C) :=
  MonoidHom.toHomPerm
    { toFun := fun c x => if x.1 ∈ A then (x.1, c * x.2) else x
      map_one' := by funext x; simp [Function.End.one_def]
      map_mul' := fun c d => by
        funext x
        refine Eq.trans ?_ (Function.comp_apply (x := x)).symm
        by_cases h : x.1 ∈ A <;> simp [h, mul_assoc] }

open Classical in
private theorem onFibres_apply (A : Set ℤ) (c : C) (x : ℤ × C) :
    onFibres A c x = if x.1 ∈ A then (x.1, c * x.2) else x := rfl

private theorem onFibres_injective : Function.Injective (onFibres (C := C) {0}) := by
  intro c d h
  simpa [onFibres_apply] using congrArg (fun p : Perm (ℤ × C) => (p (0, 1)).2) h

/-- The translation by `1` of the first coordinate of `ℤ × C`. -/
private def shift (C : Type*) : Perm (ℤ × C) := (Equiv.addRight 1).prodCongr (Equiv.refl C)

private theorem commutator_onFibres (c : C) :
    ⁅onFibres (Set.Ici 0) c, shift C⁆ = onFibres {0} c := by
  rw [commutatorElement_def, mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul]
  refine Equiv.ext fun ⟨n, x⟩ => ?_
  simp only [Perm.mul_apply, onFibres_apply, shift, Set.mem_Ici, Set.mem_singleton_iff,
    Equiv.prodCongr_apply, Prod.map, Equiv.coe_addRight, Equiv.refl_apply]
  rcases lt_trichotomy n (-1) with h | h | h
  · simp [show ¬ 0 ≤ n by omega, show ¬ 0 ≤ n + 1 by omega, show ¬ n + 1 = 0 by omega]
  · simp [h]
  · simp [show 0 ≤ n by omega, show 0 ≤ n + 1 by omega, show ¬ n + 1 = 0 by omega]

/-- Every countable group `C` has copies in all nontrivial normal subgroups of some nontrivial
countable group. -/
private theorem exists_countable_copies (C : Type) [Group C] [Countable C] :
    ∃ (S : Type) (_ : Group S), Countable S ∧ Nontrivial S ∧ CopyInEveryNormal C S := by
  let gen : (Σ k, Fin k → ℤ × C) × Option C → Perm (ℕ → ℤ × C) := fun x =>
    onCylinder x.1.1 x.1.2 (x.2.elim (shift C) (onFibres (Set.Ici 0)))
  let S : Subgroup (Perm (ℕ → ℤ × C)) := (FreeGroup.lift gen).range
  have hgen : ∀ x, gen x ∈ S := fun x => ⟨FreeGroup.of x, FreeGroup.lift_apply_of⟩
  let a : ∀ k, (Fin k → ℤ × C) → C → S := fun k w c => ⟨_, hgen (⟨k, w⟩, some c)⟩
  let b : ∀ k, (Fin k → ℤ × C) → S := fun k w => ⟨_, hgen (⟨k, w⟩, none)⟩
  have hab : ∀ k w c, ⁅(a k w c : Perm (ℕ → ℤ × C)), (b k w : Perm (ℕ → ℤ × C))⁆ =
      onCylinder k w (onFibres {0} c) := fun k w c => by
    rw [← commutator_onFibres, map_commutatorElement]; rfl
  have hS : S ≤ treeAut (ℤ × C) :=
    FreeGroup.range_lift_le (Set.range_subset_iff.mpr fun _ => onCylinder_mem_treeAut _ _ _)
  refine ⟨S, inferInstance, Set.countable_range (FreeGroup.lift gen),
    ⟨b 0 Fin.elim0, 1, fun h => ?_⟩, fun N hN hne => ?_⟩
  · have h' : shift C = 1 := onCylinder_injective 0 Fin.elim0
      ((congrArg Subtype.val h).trans (map_one _).symm)
    simpa [shift] using congrArg (fun p : Perm (ℤ × C) => (p (0, 1)).1) h'
  · obtain ⟨g, hgN, hg⟩ := N.bot_or_exists_ne_one.resolve_left hne
    obtain ⟨k, w, hw⟩ := exists_cylinder_disjoint (hS g.2) fun h => hg (Subtype.ext h)
    let f : C →* S := ((onCylinder k w).comp (onFibres {0})).codRestrict S
      fun c => hab k w c ▸ ⁅a k w c, b k w⁆.2
    refine ⟨f, fun c d h => onFibres_injective (onCylinder_injective _ _ (congrArg Subtype.val h)),
      fun c => ?_⟩
    have hf : f c = ⁅⁅g, (a k w c)⁻¹⁆, b k w⁆ := by
      refine Subtype.ext ((hab k w c).symm.trans ?_)
      have := commutator_eq_of_disjoint {y | ∀ i : Fin k, y i = w i}
        (a := (a k w c : Perm (ℕ → ℤ × C))⁻¹) (b := b k w)
        (fun y hy => Perm.inv_eq_iff_eq.mpr (ite_eq_right hy).symm) (fun y hy => ite_eq_right hy) hw
      rw [inv_inv] at this
      exact this.symm
    rw [hf]
    exact Subgroup.commutator_le_left N ⊤ (Subgroup.commutator_mem_commutator
      (Subgroup.commutator_le_left N ⊤ (Subgroup.commutator_mem_commutator hgN trivial)) trivial)

end Cylinder

/-! ### Two-generator groups with a copy of a given group in every nontrivial normal subgroup -/

/-- For every subgroup `H` of `G`, some normal subgroup of `G` is maximal among those that meet `H`
trivially. -/
private theorem exists_normal_maximal_disjoint {G : Type*} [Group G] (H : Subgroup G) :
    ∃ M : Subgroup G, M.Normal ∧ Disjoint M H ∧
      ∀ N : Subgroup G, N.Normal → M ≤ N → Disjoint N H → N = M := by
  obtain ⟨M, -, hM⟩ := zorn_le_nonempty₀ {M : Subgroup G | M.Normal ∧ Disjoint M H}
    (fun c hc hchain N hN => by
      refine ⟨sSup c, ⟨Subgroup.sSup_normal c fun K hK => (hc hK).1, ?_⟩, fun K hK => le_sSup hK⟩
      rw [Subgroup.disjoint_def]
      intro x hx hxH
      obtain ⟨K, hK, hxK⟩ := (Subgroup.mem_sSup_of_directedOn ⟨N, hN⟩ hchain.directedOn).mp hx
      exact Subgroup.disjoint_def.mp (hc hK).2 hxK hxH)
    ⊥ ⟨inferInstance, disjoint_bot_left⟩
  exact ⟨M, hM.prop.1, hM.prop.2, fun N hN hMN hNH => (hM.eq_of_le ⟨hN, hNH⟩ hMN).symm⟩

/-- Every countable group `C` has copies in all nontrivial normal subgroups of some nontrivial
group generated by two elements. -/
private theorem exists_twoGenerated_copies (C : Type) [Group C] [Countable C] :
    ∃ (Q : Type) (_ : Group Q) (a b : Q),
      Subgroup.closure {a, b} = ⊤ ∧ Nontrivial Q ∧ CopyInEveryNormal C Q := by
  obtain ⟨S, _, _, _, hS⟩ := exists_countable_copies C
  obtain ⟨G, _, a, b, f, hf, hab⟩ :=
    HNNEmbeddingWanted.higman_neumann_neumann_embedding (G := S)
  obtain ⟨M, hM, hMf, hmax⟩ := exists_normal_maximal_disjoint f.range
  let g : S →* G ⧸ M := (QuotientGroup.mk' M).comp f
  have hg : Function.Injective g := (injective_iff_map_eq_one _).mpr fun s hs => hf <| by
    rw [map_one]
    exact Subgroup.disjoint_def.mp hMf ((QuotientGroup.eq_one_iff _).mp hs) ⟨s, rfl⟩
  refine ⟨G ⧸ M, inferInstance, QuotientGroup.mk' M a, QuotientGroup.mk' M b, ?_,
    hg.nontrivial, fun N hN hne => ?_⟩
  · rw [← Set.image_pair, ← MonoidHom.map_closure, hab,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)]
  · have hcomap : N.comap g ≠ ⊥ := by
      intro h
      have hN' := hmax (N.comap (QuotientGroup.mk' M)) inferInstance
        (fun x hx => by simpa using (QuotientGroup.eq_one_iff x).mpr hx ▸ N.one_mem) <| by
          rw [Subgroup.disjoint_def]
          rintro _ hx ⟨s, rfl⟩
          rw [show s = 1 from Subgroup.mem_bot.mp (h ▸ hx), map_one]
      apply hne
      rw [← Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M) N, hN',
        QuotientGroup.map_mk'_self]
    obtain ⟨j, hj, hjN⟩ := hS (N.comap g) inferInstance hcomap
    exact ⟨g.comp j, hg.comp hj, hjN⟩

/-! ### Subgroups of finite wreath products -/

section Base

variable {C K Q H ι : Type*} [Group C] [Group K] [Group Q] [Group H]

/-- Let every nontrivial normal subgroup of `Q` contain a copy of `C`. If a nontrivial group `K` has
finitely many surjective homomorphisms to `Q` whose kernels meet trivially, then `K` contains a copy
of `C`. -/
private theorem exists_injective_of_iInf_ker [Nontrivial K] (hQ : CopyInEveryNormal C Q)
    (φ : ι → K →* Q) (hφ : ∀ i, Function.Surjective (φ i)) (I : Finset ι)
    (hI : ⨅ i ∈ I, (φ i).ker = ⊥) : ∃ f : C →* K, Function.Injective f := by
  classical
  induction I using Finset.induction_on with
  | empty => simp at hI
  | insert i I _ ih =>
    by_cases hL : ⨅ j ∈ I, (φ j).ker = ⊥
    · exact ih hL
    · set L : Subgroup K := ⨅ j ∈ I, (φ j).ker with hLdef
      have : L.Normal := Subgroup.normal_iInf_normal fun j =>
        Subgroup.normal_iInf_normal fun _ => inferInstance
      rw [Finset.iInf_insert, ← hLdef] at hI
      have hinj : Function.Injective ((φ i).comp L.subtype) :=
        (injective_iff_map_eq_one _).mpr fun x hx => Subtype.ext <| by
          have : x.1 ∈ (φ i).ker ⊓ L := ⟨hx, x.2⟩
          simpa [hI] using this
      obtain ⟨f, hf, hfL⟩ := hQ (L.map (φ i)) (this.map _ (hφ i)) fun h => hL <| by
        rw [Subgroup.map_eq_bot_iff] at h
        rw [← inf_eq_right.mpr h, hI]
      have hrange : ∀ c, f c ∈ ((φ i).comp L.subtype).range := fun c => by
        rw [MonoidHom.range_comp, Subgroup.range_subtype]; exact hfL c
      let e := (MonoidHom.ofInjective hinj).symm
      exact ⟨L.subtype.comp (e.toMonoidHom.comp (f.codRestrict _ hrange)),
        L.subtype_injective.comp (e.injective.comp fun c d h => hf (congrArg Subtype.val h))⟩

/-- The value in the coordinate `x` of the elements of the base group of a wreath product. -/
private def baseEval (x : H) : (RegularWreathProduct.rightHom : Q ≀ᵣ H →* H).ker →* Q where
  toFun g := g.1.left x
  map_one' := rfl
  map_mul' g h := by
    have : g.1.right = 1 := g.2
    simp [this]

/-- Let every nontrivial normal subgroup of the nontrivial group `Q` contain a copy of `C`. If the
image of `ψ : K → Q ≀ᵣ H`, with `H` finite, contains elements of the base group with any given
value in any given coordinate, then this image contains a copy of `C`. -/
private theorem exists_injective_range [Finite H] [Nontrivial Q] (hQ : CopyInEveryNormal C Q)
    (ψ : K →* Q ≀ᵣ H) (hψ : ∀ x q, ∃ g, (ψ g).right = 1 ∧ (ψ g).left x = q) :
    ∃ f : C →* ψ.range, Function.Injective f := by
  have := Fintype.ofFinite H
  let N : Subgroup ψ.range := RegularWreathProduct.rightHom.ker.comap ψ.range.subtype
  let ev : H → N →* Q := fun x => (baseEval x).comp (ψ.range.subtype.subgroupComap _)
  have hev : ∀ x, Function.Surjective (ev x) := fun x q => by
    obtain ⟨g, hg, hgq⟩ := hψ x q
    exact ⟨⟨⟨ψ g, g, rfl⟩, hg⟩, hgq⟩
  have : Nontrivial N := (hev 1).nontrivial
  obtain ⟨f, hf⟩ := exists_injective_of_iInf_ker hQ ev hev Finset.univ <| by
    rw [eq_bot_iff]
    intro g hg
    simp only [Finset.mem_univ, iInf_pos, Subgroup.mem_iInf] at hg
    exact Subtype.ext (Subtype.ext (RegularWreathProduct.ext (funext hg) g.2))
  exact ⟨N.subtype.comp f, N.subtype_injective.comp hf⟩

end Base

/-! ### Integral linear equations -/

/-- A homomorphism from `ℤᴬ` to `ℤᴮ` with `|B| < |A|` kills a vector some integral linear
combination of whose coordinates is `1`. -/
private theorem exists_primitive_of_card_lt {A B : Type*} [Fintype A] [Fintype B]
    (h : Fintype.card B < Fintype.card A) (F : (A → ℤ) →ₗ[ℤ] (B → ℤ)) :
    ∃ e u : A → ℤ, F e = 0 ∧ ∑ i, e i * u i = 1 := by
  obtain ⟨f, hf, hne⟩ : ∃ f, F f = 0 ∧ f ≠ 0 := by
    simpa [injective_iff_map_eq_zero] using
      fun hi : Function.Injective F => (card_le_of_injective ℤ F hi).not_gt h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  obtain ⟨e, he, hgcd⟩ := Finset.univ.extract_gcd f ⟨i, Finset.mem_univ i⟩
  obtain ⟨u, hu⟩ := Finset.univ.gcd_eq_sum_mul e
  refine ⟨e, u, ?_, hu.symm.trans hgcd⟩
  have hfe : f = Finset.univ.gcd f • e := funext fun j => he j (Finset.mem_univ j)
  have hg : Finset.univ.gcd f ≠ 0 := fun h0 =>
    hi (Finset.gcd_eq_zero_iff.mp h0 i (Finset.mem_univ i))
  rw [hfe, map_smul] at hf
  exact (smul_eq_zero.mp hf).resolve_left hg

/-- A subgroup that contains the powers of `b` with exponents `e i` contains `b` if some integral
linear combination of these exponents is `1`. -/
private theorem mem_of_zpow_mem {A Q : Type*} [Fintype A] [Group Q] {P : Subgroup Q} {b : Q}
    {e u : A → ℤ} (h : ∑ i, e i * u i = 1) (hb : ∀ i, b ^ e i ∈ P) : b ∈ P := by
  have : Multiplicative.ofAdd 1 ∈ P.comap (zpowersHom Q b) := by
    rw [← h, ofAdd_sum]
    refine prod_mem fun i _ => ?_
    rw [mul_comm, ← smul_eq_mul, ofAdd_zsmul]
    exact zpow_mem (by simpa using hb i) _
  simpa using this

/-- Fewer elements of a free group than its rank are killed by a homomorphism to `ℤ` that takes the
value `1`. -/
private theorem exists_hom_int {X M : Type*} [Fintype X] [Fintype M]
    (h : Fintype.card M < Fintype.card X) (R : M → FreeGroup X) :
    ∃ D : FreeGroup X →* Multiplicative ℤ, (∀ k, D (R k) = 1) ∧ ∃ w, D w = .ofAdd 1 := by
  let δ : FreeGroup X →* Multiplicative ((X → ℤ) →ₗ[ℤ] ℤ) :=
    FreeGroup.lift fun x => .ofAdd (LinearMap.proj x)
  obtain ⟨d, u, hd, hu⟩ := exists_primitive_of_card_lt h (LinearMap.pi fun k => (δ (R k)).toAdd)
  let D : FreeGroup X →* Multiplicative ℤ :=
    (LinearMap.applyₗ d).toAddMonoidHom.toMultiplicative.comp δ
  refine ⟨D, congrFun hd, mem_of_zpow_mem (P := D.range) hu fun x => ⟨FreeGroup.of x, ?_⟩⟩
  simp [D, δ, ← ofAdd_zsmul]

/-! ### Words of exponent sum zero in one letter -/

section Band

variable {J : Type*}

/-- The exponent sum of the letter `none`. -/
private def deg (J : Type*) : FreeGroup (Option J) →* Multiplicative ℤ :=
  FreeGroup.lift fun o => o.elim (.ofAdd 1) fun _ => 1

/-- The subgroup generated by the conjugates of the letters `some j` by the powers of the letter
`none` with exponents of absolute value at most `L`. -/
private def band (J : Type*) (L : ℕ) : Subgroup (FreeGroup (Option J)) :=
  Subgroup.closure {g | ∃ (l : ℤ) (j : J), l.natAbs ≤ L ∧
    g = FreeGroup.of none ^ l * FreeGroup.of (some j) * (FreeGroup.of none ^ l)⁻¹}

private theorem band_mono {L L' : ℕ} (h : L ≤ L') : band J L ≤ band J L' :=
  Subgroup.closure_mono fun _ ⟨l, j, hl, hg⟩ => ⟨l, j, hl.trans h, hg⟩

private theorem conj_mem_band {L : ℕ} (l : ℤ) {g : FreeGroup (Option J)} (hg : g ∈ band J L) :
    FreeGroup.of none ^ l * g * (FreeGroup.of none ^ l)⁻¹ ∈ band J (l.natAbs + L) := by
  have h : band J L ≤ (band J (l.natAbs + L)).comap
      (MulAut.conj (FreeGroup.of (none : Option J) ^ l)).toMonoidHom := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨k, j, hk, rfl⟩
    refine Subgroup.subset_closure ⟨l + k, j, (Int.natAbs_add_le l k).trans (by omega), ?_⟩
    change FreeGroup.of none ^ l * _ * (FreeGroup.of none ^ l)⁻¹ = _
    simp only [zpow_add, mul_inv_rev, mul_assoc]
  exact h hg

/-- Every element `g` of the free group is the product of an element of some `band J L` and the
power of the letter `none` with exponent `deg J g`. -/
private theorem exists_mem_band (g : FreeGroup (Option J)) :
    ∃ L, g * (FreeGroup.of none ^ (deg J g).toAdd)⁻¹ ∈ band J L := by
  have hof : ∀ o : Option J, ∃ L, FreeGroup.of o *
      (FreeGroup.of none ^ (deg J (FreeGroup.of o)).toAdd)⁻¹ ∈ band J L := by
    rintro (_ | j)
    · exact ⟨0, by simp [deg, one_mem]⟩
    · exact ⟨0, Subgroup.subset_closure ⟨0, j, by simp, by simp [deg]⟩⟩
  induction g using FreeGroup.induction_on with
  | one => exact ⟨0, by simp [one_mem]⟩
  | of o => exact hof o
  | inv_of o _ =>
    obtain ⟨L, hL⟩ := hof o
    have := conj_mem_band (-(deg J (FreeGroup.of o)).toAdd) (inv_mem hL)
    exact ⟨_, by simpa [mul_assoc] using this⟩
  | mul g h hg hh =>
    obtain ⟨L, hL⟩ := hg
    obtain ⟨L', hL'⟩ := hh
    refine ⟨max L ((deg J g).toAdd.natAbs + L'), ?_⟩
    have := mul_mem (band_mono (le_max_left _ _) hL)
      (band_mono (le_max_right L _) (conj_mem_band (deg J g).toAdd hL'))
    simpa [zpow_add, mul_assoc] using this

end Band

/-! ### Homomorphisms to finite wreath products that kill given relators -/

section Wreath

variable {J Q : Type*} [Group Q] {n : ℕ}

/-- The homomorphism to the wreath product of the group of linear forms in the exponents
`e (x, j)` that sends the letter `none` to the generator `1` of the cyclic group and the letter
`some j` to the element of the base group with value `e (x, j)` in the coordinate `x`. -/
private def linearHom (J : Type*) (n : ℕ) : FreeGroup (Option J) →*
    Multiplicative ((ZMod n × J → ℤ) →ₗ[ℤ] ℤ) ≀ᵣ Multiplicative (ZMod n) :=
  FreeGroup.lift fun o => o.elim (RegularWreathProduct.inl (.ofAdd 1)) fun j =>
    ⟨fun x => .ofAdd (LinearMap.proj (x.toAdd, j)), 1⟩

private theorem linearHom_conj (l : ℤ) (j : J) :
    linearHom J n (FreeGroup.of none ^ l * FreeGroup.of (some j) * (FreeGroup.of none ^ l)⁻¹) =
      ⟨fun x => .ofAdd (LinearMap.proj (x.toAdd - l, j)), 1⟩ := by
  rw [map_mul, map_mul, map_inv, map_zpow, linearHom, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of, Option.elim_none, Option.elim_some, ← map_zpow, ← ofAdd_zsmul]
  ext x
  · simp [sub_eq_neg_add]
  · simp

/-- The homomorphism from `ℤ` to the wreath product of `Q` with the cyclic group of order `n` that
sends `1` to the generator `1` of the cyclic group, multiplied on the left by the element of the
base group with value `a` in the coordinate `0` and trivial other values. -/
private def rotation (n : ℕ) [NeZero n] (a : Q) :
    Multiplicative ℤ →* Q ≀ᵣ Multiplicative (ZMod n) where
  toFun l := ⟨fun x => a ^ (-((x.toAdd.val - l.toAdd) / (n : ℤ))), .ofAdd (l.toAdd : ZMod n)⟩
  map_one' := by
    ext x
    · have : (x.toAdd.val - 0 : ℤ) / n = 0 := by
        rw [sub_zero]
        exact Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast x.toAdd.val_lt)
      change a ^ (-((x.toAdd.val - 0 : ℤ) / n)) = 1
      rw [this, neg_zero, zpow_zero]
    · simp
  map_mul' l k := by
    ext x
    · have hn : (n : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
      have hx : (((.ofAdd (l.toAdd : ZMod n))⁻¹ * x : Multiplicative (ZMod n)).toAdd.val : ℤ) =
          (x.toAdd.val - l.toAdd) % n := by
        rw [← ZMod.val_intCast]
        congr 2
        simp [sub_eq_neg_add]
      change a ^ (-((x.toAdd.val - (l.toAdd + k.toAdd)) / (n : ℤ))) =
        a ^ (-((x.toAdd.val - l.toAdd) / (n : ℤ))) *
          a ^ (-((((.ofAdd (l.toAdd : ZMod n))⁻¹ * x).toAdd.val - k.toAdd) / (n : ℤ)))
      rw [hx, ← zpow_add, Int.emod_def,
        show (x.toAdd.val - l.toAdd : ℤ) - n * ((x.toAdd.val - l.toAdd) / n) - k.toAdd =
          (x.toAdd.val - (l.toAdd + k.toAdd)) + -((x.toAdd.val - l.toAdd) / n) * n by ring,
        Int.add_mul_ediv_right _ _ hn]
      congr 1
      ring
    · simp

variable [NeZero n]

/-- The homomorphism to the wreath product that sends the letter `none` to `rotation n a 1` and the
letter `some j` to the element of the base group with value `b ^ e (x, j)` in the coordinate `x`. -/
private def wreathHom (a b : Q) (e : ZMod n × J → ℤ) :
    FreeGroup (Option J) →* Q ≀ᵣ Multiplicative (ZMod n) :=
  FreeGroup.lift fun o =>
    o.elim (rotation n a (.ofAdd 1)) fun j => ⟨fun x => b ^ e (x.toAdd, j), 1⟩

private theorem wreathHom_none_zpow (a b : Q) (e : ZMod n × J → ℤ) (l : ℤ) :
    wreathHom a b e (FreeGroup.of none ^ l) = rotation n a (.ofAdd l) := by
  rw [map_zpow, wreathHom, FreeGroup.lift_apply_of, Option.elim_none, ← map_zpow, ← ofAdd_zsmul,
    smul_eq_mul, mul_one]

private theorem wreathHom_conj (a b : Q) (e : ZMod n × J → ℤ) (l : ℤ) (j : J) :
    wreathHom a b e (FreeGroup.of none ^ l * FreeGroup.of (some j) * (FreeGroup.of none ^ l)⁻¹) =
      ⟨fun x => a ^ (-((x.toAdd.val - l) / (n : ℤ))) * b ^ e (x.toAdd - l, j) *
        (a ^ (-((x.toAdd.val - l) / (n : ℤ))))⁻¹, 1⟩ := by
  rw [map_mul, map_mul, map_inv, wreathHom_none_zpow, wreathHom, FreeGroup.lift_apply_of,
    Option.elim_some]
  ext x
  · simp [rotation, sub_eq_neg_add]
  · simp

/-- If the exponents `e` vanish in the coordinates `-L, …, L - 1`, then `wreathHom a b e` sends the
elements of `band J L` to elements of the base group whose values are the powers of `b` with the
exponents that `linearHom` gives. -/
private theorem wreathHom_of_mem_band (a b : Q) {L : ℕ} {e : ZMod n × J → ℤ}
    (he : ∀ p j, p.val < L ∨ n ≤ p.val + L → e (p, j) = 0) {g : FreeGroup (Option J)}
    (hg : g ∈ band J L) : (linearHom J n g).right = 1 ∧
      wreathHom a b e g = ⟨fun x => b ^ ((linearHom J n g).left x).toAdd e, 1⟩ := by
  induction hg using Subgroup.closure_induction with
  | one => exact ⟨by simp, by ext x <;> simp⟩
  | mem g hg =>
    obtain ⟨l, j, hl, rfl⟩ := hg
    rw [linearHom_conj, wreathHom_conj]
    refine ⟨rfl, RegularWreathProduct.ext (funext fun x => ?_) rfl⟩
    by_cases h : e (x.toAdd - l, j) = 0
    · simp [h]
    · have hp := mt (he _ _) h
      push Not at hp
      set p : ZMod n := x.toAdd - l with hpdef
      have hx : (x.toAdd.val : ℤ) = p.val + l := by
        have h1 : x.toAdd = ((p.val + l : ℤ) : ZMod n) := by simp [hpdef]
        rw [h1, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
      have hdiv : (x.toAdd.val - l : ℤ) / n = 0 := by
        rw [hx, add_sub_cancel_right]
        exact Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast p.val_lt)
      simp [hdiv, -ZMod.natCast_val]
  | mul g h _ _ hg hh =>
    refine ⟨by simp [hg.1, hh.1], ?_⟩
    rw [map_mul, hg.2, hh.2]
    ext x
    · simp [hg.1, zpow_add]
    · simp
  | inv g _ hg =>
    refine ⟨by simp [hg.1], ?_⟩
    rw [map_inv, hg.2]
    ext x
    · simp [hg.1]
    · simp

end Wreath

section Relators

variable {M Q : Type*} [Group Q] {a b : Q}

/-- Fewer elements than there are letters `some j`, all of exponent sum zero in the letter `none`,
are killed by a homomorphism to the wreath product of the two-generator group `Q` with a finite
cyclic group whose image contains elements of the base group with any given value in any given
coordinate. -/
private theorem exists_wreathHom_of_deg {J : Type*} [Fintype J] [Fintype M]
    (hab : Subgroup.closure {a, b} = ⊤) (hcard : Fintype.card M < Fintype.card J)
    (R : M → FreeGroup (Option J)) (hR : ∀ k, deg J (R k) = 1) :
    ∃ (n : ℕ) (_ : NeZero n) (ψ : FreeGroup (Option J) →* Q ≀ᵣ Multiplicative (ZMod n)),
      (∀ k, ψ (R k) = 1) ∧ ∀ x q, ∃ g, (ψ g).right = 1 ∧ (ψ g).left x = q := by
  choose L' hL' using fun k => exists_mem_band (R k)
  let L := Finset.univ.sup L'
  have hL : ∀ k, R k ∈ band J L := fun k => by
    simpa [hR] using band_mono (Finset.le_sup (f := L') (Finset.mem_univ k)) (hL' k)
  let n := 2 * L * Fintype.card J + 1
  have hn : NeZero n := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨e, u, he, hu⟩ := exists_primitive_of_card_lt (A := ZMod n × J)
    (B := (M × ZMod n) ⊕ (Fin (2 * L) × J)) (by
      have h1 := Nat.mul_le_mul_right n hcard
      have h2 : 2 * L * Fintype.card J < n := Nat.lt_succ_self _
      rw [Nat.succ_mul] at h1
      simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_fin]
      linarith [mul_comm n (Fintype.card J)])
    (LinearMap.pi (Sum.elim (fun k => ((linearHom J n (R k.1)).left (.ofAdd k.2)).toAdd)
      fun i => LinearMap.proj ((((i.1 : ℕ) - L : ℤ) : ZMod n), i.2)))
  have hcut : ∀ p j, p.val < L ∨ n ≤ p.val + L → e (p, j) = 0 := by
    intro p j hp
    have hlt := p.val_lt
    rcases hp with hp | hp
    · simpa using congrFun he (.inr (⟨p.val + L, by omega⟩, j))
    · simpa [Nat.cast_sub hp] using congrFun he (.inr (⟨p.val + L - n, by omega⟩, j))
  refine ⟨n, hn, wreathHom a b e, fun k => ?_, fun x => ?_⟩
  · rw [(wreathHom_of_mem_band a b hcut (hL k)).2]
    ext x
    · have : ((linearHom J n (R k)).left x).toAdd e = 0 := congrFun he (.inl (k, x.toAdd))
      simp [this]
    · simp
  · let P : Subgroup Q := ((baseEval x).comp ((wreathHom a b e).subgroupComap _)).range
    have hdiv : ∀ p : ZMod n, (p.val : ℤ) / n = 0 := fun p =>
      Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast p.val_lt)
    have ha : a ∈ P := by
      have hw := wreathHom_none_zpow a b e n
      refine ⟨⟨FreeGroup.of none ^ (n : ℤ), ?_⟩, ?_⟩
      · exact (congrArg RegularWreathProduct.right hw).trans (by simp [rotation])
      · refine (congrArg (fun g => g.left x) hw).trans ?_
        have : (x.toAdd.val - n : ℤ) / n = -1 := by
          rw [show (x.toAdd.val - n : ℤ) = x.toAdd.val + -1 * n by ring,
            Int.add_mul_ediv_right _ _ (by exact_mod_cast hn.ne), hdiv, zero_add]
        simp [rotation, this, -ZMod.natCast_val]
    have hb : b ∈ P := mem_of_zpow_mem hu fun ⟨p, j⟩ => by
      have hw := wreathHom_conj a b e ((x.toAdd.val : ℤ) - p.val) j
      refine ⟨⟨_, congrArg RegularWreathProduct.right hw⟩,
        (congrArg (fun g => g.left x) hw).trans ?_⟩
      simp [hdiv, -ZMod.natCast_val, ZMod.natCast_zmod_val]
    have hP : P = ⊤ := by
      rw [eq_top_iff, ← hab, Subgroup.closure_le]
      exact Set.pair_subset ha hb
    intro q
    obtain ⟨g, hg⟩ : q ∈ P := hP ▸ Subgroup.mem_top q
    exact ⟨g, g.2, hg⟩

/-- Elements of a free group, at least two fewer than its rank, are killed by a homomorphism to the
wreath product of the two-generator group `Q` with a finite cyclic group whose image contains
elements of the base group with any given value in any given coordinate. -/
private theorem exists_wreathHom {X : Type*} [Fintype X] [Fintype M]
    (hab : Subgroup.closure {a, b} = ⊤) (hcard : Fintype.card M + 2 ≤ Fintype.card X)
    (R : M → FreeGroup X) :
    ∃ (n : ℕ) (_ : NeZero n) (ψ : FreeGroup X →* Q ≀ᵣ Multiplicative (ZMod n)),
      (∀ k, ψ (R k) = 1) ∧ ∀ x q, ∃ g, (ψ g).right = 1 ∧ (ψ g).left x = q := by
  obtain ⟨D, hD, w, hw⟩ := exists_hom_int (by omega) R
  let π : FreeGroup X →* FreeGroup (Option X) :=
    FreeGroup.lift fun j => FreeGroup.of (some j) * FreeGroup.of none ^ (D (FreeGroup.of j)).toAdd
  have hπ : ∀ g, deg X (π g) = D g := DFunLike.congr_fun (f := (deg X).comp π) <|
    FreeGroup.ext_hom _ _ fun j => by simp [π, deg, ← ofAdd_zsmul]
  obtain ⟨n, hn, ψ, hψ, hsurj⟩ := exists_wreathHom_of_deg (M := Option M) hab (by simp; omega)
    (fun k => k.elim (π w * (FreeGroup.of none)⁻¹) fun k => π (R k)) (by
      rintro (_ | k)
      · have : deg X (FreeGroup.of none) = .ofAdd 1 := FreeGroup.lift_apply_of
        simp [hπ, hw, this]
      · simp [hπ, hD])
  have hnone : ψ (FreeGroup.of none) = ψ (π w) :=
    (mul_inv_eq_one.mp (by simpa using hψ none)).symm
  have hrange : ψ.range ≤ (ψ.comp π).range := by
    rw [MonoidHom.range_eq_map ψ, ← FreeGroup.closure_range_of, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨_, ⟨_ | j, rfl⟩, rfl⟩
    · exact ⟨w, hnone.symm⟩
    · refine ⟨FreeGroup.of j * w ^ (-(D (FreeGroup.of j)).toAdd), ?_⟩
      simp [π, hnone]
  refine ⟨n, hn, ψ.comp π, fun k => hψ (some k), fun x q => ?_⟩
  obtain ⟨g, hg⟩ := hsurj x q
  obtain ⟨g', hg'⟩ := hrange ⟨g, rfl⟩
  exact ⟨g', by rwa [hg']⟩

end Relators

/-- **Groups of deficiency at least two are SQ-universal.** Let `m + 2 ≤ r`, and let `G` be the
quotient of the free group on `r` letters by the normal closure of `m` of its elements. Then every
countable group embeds in some quotient of `G`. This theorem of Baumslag and Pride gives a positive
answer to Problem 4.39 of the Kourovka Notebook.

Source: B. Baumslag and S. J. Pride, Groups with two more generators than relators, J. London Math.
Soc. (2) 17 (1978), 425-426, https://doi.org/10.1112/jlms/s2-17.3.425. The problem: E. I. Khukhro
and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 4.39 (A. M. Macbeath, P. M. Neumann)
(not read; unverified). -/
public theorem twoMoreGeneratorsThanRelatorsSQUniversal_holds :
    twoMoreGeneratorsThanRelatorsSQUniversal := by
  intro r m R hr C _ _
  obtain ⟨Q, _, a, b, hab, _, hQ⟩ := exists_twoGenerated_copies C
  obtain ⟨n, _, ψ, hψR, hψ⟩ := exists_wreathHom hab (by simpa using hr) R
  let φ := QuotientGroup.lift (Subgroup.normalClosure (Set.range R)) ψ
    (Subgroup.normalClosure_le_normal (Set.range_subset_iff.mpr hψR))
  obtain ⟨f, hf⟩ := exists_injective_range hQ φ fun x q =>
    let ⟨g, hg⟩ := hψ x q
    ⟨g, hg⟩
  exact ⟨φ.range, inferInstance, φ.rangeRestrict, φ.rangeRestrict_surjective, f, hf⟩

end MathlibExt.GroupTheory.TwoMoreGeneratorsSQUniversalKourovka4Problem39Wanted
