/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.QuotientGroup.Basic
public import MathlibExt.GroupTheory.MinimaxGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import MathlibExt.RingTheory.Jacobson.CharZeroFiniteType
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Order.WellFounded
import Mathlib.Algebra.Module.ZMod
import Mathlib.RingTheory.Artinian.Module
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.FinitePresentation
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group

/-!
# Soluble products of minimax groups (Kourovka Notebook Problem 9.54)

Suppose a soluble group is the setwise product of two minimax subgroups. Must it also be
minimax? The theorem `solubleProductMinimaxIsMinimax_holds` establishes that it must. The question
is Problem 9.54 (D. J. S. Robinson) of the Kourovka Notebook; the sources are listed with the
statement at the end of this file.
-/

namespace MathlibExt.GroupTheory.SolubleProductMinimax

open MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90Wanted
open scoped Pointwise commutatorElement

/-! ## Closure properties of minimax groups -/

private theorem isMinimax_of_subsingleton (G : Type*) [Group G] [Subsingleton G] : IsMinimax G :=
  ⟨0, fun _ => ⊤, Subgroup.eq_bot_of_subsingleton ⊤, rfl, fun i => i.elim0⟩

/-- The condition on each factor of a minimax series. -/
private def MaxOrMin (X : Type*) [Group X] : Prop :=
  HasMaxCondition X ∨ HasMinCondition X

private theorem hasMaxCondition_of_surjective {X Y : Type*} [Group X] [Group Y] (φ : X →* Y)
    (hφ : Function.Surjective φ) (h : HasMaxCondition X) : HasMaxCondition Y := by
  intro T
  have : IsMulFG (T.comap φ) := h (T.comap φ)
  rw [← Subgroup.map_comap_eq_self_of_surjective hφ T]
  exact IsMulFG.of_surjective (φ.subgroupMap (T.comap φ)) (φ.subgroupMap_surjective _)

private theorem hasMinCondition_of_surjective {X Y : Type*} [Group X] [Group Y] (φ : X →* Y)
    (hφ : Function.Surjective φ) (h : HasMinCondition X) : HasMinCondition Y := by
  have : WellFoundedLT (Subgroup X) := h
  have hmono : StrictMono (Subgroup.comap φ) := by
    refine Monotone.strictMono_of_injective (fun _ _ hab => Subgroup.comap_mono hab) ?_
    intro A B hAB
    rw [← Subgroup.map_comap_eq_self_of_surjective hφ A, hAB,
      Subgroup.map_comap_eq_self_of_surjective hφ B]
  exact hmono.wellFoundedLT

private theorem maxOrMin_of_surjective {X Y : Type*} [Group X] [Group Y] (φ : X →* Y)
    (hφ : Function.Surjective φ) (h : MaxOrMin X) : MaxOrMin Y :=
  h.imp (hasMaxCondition_of_surjective φ hφ) (hasMinCondition_of_surjective φ hφ)

private theorem hasMaxCondition_of_injective {X Y : Type*} [Group X] [Group Y] (φ : X →* Y)
    (hφ : Function.Injective φ) (h : HasMaxCondition Y) : HasMaxCondition X := by
  intro T
  have : IsMulFG (T.map φ) := h (T.map φ)
  exact (isMulFG_congr (T.equivMapOfInjective φ hφ)).mpr this

private theorem hasMinCondition_of_injective {X Y : Type*} [Group X] [Group Y] (φ : X →* Y)
    (hφ : Function.Injective φ) (h : HasMinCondition Y) : HasMinCondition X := by
  have : WellFoundedLT (Subgroup Y) := h
  have hmono : StrictMono (Subgroup.map φ) :=
    Monotone.strictMono_of_injective (fun _ _ hab => Subgroup.map_mono hab)
      (Subgroup.map_injective hφ)
  exact hmono.wellFoundedLT

private theorem maxOrMin_of_injective {X Y : Type*} [Group X] [Group Y] (φ : X →* Y)
    (hφ : Function.Injective φ) (h : MaxOrMin Y) : MaxOrMin X :=
  h.imp (hasMaxCondition_of_injective φ hφ) (hasMinCondition_of_injective φ hφ)

/-- One step of a minimax series: `A ≤ B`, `A` is normal in `B` and `B / A` satisfies the
maximal or the minimal condition on subgroups. -/
private def Step {G : Type*} [Group G] (A B : Subgroup G) : Prop :=
  A ≤ B ∧ ∃ _ : (A.subgroupOf B).Normal, MaxOrMin (B ⧸ A.subgroupOf B)

private theorem reflTransGen_of_series {G : Type*} [Group G] {n : ℕ} (H : Fin (n + 1) → Subgroup G)
    (hH : ∀ i : Fin n, Step (H i.castSucc) (H i.succ)) :
    Relation.ReflTransGen Step (H 0) (H (Fin.last n)) := by
  have key : ∀ k (hk : k ≤ n), Relation.ReflTransGen Step (H 0) (H ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact Relation.ReflTransGen.refl
    | succ k ih =>
      intro hk
      exact (ih (Nat.le_of_succ_le hk)).tail (hH ⟨k, hk⟩)
  exact key n le_rfl

private theorem series_of_reflTransGen {G : Type*} [Group G] {A B : Subgroup G}
    (h : Relation.ReflTransGen Step A B) :
    ∃ (n : ℕ) (H : Fin (n + 1) → Subgroup G), H 0 = A ∧ H (Fin.last n) = B ∧
      ∀ i : Fin n, Step (H i.castSucc) (H i.succ) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, fun _ => B, rfl, rfl, fun i => i.elim0⟩
  | head hAC _ ih =>
    obtain ⟨n, H, h0, hn, hstep⟩ := ih
    refine ⟨n + 1, Fin.cons _ H, rfl, ?_, ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, hn]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [h0] using hAC
      · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact hstep j

private theorem isMinimax_iff_reflTransGen (G : Type*) [Group G] :
    IsMinimax G ↔ Relation.ReflTransGen Step (⊥ : Subgroup G) ⊤ := by
  constructor
  · rintro ⟨n, H, h0, hn, hH⟩
    have := reflTransGen_of_series H hH
    rwa [h0, hn] at this
  · intro h
    exact series_of_reflTransGen h

private theorem step_map {G Q : Type*} [Group G] [Group Q] (f : G →* Q) {A B : Subgroup G}
    (h : Step A B) : Step (A.map f) (B.map f) := by
  obtain ⟨hAB, hN, hP⟩ := h
  have hφ : Function.Surjective (f.subgroupMap B) := f.subgroupMap_surjective B
  have heq : (A.map f).subgroupOf (B.map f) = (A.subgroupOf B).map (f.subgroupMap B) := by
    ext ⟨y, hy⟩
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a, hAB ha⟩, ha, rfl⟩
    · rintro ⟨⟨b, hb⟩, hbA, hbe⟩
      refine ⟨b, hbA, ?_⟩
      exact congrArg Subtype.val hbe
  have hN' : ((A.map f).subgroupOf (B.map f)).Normal := heq ▸ hN.map _ hφ
  refine ⟨Subgroup.map_mono hAB, hN', ?_⟩
  refine maxOrMin_of_surjective
    (QuotientGroup.map (A.subgroupOf B) ((A.map f).subgroupOf (B.map f)) (f.subgroupMap B) ?_)
    (QuotientGroup.map_surjective_of_surjective _ _ _
      ((QuotientGroup.mk'_surjective _).comp hφ) _) hP
  intro x hx
  exact ⟨x.1, hx, rfl⟩

private theorem step_comap {G Q : Type*} [Group G] [Group Q] (f : G →* Q) {A B : Subgroup Q}
    (h : Step A B) : Step (A.comap f) (B.comap f) := by
  obtain ⟨hAB, hN, hP⟩ := h
  set ψ : B.comap f →* B := f.subgroupComap B
  have heq : (A.comap f).subgroupOf (B.comap f) = (A.subgroupOf B).comap ψ := by
    ext x
    exact Iff.rfl
  have hN' : ((A.comap f).subgroupOf (B.comap f)).Normal := heq ▸ hN.comap ψ
  refine ⟨Subgroup.comap_mono hAB, hN', ?_⟩
  let φ := QuotientGroup.map ((A.comap f).subgroupOf (B.comap f)) (A.subgroupOf B) ψ
    (fun x hx => hx)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    induction x using QuotientGroup.induction_on with
    | H x =>
      have hx' : ((ψ x : B) : B ⧸ A.subgroupOf B) = 1 := hx
      rw [QuotientGroup.eq_one_iff] at hx'
      exact (QuotientGroup.eq_one_iff x).mpr hx'
  exact maxOrMin_of_injective φ hinj hP

/-- A group satisfying the maximal or the minimal condition is minimax. -/
private theorem isMinimax_of_maxOrMin {X : Type*} [Group X] (h : MaxOrMin X) : IsMinimax X := by
  rw [isMinimax_iff_reflTransGen]
  refine Relation.ReflTransGen.single ⟨bot_le, inferInstance, ?_⟩
  exact maxOrMin_of_surjective
    ((QuotientGroup.mk' ((⊥ : Subgroup X).subgroupOf ⊤)).comp
      (MonoidHom.codRestrict (MonoidHom.id X) ⊤ fun x => Subgroup.mem_top x))
    ((QuotientGroup.mk'_surjective _).comp fun y => ⟨y.1, rfl⟩) h

/-- Homomorphic images of minimax groups are minimax. -/
private theorem isMinimax_of_surjective {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hf : Function.Surjective f) (h : IsMinimax G) : IsMinimax Q := by
  rw [isMinimax_iff_reflTransGen] at h ⊢
  have := h.lift (Subgroup.map f) (fun _ _ hab => step_map f hab)
  dsimp only [Function.onFun] at this
  rwa [Subgroup.map_bot, Subgroup.map_top_of_surjective f hf] at this

/-- Extensions of minimax groups by minimax groups are minimax. -/
private theorem isMinimax_of_normal {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : IsMinimax N) (hQ : IsMinimax (G ⧸ N)) : IsMinimax G := by
  rw [isMinimax_iff_reflTransGen] at hN hQ ⊢
  have h1 := hN.lift (Subgroup.map N.subtype) (fun _ _ hab => step_map N.subtype hab)
  have h2 := hQ.lift (Subgroup.comap (QuotientGroup.mk' N))
    (fun _ _ hab => step_comap _ hab)
  dsimp only [Function.onFun] at h1 h2
  rw [Subgroup.map_bot, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h1
  rw [MonoidHom.comap_bot, QuotientGroup.ker_mk', Subgroup.comap_top] at h2
  exact h1.trans h2

/-- A group with an injective homomorphism into a minimax group is minimax; in particular
subgroups of minimax groups are minimax. -/
private theorem isMinimax_of_injective {X Y : Type*} [Group X] [Group Y] (f : X →* Y)
    (hf : Function.Injective f) (h : IsMinimax Y) : IsMinimax X := by
  rw [isMinimax_iff_reflTransGen] at h ⊢
  have := h.lift (Subgroup.comap f) (fun _ _ hab => step_comap f hab)
  dsimp only [Function.onFun] at this
  rwa [MonoidHom.comap_bot, (MonoidHom.ker_eq_bot_iff f).mpr hf, Subgroup.comap_top] at this

private theorem isMinimax_subgroup {G : Type*} [Group G] (S : Subgroup G) (h : IsMinimax G) :
    IsMinimax S :=
  isMinimax_of_injective S.subtype S.subtype_injective h

private theorem isMinimax_map {G Q : Type*} [Group G] [Group Q] (f : G →* Q) (H : Subgroup G)
    (h : IsMinimax H) : IsMinimax (H.map f) :=
  isMinimax_of_surjective (f.subgroupMap H) (f.subgroupMap_surjective H) h

private theorem product_map {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hf : Function.Surjective f) (H K : Subgroup G) (hHK : (H : Set G) * (K : Set G) = Set.univ) :
    ((H.map f : Subgroup Q) : Set Q) * ((K.map f : Subgroup Q) : Set Q) = Set.univ := by
  refine Set.eq_univ_of_forall fun q => ?_
  obtain ⟨g, rfl⟩ := hf q
  have hg : g ∈ (H : Set G) * (K : Set G) := hHK ▸ Set.mem_univ g
  obtain ⟨h, hh, k, hk, rfl⟩ := hg
  exact ⟨f h, ⟨h, hh, rfl⟩, f k, ⟨k, hk, rfl⟩, (map_mul f h k).symm⟩

/-! ## Minimality up to finite index and submonoids of right fractions -/

section

open Subgroup

/-- Every nonempty family of subgroups has a member minimal up to finite index. -/
private def MinUpToIndex (G : Type*) [Group G] : Prop :=
  ∀ S : Set (Subgroup G), S.Nonempty → ∃ U ∈ S, ∀ V ∈ S, V ≤ U → V.relIndex U ≠ 0

namespace MinUpToIndex

variable {G G' : Type*} [Group G] [Group G']

private theorem of_injective (f : G →* G') (hf : Function.Injective f) (h : MinUpToIndex G') :
    MinUpToIndex G := by
  intro S hs
  obtain ⟨_, ⟨U, hu, rfl⟩, hmin⟩ := h _ (hs.image (Subgroup.map f))
  refine ⟨U, hu, fun V hv hle => ?_⟩
  rw [← relIndex_map_map_of_injective V U hf]
  exact hmin _ ⟨V, hv, rfl⟩ (Subgroup.map_mono hle)

private theorem finite_fibre (N A B : Subgroup G) [N.Normal] (hle : A ≤ B)
    (hf : A.relIndex (B ⊓ N) ≠ 0) : A.relIndex ((A ⊔ N) ⊓ B) ≠ 0 := by
  let T := (A ⊔ N) ⊓ B
  have hi : B ⊓ N ≤ T := le_inf (inf_le_right.trans le_sup_right) inf_le_left
  have : (A.subgroupOf (B ⊓ N)).FiniteIndex := ⟨hf⟩
  let f : ↥(B ⊓ N) ⧸ A.subgroupOf (B ⊓ N) → T ⧸ A.subgroupOf T :=
    fun x => QuotientGroup.mk (inclusion hi x.out)
  suffices Function.Surjective f by
    have := Finite.of_surjective f this
    exact index_ne_zero_of_finite (H := A.subgroupOf T)
  intro x
  induction x using QuotientGroup.induction_on with
  | H x =>
    obtain ⟨hx, hxB⟩ := Subgroup.mem_inf.mp x.2
    rw [sup_comm, ← SetLike.mem_coe, Subgroup.normal_mul, Set.mem_mul] at hx
    obtain ⟨n, hn, a, ha, he⟩ := hx
    have hnB : n ∈ B := by
      rw [← mul_inv_cancel_right n a, he]
      exact B.mul_mem hxB (B.inv_mem (hle ha))
    let y : ↥(B ⊓ N) := ⟨n, hnB, hn⟩
    let q : ↥(B ⊓ N) ⧸ A.subgroupOf (B ⊓ N) := QuotientGroup.mk y
    have hq : (q.out.val)⁻¹ * n ∈ A := by
      have heq := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
      exact heq
    refine ⟨q, QuotientGroup.eq.mpr ?_⟩
    change (q.out.val)⁻¹ * x.val ∈ A
    rw [← he, ← mul_assoc]
    exact A.mul_mem hq ha

private theorem of_normal (N : Subgroup G) [N.Normal] (hn : MinUpToIndex N)
    (hq : MinUpToIndex (G ⧸ N)) : MinUpToIndex G := by
  intro S hs
  obtain ⟨_, ⟨U, hu, rfl⟩, hu'⟩ := hq _ (hs.image (Subgroup.map (QuotientGroup.mk' N)))
  have ht : {V ∈ S | V ≤ U}.Nonempty := ⟨U, hu, le_rfl⟩
  obtain ⟨_, ⟨V, ⟨hv, hvu⟩, rfl⟩, hv'⟩ := hn _ (ht.image (Subgroup.comap N.subtype))
  refine ⟨V, hv, fun W hw hwv => ?_⟩
  have hwu := hwv.trans hvu
  have h1 := hu' _ ⟨W, hw, rfl⟩ (Subgroup.map_mono hwu)
  rw [← relIndex_comap, Subgroup.comap_map_eq, QuotientGroup.ker_mk'] at h1
  have h2 := hv' _ ⟨W, ⟨hw, hwu⟩, rfl⟩ (Subgroup.comap_mono hwv)
  rw [relIndex_comap] at h2
  change W.relIndex ((V.subgroupOf N).map N.subtype) ≠ 0 at h2
  rw [subgroupOf_map_subtype] at h2
  have h3 := finite_fibre N W V hwv h2
  have h4 : (W ⊔ N).relIndex V ≠ 0 := fun h => h1 (relIndex_eq_zero_of_le_right hvu h)
  have h5 := mul_ne_zero h3 h4
  rwa [relIndex_inf_mul_relIndex, inf_of_le_left le_sup_left] at h5

private theorem of_cyclic [IsCyclic G] : MinUpToIndex G := by
  intro S hs
  by_cases hb : ⊥ ∈ S
  · refine ⟨⊥, hb, fun V _ hle => ?_⟩
    simp [le_bot_iff.mp hle]
  obtain ⟨U, hu⟩ := hs
  refine ⟨U, hu, fun V hv _ he => hb ?_⟩
  have hV : V ≤ ⊥ := IsCyclic.subgroup_le_iff_index_dvd.mpr (by
    rw [index_eq_zero_of_relIndex_eq_zero he]; exact dvd_zero _)
  rwa [← le_bot_iff.mp hV]

private theorem of_fg_abelian {X : Type*} [CommGroup X] (h : (⊤ : Subgroup X).FG) :
    MinUpToIndex X := by
  classical
  obtain ⟨_, s, _, hs⟩ := Group.fg_iff'.mp (Group.fg_def.mpr h)
  have hfg : ∀ t : Finset X, MinUpToIndex ↥(Subgroup.closure (t : Set X)) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Subgroup.closure_empty]
      exact of_cyclic
    | @insert x t _ ih =>
      let A := Subgroup.closure (t : Set X)
      let B := Subgroup.closure ((↑(insert x t : Finset X)) : Set X)
      have hle : A ≤ B := Subgroup.closure_mono (by simp)
      refine of_normal (A.subgroupOf B)
        (of_injective (subgroupOfEquivOfLe hle).toMonoidHom
          (subgroupOfEquivOfLe hle).injective ih) ?_
      have he : B = Subgroup.zpowers x ⊔ A := by
        simp only [B, A, Finset.coe_insert, ← Set.singleton_union, Subgroup.closure_union,
          Subgroup.zpowers_eq_closure]
      have hx : Subgroup.zpowers x ≤ B := by rw [he]; exact le_sup_left
      have hsurj : Function.Surjective ((QuotientGroup.mk' (A.subgroupOf B)).comp
          (Subgroup.inclusion hx)) := by
        intro y
        induction y using QuotientGroup.induction_on with
        | H y =>
          obtain ⟨y, hy⟩ := y
          rw [he, ← SetLike.mem_coe, Subgroup.mul_normal, Set.mem_mul] at hy
          obtain ⟨z, hz, a, ha, hza⟩ := hy
          refine ⟨⟨z, hz⟩, QuotientGroup.eq.mpr ?_⟩
          change z⁻¹ * y ∈ A
          rwa [← hza, inv_mul_cancel_left]
      have := isCyclic_of_surjective _ hsurj
      exact of_cyclic
  have htop := hfg s
  rw [hs] at htop
  exact of_injective (MonoidHom.codRestrict (MonoidHom.id X) ⊤ fun _ => trivial)
    (fun _ _ he => congrArg Subtype.val he) htop

private theorem of_max (n : ℕ) (h : Subgroup.derivedSeries G n = ⊥) (hm : HasMaxCondition G) :
    MinUpToIndex G := by
  induction n generalizing G with
  | zero =>
    have : Subsingleton G := ⟨fun x y => by
      have hx : x ∈ (⊥ : Subgroup G) := h ▸ (show x ∈ Subgroup.derivedSeries G 0 from trivial)
      have hy : y ∈ (⊥ : Subgroup G) := h ▸ (show y ∈ Subgroup.derivedSeries G 0 from trivial)
      exact (Subgroup.mem_bot.mp hx).trans (Subgroup.mem_bot.mp hy).symm⟩
    exact of_cyclic
  | succ n ih =>
    let K := Subgroup.derivedSeries G n
    refine of_normal K ?_ (ih ?_ (hasMaxCondition_of_surjective _
      (QuotientGroup.mk'_surjective K) hm))
    · let : CommGroup K := { (inferInstance : Group K) with
        mul_comm := fun x y => by
          have hc : ⁅x.val, y.val⁆ ∈ Subgroup.derivedSeries G (n + 1) :=
            Subgroup.commutator_mem_commutator x.2 y.2
          rw [h, Subgroup.mem_bot] at hc
          exact Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mp hc) }
      exact of_fg_abelian (hasMaxCondition_of_injective K.subtype K.subtype_injective hm ⊤)
    · rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective K)]
      exact QuotientGroup.map_mk'_self K

private theorem of_min (h : HasMinCondition G) : MinUpToIndex G := by
  intro S hs
  let w : WellFounded ((· < ·) : Subgroup G → Subgroup G → Prop) := h
  refine ⟨w.min S hs, w.min_mem S hs, fun V hv hle => ?_⟩
  rw [relIndex_eq_one.mpr (le_of_eq (eq_of_le_of_not_lt hle (w.not_lt_min S hv)).symm)]
  exact one_ne_zero

private theorem of_minimax (hsol : Group.IsSolvable G) (hm : IsMinimax G) : MinUpToIndex G := by
  rw [isMinimax_iff_reflTransGen] at hm
  have htop : MinUpToIndex ↥(⊤ : Subgroup G) := by
    generalize (⊤ : Subgroup G) = V at hm ⊢
    induction hm with
    | refl => exact of_cyclic
    | @tail U V _ hstep ih =>
      obtain ⟨hle, hn, hm⟩ := hstep
      refine of_normal (U.subgroupOf V)
        (of_injective (subgroupOfEquivOfLe hle).toMonoidHom
          (subgroupOfEquivOfLe hle).injective ih) ?_
      rcases hm with hmax | hmin
      · obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable (V ⧸ U.subgroupOf V)).solvable
        exact of_max n hn hmax
      · exact of_min hmin
  exact of_injective (MonoidHom.codRestrict (MonoidHom.id G) ⊤ fun _ => trivial)
    (fun _ _ he => congrArg Subtype.val he) htop

end MinUpToIndex

/-- A submonoid in which two elements always have a common right multiple. -/
private def CommonMultiple {H : Type*} [Group H] (P : Submonoid H) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, ∃ c ∈ P, ∃ d ∈ P, a * c = b * d

namespace CommonMultiple

variable {H : Type*} [Group H] {P Q : Submonoid H}

/-- The subgroup of right fractions of `P`. -/
private def fractions (h : CommonMultiple P) : Subgroup H where
  carrier := {g | ∃ a ∈ P, ∃ b ∈ P, g * b = a}
  one_mem' := ⟨1, P.one_mem, 1, P.one_mem, one_mul _⟩
  mul_mem' := by
    rintro g k ⟨a, ha, b, hb, he⟩ ⟨c, hc, d, hd, hf⟩
    obtain ⟨u, hu, v, hv, huv⟩ := h b hb c hc
    refine ⟨a * u, P.mul_mem ha hu, d * v, P.mul_mem hd hv, ?_⟩
    rw [mul_assoc, ← mul_assoc k, hf, ← huv, ← mul_assoc, he]
  inv_mem' := by
    rintro g ⟨a, ha, b, hb, he⟩
    exact ⟨b, hb, a, ha, inv_mul_eq_iff_eq_mul.mpr he.symm⟩

private theorem fractions_mono (h : CommonMultiple P) (h' : CommonMultiple Q) (hle : P ≤ Q) :
    h.fractions ≤ h'.fractions := by
  rintro g ⟨a, ha, b, hb, he⟩
  exact ⟨a, hle ha, b, hle hb, he⟩

private theorem exists_right_multiple (h : CommonMultiple P) (h' : CommonMultiple Q) (hle : P ≤ Q)
    (hi : h.fractions.relIndex h'.fractions ≠ 0) {g : H} (hg : g ∈ Q) :
    ∃ x ∈ Q, g * x ∈ P := by
  let T := h.fractions.subgroupOf h'.fractions
  have : T.FiniteIndex := ⟨hi⟩
  have hg' : g ∈ h'.fractions := ⟨g, hg, 1, Q.one_mem, mul_one g⟩
  have hp : g ^ T.normalCore.index ∈ h.fractions :=
    T.normalCore_le (T.normalCore.pow_index_mem ⟨g, hg'⟩)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero T.normalCore.index_ne_zero_of_finite
  rw [hn, pow_succ'] at hp
  obtain ⟨a, ha, b, hb, he⟩ := hp
  exact ⟨_, Q.mul_mem (Q.pow_mem hg n) (hle hb), (mul_assoc g _ _ ▸ he : g * (g ^ n * b) = a) ▸ ha⟩

end CommonMultiple

end

/-! ## Abelian minimax groups and their integral group rings -/

section

open Subgroup

variable {G : Type*} [CommGroup G]

private theorem torsion_of_min (h : HasMinCondition G) (x : G) : ∃ n : ℕ, n ≠ 0 ∧ x ^ n = 1 := by
  let S := {U : Subgroup G | ∃ n : ℕ, n ≠ 0 ∧ U = zpowers (x ^ n)}
  have hs : S.Nonempty := ⟨_, 1, one_ne_zero, rfl⟩
  let w : WellFounded ((· < ·) : Subgroup G → Subgroup G → Prop) := h
  obtain ⟨n, hn, he⟩ := w.min_mem S hs
  have h2 : zpowers (x ^ (n * 2)) ∈ S := ⟨n * 2, by omega, rfl⟩
  have hm := w.not_lt_min S h2
  rw [he] at hm
  have hle : zpowers (x ^ (n * 2)) ≤ zpowers (x ^ n) := by
    rw [pow_mul]; exact zpowers_le.mpr (pow_mem (mem_zpowers _) _)
  have hmem : x ^ n ∈ zpowers (x ^ (n * 2)) :=
    (eq_of_le_of_not_lt hle hm).symm ▸ mem_zpowers _
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hmem
  rw [pow_mul, ← zpow_natCast, ← zpow_mul] at hk
  have hk' : (x ^ n) ^ ((2 : ℤ) * k - 1) = 1 := by
    rw [zpow_sub, zpow_one, show ((2 : ℤ) * k) = ((2 : ℕ) : ℤ) * k by rfl, hk, mul_inv_cancel]
  have hne : orderOf (x ^ n) ≠ 0 := by
    intro h0
    have hd := orderOf_dvd_iff_zpow_eq_one.mpr hk'
    rw [h0, Nat.cast_zero, zero_dvd_iff] at hd
    omega
  exact ⟨n * orderOf (x ^ n), mul_ne_zero hn hne, by rw [pow_mul, pow_orderOf_eq_one]⟩

/-- An abelian minimax group has a finitely generated subgroup with torsion quotient. -/
private theorem powers_in_fg (hm : IsMinimax G) :
    ∃ S : Set G, S.Finite ∧ ∀ x : G, ∃ n : ℕ, n ≠ 0 ∧ x ^ n ∈ closure S := by
  rw [isMinimax_iff_reflTransGen] at hm
  suffices ∃ S : Set G, S.Finite ∧ ∀ x ∈ (⊤ : Subgroup G),
      ∃ n : ℕ, n ≠ 0 ∧ x ^ n ∈ closure S by
    obtain ⟨S, hs, he⟩ := this
    exact ⟨S, hs, fun x => he x (mem_top x)⟩
  generalize (⊤ : Subgroup G) = V at hm ⊢
  induction hm with
  | refl =>
    refine ⟨∅, Set.finite_empty, fun x hx => ⟨1, one_ne_zero, ?_⟩⟩
    simp [mem_bot.mp hx]
  | @tail U V _ step ih =>
    obtain ⟨S, hs, hS⟩ := ih
    obtain ⟨hle, hN, h⟩ := step
    let q := QuotientGroup.mk' (U.subgroupOf V)
    rcases h with hmax | hmin
    · obtain ⟨T, hT, ht⟩ := (Subgroup.fg_iff _).mp (hmax ⊤)
      obtain ⟨s, hs'⟩ := (QuotientGroup.mk'_surjective (U.subgroupOf V)).hasRightInverse
      have hq : (closure (s '' T)).map q = ⊤ := by
        rw [MonoidHom.map_closure, Set.image_image, show (fun x => q (s x)) = id from funext hs',
          Set.image_id, hT]
      refine ⟨S ∪ V.subtype '' (s '' T), hs.union ((ht.image s).image _), ?_⟩
      intro x hx
      have hx' : q ⟨x, hx⟩ ∈ (closure (s '' T)).map q := hq ▸ mem_top _
      obtain ⟨v, hv, he⟩ := hx'
      have hU : v.val⁻¹ * x ∈ U := by
        have he' := QuotientGroup.eq.mp he
        exact he'
      obtain ⟨n, hn, hnx⟩ := hS _ hU
      have hv' : v.val ∈ closure (V.subtype '' (s '' T)) := by
        rw [← MonoidHom.map_closure]; exact ⟨v, hv, rfl⟩
      refine ⟨n, hn, ?_⟩
      rw [← mul_inv_cancel_left v.val x, mul_pow]
      exact mul_mem (pow_mem (closure_mono Set.subset_union_right hv') _)
        (closure_mono Set.subset_union_left hnx)
    · refine ⟨S, hs, ?_⟩
      intro x hx
      obtain ⟨n, hn, he⟩ := torsion_of_min hmin (q ⟨x, hx⟩)
      rw [← map_pow] at he
      dsimp only [q] at he
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at he
      have hU : x ^ n ∈ U := he
      obtain ⟨m, hm, hx'⟩ := hS _ hU
      exact ⟨n * m, mul_ne_zero hn hm, by rwa [pow_mul]⟩

end

section

open MonoidAlgebra

private theorem int_in_maximal_of_finiteType (R : Type*) [CommRing R] [Algebra ℤ R]
    [Algebra.FiniteType ℤ R] (I : Ideal R) [I.IsMaximal] : ∃ m : ℕ, m ≠ 0 ∧ (m : R) ∈ I := by
  let := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing ℤ (R ⧸ I)
  have hi := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap ℤ (R ⧸ I))
    (Algebra.isIntegral_def.mp inferInstance) ⊥
  have hne : (⊥ : Ideal (R ⧸ I)).comap (algebraMap ℤ (R ⧸ I)) ≠ ⊥ := by
    intro he
    rw [he] at hi
    exact Int.not_isField (Ring.isField_iff_maximal_bot.mpr hi)
  obtain ⟨x, hx, hx0⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hne)
  have h0 : x ≠ 0 := hx0
  have h1 : (x : R ⧸ I) = 0 := by simpa using hx
  refine ⟨x.natAbs, mt Int.natAbs_eq_zero.mp h0, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_natCast, ← Int.cast_natCast, Int.natCast_natAbs]
  rcases abs_choice x with h | h <;> simp [h, h1]

private theorem jacobson_of_minimax {K : Type*} [CommGroup K] (hm : IsMinimax K) :
    IsJacobsonRing (MonoidAlgebra ℤ K) ∧ ∀ I : Ideal (MonoidAlgebra ℤ K), I.IsMaximal →
      ∃ m : ℕ, m ≠ 0 ∧ (m : MonoidAlgebra ℤ K) ∈ I := by
  obtain ⟨S, hs, hS⟩ := powers_in_fg hm
  let f := MonoidAlgebra.of ℤ K
  let A := Algebra.adjoin ℤ (f '' S ∪ (fun x => f x⁻¹) '' S)
  have : Algebra.FiniteType ℤ A :=
    Algebra.FiniteType.adjoin_of_finite ((hs.image f).union (hs.image _))
  have hmem : ∀ x ∈ Subgroup.closure S, f x ∈ A ∧ f x⁻¹ ∈ A := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact ⟨Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩),
        Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)⟩
    | one => simp
    | mul x y _ _ hx hy =>
      rw [mul_inv_rev, map_mul, map_mul]
      exact ⟨A.mul_mem hx.1 hy.1, A.mul_mem hy.2 hx.2⟩
    | inv x _ hx => rw [inv_inv]; exact hx.symm
  have : Algebra.IsIntegral A (MonoidAlgebra ℤ K) := by
    constructor
    intro r
    induction r using MonoidAlgebra.induction_on with
    | of x =>
      obtain ⟨n, hn, h⟩ := hS x
      apply IsIntegral.of_pow (Nat.pos_of_ne_zero hn)
      rw [← map_pow]
      exact isIntegral_algebraMap (R := A) (x := ⟨_, (hmem _ h).1⟩)
    | add x y hx hy => exact hx.add hy
    | smul n x hx => exact hx.zsmul n
  have := isJacobsonRing_of_finiteType (A := ℤ) (B := A)
  refine ⟨isJacobsonRing_of_isIntegral (R := A), ?_⟩
  intro I hi
  have := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap A (MonoidAlgebra ℤ K))
    (Algebra.isIntegral_def.mp inferInstance) I
  obtain ⟨m, hm', he⟩ := int_in_maximal_of_finiteType A (I.comap (algebraMap A _))
  exact ⟨m, hm', by simpa using he⟩

end

/-! ## Semilinear orbits and the Jacobson radical -/

/-- A semilinear orbit containing the vectors `r • z` for scalars of augmentation one. -/
private structure SemiOrbit (H R X : Type*) [Group H] [CommRing R] [AddCommGroup X] where
  aug : R →+* ℤ
  z : X
  ρ : R →+* Module.End ℤ X
  act : H → X → X
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  twist : H → R →+* R
  aug_twist : ∀ g r, aug (twist g r) = aug r
  semi : ∀ g r x, act g (ρ r x) = ρ (twist g r) (act g x)
  onto : ∀ r, aug r = 1 → ∃ g, act g z = ρ r z

namespace SemiOrbit

variable {H R X : Type*} [Group H] [CommRing R] [AddCommGroup X] (E : SemiOrbit H R X)

/-- The elements of the acting group reaching the given set of scalar translates of `z`. -/
private def reaches (S : Submonoid R) (hs : ∀ g r, r ∈ S → E.twist g r ∈ S) : Submonoid H where
  carrier := {g | ∃ r ∈ S, E.act g E.z = E.ρ r E.z}
  one_mem' := ⟨1, S.one_mem, by rw [E.act_one, map_one]; rfl⟩
  mul_mem' := by
    rintro g h ⟨r, hr, he⟩ ⟨s, hs', hf⟩
    refine ⟨_, S.mul_mem (hs g s hs') hr, ?_⟩
    rw [E.act_mul, hf, E.semi, he, map_mul]; rfl

private theorem common (S : Submonoid R) (hs : ∀ g r, r ∈ S → E.twist g r ∈ S)
    (ha : ∀ r ∈ S, E.aug r = 1) : CommonMultiple (E.reaches S hs) := by
  rintro g ⟨r, hr, he⟩ h ⟨s, hs', hf⟩
  obtain ⟨t, ht⟩ := E.onto (r * s) (ha _ (S.mul_mem hr hs'))
  refine ⟨g⁻¹ * t, ⟨_, hs g⁻¹ _ hs', ?_⟩, h⁻¹ * t, ⟨_, hs h⁻¹ _ hr, ?_⟩, by simp⟩
  · rw [E.act_mul, ht, mul_comm r, map_mul, mul_apply_eq_comp, ← he, E.semi,
      ← E.act_mul, inv_mul_cancel, E.act_one]
  · rw [E.act_mul, ht, map_mul, mul_apply_eq_comp, ← hf, E.semi,
      ← E.act_mul, inv_mul_cancel, E.act_one]

/-- Scalars congruent to one modulo `n` with augmentation one. -/
private def congruent (n : ℕ) : Submonoid R where
  carrier := {r | E.aug r = 1 ∧ (n : R) ∣ r - 1}
  one_mem' := ⟨map_one _, by simp⟩
  mul_mem' := by
    rintro r s ⟨hr, hr'⟩ ⟨hs, hs'⟩
    refine ⟨by rw [map_mul, hr, hs, one_mul], ?_⟩
    rw [show r * s - 1 = r * (s - 1) + (r - 1) by ring]
    exact dvd_add (dvd_mul_of_dvd_right hs' r) hr'

private theorem twist_congruent (n : ℕ) (g : H) (r : R) (hr : r ∈ E.congruent n) :
    E.twist g r ∈ E.congruent n := by
  obtain ⟨ha, t, ht⟩ := hr
  refine ⟨(E.aug_twist g r).trans ha, E.twist g t, ?_⟩
  simpa only [map_sub, map_one, map_mul, map_natCast] using congrArg (E.twist g) ht

/-- Right fractions of the orbit elements congruent to the identity on `z` modulo `n`. -/
private def congruenceGroup (n : ℕ) : Subgroup H :=
  (E.common (E.congruent n) (E.twist_congruent n) (fun _ h => h.1)).fractions

private theorem congruence_mono {m n : ℕ} (h : m ∣ n) :
    E.reaches (E.congruent n) (E.twist_congruent n) ≤
      E.reaches (E.congruent m) (E.twist_congruent m) := by
  rintro g ⟨r, ⟨hr, ht⟩, hg⟩
  exact ⟨r, ⟨hr, (Nat.cast_dvd_cast h).trans ht⟩, hg⟩

/-- The annihilator of the base vector. -/
private def annihilator : Ideal R where
  carrier := {r | E.ρ r E.z = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change E.ρ (a + b) E.z = 0
    rw [map_add, LinearMap.add_apply, show E.ρ a E.z = 0 from ha, show E.ρ b E.z = 0 from hb,
      zero_add]
  smul_mem' := by
    intro a b hb
    change E.ρ (a * b) E.z = 0
    rw [map_mul, mul_apply_eq_comp, show E.ρ b E.z = 0 from hb, map_zero]

private theorem exists_scalar (hm : MinUpToIndex H) : ∃ n : ℕ, n ≠ 0 ∧
    ∀ m : ℕ, m ≠ 0 → ∀ r ∈ E.congruent n,
      ∃ s t : R, r * s - (1 + m * t) ∈ E.annihilator := by
  have hne : (E.congruenceGroup '' {n : ℕ | n ≠ 0}).Nonempty :=
    ⟨_, 1, one_ne_zero, rfl⟩
  obtain ⟨_, ⟨n, hn, rfl⟩, hmin⟩ := hm _ hne
  refine ⟨n, hn, ?_⟩
  intro m hm' r hr
  obtain ⟨g, hg⟩ := E.onto r hr.1
  have hle := E.congruence_mono (dvd_mul_right n m)
  have ht := hmin _ ⟨n * m, mul_ne_zero hn hm', rfl⟩
    (CommonMultiple.fractions_mono _ _ hle)
  obtain ⟨x, ⟨s, hs, hx⟩, hgx⟩ := CommonMultiple.exists_right_multiple _ _ hle ht
    (g := g) ⟨r, hr, hg⟩
  obtain ⟨a, ⟨_, t, ha⟩, h⟩ := E.congruence_mono (dvd_mul_left m n) hgx
  refine ⟨E.twist g s, t, ?_⟩
  change E.ρ (r * E.twist g s - (1 + m * t)) E.z = 0
  rw [← ha, add_sub_cancel, map_sub, LinearMap.sub_apply, sub_eq_zero, mul_comm, map_mul,
    mul_apply_eq_comp, ← hg, ← E.semi, ← hx, ← E.act_mul, h]

private theorem exists_jacobson (hm : MinUpToIndex H)
    (hchar : ∀ I : Ideal R, I.IsMaximal → ∃ m : ℕ, m ≠ 0 ∧ (m : R) ∈ I) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ r, E.aug r = 0 → (n : R) * r ∈ E.annihilator.jacobson := by
  obtain ⟨n, hn, h⟩ := E.exists_scalar hm
  refine ⟨n, hn, fun r hr => ?_⟩
  rw [Ideal.jacobson, Ideal.mem_sInf]
  rintro I ⟨hle, hmax⟩
  obtain ⟨m, hm', hmI⟩ := hchar I hmax
  by_contra he
  have ht : I ⊔ Ideal.span {(n : R) * r} = ⊤ := by
    apply hmax.1.2
    refine ⟨le_sup_left, fun h' => he ?_⟩
    exact (sup_le_iff.mp h').2 (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp
    (show (1 : R) ∈ I ⊔ Ideal.span {(n : R) * r} from ht.symm ▸ Submodule.mem_top)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hy
  have hxn : x ∈ E.congruent n := by
    rw [eq_sub_of_add_eq hxy]
    exact ⟨by simp [hr], -(r * a), by ring⟩
  obtain ⟨s, t, hst⟩ := h m hm' x hxn
  have h1 := I.sub_mem (I.mul_mem_right s hx) (hle hst)
  rw [sub_sub_cancel] at h1
  have h2 := I.sub_mem h1 (I.mul_mem_right t hmI)
  rw [add_sub_cancel_right] at h2
  exact hmax.ne_top (I.eq_top_iff_one.mpr h2)

end SemiOrbit

/-! ## Transitive affine actions and central factors -/

/-- A transitive affine action on `M`, given by its linear maps and the orbit map of `1`. -/
private structure AffineOrbit (H M : Type*) [Group H] [CommGroup M] where
  lin : H → M →* M
  point : H → M
  surj : Function.Surjective point
  cocycle : ∀ g h, point (g * h) = point g * lin g (point h)

namespace AffineOrbit

universe u v

variable {H : Type u} {M : Type v} [Group H] [CommGroup M] (D : AffineOrbit H M)

/-- An invariant subgroup of the translation group. -/
private def Stable (V : Subgroup M) : Prop := ∀ g : H, ∀ v ∈ V, D.lin g v ∈ V

/-- Two invariant subgroups with a quotient fixed by `K`. -/
private def CentralStep (K : Subgroup H) (U V : Subgroup M) : Prop :=
  U ≤ V ∧ D.Stable U ∧ D.Stable V ∧ ∀ k ∈ K, ∀ v ∈ V, v⁻¹ * D.lin k v ∈ U

/-- The conclusion for affine actions of groups of derived length at most `n`. -/
private def Bound (n : ℕ) : Prop :=
  ∀ {H : Type u} {M : Type v} [Group H] [CommGroup M], AffineOrbit H M →
    IsMinimax H → Subgroup.derivedSeries H n = ⊥ → IsMinimax M

private theorem point_one : D.point 1 = 1 := by
  obtain ⟨g, hg⟩ := D.surj 1
  simpa only [one_mul, hg, map_one, mul_one] using (D.cocycle 1 g).symm

private theorem lin_mul (g h : H) (x : M) : D.lin (g * h) x = D.lin g (D.lin h x) := by
  obtain ⟨k, rfl⟩ := D.surj x
  have he := D.cocycle (g * h) k
  rw [mul_assoc, D.cocycle, D.cocycle h, map_mul, D.cocycle, mul_assoc] at he
  exact (mul_left_cancel (mul_left_cancel he)).symm

private theorem lin_one (x : M) : D.lin 1 x = x := by
  obtain ⟨k, rfl⟩ := D.surj x
  simpa only [one_mul, D.point_one] using (D.cocycle 1 k).symm

section

open MonoidAlgebra

/-- The linearisation of an affine map on `M` by one homogeneous coordinate. -/
private def homog (g : H) : Module.End ℤ (ℤ × Additive M) :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun x => (x.1, x.1 • Additive.ofMul (D.point g) + (D.lin g).toAdditive x.2)
    map_zero' := by simp
    map_add' := by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, add_smul, map_add, Prod.mk_add_mk]
      congr 1
      abel }

private theorem homog_one (x : ℤ × Additive M) : D.homog 1 x = x := by
  refine Prod.ext rfl ?_
  change x.1 • Additive.ofMul (D.point 1) + Additive.ofMul (D.lin 1 x.2.toMul) = x.2
  simp [D.point_one, D.lin_one]

private theorem homog_mul (g h : H) (x : ℤ × Additive M) :
    D.homog (g * h) x = D.homog g (D.homog h x) := by
  refine Prod.ext rfl ?_
  change x.1 • Additive.ofMul (D.point (g * h)) + (D.lin (g * h)).toAdditive x.2 =
    x.1 • Additive.ofMul (D.point g) + (D.lin g).toAdditive
      (x.1 • Additive.ofMul (D.point h) + (D.lin h).toAdditive x.2)
  rw [D.cocycle, show Additive.ofMul (D.point g * D.lin g (D.point h)) =
    Additive.ofMul (D.point g) + Additive.ofMul (D.lin g (D.point h)) from rfl,
    smul_add, map_add, map_zsmul, add_assoc]
  rw [add_right_inj]
  exact congrArg (fun y => x.1 • Additive.ofMul (D.lin g (D.point h)) + y)
    (congrArg Additive.ofMul (D.lin_mul g h x.2.toMul))

/-- The integer group ring representation induced by the affine action of a subgroup. -/
private noncomputable def rep (K : Subgroup H) :
    MonoidAlgebra ℤ K →+* Module.End ℤ (ℤ × Additive M) :=
  (MonoidAlgebra.lift ℤ _ K {
    toFun := fun k : K => D.homog k.val
    map_one' := LinearMap.ext D.homog_one
    map_mul' := fun k l => LinearMap.ext (D.homog_mul k l) }).toRingHom

private theorem rep_of (K : Subgroup H) (k : K) : D.rep K (of ℤ K k) = D.homog k := by
  simp [rep]

/-- The augmentation homomorphism on an integral group ring. -/
private noncomputable def aug (K : Type*) [Group K] : MonoidAlgebra ℤ K →+* ℤ :=
  (MonoidAlgebra.lift ℤ ℤ K 1).toRingHom

private theorem aug_of {K : Type*} [Group K] (k : K) : aug K (of ℤ K k) = 1 := by
  simp [aug]

private theorem rep_fst (K : Subgroup H) (r : MonoidAlgebra ℤ K) (x : ℤ × Additive M) :
    (D.rep K r x).1 = aug K r * x.1 := by
  induction r using MonoidAlgebra.induction_on with
  | of k => rw [rep_of, aug_of, one_mul]; rfl
  | add r s hr hs => rw [map_add, LinearMap.add_apply, Prod.fst_add, map_add, add_mul, hr, hs]
  | smul n r hr =>
    rw [map_zsmul, LinearMap.smul_apply, Prod.smul_fst, hr, map_zsmul, zsmul_eq_mul,
      zsmul_eq_mul, mul_assoc]

/-- Conjugation on the group ring of a normal subgroup. -/
private noncomputable def twist (K : Subgroup H) [hn : K.Normal] (g : H) :
    MonoidAlgebra ℤ K →+* MonoidAlgebra ℤ K :=
  (MonoidAlgebra.lift ℤ _ K ((of ℤ K).comp (MonoidHom.mk'
    (fun k : K => (⟨g * k * g⁻¹, hn.conj_mem _ k.2 g⟩ : K)) (by
      intro k l; apply Subtype.ext; simp only [Subgroup.coe_mul]; group)))).toRingHom

private theorem twist_of (K : Subgroup H) [hn : K.Normal] (g : H) (k : K) :
    twist K g (of ℤ K k) = of ℤ K ⟨g * k * g⁻¹, hn.conj_mem _ k.2 g⟩ := by
  simp [twist]

private theorem aug_twist (K : Subgroup H) [K.Normal] (g : H) (r : MonoidAlgebra ℤ K) :
    aug K (twist K g r) = aug K r := by
  induction r using MonoidAlgebra.induction_on with
  | of k => rw [twist_of, aug_of, aug_of]
  | add r s hr hs => rw [map_add, map_add, hr, hs, map_add]
  | smul n r hr => rw [map_zsmul, map_zsmul, hr, map_zsmul]

private theorem homog_rep (K : Subgroup H) [K.Normal] (g : H) (r : MonoidAlgebra ℤ K)
    (x : ℤ × Additive M) : D.homog g (D.rep K r x) = D.rep K (twist K g r) (D.homog g x) := by
  induction r using MonoidAlgebra.induction_on with
  | of k =>
    rw [twist_of, rep_of, rep_of, ← homog_mul, ← homog_mul, inv_mul_cancel_right]
  | add r s hr hs =>
    rw [map_add, LinearMap.add_apply, map_add, hr, hs, map_add, map_add, LinearMap.add_apply]
  | smul n r hr =>
    rw [map_zsmul, LinearMap.smul_apply, map_zsmul, hr, map_zsmul, map_zsmul, LinearMap.smul_apply]

private theorem rep_onto (K : Subgroup H) (r : MonoidAlgebra ℤ K) (hr : aug K r = 1) :
    ∃ g : H, D.homog g (1, 0) = D.rep K r (1, 0) := by
  obtain ⟨g, hg⟩ := D.surj (D.rep K r (1, 0)).2.toMul
  refine ⟨g, Prod.ext ?_ ?_⟩
  · rw [rep_fst, hr, one_mul]; rfl
  · change (1 : ℤ) • Additive.ofMul (D.point g) + (D.lin g).toAdditive 0 = _
    rw [one_smul, map_zero, add_zero, hg]; rfl

private theorem nilpotent_at_base (hsol : Group.IsSolvable H) (hm : IsMinimax H)
    (K : Subgroup H) [K.Normal] (hab : ∀ k ∈ K, ∀ l ∈ K, k * l = l * k) (k : K) :
    ∃ j m : ℕ, m ≠ 0 ∧ m • ((D.homog k - 1) ^ j) (1, 0) = 0 := by
  let : CommGroup K := { (inferInstance : Group K) with
    mul_comm := fun x y => Subtype.ext (hab x x.2 y y.2) }
  let E : SemiOrbit H (MonoidAlgebra ℤ K) (ℤ × Additive M) := {
    aug := aug K
    z := (1, 0)
    ρ := D.rep K
    act := fun g => D.homog g
    act_one := D.homog_one
    act_mul := D.homog_mul
    twist := twist K
    aug_twist := aug_twist K
    semi := D.homog_rep K
    onto := D.rep_onto K }
  obtain ⟨hjac, hchar⟩ := jacobson_of_minimax (isMinimax_subgroup K hm)
  obtain ⟨n, hn, h⟩ := E.exists_jacobson (MinUpToIndex.of_minimax hsol hm) hchar
  specialize h (of ℤ K k - 1) (by change aug K _ = 0; rw [map_sub, aug_of, map_one, sub_self])
  rw [← Ideal.radical_eq_jacobson] at h
  obtain ⟨j, hj⟩ := h
  refine ⟨j, n ^ j, pow_ne_zero _ hn, ?_⟩
  change D.rep K (((n : MonoidAlgebra ℤ K) * (of ℤ K k - 1)) ^ j) (1, 0) = 0 at hj
  rw [mul_pow, ← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, LinearMap.smul_apply,
    map_pow, map_sub, rep_of, map_one] at hj
  exact hj

end

/-- The subgroup acting transitively on an invariant subgroup. -/
private def preimage (V : Subgroup M) (hv : D.Stable V) : Subgroup H where
  carrier := {g | D.point g ∈ V}
  one_mem' := by simp [D.point_one]
  mul_mem' := by
    intro g h hg hh
    change D.point (g * h) ∈ V
    rw [D.cocycle]
    exact V.mul_mem hg (hv g _ hh)
  inv_mem' := by
    intro g hg
    change D.point g⁻¹ ∈ V
    have he := D.cocycle g⁻¹ g
    rw [inv_mul_cancel, D.point_one] at he
    rw [eq_inv_of_mul_eq_one_left he.symm]
    exact V.inv_mem (hv _ _ hg)

/-- Restrict the affine action to an invariant subgroup and its setwise stabiliser. -/
private def restrict (V : Subgroup M) (hv : D.Stable V) : AffineOrbit (D.preimage V hv) V where
  lin g := ((D.lin g).comp V.subtype).codRestrict V (fun v => hv g v v.2)
  point g := ⟨D.point g, g.2⟩
  surj := by
    intro v
    obtain ⟨g, hg⟩ := D.surj v
    exact ⟨⟨g, show D.point g ∈ V from hg.symm ▸ v.2⟩, Subtype.ext hg⟩
  cocycle g h := Subtype.ext (D.cocycle g h)

/-- Induced affine action on the quotient by an invariant subgroup. -/
private def quotient (V : Subgroup M) (hv : D.Stable V) : AffineOrbit H (M ⧸ V) where
  lin g := QuotientGroup.map V V (D.lin g) (fun _ hx => hv g _ hx)
  point g := QuotientGroup.mk' V (D.point g)
  surj := (QuotientGroup.mk'_surjective V).comp D.surj
  cocycle g h := by rw [D.cocycle, map_mul]; rfl

private theorem lin_conj (K : Subgroup H) [hKn : K.Normal]
    (hfix : ∀ k ∈ K, ∀ x, D.lin k x = x) (g : H) {k : H} (hk : k ∈ K) :
    D.lin g (D.point k) = D.point (g * k * g⁻¹) := by
  have he := D.cocycle (g * k * g⁻¹) g
  rw [inv_mul_cancel_right, D.cocycle, hfix _ (hKn.conj_mem _ hk g),
    mul_comm (D.point g)] at he
  exact mul_right_cancel he

private theorem descend (K : Subgroup H) [K.Normal] (hzero : ∀ k ∈ K, D.point k = 1) :
    Nonempty (AffineOrbit (H ⧸ K) M) := by
  obtain ⟨s, hs⟩ := (QuotientGroup.mk'_surjective K).hasRightInverse
  have he : ∀ g, D.point (s (QuotientGroup.mk' K g)) = D.point g := by
    intro g
    have hk : g⁻¹ * s (QuotientGroup.mk' K g) ∈ K := (QuotientGroup.eq.mp (hs _).symm)
    simpa only [mul_inv_cancel_left, hzero _ hk, map_one, mul_one] using
      D.cocycle g (g⁻¹ * s (QuotientGroup.mk' K g))
  refine ⟨⟨fun g => D.lin (s g), fun g => D.point (s g), ?_, ?_⟩⟩
  · intro x
    obtain ⟨g, rfl⟩ := D.surj x
    exact ⟨_, he g⟩
  · intro g h
    have ht := he (s g * s h)
    rw [map_mul, hs g, hs h, D.cocycle] at ht
    exact ht

private theorem of_trivial_action {n : ℕ} (ih : Bound.{u, v} n) (hm : IsMinimax H)
    (hfix : ∀ k ∈ Subgroup.derivedSeries H n, ∀ x, D.lin k x = x) : IsMinimax M := by
  let K := Subgroup.derivedSeries H n
  let f : K →* M := MonoidHom.mk' (fun k => D.point k) fun k l => by
    change D.point (k.val * l.val) = _
    rw [D.cocycle, hfix k k.2]
  have hf : D.Stable f.range := by
    rintro g _ ⟨k, rfl⟩
    exact ⟨⟨_, (Subgroup.derivedSeries_normal H n).conj_mem _ k.2 g⟩,
      (D.lin_conj K hfix g k.2).symm⟩
  refine isMinimax_of_normal f.range
    (isMinimax_of_surjective f.rangeRestrict f.rangeRestrict_surjective
      (isMinimax_subgroup _ hm)) ?_
  have hzero : ∀ k ∈ K, (D.quotient _ hf).point k = 1 := fun k hk =>
    (QuotientGroup.eq_one_iff _).mpr ⟨⟨k, hk⟩, rfl⟩
  obtain ⟨D'⟩ := (D.quotient _ hf).descend K hzero
  refine ih D' (isMinimax_of_surjective _ (QuotientGroup.mk'_surjective K) hm) ?_
  rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective K)]
  exact QuotientGroup.map_mk'_self K

private theorem of_central_step {n : ℕ} (ih : Bound.{u, v} n) (hm : IsMinimax H)
    {U V : Subgroup M} (h : D.CentralStep (Subgroup.derivedSeries H n) U V)
    (hu : IsMinimax U) : IsMinimax V := by
  obtain ⟨hle, hu', hv', hfix⟩ := h
  have hstab : (D.restrict V hv').Stable (U.subgroupOf V) := fun g x hx => hu' g x hx
  refine isMinimax_of_normal (U.subgroupOf V)
    (isMinimax_of_injective (Subgroup.subgroupOfEquivOfLe hle).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hle).injective hu) ?_
  refine ((D.restrict V hv').quotient _ hstab).of_trivial_action ih
    (isMinimax_subgroup _ hm) ?_
  intro k hk x
  have hk' : (k : H) ∈ Subgroup.derivedSeries H n :=
    Subgroup.map_derivedSeries_le_derivedSeries (D.preimage V hv').subtype n ⟨k, hk, rfl⟩
  induction x using QuotientGroup.induction_on with
  | H v =>
    symm
    exact QuotientGroup.eq.mpr (hfix k hk' v v.2)

/-! ## The upper central filtration modulo torsion -/

section

/-- The part of the homogeneous representation centralised by `S` in at most `n` steps,
modulo additive torsion. -/
private def upper (S : Set H) : ℕ → AddSubgroup (ℤ × Additive M)
  | 0 => AddCommGroup.torsion _
  | n + 1 => ⨅ k ∈ S, (upper S n).comap (D.homog k - 1).toAddMonoidHom

variable {S : Set H} {n : ℕ} {v : ℤ × Additive M}

private theorem mem_upper_zero : v ∈ D.upper S 0 ↔ ∃ m : ℕ, m ≠ 0 ∧ m • v = 0 := by
  simp only [upper, AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero,
    Nat.pos_iff_ne_zero]

private theorem mem_upper_succ : v ∈ D.upper S (n + 1) ↔
    ∀ k ∈ S, D.homog k v - v ∈ D.upper S n := by
  rw [upper]
  simp only [AddSubgroup.mem_iInf, AddSubgroup.mem_comap]
  rfl

private theorem upper_map {g : H} (hg : ∀ k ∈ S, g⁻¹ * k * g ∈ S) (hv : v ∈ D.upper S n) :
    D.homog g v ∈ D.upper S n := by
  induction n generalizing v with
  | zero =>
    obtain ⟨m, hm, hv⟩ := D.mem_upper_zero.mp hv
    exact D.mem_upper_zero.mpr ⟨m, hm, by rw [← map_nsmul, hv, map_zero]⟩
  | succ n ih =>
    refine D.mem_upper_succ.mpr fun k hk => ?_
    have h := ih (D.mem_upper_succ.mp hv _ (hg _ hk))
    rwa [map_sub, ← D.homog_mul, mul_assoc g⁻¹, mul_inv_cancel_left, D.homog_mul] at h

private theorem upper_mono (S : Set H) (n : ℕ) : D.upper S n ≤ D.upper S (n + 1) := by
  induction n with
  | zero =>
    intro x hx
    refine D.mem_upper_succ.mpr fun g _ => (D.upper S 0).sub_mem ?_ hx
    obtain ⟨m, hm, he⟩ := D.mem_upper_zero.mp hx
    exact D.mem_upper_zero.mpr ⟨m, hm, by rw [← map_nsmul, he, map_zero]⟩
  | succ n ih =>
    intro x hx
    exact D.mem_upper_succ.mpr fun k hk => ih (D.mem_upper_succ.mp hx k hk)

private theorem upper_zero_le (S : Set H) (n : ℕ) : D.upper S 0 ≤ D.upper S n :=
  monotone_nat_of_le_succ (D.upper_mono S) (Nat.zero_le n)

private theorem upper_pure {m : ℕ} (hm : m ≠ 0) (hv : m • v ∈ D.upper S n) :
    v ∈ D.upper S n := by
  induction n generalizing v with
  | zero =>
    obtain ⟨k, hk, he⟩ := D.mem_upper_zero.mp hv
    exact D.mem_upper_zero.mpr ⟨k * m, mul_ne_zero hk hm, by rw [mul_smul, he]⟩
  | succ n ih =>
    refine D.mem_upper_succ.mpr fun g hg => ih ?_
    rw [smul_sub, ← map_nsmul]
    exact D.mem_upper_succ.mp hv g hg

private theorem homog_commute {g h : H} (hc : g * h = h * g) : Commute (D.homog g) (D.homog h) := by
  change D.homog g * D.homog h = D.homog h * D.homog g
  refine LinearMap.ext fun x => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, ← D.homog_mul, ← D.homog_mul, hc]

private theorem diff_commute {g h : H} (hc : g * h = h * g) (j : ℕ) (x : ℤ × Additive M) :
    ((D.homog g - 1) ^ j) (D.homog h x - x) =
      D.homog h (((D.homog g - 1) ^ j) x) - ((D.homog g - 1) ^ j) x := by
  have he : Commute ((D.homog g - 1) ^ j) (D.homog h) :=
    ((D.homog_commute hc).sub_left (Commute.one_left _)).pow_left j
  rw [map_sub, ← mul_apply_eq_comp, he.eq, mul_apply_eq_comp]

private theorem upper_comm {g : H} (hc : ∀ h ∈ S, g * h = h * g) (hv : v ∈ D.upper S n) :
    D.homog g v - v ∈ D.upper S n := by
  refine (D.upper S n).sub_mem (D.upper_map ?_ hv) hv
  intro k hk
  rwa [mul_assoc, ← hc k hk, inv_mul_cancel_left]

private theorem upper_insert {g : H} (hc : ∀ h ∈ S, g * h = h * g) {j : ℕ}
    (hv : v ∈ D.upper S n) (hj : ((D.homog g - 1) ^ j) v ∈ D.upper S 0) :
    v ∈ D.upper (insert g S) (n + j) := by
  induction n generalizing j v with
  | zero => exact D.upper_zero_le _ _ hv
  | succ n ih =>
    induction j generalizing v with
    | zero =>
      rw [pow_zero] at hj
      exact D.upper_zero_le _ _ hj
    | succ j ih' =>
      rw [Nat.add_succ, D.mem_upper_succ]
      intro k hk
      rcases Set.mem_insert_iff.mp hk with rfl | hk
      · apply ih' (D.upper_comm hc hv)
        rw [pow_succ, mul_apply_eq_comp] at hj
        exact hj
      · rw [Nat.succ_add, ← Nat.add_succ]
        apply ih (D.mem_upper_succ.mp hv k hk)
        rw [D.diff_commute (hc k hk)]
        obtain ⟨m, hm, he⟩ := D.mem_upper_zero.mp hj
        exact D.mem_upper_zero.mpr ⟨m, hm, by rw [smul_sub, ← map_nsmul, he, map_zero, sub_zero]⟩

private theorem upper_finite {K : Subgroup H} [K.Normal] (hsol : Group.IsSolvable H)
    (hm : IsMinimax H) (hab : ∀ k ∈ K, ∀ l ∈ K, k * l = l * k) (hs : S.Finite) (hsk : S ⊆ K) :
    ∃ n, (1, 0) ∈ D.upper S n := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, D.mem_upper_succ.mpr (by simp)⟩
  | @insert g S hg hs ih =>
    obtain ⟨hgk, hsk⟩ := Set.insert_subset_iff.mp hsk
    obtain ⟨n, hn⟩ := ih hsk
    obtain ⟨j, m, hm', he⟩ := D.nilpotent_at_base hsol hm K hab ⟨g, hgk⟩
    exact ⟨n + j, D.upper_insert (fun h hh => hab g hgk h (hsk hh)) hn
      (D.mem_upper_zero.mpr ⟨m, hm', he⟩)⟩

private theorem upper_closure {K : Subgroup H} (hab : ∀ k ∈ K, ∀ l ∈ K, k * l = l * k)
    (hsk : S ⊆ K) (hv : v ∈ D.upper S (n + 1)) (g : H) (hg : g ∈ Subgroup.closure S) :
    D.homog g v - v ∈ D.upper S n := by
  have hmap : ∀ g ∈ K, ∀ x ∈ D.upper S n, D.homog g x ∈ D.upper S n := by
    intro g hg x hx
    refine D.upper_map ?_ hx
    intro k hk
    rw [mul_assoc, ← hab g hg k (hsk hk), inv_mul_cancel_left]
    exact hk
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact D.mem_upper_succ.mp hv x hx
  | one => rw [D.homog_one, sub_self]; exact zero_mem _
  | mul x y hx _ ihx ihy =>
    have hm := (D.upper S n).add_mem (hmap x ((Subgroup.closure_le K).mpr hsk hx) _ ihy) ihx
    rwa [map_sub, sub_add_sub_cancel, ← D.homog_mul] at hm
  | inv x hx ih =>
    have hm := (D.upper S n).neg_mem (hmap x⁻¹
      (K.inv_mem ((Subgroup.closure_le K).mpr hsk hx)) _ ih)
    rwa [map_sub, ← D.homog_mul, inv_mul_cancel, D.homog_one, neg_sub] at hm

private theorem upper_pow_linear {g : H} (hc : ∀ h ∈ S, g * h = h * g)
    (h2 : D.homog g (D.homog g v - v) - (D.homog g v - v) ∈ D.upper S n) (m : ℕ) :
    (D.homog (g ^ m) v - v) - m • (D.homog g v - v) ∈ D.upper S n := by
  induction m with
  | zero => simp [D.homog_one]
  | succ m ih =>
    have him := D.upper_map (g := g) (S := S) (by
      intro k hk; rwa [mul_assoc, ← hc k hk, inv_mul_cancel_left]) ih
    have hs := (D.upper S n).add_mem him ((D.upper S n).nsmul_mem h2 m)
    rw [map_sub, map_sub, ← D.homog_mul, map_nsmul, smul_sub] at hs
    rw [pow_succ', succ_nsmul]
    convert hs using 1
    abel

private theorem upper_root {g : H} (hc : ∀ h ∈ S, g * h = h * g) {m : ℕ} (hm : m ≠ 0)
    (hp : D.homog (g ^ m) v - v ∈ D.upper S n) {j : ℕ}
    (hj : ((D.homog g - 1) ^ j) v ∈ D.upper S 0) : D.homog g v - v ∈ D.upper S n := by
  induction j generalizing v with
  | zero =>
    rw [pow_zero] at hj
    exact D.upper_comm hc (D.upper_zero_le _ _ hj)
  | succ j ih =>
    have h2 : D.homog g (D.homog g v - v) - (D.homog g v - v) ∈ D.upper S n := by
      apply ih
      · have hu := D.upper_comm hc hp
        rw [map_sub, ← D.homog_mul, (Commute.self_pow g m).eq] at hu
        rw [map_sub, ← D.homog_mul]
        convert hu using 1
        abel
      · rw [pow_succ, mul_apply_eq_comp] at hj
        exact hj
    apply D.upper_pure hm
    have he := (D.upper S n).sub_mem hp (D.upper_pow_linear hc h2 m)
    rwa [sub_sub_cancel] at he

private theorem upper_full {K : Subgroup H} (hab : ∀ k ∈ K, ∀ l ∈ K, k * l = l * k)
    (hsk : S ⊆ K) (hgen : ∀ k ∈ K, ∃ m : ℕ, m ≠ 0 ∧ k ^ m ∈ Subgroup.closure S)
    (hv : v ∈ D.upper S n) (ht : ∀ k ∈ K, ∃ j : ℕ, ((D.homog k - 1) ^ j) v ∈ D.upper S 0) :
    v ∈ D.upper K n := by
  induction n generalizing v with
  | zero => exact hv
  | succ n ih =>
    refine D.mem_upper_succ.mpr fun k hk => ?_
    obtain ⟨m, hm, hmk⟩ := hgen k hk
    obtain ⟨j, hj⟩ := ht k hk
    apply ih (D.upper_root (fun l hl => hab k hk l (hsk hl)) hm
      (D.upper_closure hab hsk hv _ hmk) hj)
    intro l hl
    obtain ⟨i, hi⟩ := ht l hl
    refine ⟨i, ?_⟩
    rw [D.diff_commute (hab l hl k hk)]
    exact D.upper_comm (fun h hh => hab k hk h (hsk hh)) hi

private theorem upper_at_base (hsol : Group.IsSolvable H) (hm : IsMinimax H)
    (K : Subgroup H) [K.Normal] (hab : ∀ k ∈ K, ∀ l ∈ K, k * l = l * k) :
    ∃ n, (1, 0) ∈ D.upper K n := by
  let : CommGroup K := { (inferInstance : Group K) with
    mul_comm := fun x y => Subtype.ext (hab x x.2 y y.2) }
  obtain ⟨S, hs, hgen⟩ := powers_in_fg (isMinimax_subgroup K hm)
  have hsk : K.subtype '' S ⊆ K := by rintro _ ⟨k, _, rfl⟩; exact k.2
  obtain ⟨n, hn⟩ := D.upper_finite hsol hm hab (hs.image _) hsk
  refine ⟨n, D.upper_full hab hsk ?_ hn ?_⟩
  · intro k hk
    obtain ⟨m, hm', he⟩ := hgen ⟨k, hk⟩
    rw [← MonoidHom.map_closure]
    exact ⟨m, hm', _, he, rfl⟩
  · intro k hk
    obtain ⟨j, m, hm', he⟩ := D.nilpotent_at_base hsol hm K hab ⟨k, hk⟩
    exact ⟨j, D.mem_upper_zero.mpr ⟨m, hm', he⟩⟩

/-- The subgroup of translations centralised by `K` in `n` steps modulo torsion. -/
private def layer (K : Subgroup H) (n : ℕ) : Subgroup M where
  carrier := {v | (0, Additive.ofMul v) ∈ D.upper K n}
  one_mem' := (D.upper K n).zero_mem
  mul_mem' := by
    intro a b ha hb
    have h := (D.upper K n).add_mem (show (0, Additive.ofMul a) ∈ _ from ha)
      (show (0, Additive.ofMul b) ∈ _ from hb)
    rw [Prod.mk_add_mk, zero_add] at h
    exact h
  inv_mem' := by
    intro a ha
    have h := (D.upper K n).neg_mem (show (0, Additive.ofMul a) ∈ _ from ha)
    rw [Prod.neg_mk, neg_zero] at h
    exact h

private theorem layer_zero (K : Subgroup H) : D.layer K 0 = CommGroup.torsion M := by
  ext v
  change (0, Additive.ofMul v) ∈ D.upper K 0 ↔ _
  rw [D.mem_upper_zero, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
  simp only [Prod.smul_mk, smul_zero, Prod.mk.injEq, Prod.zero_eq_mk, true_and, Nat.pos_iff_ne_zero]
  rfl

private theorem layer_stable (K : Subgroup H) [hk : K.Normal] (n : ℕ) : D.Stable (D.layer K n) := by
  intro g v hv
  have h := D.upper_map (S := K) (g := g) (n := n)
    (fun k h => by simpa using hk.conj_mem k h g⁻¹)
    (show (0, Additive.ofMul v) ∈ _ from hv)
  change (0, (0 : ℤ) • Additive.ofMul (D.point g) + Additive.ofMul (D.lin g v)) ∈ _ at h
  rw [zero_smul, zero_add] at h
  exact h

private theorem layer_step (K : Subgroup H) [K.Normal] (n : ℕ) :
    D.CentralStep K (D.layer K n) (D.layer K (n + 1)) := by
  refine ⟨fun _ h => D.upper_mono _ _ h, D.layer_stable K n, D.layer_stable K _, ?_⟩
  intro k hk v hv
  have h := D.mem_upper_succ.mp (show (0, Additive.ofMul v) ∈ D.upper K (n + 1) from hv) k hk
  change (0, (0 : ℤ) • Additive.ofMul (D.point k) + Additive.ofMul (D.lin k v)) -
    (0, Additive.ofMul v) ∈ D.upper K n at h
  rw [zero_smul, zero_add, Prod.mk_sub_mk, sub_zero, sub_eq_neg_add] at h
  exact h

private theorem series_mod_torsion (hsol : Group.IsSolvable H) (hm : IsMinimax H) (K : Subgroup H)
    [hk : K.Normal] (hab : ∀ k ∈ K, ∀ l ∈ K, k * l = l * k) :
    Relation.ReflTransGen (D.CentralStep K) (CommGroup.torsion M) ⊤ := by
  obtain ⟨n, hn⟩ := D.upper_at_base hsol hm K hab
  have he : D.layer K n = ⊤ := by
    refine top_le_iff.mp fun v _ => ?_
    obtain ⟨g, rfl⟩ := D.surj v
    have h := (D.upper (K : Set H) n).sub_mem (D.upper_map (g := g)
      (fun k h => by simpa using hk.conj_mem k h g⁻¹) hn) hn
    change (1, (1 : ℤ) • Additive.ofMul (D.point g) + (D.lin g).toAdditive 0) -
      (1, 0) ∈ D.upper K n at h
    rw [one_smul, map_zero, add_zero, Prod.mk_sub_mk, sub_self, sub_zero] at h
    exact h
  rw [← he, ← D.layer_zero K]
  clear hn he
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail (D.layer_step K n)

end

end AffineOrbit

/-! ## Prime support and the minimal condition for torsion groups -/

section
variable {G G' : Type*} [CommGroup G] [CommGroup G']

/-- The set of primes occurring as orders of elements. -/
private def primes (G : Type*) [CommGroup G] : Set ℕ := {p | p.Prime ∧ ∃ g : G, orderOf g = p}

/-- Elements whose finite orders have all their prime factors in `s`. -/
private def part (G : Type*) [CommGroup G] (s : Set ℕ) : Subgroup G where
  carrier := {x : G | ∃ n : ℕ, n ≠ 0 ∧ x ^ n = 1 ∧ ∀ p : ℕ, p.Prime → p ∣ n → p ∈ s}
  one_mem' := ⟨1, one_ne_zero, one_pow _, fun p hp hd => (hp.not_dvd_one hd).elim⟩
  inv_mem' := by
    rintro x ⟨n, hn, hx, ht⟩
    exact ⟨n, hn, by rw [inv_pow, hx, inv_one], ht⟩
  mul_mem' := by
    rintro x y ⟨n, hn, hx, hs⟩ ⟨m, hm, hy, ht⟩
    refine ⟨n * m, mul_ne_zero hn hm, ?_, fun p hp hd => ?_⟩
    · rw [mul_pow, pow_mul, hx, one_pow, one_mul, mul_comm n, pow_mul, hy, one_pow]
    · exact (hp.dvd_mul.mp hd).elim (hs p hp) (ht p hp)

private theorem mem_part_of_prime {g : G} (hg : (orderOf g).Prime) {s : Set ℕ} :
    g ∈ part G s ↔ orderOf g ∈ s := by
  constructor
  · rintro ⟨m, _, hm, hs⟩
    exact hs _ hg (orderOf_dvd_of_pow_eq_one hm)
  · intro h
    refine ⟨orderOf g, hg.ne_zero, pow_orderOf_eq_one _, fun p hp hd => ?_⟩
    rwa [((Nat.dvd_prime hg).mp hd).resolve_left hp.ne_one]

private theorem part_mono {s t : Set ℕ} (h : s ⊆ t) : part G s ≤ part G t := by
  rintro x ⟨n, hn, hx, hs⟩
  exact ⟨n, hn, hx, fun p hp hd => h (hs p hp hd)⟩

private theorem part_map (s : Set ℕ) (f : G →* G') {x : G} (hx : x ∈ part G s) :
    f x ∈ part G' s := by
  obtain ⟨n, hn, he, hs⟩ := hx
  exact ⟨n, hn, by rw [← map_pow, he, map_one], hs⟩

private theorem finite_of_part_index {s t : Set ℕ} (hs : s ⊆ primes G)
    (hi : (part G t).relIndex (part G s) ≠ 0) : (s \ t).Finite := by
  refine (Set.finite_Iic ((part G t).relIndex (part G s))).subset ?_
  rintro p ⟨hp, ht⟩
  obtain ⟨hpr, g, rfl⟩ := hs hp
  have hg := (mem_part_of_prime hpr).mpr hp
  have hm := (part G t).pow_relIndex_mem hg
  obtain ⟨n, _, he, hn⟩ := hm
  rw [← pow_mul] at he
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hi) ((hpr.dvd_mul.mp
    (orderOf_dvd_of_pow_eq_one he)).resolve_right (fun hd => ht (hn _ hpr hd)))

private theorem infinite_partition {s : Set ℕ} (hs : s.Infinite) :
    ∃ t ⊆ s, t.Infinite ∧ (s \ t).Infinite := by
  let f := hs.natEmbedding s
  let g := fun i => (f (2 * i)).val
  let h := fun i => (f (2 * i + 1)).val
  have hg : Function.Injective g := by
    intro i j he
    have := f.injective (Subtype.ext he : f (2 * i) = f (2 * j))
    omega
  have hh : Function.Injective h := by
    intro i j he
    have := f.injective (Subtype.ext he : f (2 * i + 1) = f (2 * j + 1))
    omega
  refine ⟨Set.range g, ?_, Set.infinite_range_of_injective hg,
    (Set.infinite_range_of_injective hh).mono ?_⟩
  · rintro _ ⟨i, rfl⟩; exact (f _).2
  · rintro _ ⟨i, rfl⟩
    refine ⟨(f _).2, ?_⟩
    rintro ⟨j, he⟩
    have := f.injective (Subtype.ext he : f (2 * j) = f (2 * i + 1))
    omega

end

namespace AffineOrbit

variable {H M : Type*} [Group H] [CommGroup M] (D : AffineOrbit H M)

private theorem relIndex_preimage {A B : Subgroup M} (ha : D.Stable A) (hb : D.Stable B)
    (hi : (D.preimage A ha).relIndex (D.preimage B hb) ≠ 0) : A.relIndex B ≠ 0 := by
  let P := (D.preimage A ha).subgroupOf (D.preimage B hb)
  have : P.FiniteIndex := ⟨hi⟩
  let f : ↥(D.preimage B hb) ⧸ P → B ⧸ A.subgroupOf B := fun q =>
    QuotientGroup.mk ((D.restrict B hb).point q.out)
  suffices Function.Surjective f by
    have := Finite.of_surjective f this
    exact Subgroup.index_ne_zero_of_finite (H := A.subgroupOf B)
  intro y
  induction y using QuotientGroup.induction_on with
  | H y =>
    obtain ⟨g, rfl⟩ := (D.restrict B hb).surj y
    let q : ↥(D.preimage B hb) ⧸ P := QuotientGroup.mk g
    have hq : D.point (q.out.val⁻¹ * g.val) ∈ A := by
      have h := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
      exact h
    refine ⟨q, QuotientGroup.eq.mpr ?_⟩
    change (D.point q.out.val)⁻¹ * D.point g.val ∈ A
    have he := D.cocycle q.out.val (q.out.val⁻¹ * g.val)
    rw [mul_inv_cancel_left] at he
    rw [he, inv_mul_cancel_left]
    exact ha _ _ hq

include D in
private theorem finite_primes (hm : MinUpToIndex H) : (primes M).Finite := by
  by_contra hinf
  let F (s : Set ℕ) := D.preimage (part M s) (fun g _ h => part_map _ (D.lin g) h)
  have hne : (F '' {s : Set ℕ | s ⊆ primes M ∧ s.Infinite}).Nonempty :=
    ⟨_, primes M, ⟨Set.Subset.rfl, hinf⟩, rfl⟩
  obtain ⟨_, ⟨s, ⟨hs, hs'⟩, rfl⟩, h⟩ := hm _ hne
  obtain ⟨t, ht, ht', hin⟩ := infinite_partition hs'
  have hle : F t ≤ F s := fun _ hx => part_mono ht hx
  have he := h _ ⟨t, ⟨ht.trans hs, ht'⟩, rfl⟩ hle
  exact hin (finite_of_part_index hs (D.relIndex_preimage _ _ he))

end AffineOrbit

section

open Subgroup

variable {G G' : Type*} [CommGroup G] [CommGroup G']

private theorem primes_subset_of_surjective (f : G →* G') (hf : Function.Surjective f)
    (ht : IsMulTorsion G) : primes G' ⊆ primes G := by
  rintro p ⟨hp, y, he⟩
  obtain ⟨x, rfl⟩ := hf y
  have hd : p ∣ orderOf x := he ▸ orderOf_map_dvd f x
  exact ⟨hp, _, orderOf_pow_orderOf_div (ht x).orderOf_pos.ne' hd⟩

private theorem finite_kernel_image (f : G →* G') (hf : Function.Surjective f) (ht : IsMulTorsion G)
    (p : ℕ) [Finite (powMonoidHom (α := G) p).ker] : Finite (powMonoidHom (α := G') p).ker := by
  classical
  by_contra hi
  have : Infinite (powMonoidHom (α := G') p).ker := ⟨hi⟩
  let n := Nat.card (powMonoidHom (α := G) p).ker
  let e := Infinite.natEmbedding (powMonoidHom (α := G') p).ker
  choose g hg using fun i : Fin (n + 1) => hf (e i).val
  let A := Subgroup.closure (Set.range g)
  have : Group.FG A := (Group.fg_iff_subgroup_fg _).mpr ((Subgroup.fg_iff _).mpr
    ⟨_, rfl, Set.finite_range _⟩)
  have : Finite A := CommGroup.finite_of_fg_isMulTorsion _ (ht.subgroup A)
  let q := f.comp A.subtype
  have hq : ∀ x : A, q x ^ p = 1 := by
    have hle : A ≤ (powMonoidHom (α := G') p).ker.comap f := by
      refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Subgroup.mem_comap, hg]
      exact (e i).2
    exact fun x => hle x.2
  have hsub : (powMonoidHom (α := A) p).range ≤ q.ker := by
    rintro _ ⟨a, rfl⟩
    rw [MonoidHom.mem_ker, powMonoidHom_apply, map_pow, hq]
  have hcard : Nat.card q.range ≤ Nat.card (powMonoidHom (α := A) p).ker := by
    have hd := Subgroup.index_dvd_of_le hsub
    rw [Subgroup.index_ker, Subgroup.index_range] at hd
    exact Nat.le_of_dvd Nat.card_pos hd
  have hupper : Nat.card (powMonoidHom (α := A) p).ker ≤ n := by
    let k : (powMonoidHom (α := A) p).ker → (powMonoidHom (α := G) p).ker :=
      fun a => ⟨a.val.val, congrArg Subtype.val (show a.val ^ p = 1 from a.2)⟩
    apply Nat.card_le_card_of_injective k
    intro a b he
    have he' := congrArg Subtype.val he
    exact Subtype.ext (Subtype.ext he')
  have hlower : Nat.card (Fin (n + 1)) ≤ Nat.card q.range := by
    have : Finite q.range := Finite.of_surjective q.rangeRestrict q.rangeRestrict_surjective
    let l : Fin (n + 1) → q.range := fun i =>
      ⟨(e i).val, ⟨⟨g i, Subgroup.subset_closure (Set.mem_range_self i)⟩, hg i⟩⟩
    apply Nat.card_le_card_of_injective l
    intro a b he
    have he' := congrArg Subtype.val he
    exact Fin.ext (e.injective (Subtype.ext he'))
  rw [Nat.card_fin] at hlower
  exact Nat.not_succ_le_self n (hlower.trans (hcard.trans hupper))

private theorem finite_prime_orders (hs : (primes G).Finite)
    (hf : ∀ p : ℕ, p.Prime → Finite (powMonoidHom (α := G) p).ker) :
    {x : G | (orderOf x).Prime}.Finite := by
  have hU : (⋃ p ∈ primes G, ((powMonoidHom (α := G) p).ker : Set G)).Finite :=
    hs.biUnion fun p hp => Set.finite_coe_iff.mp (hf _ hp.1)
  exact hU.subset fun x hx => Set.mem_biUnion ⟨hx, x, rfl⟩ (pow_orderOf_eq_one x)

private theorem min_of_finite_prime_orders (ht : IsMulTorsion G) (hs : (primes G).Finite)
    (hf : ∀ p : ℕ, p.Prime → Finite (powMonoidHom (α := G) p).ker) : HasMinCondition G := by
  classical
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨?_⟩
  rintro ⟨A, hA⟩
  have ha : StrictAnti A := strictAnti_nat_of_succ_lt hA
  let N := ⨅ i, A i
  let q := QuotientGroup.mk' N
  have hq := QuotientGroup.mk'_surjective N
  have ht' : IsMulTorsion (G ⧸ N) := IsMulTorsion.of_surjective hq ht
  have hfin := finite_prime_orders (hs.subset (primes_subset_of_surjective q hq ht))
    (fun p hp => by have := hf p hp; exact finite_kernel_image q hq ht p)
  have he : ∀ x : G ⧸ N, (orderOf x).Prime → ∃ i, x ∉ (A i).map q := by
    intro x hx
    obtain ⟨x, rfl⟩ := hq x
    by_contra! he
    have hxN : x ∈ N := by
      refine Subgroup.mem_iInf.mpr fun i => ?_
      obtain ⟨y, hy, heq⟩ := he i
      have hz : y⁻¹ * x ∈ N := QuotientGroup.eq.mp heq
      rw [← mul_inv_cancel_left y x]
      exact (A i).mul_mem hy ((iInf_le A i : N ≤ A i) hz)
    have hx1 : q x = 1 := (QuotientGroup.eq_one_iff _).mpr hxN
    exact hx.ne_one (orderOf_eq_one_iff.mpr hx1)
  choose! i hi using he
  obtain ⟨n, hn⟩ := (hfin.image i).bddAbove
  obtain ⟨x, hx, hx'⟩ := IsConcreteLE.exists_of_lt (ha (Nat.lt_succ_self n))
  have hxq : q x ≠ 1 := by
    intro he
    have hxn : x ∈ N := (QuotientGroup.eq_one_iff _).mp he
    exact hx' ((iInf_le A (n + 1) : N ≤ A (n + 1)) hxn)
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (mt orderOf_eq_one_iff.mp hxq)
  let y := q x ^ (orderOf (q x) / p)
  have hyp : (orderOf y).Prime := (orderOf_pow_orderOf_div (ht' (q x)).orderOf_pos.ne' hd).symm ▸ hp
  have hy : y ∈ (A n).map q := pow_mem (show q x ∈ (A n).map q from ⟨x, hx, rfl⟩) _
  exact hi y hyp (Subgroup.map_mono (ha.antitone (hn ⟨y, hyp, rfl⟩)) hy)

end

section

variable {G : Type*} [CommGroup G]

private theorem finite_of_min_prime (hmin : HasMinCondition G) {p : ℕ} (hp : p.Prime)
    (he : ∀ x : G, x ^ p = 1) : Finite G := by
  let hp' : Fact p.Prime := ⟨hp⟩
  let hm : Module (ZMod p) (Additive G) := AddCommGroup.zmodModule (n := p) (G := Additive G)
    (fun x => congrArg Additive.ofMul (he x.toMul))
  have hw : WellFoundedLT (Subgroup G) := hmin
  have : IsArtinian (ZMod p) (Additive G) := by
    change WellFoundedLT (Submodule (ZMod p) (Additive G))
    let e := (AddSubgroup.toZModSubmodule p (M := Additive G)).symm
    have h1 : WellFoundedLT (AddSubgroup (Additive G)) :=
      (Subgroup.toAddSubgroup (G := G)).symm.strictMono.wellFoundedLT
    exact e.strictMono.wellFoundedLT
  let b := Module.Free.chooseBasis (ZMod p) (Additive G)
  have hfin : (Set.range b).Finite :=
    IsArtinian.finite_of_linearIndependent
      ((linearIndepOn_range_iff b.injective id).mpr b.linearIndependent)
  have : Finite (Set.range b) := Set.finite_coe_iff.mpr hfin
  have : Finite (Module.Free.ChooseBasisIndex (ZMod p) (Additive G)) :=
    Finite.of_injective (Set.rangeFactorization b) (by
      intro i j h
      exact b.injective (congrArg Subtype.val h))
  have := Module.Finite.of_basis b
  have : Finite (Additive G) := Module.finite_of_finite (ZMod p)
  exact Finite.of_equiv (Additive G) Additive.toMul

private theorem finite_of_minimax_prime (hm : IsMinimax G) {p : ℕ} (hp : p.Prime)
    (he : ∀ x : G, x ^ p = 1) : Finite G := by
  rw [isMinimax_iff_reflTransGen] at hm
  have ht : Finite ↥(⊤ : Subgroup G) := by
    generalize (⊤ : Subgroup G) = V at hm ⊢
    induction hm with
    | refl => infer_instance
    | @tail U V _ hstep ih =>
      obtain ⟨hle, hn, hm⟩ := hstep
      have hq : ∀ x : V ⧸ U.subgroupOf V, x ^ p = 1 := by
        intro x
        obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective _ x
        rw [← map_pow, show v ^ p = 1 from Subtype.ext (he v), map_one]
      have ht : Finite (V ⧸ U.subgroupOf V) := by
        rcases hm with hmax | hmin
        · have : Group.FG (V ⧸ U.subgroupOf V) := Group.fg_def.mpr (hmax ⊤)
          exact CommGroup.finite_of_fg_isMulTorsion _ (fun v =>
            isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, hq v⟩)
        · exact finite_of_min_prime hmin hp hq
      have := Finite.of_equiv U (Subgroup.subgroupOfEquivOfLe hle).symm.toEquiv
      apply Nat.finite_of_card_ne_zero
      rw [← (U.subgroupOf V).card_mul_index]
      exact mul_ne_zero Nat.card_pos.ne' Subgroup.index_ne_zero_of_finite
  exact Finite.of_surjective (⊤ : Subgroup G).subtype (fun x => ⟨⟨x, trivial⟩, rfl⟩)

private theorem finite_kernel_minimax (hm : IsMinimax G) {n : ℕ} (hn : n ≠ 0) :
    Finite (powMonoidHom (α := G) n).ker := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n = 1
    · subst n
      have he : (powMonoidHom (α := G) 1).ker = ⊥ := by ext; simp
      rw [he]; infer_instance
    obtain ⟨p, hp, m, he⟩ := Nat.exists_prime_and_dvd h
    have hm' : m ≠ 0 := by rintro rfl; simp [he] at hn
    have hlt : m < n := he.symm ▸ lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm') hp.one_lt
    have hmp := ih m hlt hm'
    let N := (powMonoidHom (α := G) n).ker
    let f : N →* G := (powMonoidHom p).comp N.subtype
    have hk : Finite f.ker := finite_of_minimax_prime
      (isMinimax_subgroup _ (isMinimax_subgroup N hm)) hp fun k =>
        Subtype.ext (Subtype.ext (show f k.val = 1 from k.2))
    have hr : f.range ≤ (powMonoidHom (α := G) m).ker := by
      rintro _ ⟨x, rfl⟩
      change (x.val ^ p) ^ m = 1
      rw [← pow_mul, ← he]; exact x.2
    have := Finite.of_injective (Subgroup.inclusion hr) (Subgroup.inclusion_injective hr)
    exact Nat.finite_of_card_ne_zero (by rw [← Subgroup.card_ker_mul_card_range f]
                                         exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne')

end

/-! ## Affine actions with finite linear orbits -/

namespace AffineOrbit
open Subgroup
variable {H M : Type*} [Group H] [CommGroup M] (D : AffineOrbit H M)

/-- A finite set lies in a finite invariant subgroup whenever the action has finite
linear orbits on a torsion abelian group. -/
private theorem finite_hull (ho : ∀ v, (Set.range fun g => D.lin g v).Finite)
    (ht : IsMulTorsion M) {s : Set M} (hs : s.Finite) :
    ∃ A : Subgroup M, Finite A ∧ D.Stable A ∧ s ⊆ A := by
  let t := ⋃ v ∈ s, Set.range (fun g => D.lin g v)
  have htf : t.Finite := hs.biUnion (fun v _ => ho v)
  have hfg : Group.FG (Subgroup.closure t) := (Group.fg_iff_subgroup_fg _).mpr
    ((Subgroup.fg_iff _).mpr ⟨t, rfl, htf⟩)
  refine ⟨Subgroup.closure t, CommGroup.finite_of_fg_isMulTorsion _ (ht.subgroup _), ?_, ?_⟩
  · intro g v hv
    suffices h : (Subgroup.closure t).map (D.lin g) ≤ Subgroup.closure t from h ⟨v, hv, rfl⟩
    rw [MonoidHom.map_closure]
    apply Subgroup.closure_mono
    rintro _ ⟨x, hx, rfl⟩
    simp only [t, Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨y, hy, h, rfl⟩ := hx
    exact Set.mem_biUnion hy ⟨_, D.lin_mul g h y⟩
  · intro x hx
    exact Subgroup.subset_closure (Set.mem_biUnion hx ⟨1, D.lin_one x⟩)

private theorem finite_point_step_min (ho : ∀ v, (Set.range fun g => D.lin g v).Finite)
    (hm : IsMinimax H) {p : ℕ} (hp : p.Prime) (he : ∀ v : M, v ^ p = 1)
    (V : Subgroup H) (N : Subgroup V) [N.Normal] (hmin : HasMinCondition (V ⧸ N))
    (hn : ∀ x : V, x ∈ N → D.point x = 1) : (D.point '' (V : Set H)).Finite := by
  classical
  let q := QuotientGroup.mk' N
  let R := {A : Subgroup (V ⧸ N) | A.FiniteIndex}
  have hne : R.Nonempty := ⟨⊤, inferInstanceAs (⊤ : Subgroup (V ⧸ N)).FiniteIndex⟩
  let w : WellFounded ((· < ·) : Subgroup (V ⧸ N) → Subgroup (V ⧸ N) → Prop) := hmin
  let A := w.min R hne
  have ha : A.FiniteIndex := w.min_mem R hne
  have hsmall : ∀ B : Subgroup (V ⧸ N), B.FiniteIndex → A ≤ B := by
    intro B hb
    have hi : (A ⊓ B).FiniteIndex := inferInstance
    have heq : A ⊓ B = A := eq_of_le_of_not_lt inf_le_left (w.not_lt_min R hi)
    exact inf_eq_left.mp heq
  let P := A.comap q
  have hP : P.FiniteIndex := by
    rw [finiteIndex_iff, index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
    exact ha.index_ne_zero
  have hfix : ∀ x : V, x ∈ P → ∀ y : V, D.lin x (D.point y) = D.point y := by
    intro x hx y
    let act : MulAction V M := {
      smul := fun v m => D.lin v m
      one_smul := fun m => D.lin_one _
      mul_smul := fun v w m => D.lin_mul v w m }
    let B := MulAction.stabilizer V (D.point y)
    have hb : B.FiniteIndex := by
      rw [finiteIndex_iff, MulAction.index_stabilizer]
      have hfin : (MulAction.orbit V (D.point y)).Finite := by
        refine (ho (D.point y)).subset ?_
        rintro _ ⟨g, rfl⟩; exact ⟨g, rfl⟩
      exact (Set.ncard_pos hfin).mpr ⟨_, MulAction.mem_orbit_self _⟩ |>.ne'
    have hnB : N ≤ B := by
      intro n hn'
      have hy : (y⁻¹ * n * y : V) ∈ N := by
        simpa using (inferInstance : N.Normal).conj_mem n hn' y⁻¹
      have h1 := D.cocycle n y
      have h2 := D.cocycle y (y⁻¹ * n * y : V)
      rw [hn _ hn', one_mul] at h1
      rw [hn _ hy, map_one, mul_one, coe_mul, coe_mul, coe_inv, mul_assoc y.val⁻¹,
        mul_inv_cancel_left] at h2
      exact h1.symm.trans h2
    have hbi : (B.map q).FiniteIndex :=
      ⟨ne_zero_of_dvd_ne_zero hb.index_ne_zero (B.index_map_dvd (QuotientGroup.mk'_surjective _))⟩
    have hxB : x ∈ (B.map q).comap q := hsmall _ hbi hx
    rw [comap_map_eq, QuotientGroup.ker_mk', sup_of_le_left hnB] at hxB
    exact hxB
  let f : P →* M := MonoidHom.mk' (fun x : P => D.point x.val) fun x y => by
    change D.point (x.val.val * y.val.val) = _
    rw [D.cocycle, hfix x x.2 y]
  have hmP := isMinimax_subgroup P (isMinimax_subgroup V hm)
  have hfr : IsMinimax f.range :=
    isMinimax_of_surjective f.rangeRestrict f.rangeRestrict_surjective hmP
  have : Finite f.range := finite_of_minimax_prime hfr hp (fun x => Subtype.ext (he x))
  have ht : (⋃ c : V ⧸ P, (fun x => D.point c.out.val * D.lin c.out.val x) ''
      (f.range : Set M)).Finite := Set.finite_iUnion fun _ => (Set.toFinite _).image _
  refine ht.subset ?_
  rintro _ ⟨v, hv, rfl⟩
  let c : V ⧸ P := QuotientGroup.mk ⟨v, hv⟩
  have hv' : c.out⁻¹ * ⟨v, hv⟩ ∈ P := QuotientGroup.eq.mp (QuotientGroup.out_eq' c)
  refine Set.mem_iUnion.mpr ⟨c, D.point (c.out.val⁻¹ * v), ⟨⟨_, hv'⟩, rfl⟩, ?_⟩
  dsimp only
  rw [← D.cocycle, mul_inv_cancel_left]

private theorem finite_of_finite_orbits (ho : ∀ v, (Set.range fun g => D.lin g v).Finite)
    (hm : IsMinimax H) {p : ℕ} (hp : p.Prime) (he : ∀ v : M, v ^ p = 1) : Finite M := by
  have ht : IsMulTorsion M := fun v => isOfFinOrder_iff_pow_eq_one.mpr ⟨p, hp.pos, he v⟩
  have h := (isMinimax_iff_reflTransGen _).mp hm
  suffices (D.point '' ((⊤ : Subgroup H) : Set H)).Finite by
    rw [coe_top, Set.image_univ, D.surj.range_eq] at this
    exact Set.finite_univ_iff.mp this
  generalize (⊤ : Subgroup H) = V at h ⊢
  induction h with
  | refl => simp
  | @tail U V _ hs ih =>
    obtain ⟨hle, hn, hs⟩ := hs
    let N := U.subgroupOf V
    let q := QuotientGroup.mk' N
    rcases hs with hmax | hmin
    · obtain ⟨s, hs, hsf⟩ := (Subgroup.fg_iff _).mp (hmax ⊤)
      obtain ⟨t, ht'⟩ := (QuotientGroup.mk'_surjective N).hasRightInverse
      obtain ⟨L, hL, hl, hsub⟩ := D.finite_hull ho ht
        (ih.union (hsf.image (fun a => D.point (t a).val)))
      let B := (D.preimage L hl).subgroupOf V
      have hnB : N ≤ B := fun x hx => hsub (Or.inl ⟨x, hx, rfl⟩)
      have hq : B.map q = ⊤ := by
        rw [← hs, le_antisymm_iff]
        refine ⟨hs.symm ▸ le_top, (Subgroup.closure_le _).mpr ?_⟩
        intro a ha
        exact ⟨t a, hsub (Or.inr ⟨a, ha, rfl⟩), ht' a⟩
      have hb : B = ⊤ := by
        have hh := B.comap_map_eq q
        rw [hq, comap_top, QuotientGroup.ker_mk', sup_of_le_left hnB] at hh
        exact hh.symm
      refine (Set.toFinite (L : Set M)).subset ?_
      rintro _ ⟨v, hv, rfl⟩
      exact (show (⟨v, hv⟩ : V) ∈ B from hb ▸ mem_top _)
    · obtain ⟨L, hL, hl, hsub⟩ := D.finite_hull ho ht ih
      let E := D.quotient L hl
      have hE : ∀ v, (Set.range fun g => E.lin g v).Finite := by
        intro v
        obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective L v
        exact ((ho v).image (QuotientGroup.mk' L)).subset (by
          rintro _ ⟨g, rfl⟩; exact ⟨_, ⟨g, rfl⟩, rfl⟩)
      have hep : ∀ v : M ⧸ L, v ^ p = 1 := by
        intro v
        obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective L v
        rw [← map_pow, he, map_one]
      have hz : ∀ x : V, x ∈ N → E.point x = 1 := fun x hx =>
        (QuotientGroup.eq_one_iff _).mpr (hsub ⟨x, hx, rfl⟩)
      have hfi := E.finite_point_step_min hE hm hp hep V N hmin hz
      refine ((hfi.image Quotient.out).mul (Set.toFinite (L : Set M))).subset ?_
      rintro _ ⟨v, hv, rfl⟩
      let c := E.point v
      have hc : c.out⁻¹ * D.point v ∈ L := by
        have hi := QuotientGroup.eq.mp (QuotientGroup.out_eq' c)
        exact hi
      exact ⟨_, ⟨c, ⟨v, hv, rfl⟩, rfl⟩, _, hc, mul_inv_cancel_left _ _⟩

end AffineOrbit

/-! ## Specialisation of units and bounds on prime orders -/

section

open Polynomial PrimeSpectrum

section

variable {R S : Type*} [CommRing R] [CommRing S]

private theorem basic_open_in_range [IsDomain R] (f : R →+* S) (h : f.FinitePresentation)
    (hf : Function.Injective f) :
    ∃ r : R, r ≠ 0 ∧ ∀ P : PrimeSpectrum R, r ∉ P.asIdeal → P ∈ Set.range (comap f) := by
  obtain ⟨T, hT⟩ := exists_constructibleSetData_iff.mpr (isConstructible_range_comap h)
  have hz : (⟨⊥, inferInstance⟩ : PrimeSpectrum R) ∈ Set.range (comap f) := by
    rw [mem_range_comap_iff]
    change Ideal.comap f (Ideal.map f ⊥) = ⊥
    rw [Ideal.map_bot, ← RingHom.ker_eq_comap_bot, (RingHom.injective_iff_ker_eq_bot f).mp hf]
  rw [← hT, ConstructibleSetData.toSet] at hz
  simp only [Set.mem_iUnion] at hz
  obtain ⟨C, hc, hc₀, hc₁⟩ := hz
  have he : C.f ≠ 0 := fun h => hc₁ ((mem_zeroLocus _ _).mpr
    (Set.singleton_subset_iff.mpr h))
  refine ⟨C.f, he, fun P hp => ?_⟩
  rw [← hT, ConstructibleSetData.toSet]
  refine Set.mem_biUnion hc ⟨(mem_zeroLocus _ _).mpr ?_, ?_⟩
  · intro x hx
    have hx' : x = 0 := (mem_zeroLocus _ _).mp hc₀ hx
    exact hx' ▸ P.asIdeal.zero_mem
  · intro hx
    exact hp ((mem_zeroLocus _ _).mp hx (Set.mem_singleton _))

private theorem integral_unit_finite_order {F : Type*} [Field F] [Finite F] [Algebra F R]
    {x : R} (hx : IsUnit x) (hi : IsIntegral F x) : IsOfFinOrder x := by
  classical
  have := Algebra.finite_adjoin_simple_of_isIntegral hi
  have hf : Finite (Algebra.adjoin F ({x} : Set R)) := Module.finite_of_finite F
  let a : Algebra.adjoin F ({x} : Set R) := ⟨x, Algebra.subset_adjoin (Set.mem_singleton _)⟩
  obtain ⟨m, n, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => a ^ n)
  obtain ⟨i, j, hij, heq⟩ : ∃ i j : ℕ, i < j ∧ a ^ i = a ^ j := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨m, n, h, he⟩
    · exact ⟨n, m, h, he.symm⟩
  have hu : x ^ i = x ^ j := congrArg Subtype.val heq
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨j - i, by omega, (hx.pow i).mul_right_cancel ?_⟩
  rw [← pow_add, Nat.sub_add_cancel hij.le, one_mul, hu]

private theorem specialize {p : ℕ} (hp : p.Prime) [Algebra ℤ R] [Algebra.FiniteType ℤ R]
    (hpR : (p : R) = 0) {x : R} (hu : IsUnit x) (hx : ¬IsOfFinOrder x) (n : ℕ) :
    ∃ (q : ℕ) (P : Ideal R), q.Prime ∧ n < q ∧ P.IsPrime ∧ x ^ q - 1 ∈ P ∧ x - 1 ∉ P := by
  classical
  have : Nontrivial R := by
    by_contra! h
    exact hx (isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, Subsingleton.elim _ _⟩)
  let hp' : Fact p.Prime := ⟨hp⟩
  let hch : CharP R p := (CharP.charP_iff_prime_eq_zero hp).mpr hpR
  let : Algebra (ZMod p) R := (ZMod.castHom (dvd_refl p) R).toAlgebra
  have htr : Transcendental (ZMod p) x := fun ha => hx (integral_unit_finite_order hu ha.isIntegral)
  let f := (aeval (R := ZMod p) x).toRingHom
  have hft : f.FiniteType := by
    apply RingHom.FiniteType.of_comp_finiteType (f := algebraMap ℤ (ZMod p)[X])
    rw [show f.comp (algebraMap ℤ (ZMod p)[X]) = algebraMap ℤ R from Subsingleton.elim _ _]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  obtain ⟨r, hr, hspec⟩ := basic_open_in_range f (RingHom.FinitePresentation.of_finiteType.mp hft)
    (transcendental_iff_injective.mp htr)
  let F := AlgebraicClosure (ZMod p)
  have hfin : {a : F | aeval a r = 0}.Finite := by
    refine (r.aroots F).toFinset.finite_toSet.subset fun a ha => ?_
    exact Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hr, ha⟩)
  obtain ⟨b, hb⟩ := (hfin.image orderOf).bddAbove
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (n + p + b + 1)
  have hne : ¬ p ∣ q := by
    intro h
    have := ((Nat.dvd_prime hprime).mp h).resolve_left hp.ne_one
    omega
  have : NeZero (q : F) := ⟨mt (CharP.cast_eq_zero_iff F p q).mp hne⟩
  have : NeZero q := ⟨hprime.ne_zero⟩
  obtain ⟨a, ha⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot F q
  let ψ := (aeval (R := ZMod p) a).toRingHom
  let P : PrimeSpectrum (ZMod p)[X] := ⟨RingHom.ker ψ, RingHom.ker_isPrime ψ⟩
  have hn : r ∉ P.asIdeal := by
    intro he
    have hle : orderOf a ≤ b := hb ⟨a, he, rfl⟩
    rw [← ha.eq_orderOf] at hle
    omega
  obtain ⟨Q, hQ⟩ := hspec P hn
  have eq := congrArg PrimeSpectrum.asIdeal hQ
  change Ideal.comap f Q.asIdeal = RingHom.ker ψ at eq
  have hs : (X ^ q - 1 : (ZMod p)[X]) ∈ Ideal.comap f Q.asIdeal := by
    rw [eq, RingHom.mem_ker]
    simp [ψ, ha.pow_eq_one]
  have ht : (X - 1 : (ZMod p)[X]) ∉ Ideal.comap f Q.asIdeal := by
    rw [eq, RingHom.mem_ker]
    simpa [ψ, sub_eq_zero] using ha.ne_one hprime.one_lt
  exact ⟨q, Q.asIdeal, hprime, by omega, Q.isPrime, by simpa [f] using hs, by simpa [f] using ht⟩

private theorem specialize_integral {p : ℕ} (hp : p.Prime) [Algebra ℤ R] [Algebra.FiniteType ℤ R]
    [Algebra R S] [Algebra.IsIntegral R S] (I : Ideal S) (hpI : (p : S) ∈ I)
    (x : R) (hu : IsUnit x)
    (hx : ¬IsOfFinOrder (Ideal.Quotient.mk I (algebraMap R S x))) (n : ℕ) :
    ∃ (q : ℕ) (P : Ideal S), q.Prime ∧ n < q ∧ P.IsPrime ∧ I ≤ P ∧
      (algebraMap R S x) ^ q - 1 ∈ P ∧ algebraMap R S x - 1 ∉ P := by
  let J := I.under R
  let f := Ideal.Quotient.mk J
  have hpJ : (p : R ⧸ J) = 0 := by
    rw [← map_natCast f, Ideal.Quotient.eq_zero_iff_mem]
    change algebraMap R S (p : R) ∈ I
    rwa [map_natCast]
  have hx' : ¬IsOfFinOrder (f x) := by
    intro h
    obtain ⟨m, hm, he⟩ := h.exists_pow_eq_one
    apply hx
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, ?_⟩
    rw [← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem, ← map_pow, ← map_one (algebraMap R S), ← map_sub]
    change x ^ m - 1 ∈ J
    rw [← Ideal.Quotient.eq, map_pow, map_one]
    exact he
  have hxunit : IsUnit (f x) := by
    exact hu.map f
  obtain ⟨q, P, hq, hqn, hP, hpw, hne⟩ := specialize hp hpJ hxunit hx' n
  have hle : I.under R ≤ P.comap f := fun a ha => by
    rw [Ideal.mem_comap, show f a = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact P.zero_mem
  obtain ⟨Q, hi, hQ, he⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (P.comap f) I hle
  refine ⟨q, Q, hq, hqn, hQ, hi, ?_, ?_⟩
  · rw [← map_pow, ← map_one (algebraMap R S), ← map_sub]
    change x ^ q - 1 ∈ Q.under R
    rwa [he, Ideal.mem_comap, map_sub, map_pow, map_one]
  · rw [← map_one (algebraMap R S), ← map_sub]
    change x - 1 ∉ Q.under R
    rwa [he, Ideal.mem_comap, map_sub, map_one]

end

section

variable {H K R X : Type*} [Group H] [CommGroup K] [CommRing R] [AddCommGroup X]

private theorem finite_primes_minimax (hm : IsMinimax K) : (primes K).Finite := by
  let D : AffineOrbit K K := ⟨fun _ => MonoidHom.id K, id, Function.surjective_id, fun _ _ => rfl⟩
  exact D.finite_primes (MinUpToIndex.of_minimax inferInstance hm)

/-- No element of the specified group has prime order greater than `n` modulo `I`. -/
private def PrimeBound (f : K →* R) (n : ℕ) (I : Ideal R) : Prop :=
  ∀ k : K, ∀ q : ℕ, q.Prime → n < q → f k ^ q - 1 ∈ I → f k - 1 ∈ I

private theorem primeBound_of_minimax (hm : IsMinimax K) (f : K →* R) (I : Ideal R) :
    ∃ n : ℕ, PrimeBound f n I := by
  let φ := ((Ideal.Quotient.mk I).toMonoidHom.comp f).toHomUnits
  have hφ := isMinimax_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective hm
  obtain ⟨n, hn⟩ := (finite_primes_minimax hφ).bddAbove
  refine ⟨n, fun k q hq hlt he => ?_⟩
  by_contra hne
  have hpow : (φ.rangeRestrict k) ^ q = 1 := by
    apply Subtype.ext
    apply Units.ext
    change ((φ k ^ q : (R ⧸ I)ˣ) : R ⧸ I) = 1
    rw [Units.val_pow_eq_pow_val]
    change Ideal.Quotient.mk I (f k) ^ q = 1
    rw [← map_pow, ← sub_eq_zero, ← map_one (Ideal.Quotient.mk I), ← map_sub,
      Ideal.Quotient.eq_zero_iff_mem]
    exact he
  have hn1 : φ.rangeRestrict k ≠ 1 := by
    intro hj
    have hh := congrArg (fun a : φ.range => a.val.val) hj
    change Ideal.Quotient.mk I (f k) = 1 at hh
    apply hne
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hh, sub_self]
  have ho : orderOf (φ.rangeRestrict k) = q :=
    ((Nat.dvd_prime hq).mp (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
      (mt orderOf_eq_one_iff.mp hn1)
  exact hlt.not_ge (hn ⟨hq, _, ho⟩)

namespace SemiOrbit

variable (E : SemiOrbit H R X) (f : K →* R)

/-- Scalars of augmentation one avoiding all prime ideals of characteristic `p` where
the prime orders in the image of `f` are bounded by `n`. -/
private def tested (p n : ℕ) : Submonoid R where
  carrier := {r | E.aug r = 1 ∧ ∀ I : Ideal R, I.IsPrime → (p : R) ∈ I → PrimeBound f n I → r ∉ I}
  one_mem' := ⟨map_one _, fun I hi _ _ => (I.ne_top_iff_one.mp hi.ne_top)⟩
  mul_mem' := by
    rintro r s ⟨ha, hr⟩ ⟨hb, hs⟩
    refine ⟨by rw [map_mul, ha, hb, mul_one], fun I hi hp h hmul => ?_⟩
    exact (hi.mem_or_mem hmul).elim (hr I hi hp h) (hs I hi hp h)

private theorem tested_twist (hf : ∀ g k, ∃ l, E.twist g (f k) = f l)
    (p n : ℕ) (g : H) (r : R) (h : r ∈ E.tested f p n) : E.twist g r ∈ E.tested f p n := by
  obtain ⟨ha, hh⟩ := h
  refine ⟨(E.aug_twist _ _).trans ha, fun I hi hp hb =>
    hh (I.comap (E.twist g)) (Ideal.comap_isPrime _ _) ?_ ?_⟩
  · rwa [Ideal.mem_comap, map_natCast]
  · intro k q hq hlt hk
    obtain ⟨l, hl⟩ := hf g k
    rw [Ideal.mem_comap, map_sub, map_pow, map_one, hl] at hk
    rw [Ideal.mem_comap, map_sub, map_one, hl]
    exact hb l q hq hlt hk

private theorem tested_multiple (hm : MinUpToIndex H) (hk : IsMinimax K)
    (hf : ∀ g k, ∃ l, E.twist g (f k) = f l) (p : ℕ) :
    ∃ n : ℕ, ∀ r ∈ E.tested f p n, ∀ I : Ideal R, I.IsPrime →
      (p : R) ∈ I → E.annihilator ≤ I → r ∉ I := by
  let P (i : ℕ) := E.reaches (E.tested f p i) (E.tested_twist f hf p i)
  have hc (i : ℕ) : CommonMultiple (P i) := E.common _ _ (fun _ h => h.1)
  let F (i : ℕ) := (hc i).fractions
  obtain ⟨_, ⟨n, rfl⟩, hmin⟩ := hm (Set.range F) (Set.range_nonempty _)
  refine ⟨n, fun r hr I hi hp hle hri => ?_⟩
  obtain ⟨m, hbound⟩ := primeBound_of_minimax hk f I
  have hP : P (n + m) ≤ P n := by
    rintro g ⟨s, ⟨ha, hs⟩, hg⟩
    refine ⟨s, ⟨ha, fun J hj hJ hb => hs J hj hJ ?_⟩, hg⟩
    exact fun k q hq hlt => hb k q hq (by omega)
  have hindex := hmin _ ⟨n + m, rfl⟩ (CommonMultiple.fractions_mono _ _ hP)
  obtain ⟨g, hg⟩ := E.onto r hr.1
  obtain ⟨x, ⟨s, _, hx⟩, ⟨t, ⟨_, ht⟩, he⟩⟩ :=
    CommonMultiple.exists_right_multiple (hc (n + m)) (hc n) hP hindex (g := g) ⟨r, hr, hg⟩
  apply ht I hi hp (fun k q hq hlt => hbound k q hq (by omega))
  rw [E.act_mul, hx, E.semi, hg] at he
  have ha : t - E.twist g s * r ∈ E.annihilator := by
    change E.ρ (t - _) E.z = 0
    rw [map_sub, LinearMap.sub_apply, map_mul, mul_apply_eq_comp, he, sub_self]
  simpa only [sub_add_cancel] using I.add_mem (hle ha) (I.mul_mem_left (E.twist g s) hri)

private theorem exists_prime_bound (hm : MinUpToIndex H) (hk : IsMinimax K)
    (hf : ∀ g k, ∃ l, E.twist g (f k) = f l) (ha : ∀ k, E.aug (f k) = 1)
    {p : ℕ} (hp : p.Prime) :
    ∃ n : ℕ, ∀ I : Ideal R, I.IsPrime → (p : R) ∈ I → E.annihilator ≤ I → PrimeBound f n I := by
  obtain ⟨n, hn⟩ := E.tested_multiple f hm hk hf p
  refine ⟨n + p, fun I hi hpI hle k q hq hlt he => ?_⟩
  by_contra hne
  obtain ⟨a, b, hab⟩ := ((Nat.coprime_primes hq hp).mpr (by omega)).isCoprime
  let t := ∑ i ∈ Finset.range q, f k ^ i
  let r := (a : R) * t + (b : R) * p
  have hri : r ∈ I := by
    have ht : t * (f k - 1) ∈ I := (geom_sum_mul (f k) q).symm ▸ he
    exact I.add_mem (I.mul_mem_left _ ((hi.mem_or_mem ht).resolve_right hne))
      (I.mul_mem_left _ hpI)
  have har : E.aug r = 1 := by simpa [r, t, map_sum, ha] using hab
  have hr : r ∈ E.tested f p n := by
    refine ⟨har, fun J hj hpJ hbound hrJ => ?_⟩
    have htt : r * (f k - 1) = a * (f k ^ q - 1) + b * p * (f k - 1) := by
      dsimp only [r, t]
      rw [add_mul, mul_assoc, geom_sum_mul]
    have hmem : (a : R) * (f k ^ q - 1) ∈ J := by
      have h1 := J.mul_mem_right (f k - 1) hrJ
      rw [htt] at h1
      simpa using J.sub_mem h1 (J.mul_mem_right (f k - 1) (J.mul_mem_left (b : R) hpJ))
    have hcast : (a : R) * q + b * p = 1 := by
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using
        congrArg (fun z : ℤ => (z : R)) hab
    have han : (a : R) ∉ J := by
      intro h
      apply J.ne_top_iff_one.mp hj.ne_top
      rw [← hcast]
      exact J.add_mem (J.mul_mem_right (q : R) h) (J.mul_mem_left _ hpJ)
    have hkJ := hbound k q hq (by omega) ((hj.mem_or_mem hmem).resolve_left han)
    have heq : Ideal.Quotient.mk J (f k) = 1 := by
      rw [← sub_eq_zero, ← map_one (Ideal.Quotient.mk J), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hkJ
    have hr1 : Ideal.Quotient.mk J r = 1 := by
      simpa [r, t, map_sum, heq] using congrArg (Ideal.Quotient.mk J) hcast
    exact one_ne_zero (hr1.symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hrJ))
  exact hn _ hr I hi hpI hle hri

private theorem torsion_mod_prime (hm : MinUpToIndex H) (hk : IsMinimax K)
    (hf : ∀ g k, ∃ l, E.twist g (f k) = f l) (ha : ∀ k, E.aug (f k) = 1)
    {p : ℕ} (hp : p.Prime) (I : Ideal R) (hpI : (p : R) ∈ I) (hi : E.annihilator ≤ I)
    [Algebra ℤ R] (hgen : ∀ r : R, ∀ A : Subalgebra ℤ R,
      (∀ k, IsIntegral A (f k)) → IsIntegral A r) (k : K) :
    IsOfFinOrder (Ideal.Quotient.mk I (f k)) := by
  by_contra h
  obtain ⟨n, hn⟩ := E.exists_prime_bound f hm hk hf ha hp
  obtain ⟨S, hs, hS⟩ := powers_in_fg hk
  let T := insert k S
  let A := Algebra.adjoin ℤ (f '' T ∪ (fun x => f x⁻¹) '' T)
  have ht : T.Finite := hs.insert _
  have : Algebra.FiniteType ℤ A :=
    Algebra.FiniteType.adjoin_of_finite ((ht.image f).union (ht.image _))
  have hmem : ∀ x ∈ Subgroup.closure T, f x ∈ A ∧ f x⁻¹ ∈ A := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem x hx => exact ⟨Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩),
        Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)⟩
    | one => simp
    | mul x y _ _ hx hy =>
      rw [mul_inv_rev, map_mul, map_mul]
      exact ⟨A.mul_mem hx.1 hy.1, A.mul_mem hy.2 hx.2⟩
    | inv x _ hx => rw [inv_inv]; exact hx.symm
  have hint : Algebra.IsIntegral A R := by
    refine ⟨fun r => hgen r A (fun x => ?_)⟩
    obtain ⟨m, hm', hx⟩ := hS x
    refine IsIntegral.of_pow (Nat.pos_of_ne_zero hm') ?_
    rw [← map_pow]
    exact isIntegral_algebraMap (R := A)
      (x := ⟨_, (hmem _ (Subgroup.closure_mono (Set.subset_insert _ _) hx)).1⟩)
  obtain ⟨h1, h2⟩ := hmem k (Subgroup.subset_closure (Set.mem_insert _ _))
  let a : A := ⟨f k, h1⟩
  have hu : IsUnit a := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨f k⁻¹, h2⟩, Subtype.ext ?_⟩
    change f k * f k⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  obtain ⟨q, P, hq, hqn, hP, hIP, hpow, hne⟩ := specialize_integral hp I hpI a hu h n
  exact hne (hn P hP (hIP hpI) (hi.trans hIP) k q hq hqn hpow)

private theorem torsion_scalar (hm : MinUpToIndex H) (hk : IsMinimax K)
    (hf : ∀ g k, ∃ l, E.twist g (f k) = f l) (ha : ∀ k, E.aug (f k) = 1)
    {p : ℕ} (hp : p.Prime) (hker : E.annihilator ≤ RingHom.ker E.aug)
    (hkill : ∀ x, E.aug x = 0 → (p : R) * x ∈ E.annihilator)
    [Algebra ℤ R] (hgen : ∀ r : R, ∀ A : Subalgebra ℤ R,
      (∀ k, IsIntegral A (f k)) → IsIntegral A r) (k : K) :
    IsOfFinOrder (Ideal.Quotient.mk E.annihilator (f k)) := by
  let I := E.annihilator ⊔ Ideal.span {(p : R)}
  have hpI : (p : R) ∈ I := (show Ideal.span {(p : R)} ≤ I from le_sup_right)
    (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨m, hm', he⟩ :=
    (E.torsion_mod_prime f hm hk hf ha hp I hpI le_sup_left hgen k).exists_pow_eq_one
  rw [← map_pow, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at he
  obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp he
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hy
  have he' := congrArg E.aug hxy
  have hx' : E.aug x = 0 := hker hx
  rw [map_add, hx', map_mul, map_natCast, map_sub, map_pow, ha, one_pow, map_one,
    sub_self, zero_add] at he'
  have hr : E.aug r = 0 := (mul_eq_zero.mp he').resolve_left (by exact_mod_cast hp.ne_zero)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm', ?_⟩
  rw [← map_pow, ← map_one (Ideal.Quotient.mk E.annihilator), Ideal.Quotient.eq, ← hxy]
  exact E.annihilator.add_mem hx (hkill _ hr)

end SemiOrbit
end

end

/-! ## Roots of unity in the scalar quotient -/

section
variable {B : Type*} [CommRing B]

/-- The roots of unity in a commutative ring with augmentation one. -/
private def augRoots (a : B →+* ℤ) (q : ℕ) : Subgroup Bˣ where
  carrier := {x | a x = 1 ∧ (x : B) ^ q = 1}
  one_mem' := by simp
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨by rw [Units.val_mul, map_mul, hx, hy, one_mul],
      by rw [Units.val_mul, mul_pow, hx', hy', one_mul]⟩
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    constructor
    · have h := congrArg a x.val_inv
      rwa [map_mul, hx, one_mul, map_one] at h
    · have h := congrArg (fun b => b ^ q) x.val_inv
      rwa [mul_pow, hx', one_mul, one_pow] at h

/-- An element `x` with `a x = 1` and `x ^ q = 1`, as a member of `augRoots a q`. -/
private def augRoot {a : B →+* ℤ} {q : ℕ} (hq : 0 < q) (x : B) (hx : a x = 1) (hp : x ^ q = 1) :
    augRoots a q :=
  ⟨⟨x, x ^ (q - 1), by rw [← pow_succ', Nat.sub_add_cancel hq, hp],
      by rw [← pow_succ, Nat.sub_add_cancel hq, hp]⟩, hx, hp⟩

private theorem augRoot_ext {a : B →+* ℤ} {q : ℕ} {x y : augRoots a q}
    (h : x.val.val = y.val.val) : x = y := Subtype.ext (Units.ext h)

end

/-- A quotient ring encoding equality of scalar multiples of a given vector. -/
private structure ScalarOrbit (H R X B : Type*) [Group H] [CommRing R] [AddCommGroup X] [CommRing B]
    extends SemiOrbit H R X where
  π : R →+* B
  ontoπ : Function.Surjective π
  eqπ : ∀ r s, π r = π s ↔ ρ r z = ρ s z
  a : B →+* ℤ
  augπ : ∀ r, a (π r) = aug r

namespace ScalarOrbit

variable {H R X B : Type*} [Group H] [CommRing R] [AddCommGroup X] [CommRing B]
    (E : ScalarOrbit H R X B)

/-- The `H`-orbit element indexed by `g` is the scalar multiple indexed by `r`. -/
private def Hit (g : H) (r : R) : Prop := E.act g E.z = E.ρ r E.z

variable {E} {g h : H} {r s : R}

private theorem Hit.unique (hr : E.Hit g r) (hs : E.Hit g s) : E.π r = E.π s :=
  (E.eqπ r s).mpr (hr.symm.trans hs)

private theorem Hit.mul (hr : E.Hit g r) (hs : E.Hit h s) : E.Hit (g * h) (r * E.twist g s) := by
  unfold Hit at *
  rw [E.act_mul, hs, E.semi, hr, mul_comm r, map_mul, mul_apply_eq_comp]

private theorem Hit.congr (hr : E.Hit g r) (t u : R) :
    E.π r * E.π (E.twist g t) = E.π r * E.π (E.twist g u) ↔ E.π t = E.π u := by
  have hinj : Function.Injective (E.act g) := by
    intro a b h
    simpa only [← E.act_mul, inv_mul_cancel, E.act_one] using congrArg (E.act g⁻¹) h
  unfold Hit at hr
  rw [← map_mul, ← map_mul, E.eqπ, mul_comm r, mul_comm r, map_mul, map_mul,
    mul_apply_eq_comp, mul_apply_eq_comp, ← hr, ← E.semi, ← E.semi, hinj.eq_iff, E.eqπ]

private theorem Hit.twist_eq (hr : E.Hit g r) (hu : IsUnit (E.π r)) (t u : R) :
    E.π (E.twist g t) = E.π (E.twist g u) ↔ E.π t = E.π u := by
  rw [← hr.congr t u]
  exact ⟨congrArg (E.π r * ·), hu.mul_left_cancel⟩

private theorem Hit.twist_pow (hr : E.Hit g r) (hu : IsUnit (E.π r)) (t : R) (q : ℕ) :
    E.π (E.twist g t) ^ q = 1 ↔ E.π t ^ q = 1 := by
  simpa only [map_pow, map_one] using hr.twist_eq hu (t ^ q) 1

private theorem Hit.inv (hr : E.Hit g r) {q : ℕ} (hq : 0 < q) (ha : E.aug r = 1)
    (hp : E.π r ^ q = 1) : ∃ t, E.Hit g⁻¹ t ∧ E.aug t = 1 ∧ E.π t ^ q = 1 := by
  let s := r ^ (q - 1)
  have hs : E.π (s * r) = E.π 1 := by
    rw [show s * r = r ^ q by rw [← pow_succ, Nat.sub_add_cancel hq], map_pow, hp, map_one]
  have hz : E.ρ s (E.act g E.z) = E.z := by
    unfold Hit at hr
    rw [hr, ← mul_apply_eq_comp, ← map_mul, (E.eqπ _ _).mp hs, map_one]; rfl
  let t := E.twist g⁻¹ s
  have ht : E.Hit g⁻¹ t := by
    have h := congrArg (E.act g⁻¹) hz
    rw [E.semi, ← E.act_mul, inv_mul_cancel, E.act_one] at h
    exact h.symm
  have he := (hr.mul ht).unique (s := 1)
    (by unfold Hit; rw [mul_inv_cancel, E.act_one, map_one]; rfl)
  rw [map_mul, map_one] at he
  have hu : IsUnit (E.π r) := isUnit_iff_exists_inv.mpr ⟨_, he⟩
  refine ⟨t, ht, by simp [t, s, E.aug_twist, ha], (hr.twist_pow hu t q).mp ?_⟩
  simpa only [mul_pow, hp, one_mul, one_pow] using congrArg (fun x => x ^ q) he

variable (E)

/-- The subgroup taking `z` to the `q`-th roots of augmentation one times `z`. -/
private def rootGroup (q : ℕ) (hq : 0 < q) : Subgroup H where
  carrier := {g | ∃ r, E.Hit g r ∧ E.aug r = 1 ∧ E.π r ^ q = 1}
  one_mem' := ⟨1, by unfold Hit; rw [E.act_one, map_one]; rfl, map_one _, by simp⟩
  mul_mem' := by
    rintro g h ⟨r, hr, ha, hp⟩ ⟨s, hs, ha', hp'⟩
    have hu : IsUnit (E.π r) := ⟨(augRoot hq _ ((E.augπ _).trans ha) hp).val, rfl⟩
    exact ⟨_, hr.mul hs, by rw [map_mul, E.aug_twist, ha, ha', one_mul],
      by rw [map_mul, mul_pow, hp, one_mul, hr.twist_pow hu, hp']⟩
  inv_mem' := by rintro g ⟨r, hr, ha, hp⟩; exact hr.inv hq ha hp

private theorem finite_roots (hm : IsMinimax H) {q : ℕ} (hq : q.Prime)
    (horb : ∀ r, (Set.range fun g : E.rootGroup q hq.pos => E.π (E.twist g r)).Finite) :
    Finite (augRoots E.a q) := by
  classical
  let P := E.rootGroup q hq.pos
  let T := augRoots E.a q
  choose r hr ha hp using fun g : P => (show ∃ r, E.Hit g r ∧ E.aug r = 1 ∧ E.π r ^ q = 1 from g.2)
  choose s hs using fun t : T => E.ontoπ t.val.val
  have hu (g : P) : IsUnit (E.π (r g)) :=
    ⟨(augRoot hq.pos _ ((E.augπ _).trans (ha g)) (hp g)).val, rfl⟩
  let d : P → T := fun g => augRoot hq.pos (E.π (r g)) ((E.augπ _).trans (ha g)) (hp g)
  let L : P → T → T := fun g t => augRoot hq.pos (E.π (E.twist g (s t)))
    (by rw [E.augπ, E.aug_twist, ← E.augπ, hs]; exact t.2.1)
    (by rw [(hr g).twist_pow (hu g), hs]; exact t.2.2)
  have hmul (g : P) (u v : T) : L g (u * v) = L g u * L g v := by
    apply augRoot_ext
    change E.π (E.twist g (s (u * v))) = E.π (E.twist g (s u)) * E.π (E.twist g (s v))
    rw [← map_mul, ← map_mul, (hr g).twist_eq (hu g), map_mul, hs, hs, hs]
    rfl
  let lin (g : P) := MonoidHom.mk' (L g) (hmul g)
  have hd : Function.Surjective d := by
    intro t
    have haug : E.aug (s t) = 1 := by rw [← E.augπ, hs]; exact t.2.1
    obtain ⟨g, hg⟩ := E.onto _ haug
    have hg' : g ∈ P := ⟨s t, hg, haug, by rw [hs]; exact t.2.2⟩
    apply Exists.intro (⟨g, hg'⟩ : P)
    apply augRoot_ext
    exact ((hr ⟨g, hg'⟩).unique (s := s t) hg).trans (hs t)
  have hc (g h : P) : d (g * h) = d g * lin g (d h) := by
    apply augRoot_ext
    have h1 := (hr (g * h)).unique ((hr g).mul (hr h))
    change E.π (r (g * h)) = E.π (r g) * E.π (E.twist g (s (d h)))
    rw [h1, map_mul]
    exact congrArg (E.π (r g) * ·) (((hr g).twist_eq (hu g) _ _).mpr (hs (d h)).symm)
  let D : AffineOrbit P T := ⟨lin, d, hd, hc⟩
  refine D.finite_of_finite_orbits ?_ (isMinimax_subgroup _ hm) hq (fun x => ?_)
  · intro t
    let φ : T → B := fun u => u.val.val
    apply Set.Finite.of_finite_image (f := φ) _ (fun _ _ _ _ h => augRoot_ext h)
    refine (horb (s t)).subset ?_
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, rfl⟩
  · apply augRoot_ext
    change ((x.val ^ q : Bˣ) : B) = 1
    rw [Units.val_pow_eq_pow_val]
    exact x.2.2

private theorem mul_pow_congr {e x y : B} (h : e * x = e * y) (n : ℕ) : e * x ^ n = e * y ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ← mul_assoc, ih, mul_right_comm, h, mul_right_comm, mul_assoc]

private theorem Hit.project {g : H} {r : R} (hr : E.Hit g r) (he : E.π r * E.π r = E.π r)
    {q : ℕ} (hq : q.Prime) [Finite (augRoots E.a q)] (x : B) (ha : E.a x = 1)
    (hx : x ^ q = 1) : (1 - E.π r) * x = 1 - E.π r := by
  classical
  let T := augRoots E.a q
  choose s hs using fun t : T => E.ontoπ t.val.val
  let e := E.π r
  let w (t : T) := E.π (E.twist g (s t))
  let y (t : T) := 1 - e + e * w t
  have hleft (t : T) : e * y t = e * w t := by
    dsimp only [y, e]
    rw [mul_add, mul_sub, mul_one, he, sub_self, zero_add, ← mul_assoc, he]
  have hright (t : T) : (1 - e) * y t = 1 - e := by
    rw [sub_mul, one_mul, hleft]
    exact add_sub_cancel_right _ _
  have hy (t : T) : E.a (y t) = 1 := by
    have hw : E.a (w t) = 1 := by
      dsimp only [w]
      rw [E.augπ, E.aug_twist, ← E.augπ, hs]; exact t.2.1
    dsimp only [y]
    rw [map_add, map_sub, map_one, map_mul, hw, mul_one, sub_add_cancel]
  have hpow (t : T) : y t ^ q = 1 := by
    have h1 : e * w t ^ q = e := by
      have hh := (hr.congr (s t ^ q) 1).mpr (by rw [map_pow, hs, map_one]; exact t.2.2)
      rw [map_pow, map_pow, map_one, map_one, mul_one] at hh
      exact hh
    have h2 := mul_pow_congr (hleft t) q
    rw [h1] at h2
    have h3 := mul_pow_congr (show (1 - e) * y t = (1 - e) * 1 by rw [hright, mul_one]) q
    rw [one_pow, mul_one] at h3
    calc y t ^ q = e * y t ^ q + (1 - e) * y t ^ q := by ring
      _ = 1 := by rw [h2, h3]; ring
  let F (t : T) : T := augRoot hq.pos (y t) (hy t) (hpow t)
  have hinj : Function.Injective F := by
    intro u v huv
    have heq : y u = y v := congrArg (fun t : T => t.val.val) huv
    have he' := congrArg (e * ·) heq
    rw [hleft, hleft] at he'
    have h := (hr.congr (s u) (s v)).mp he'
    rw [hs, hs] at h
    exact augRoot_ext h
  obtain ⟨t, ht⟩ := (Finite.surjective_of_injective hinj) (augRoot hq.pos x ha hx)
  have h : y t = x := congrArg (fun t : T => t.val.val) ht
  rw [← h]; exact hright _

private theorem no_other_roots {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p)
    [Finite (augRoots E.a q)] (hkill : ∀ x, E.a x = 0 → (p : B) * x = 0)
    {x : B} (ha : E.a x = 1) (hx : x ^ q = 1) : x = 1 := by
  classical
  obtain ⟨a, b, hab⟩ := ((Nat.coprime_primes hq hp).mpr hne).isCoprime
  let t := ∑ i ∈ Finset.range q, x ^ i
  let e := (a : B) * t + (b : B) * p
  have hae : E.a e = 1 := by simpa [e, t, map_sum, ha] using hab
  have hcast : (a : B) * q + b * p = 1 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using
      congrArg (fun z : ℤ => (z : B)) hab
  have hk : e * x = e := by
    have hz := hkill (x - 1) (by rw [map_sub, ha, map_one, sub_self])
    rw [← sub_eq_zero, ← mul_sub_one]
    dsimp only [e, t]
    rw [add_mul, mul_assoc, geom_sum_mul, hx, sub_self, mul_zero, mul_assoc, hz,
      mul_zero, add_zero]
  have he : e * e = e := by
    have htp : e * t = e * q := by
      have hpp (i : ℕ) : e * x ^ i = e := by
        simpa using mul_pow_congr (show e * x = e * 1 from hk.trans (mul_one _).symm) i
      dsimp only [t]
      rw [Finset.mul_sum]
      simp only [hpp, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm e (q : B)]
    calc e * e = e * (a * t + b * p) := rfl
      _ = a * (e * t) + b * p * e := by ring
      _ = (a * q + b * p) * e := by rw [htp]; ring
      _ = e := by rw [hcast, one_mul]
  obtain ⟨r, hr⟩ := E.ontoπ e
  obtain ⟨g, hg⟩ := E.onto r (by rw [← E.augπ, hr, hae])
  have hproj := Hit.project E (g := g) (r := r) hg (by rw [hr, he]) hq x ha hx
  rw [hr, sub_mul, one_mul, hk] at hproj
  exact sub_left_inj.mp hproj

end ScalarOrbit

/-! ## Nilpotence in the augmentation ideal -/

section

variable {B : Type*} [CommRing B] (a : B →+* ℤ) {p : ℕ}

private theorem frobenius_augmented (hp : p.Prime) (hkill : ∀ x, a x = 0 → (p : B) * x = 0)
    {x : B} (ha : a x = 1) (m : ℕ) : (x - 1) ^ p ^ m = x ^ p ^ m - 1 := by
  let I := Ideal.span {(p : B)}
  let π := Ideal.Quotient.mk I
  have hπ : π p = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  have hchar : (p : B ⧸ I) = 0 := (map_natCast π p).symm.trans hπ
  have hpi : π ((x - 1) ^ p ^ m) = π (x ^ p ^ m - 1) := by
    rcases subsingleton_or_nontrivial (B ⧸ I) with h | h
    · exact Subsingleton.elim _ _
    have : CharP (B ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp).mpr hchar
    have : Fact p.Prime := ⟨hp⟩
    rw [map_pow, map_sub, map_sub, map_pow, map_one, sub_pow_char_pow, one_pow]
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hpi)
  have h := congrArg a hz
  rw [map_sub, map_pow, map_sub, ha, map_one, sub_self, zero_pow (pow_ne_zero _ hp.ne_zero),
    map_sub, map_pow, ha, one_pow, map_one, sub_self, sub_zero, map_mul, map_natCast] at h
  have haz : a z = 0 := (mul_eq_zero.mp h.symm).resolve_left (by exact_mod_cast hp.ne_zero)
  exact sub_eq_zero.mp (hz.trans (hkill _ haz))

private theorem nil_bound (hp : p.Prime) (hkill : ∀ x, a x = 0 → (p : B) * x = 0)
    [Finite (augRoots a p)] {x : B} (ha : a x = 0) (h : IsNilpotent x) :
    x ^ (2 * Nat.card (augRoots a p) + 2) = 0 := by
  classical
  let N := Nat.card (augRoots a p)
  have hx : ∃ n : ℕ, x ^ n = 0 := h
  let n := Nat.find hx
  have hn : x ^ n = 0 := Nat.find_spec hx
  by_cases hle : n ≤ 2 * N + 2
  · exact pow_eq_zero_of_le hle hn
  let i (k : Fin (N + 1)) := n - (k.val + 1)
  have hpos (k) : 0 < i k := by dsimp [i]; omega
  have helt (k) : i k < n := by dsimp [i]; omega
  have hnil (k) : (x ^ i k) ^ p = 0 := by
    rw [← pow_mul]
    refine pow_eq_zero_of_le (le_trans ?_ (Nat.mul_le_mul_left _ hp.two_le)) hn
    dsimp [i]; omega
  have haug (k) : a (x ^ i k + 1) = 1 := by
    rw [map_add, map_pow, ha, zero_pow (hpos k).ne', zero_add, map_one]
  have hpw (k) : (x ^ i k + 1) ^ p = 1 := by
    have he := frobenius_augmented a hp hkill (haug k) 1
    rw [pow_one, add_sub_cancel_right, hnil] at he
    exact sub_eq_zero.mp he.symm
  let f (k : Fin (N + 1)) := augRoot hp.pos _ (haug k) (hpw k)
  have hinj : Function.Injective f := by
    intro k l he
    have e : x ^ i k + 1 = x ^ i l + 1 := congrArg (fun t : augRoots a p => t.val.val) he
    have e' := add_right_cancel e
    have aux : ∀ u v : ℕ, u < v → v < n → x ^ u ≠ x ^ v := by
      intro u v huv hv heq
      have hu := (h.pow_of_pos (Nat.sub_ne_zero_of_lt huv)).isUnit_one_sub
      have hz : x ^ u * (1 - x ^ (v - u)) = 0 := by
        rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le huv.le, heq, sub_self]
      exact Nat.find_min hx (huv.trans hv) (hu.mul_right_cancel (hz.trans (zero_mul _).symm))
    have hie : i k = i l := le_antisymm (le_of_not_gt fun h' => aux _ _ h' (helt _) e'.symm)
      (le_of_not_gt fun h' => aux _ _ h' (helt _) e')
    apply Fin.ext
    dsimp [i] at hie
    omega
  have hcard := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_fin] at hcard
  exact (Nat.not_succ_le_self N hcard).elim

end

namespace ScalarOrbit

variable {H K R X B : Type*} [Group H] [CommGroup K] [CommRing R] [AddCommGroup X] [CommRing B]
    (E : ScalarOrbit H R X B)

private theorem power_order {p : ℕ} (hp : p.Prime)
    (hfin : ∀ q : ℕ, q.Prime → Finite (augRoots E.a q))
    (hkill : ∀ x, E.a x = 0 → (p : B) * x = 0) {x : B} (ha : E.a x = 1)
    (ht : IsOfFinOrder x) : IsNilpotent (x - 1) := by
  have he : orderOf x = p ^ (orderOf x).primeFactorsList.length := by
    refine Nat.eq_prime_pow_of_unique_prime_dvd ht.orderOf_pos.ne' ?_
    intro q hq hd
    by_contra hne
    have := hfin q hq
    have ho := orderOf_pow_orderOf_div ht.orderOf_pos.ne' hd
    have heq : (x ^ (orderOf x / q)) ^ q = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ho)
    have h1 := E.no_other_roots hp hq hne hkill (by rw [map_pow, ha, one_pow]) heq
    rw [h1, orderOf_one] at ho
    exact hq.ne_one ho.symm
  refine ⟨p ^ (orderOf x).primeFactorsList.length, ?_⟩
  rw [frobenius_augmented E.a hp hkill ha, ← he, pow_orderOf_eq_one, sub_self]

private theorem finite_images (f : K →* R) (hk : IsMinimax K) {n : ℕ} (hn : n ≠ 0) :
    {x : B | (∃ k, E.π (f k) = x) ∧ x ^ n = 1}.Finite := by
  let φ := (E.π.toMonoidHom.comp f).toHomUnits
  have hm := isMinimax_of_surjective φ.rangeRestrict φ.rangeRestrict_surjective hk
  have hf := finite_kernel_minimax hm hn
  let g := fun x : (powMonoidHom (α := φ.range) n).ker => x.val.val.val
  refine (Set.finite_range g).subset ?_
  rintro _ ⟨⟨k, rfl⟩, he⟩
  have hmem : φ.rangeRestrict k ∈ (powMonoidHom (α := φ.range) n).ker := by
    rw [MonoidHom.mem_ker, powMonoidHom_apply]
    apply Subtype.ext
    apply Units.ext
    change ((φ k ^ n : Bˣ) : B) = 1
    rw [Units.val_pow_eq_pow_val]; exact he
  exact ⟨⟨_, hmem⟩, rfl⟩

private theorem finite_twist_of (f : K →* R) (hk : IsMinimax K)
    (hf : ∀ g k, ∃ l, E.twist g (f k) = f l) (ht : ∀ k, IsOfFinOrder (E.π (f k)))
    {q : ℕ} (hq : q.Prime) (k : K) :
    (Set.range fun g : E.rootGroup q hq.pos => E.π (E.twist g (f k))).Finite := by
  obtain ⟨n, hn, he⟩ := (ht k).exists_pow_eq_one
  refine (E.finite_images f hk hn.ne').subset ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨r, hr, ha, hp⟩ := g.2
  obtain ⟨l, hl⟩ := hf g k
  have hu : IsUnit (E.π r) := ⟨(augRoot hq.pos _ ((E.augπ _).trans ha) hp).val, rfl⟩
  exact ⟨⟨l, congrArg E.π hl.symm⟩, (hr.twist_pow hu _ n).mpr he⟩

private theorem nilpotent_span (f : K →* R) (hk : IsMinimax K) (ha : ∀ k, E.aug (f k) = 1)
    {p : ℕ} (hp : p.Prime) (hkill : ∀ x, E.a x = 0 → (p : B) * x = 0)
    (ht : ∀ k, IsOfFinOrder (E.π (f k))) (hfin : ∀ q : ℕ, q.Prime → Finite (augRoots E.a q)) :
    ∃ n : ℕ, Ideal.span (Set.range (fun k => f k - 1)) ^ n ≤ RingHom.ker E.π := by
  classical
  have hx (k) : E.a (E.π (f k)) = 1 := (E.augπ _).trans (ha k)
  have hy (k) := E.power_order hp hfin hkill (hx k) (ht k)
  have := hfin p hp
  let n := 2 * Nat.card (augRoots E.a p) + 2
  have hpow (k : K) : E.π (f k) ^ p ^ n = 1 := by
    have hz := nil_bound E.a hp hkill (show E.a (E.π (f k) - 1) = 0 by
      rw [map_sub, hx, map_one, sub_self]) (hy k)
    rw [← sub_eq_zero, ← frobenius_augmented E.a hp hkill (hx k)]
    exact pow_eq_zero_of_le (Nat.lt_pow_self hp.one_lt).le hz
  let s := E.π '' Set.range (fun k => f k - 1)
  have hs : s.Finite := by
    refine ((E.finite_images f hk (pow_ne_zero n hp.ne_zero)).image (fun x => x - 1)).subset ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨k, rfl⟩, hpow k⟩, (map_sub E.π _ _ |>.trans (by rw [map_one])).symm⟩
  have hle : Ideal.span s ≤ (⊥ : Ideal B).radical := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, map_sub, map_one]
    exact hy k
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle (Submodule.fg_span hs)
  refine ⟨m, (Ideal.map_eq_bot_iff_le_ker E.π).mp ?_⟩
  rw [Ideal.map_pow, Ideal.map_span]
  exact le_bot_iff.mp hm

private theorem nilpotent_group_ring {Y : Type*} [AddCommGroup Y]
    (F : SemiOrbit H (MonoidAlgebra ℤ K) Y) (hsol : Group.IsSolvable H) (hm : IsMinimax H)
    (hk : IsMinimax K) (ha : ∀ k, F.aug (MonoidAlgebra.of ℤ K k) = 1)
    (hf : ∀ g k, ∃ l, F.twist g (MonoidAlgebra.of ℤ K k) = MonoidAlgebra.of ℤ K l)
    {p : ℕ} (hp : p.Prime) (hker : F.annihilator ≤ RingHom.ker F.aug)
    (hkill : ∀ r, F.aug r = 0 → (p : MonoidAlgebra ℤ K) * r ∈ F.annihilator) :
    ∃ n : ℕ, Ideal.span (Set.range (fun k => MonoidAlgebra.of ℤ K k - 1)) ^ n ≤ F.annihilator := by
  let A := MonoidAlgebra ℤ K
  let f := MonoidAlgebra.of ℤ K
  let π := Ideal.Quotient.mk F.annihilator
  let E : ScalarOrbit H A Y (A ⧸ F.annihilator) := {
    toSemiOrbit := F
    π := π
    ontoπ := Ideal.Quotient.mk_surjective
    eqπ := by
      intro r s
      rw [Ideal.Quotient.eq]
      change F.ρ (r - s) F.z = 0 ↔ _
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    a := Ideal.Quotient.lift F.annihilator F.aug (fun _ h => hker h)
    augπ := fun _ => rfl }
  have hgen : ∀ r : MonoidAlgebra ℤ K, ∀ C : Subalgebra ℤ (MonoidAlgebra ℤ K),
      (∀ k, IsIntegral C (f k)) → IsIntegral C r := by
    intro r C h
    induction r using MonoidAlgebra.induction_on with
    | of x => exact h x
    | add x y hx hy => exact hx.add hy
    | smul n x hx => exact hx.zsmul n
  have ht : ∀ k, IsOfFinOrder (E.π (f k)) := F.torsion_scalar f
    (MinUpToIndex.of_minimax hsol hm) hk hf ha hp hker hkill hgen
  have hkill' : ∀ x, E.a x = 0 → (p : A ⧸ F.annihilator) * x = 0 := by
    intro x hx
    obtain ⟨r, rfl⟩ := E.ontoπ x
    rw [E.augπ] at hx
    rw [← map_natCast E.π, ← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hkill r hx)
  have hfinite : ∀ q : ℕ, q.Prime → Finite (augRoots E.a q) := by
    intro q hq
    apply E.finite_roots hm hq
    intro r
    induction r using MonoidAlgebra.induction_on with
    | of k => exact E.finite_twist_of f hk hf ht hq k
    | add x y hx hy =>
      refine (hx.add hy).subset ?_
      rintro _ ⟨g, rfl⟩
      exact ⟨_, ⟨g, rfl⟩, _, ⟨g, rfl⟩, by simp only [map_add]⟩
    | smul n x hx =>
      refine (hx.image (fun y => n • y)).subset ?_
      rintro _ ⟨g, rfl⟩
      exact ⟨_, ⟨g, rfl⟩, by simp only [map_zsmul]⟩
  obtain ⟨n, hn⟩ := E.nilpotent_span f hk ha hp hkill' ht hfinite
  exact ⟨n, fun r hr => Ideal.Quotient.eq_zero_iff_mem.mp (hn hr)⟩

end ScalarOrbit

/-! ## The central filtration in prime exponent -/

namespace AffineOrbit

open MonoidAlgebra

variable {H M : Type*} [Group H] [CommGroup M] (D : AffineOrbit H M)

/-- The ideal generated by the augmentation differences. -/
private noncomputable def differences (K : Subgroup H) : Ideal (MonoidAlgebra ℤ K) :=
  Ideal.span (Set.range (fun k => MonoidAlgebra.of ℤ K k - 1))

private theorem nilpotent_on_z (hsol : Group.IsSolvable H) (hm : IsMinimax H)
    (K : Subgroup H) [K.Normal] (hab : ∀ k ∈ K, ∀ l ∈ K, k * l = l * k)
    {p : ℕ} (hp : p.Prime) (he : ∀ v : M, v ^ p = 1) :
    ∃ n : ℕ, ∀ r ∈ differences K ^ n, D.rep K r (1, 0) = 0 := by
  let : CommGroup K := { (inferInstance : Group K) with
    mul_comm := fun x y => Subtype.ext (hab x x.2 y y.2) }
  let F : SemiOrbit H (MonoidAlgebra ℤ K) (ℤ × Additive M) := {
    aug := aug K
    z := (1, 0)
    ρ := D.rep K
    act := fun g => D.homog g
    act_one := D.homog_one
    act_mul := D.homog_mul
    twist := twist K
    aug_twist := aug_twist K
    semi := D.homog_rep K
    onto := D.rep_onto K }
  have hker : F.annihilator ≤ RingHom.ker F.aug := by
    intro r hr
    have h := congrArg Prod.fst (show D.rep K r (1, 0) = 0 from hr)
    rw [rep_fst, mul_one] at h
    exact h
  have hkill : ∀ r, F.aug r = 0 → (p : MonoidAlgebra ℤ K) * r ∈ F.annihilator := by
    intro r hr
    change D.rep K ((p : MonoidAlgebra ℤ K) * r) (1, 0) = 0
    rw [← nsmul_eq_mul, map_nsmul, LinearMap.smul_apply]
    apply Prod.ext
    · rw [Prod.smul_fst, rep_fst, show aug K r = 0 from hr, zero_mul, smul_zero]; rfl
    · rw [Prod.smul_snd]
      exact congrArg Additive.ofMul (he (D.rep K r (1, 0)).2.toMul)
  obtain ⟨n, hn⟩ := ScalarOrbit.nilpotent_group_ring F hsol hm (isMinimax_subgroup K hm)
    (fun k => aug_of k) (fun g k => ⟨_, twist_of K g k⟩) hp hker hkill
  exact ⟨n, fun _ hr => hn hr⟩

section

variable (K : Subgroup H) [K.Normal]

private theorem twist_preserves (hab : ∀ k ∈ K, ∀ l ∈ K, k * l = l * k) (g : H) (n : ℕ)
    {r : MonoidAlgebra ℤ K} (hr : r ∈ differences K ^ n) : twist K g r ∈ differences K ^ n := by
  let : CommGroup K := { (inferInstance : Group K) with
    mul_comm := fun x y => Subtype.ext (hab x x.2 y y.2) }
  have hle : Ideal.map (twist K g) (differences K) ≤ differences K := by
    rw [differences, Ideal.map_span]
    refine Ideal.span_mono ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    rw [map_sub, map_one, twist_of]
    exact Set.mem_range_self _
  have hpow : Ideal.map (twist K g) (differences K ^ n) ≤ differences K ^ n := by
    rw [Ideal.map_pow]
    exact Ideal.pow_right_mono hle _
  exact Ideal.map_le_iff_le_comap.mp hpow hr

private theorem killed_homog (hab : ∀ k ∈ K, ∀ l ∈ K, k * l = l * k) (g : H) (n : ℕ)
    {v : ℤ × Additive M} (hv : ∀ r ∈ differences K ^ n, D.rep K r v = 0) :
    ∀ r ∈ differences K ^ n, D.rep K r (D.homog g v) = 0 := by
  intro r hr
  have he := D.homog_rep K g⁻¹ r (D.homog g v)
  rw [← D.homog_mul, inv_mul_cancel, D.homog_one,
    hv _ (twist_preserves K hab g⁻¹ n hr)] at he
  simpa only [← D.homog_mul, mul_inv_cancel, D.homog_one, map_zero] using congrArg (D.homog g) he

/-- Translations annihilated by the `n`-th power of the augmentation ideal of `K`. -/
private noncomputable def annLayer (n : ℕ) : Subgroup M where
  carrier := {v | ∀ r ∈ differences K ^ n, D.rep K r (0, Additive.ofMul v) = 0}
  one_mem' := fun r _ => map_zero (D.rep K r)
  mul_mem' := by
    intro x y hx hy r hr
    have h := map_add (D.rep K r) (0, Additive.ofMul x) (0, Additive.ofMul y)
    rw [Prod.mk_add_mk, zero_add, hx r hr, hy r hr, zero_add] at h
    exact h
  inv_mem' := by
    intro x hx r hr
    have h := map_neg (D.rep K r) (0, Additive.ofMul x)
    rw [Prod.neg_mk, neg_zero, hx r hr, neg_zero] at h
    exact h

omit [K.Normal] in
private theorem annLayer_zero (hab : ∀ k ∈ K, ∀ l ∈ K, k * l = l * k) : D.annLayer K 0 = ⊥ := by
  let : CommGroup K := { (inferInstance : Group K) with
    mul_comm := fun x y => Subtype.ext (hab x x.2 y y.2) }
  refine eq_bot_iff.mpr fun x hx => ?_
  have he := hx 1 (by rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top)
  rw [map_one] at he
  exact congrArg (fun z : ℤ × Additive M => z.2.toMul) he

private theorem annLayer_stable (hab : ∀ k ∈ K, ∀ l ∈ K, k * l = l * k) (n : ℕ) :
    D.Stable (D.annLayer K n) := by
  intro g v hv
  have h := D.killed_homog K hab g n (v := (0, Additive.ofMul v)) hv
  have he : D.homog g (0, Additive.ofMul v) = (0, Additive.ofMul (D.lin g v)) := by
    refine Prod.ext rfl ?_
    change (0 : ℤ) • Additive.ofMul (D.point g) + Additive.ofMul (D.lin g v) = _
    rw [zero_smul, zero_add]
  rw [he] at h
  exact h

private theorem annLayer_step (hab : ∀ k ∈ K, ∀ l ∈ K, k * l = l * k) (n : ℕ) :
    D.CentralStep K (D.annLayer K n) (D.annLayer K (n + 1)) := by
  let : CommGroup K := { (inferInstance : Group K) with
    mul_comm := fun x y => Subtype.ext (hab x x.2 y y.2) }
  refine ⟨fun v hv r hr => hv _ (Ideal.pow_le_pow_right (Nat.le_succ n) hr),
    D.annLayer_stable K hab n, D.annLayer_stable K hab _, ?_⟩
  intro k hk v hv r hr
  have hm : r * (of ℤ K ⟨k, hk⟩ - 1) ∈ differences K ^ (n + 1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul hr (Ideal.subset_span (Set.mem_range_self _))
  have h := hv _ hm
  rw [map_mul, map_sub, map_one, D.rep_of, mul_apply_eq_comp, LinearMap.sub_apply] at h
  change D.rep K r ((0, (0 : ℤ) • Additive.ofMul (D.point k) + Additive.ofMul (D.lin k v)) -
    (0, Additive.ofMul v)) = 0 at h
  rw [zero_smul, zero_add, Prod.mk_sub_mk, sub_zero, sub_eq_neg_add] at h
  exact h

private theorem series_of_prime (hsol : Group.IsSolvable H) (hm : IsMinimax H)
    (hab : ∀ k ∈ K, ∀ l ∈ K, k * l = l * k) {p : ℕ} (hp : p.Prime)
    (he : ∀ v : M, v ^ p = 1) : Relation.ReflTransGen (D.CentralStep K) ⊥ ⊤ := by
  obtain ⟨n, hn⟩ := D.nilpotent_on_z hsol hm K hab hp he
  have htop : D.annLayer K n = ⊤ := by
    refine top_le_iff.mp fun v _ => ?_
    obtain ⟨g, rfl⟩ := D.surj v
    intro r hr
    have hv := D.killed_homog K hab g n hn r hr
    have h := map_sub (D.rep K r) (D.homog g (1, 0)) (1, 0)
    rw [hv, hn _ hr, sub_zero] at h
    change D.rep K r ((1, (1 : ℤ) • Additive.ofMul (D.point g) + (D.lin g).toAdditive 0) -
      (1, 0)) = 0 at h
    rw [one_smul, map_zero, add_zero, Prod.mk_sub_mk, sub_self, sub_zero] at h
    exact h
  rw [← htop, ← D.annLayer_zero K hab]
  clear htop hn
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.tail (D.annLayer_step K hab n)

end

end AffineOrbit

/-! ## Minimax translation groups -/

namespace AffineOrbit

universe u v

variable {H : Type u} {M : Type v} [Group H] [CommGroup M] (D : AffineOrbit H M)

private theorem of_central_series {n : ℕ} (ih : Bound.{u, v} n) (hm : IsMinimax H)
    {U : Subgroup M} (hu : IsMinimax U)
    (hs : Relation.ReflTransGen (D.CentralStep (Subgroup.derivedSeries H n)) U ⊤) :
    IsMinimax M := by
  have htop : IsMinimax ↥(⊤ : Subgroup M) := by
    generalize (⊤ : Subgroup M) = V at hs ⊢
    induction hs with
    | refl => exact hu
    | tail _ hstep hprev => exact D.of_central_step ih hm hstep hprev
  exact isMinimax_of_surjective (⊤ : Subgroup M).subtype (fun x => ⟨⟨x, trivial⟩, rfl⟩) htop

include D in
private theorem finite_of_prime_exponent {n : ℕ} (ih : Bound.{u, v} n) (hsol : Group.IsSolvable H)
    (hm : IsMinimax H) (hab : ∀ k ∈ Subgroup.derivedSeries H n,
      ∀ l ∈ Subgroup.derivedSeries H n, k * l = l * k)
    {p : ℕ} (hp : p.Prime) (he : ∀ v : M, v ^ p = 1) : Finite M := by
  exact finite_of_minimax_prime (D.of_central_series ih hm (isMinimax_of_subsingleton _)
    (D.series_of_prime _ hsol hm hab hp he)) hp he

include D in
private theorem isMinimax_torsion {n : ℕ} (ih : Bound.{u, v} n) (hsol : Group.IsSolvable H)
    (hm : IsMinimax H) (hab : ∀ k ∈ Subgroup.derivedSeries H n,
      ∀ l ∈ Subgroup.derivedSeries H n, k * l = l * k) :
    IsMinimax (CommGroup.torsion M) := by
  let T := CommGroup.torsion M
  have ht : IsMulTorsion T := by
    intro v
    obtain ⟨m, hm', he⟩ := ((CommGroup.mem_torsion _).mp v.2).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm', Subtype.ext he⟩
  have hs : (primes T).Finite := by
    refine (D.finite_primes (MinUpToIndex.of_minimax hsol hm)).subset ?_
    rintro p ⟨hp, x, hx⟩
    exact ⟨hp, x.val, (Subgroup.orderOf_coe x).trans hx⟩
  refine isMinimax_of_maxOrMin (Or.inr (min_of_finite_prime_orders ht hs ?_))
  intro p hp
  let A := (powMonoidHom (α := M) p).ker
  have ha : D.Stable A := by
    intro g v hv
    change D.lin g v ^ p = 1
    rw [← map_pow, show v ^ p = 1 from hv, map_one]
  let P := D.preimage A ha
  have hmem {g : P} (hg : g ∈ Subgroup.derivedSeries P n) :
      (g : H) ∈ Subgroup.derivedSeries H n :=
    Subgroup.map_derivedSeries_le_derivedSeries P.subtype n ⟨g, hg, rfl⟩
  have : Finite A := (D.restrict A ha).finite_of_prime_exponent ih inferInstance
    (isMinimax_subgroup P hm) (fun k hk l hl => Subtype.ext (hab k (hmem hk) l (hmem hl)))
    hp (fun v => Subtype.ext v.2)
  let f : (powMonoidHom (α := T) p).ker → A := fun v =>
    ⟨v.val.val, congrArg Subtype.val (show v.val ^ p = 1 from v.2)⟩
  apply Finite.of_injective f
  intro x y h
  have he := congrArg Subtype.val h
  exact Subtype.ext (Subtype.ext he)

private theorem bound (n : ℕ) : Bound.{u, v} n := by
  induction n with
  | zero =>
    intro H M _ _ D _ h
    have : Subsingleton H := ⟨fun x y => by
      have hx : x ∈ (⊥ : Subgroup H) := h ▸ (show x ∈ Subgroup.derivedSeries H 0 from trivial)
      have hy : y ∈ (⊥ : Subgroup H) := h ▸ (show y ∈ Subgroup.derivedSeries H 0 from trivial)
      exact (Subgroup.mem_bot.mp hx).trans (Subgroup.mem_bot.mp hy).symm⟩
    have := Function.Surjective.subsingleton D.surj
    exact isMinimax_of_subsingleton _
  | succ n ih =>
    intro H M _ _ D hm h
    have hsol : Group.IsSolvable H := ⟨⟨n + 1, h⟩⟩
    have hab : ∀ k ∈ Subgroup.derivedSeries H n, ∀ l ∈ Subgroup.derivedSeries H n,
        k * l = l * k := by
      intro k hk l hl
      have hc : ⁅k, l⁆ ∈ Subgroup.derivedSeries H (n + 1) :=
        Subgroup.commutator_mem_commutator hk hl
      rw [h, Subgroup.mem_bot] at hc
      exact commutatorElement_eq_one_iff_mul_comm.mp hc
    exact D.of_central_series ih hm (D.isMinimax_torsion ih hsol hm hab)
      (D.series_mod_torsion hsol hm _ hab)

end AffineOrbit

/-! ## Products of minimax subgroups -/

private theorem isMinimax_of_factorization_compl {G : Type*} [Group G]
    (hsol : Group.IsSolvable G) (N A B : Subgroup G)
    [hNn : N.Normal] (hN : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a)
    (hBN : B ⊔ N = ⊤) (hprod : ∀ x : G, ∃ a ∈ A, ∃ b ∈ B, a * b = x)
    (hB : B ⊓ N = ⊥) (hAm : IsMinimax A) : IsMinimax N := by
  let : CommGroup N := { (inferInstance : Group N) with
    mul_comm := fun x y => Subtype.ext (hN x x.2 y y.2) }
  have horbit : Nonempty (AffineOrbit A N) := by
    have hex : ∀ g : G, ∃ m ∈ N, ∃ b ∈ B, m * b = g := by
      intro g
      have hg : g ∈ ((N ⊔ B : Subgroup G) : Set G) := by
        rw [sup_comm, hBN]; exact Set.mem_univ g
      rwa [Subgroup.normal_mul, Set.mem_mul] at hg
    choose d hd b hb hdb using hex
    have uniq : ∀ g m : G, m ∈ N → ∀ c ∈ B, m * c = g → d g = m := by
      intro g m hm c hc h
      have he : b g * c⁻¹ = (d g)⁻¹ * m := by
        apply mul_left_cancel (a := d g)
        rw [← mul_assoc, hdb, ← h, mul_inv_cancel_right, mul_inv_cancel_left]
      have ht : b g * c⁻¹ ∈ B ⊓ N :=
        ⟨B.mul_mem (hb g) (B.inv_mem hc), he.symm ▸ N.mul_mem (N.inv_mem (hd g)) hm⟩
      rw [hB, Subgroup.mem_bot, he, inv_mul_eq_one] at ht
      exact ht
    let lin (a : A) : N →* N := MonoidHom.mk'
      (fun v => ⟨a * v.val * (a : G)⁻¹, hNn.conj_mem _ v.2 _⟩) (by
        intro v w
        apply Subtype.ext
        simp only [Subgroup.coe_mul]
        group)
    refine ⟨⟨lin, fun a => ⟨d a, hd a⟩, ?_, ?_⟩⟩
    · intro m
      obtain ⟨a, ha, c, hc, he⟩ := hprod m
      exact ⟨⟨a, ha⟩, Subtype.ext (uniq a m m.2 _ (B.inv_mem hc)
        (by rw [← he, mul_inv_cancel_right]))⟩
    · intro a a'
      apply Subtype.ext
      change d (a.val * a'.val) = d a * (a.val * d a' * a.val⁻¹)
      refine uniq _ _ (N.mul_mem (hd _) (hNn.conj_mem _ (hd _) _)) _ (B.mul_mem (hb a) (hb a')) ?_
      rw [hN _ (hd _) _ (hNn.conj_mem _ (hd _) _)]
      calc
        _ = a.val * d a' * a.val⁻¹ * (d a * b a) * b a' := by group
        _ = a.val * (d a' * b a') := by rw [hdb]; group
        _ = _ := by rw [hdb]
  obtain ⟨D⟩ := horbit
  obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable A).solvable
  exact AffineOrbit.bound n D hAm hn

private theorem inf_normal_of_sup_eq_top {G : Type*} [Group G] (A N : Subgroup G) [hNn : N.Normal]
    (hN : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hAN : A ⊔ N = ⊤) : (A ⊓ N).Normal := by
  constructor
  intro x hx g
  obtain ⟨hxA, hxN⟩ := Subgroup.mem_inf.mp hx
  have hg : g ∈ ((A ⊔ N : Subgroup G) : Set G) := by rw [hAN]; exact Set.mem_univ g
  rw [Subgroup.mul_normal, Set.mem_mul] at hg
  obtain ⟨a, ha, n, hn, rfl⟩ := hg
  have hcomm : n * x * n⁻¹ = x := by rw [hN n hn x hxN, mul_inv_cancel_right]
  have e : a * n * x * (a * n)⁻¹ = a * (n * x * n⁻¹) * a⁻¹ := by group
  rw [e, hcomm]
  exact Subgroup.mem_inf.mpr
    ⟨A.mul_mem (A.mul_mem ha hxA) (A.inv_mem ha), hNn.conj_mem x hxN a⟩

/-- An abelian normal subgroup `N` of a soluble group `G = AB = BN` is minimax
if `A` and `B` are minimax. -/
private theorem isMinimax_of_factorization_top {G : Type*} [Group G]
    (hsol : Group.IsSolvable G) (N A B : Subgroup G) [hNn : N.Normal]
    (hN : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hBN : B ⊔ N = ⊤)
    (hprod : ∀ x : G, ∃ a ∈ A, ∃ b ∈ B, a * b = x) (hA : IsMinimax A) (hB : IsMinimax B) :
    IsMinimax N := by
  have hBn : (B ⊓ N).Normal := inf_normal_of_sup_eq_top B N hN hBN
  let q := QuotientGroup.mk' (B ⊓ N)
  have hf : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hbot : B.map q ⊓ N.map q = ⊥ := by
    refine eq_bot_iff.mpr fun y hy => ?_
    obtain ⟨⟨b, hb, rfl⟩, ⟨n, hn, hbn⟩⟩ := Subgroup.mem_inf.mp hy
    have hin : n⁻¹ * b ∈ B ⊓ N := QuotientGroup.eq.mp hbn
    have hbN : b ∈ N := by
      rw [← mul_inv_cancel_left n b]
      exact N.mul_mem hn hin.2
    exact Subgroup.mem_bot.mpr ((QuotientGroup.eq_one_iff b).mpr ⟨hb, hbN⟩)
  have : (N.map q).Normal := hNn.map _ hf
  have hNbar : IsMinimax (N.map q) := by
    refine isMinimax_of_factorization_compl inferInstance _ _ _ ?_ ?_ ?_ hbot
      (isMinimax_map q A hA)
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← map_mul, ← map_mul, hN a ha b hb]
    · rw [← Subgroup.map_sup, hBN, Subgroup.map_top_of_surjective _ hf]
    · intro y
      obtain ⟨x, rfl⟩ := hf y
      obtain ⟨a, ha, b, hb, rfl⟩ := hprod x
      exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, (map_mul q a b).symm⟩
  have hφ := q.subgroupMap_surjective N
  refine isMinimax_of_normal (q.subgroupMap N).ker ?_ ?_
  · have hker : ∀ x : (q.subgroupMap N).ker, ((x : N) : G) ∈ B := by
      intro x
      have h := congrArg Subtype.val (MonoidHom.mem_ker.mp x.2)
      exact (show ((x : N) : G) ∈ B ⊓ N from (QuotientGroup.eq_one_iff _).mp h).1
    refine isMinimax_of_injective
      (MonoidHom.codRestrict (N.subtype.comp (MonoidHom.ker _).subtype) _ hker) ?_ hB
    intro x y hxy
    exact Subtype.ext (Subtype.ext (congrArg (fun z : B => (z : G)) hxy))
  · exact isMinimax_of_injective (QuotientGroup.quotientKerEquivOfSurjective _ hφ).toMonoidHom
      (QuotientGroup.quotientKerEquivOfSurjective _ hφ).injective hNbar

/-- Every abelian normal subgroup of a soluble product of two minimax subgroups is minimax. -/
private theorem isMinimax_abelian_normal_of_product {G : Type*} [Group G] (H K N : Subgroup G)
    [N.Normal] (hN : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hsol : Group.IsSolvable G)
    (hHK : (H : Set G) * (K : Set G) = Set.univ) (hH : IsMinimax H) (hK : IsMinimax K) :
    IsMinimax N := by
  have hKX : K ≤ K ⊔ N := le_sup_left
  have hNX : N ≤ K ⊔ N := le_sup_right
  have h := isMinimax_of_factorization_top (G := ↥(K ⊔ N)) inferInstance
    (N.subgroupOf (K ⊔ N)) (H.subgroupOf (K ⊔ N)) (K.subgroupOf (K ⊔ N)) ?_ ?_ ?_ ?_ ?_
  · exact isMinimax_of_injective (Subgroup.subgroupOfEquivOfLe hNX).symm.toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hNX).symm.injective h
  · intro a ha b hb
    exact Subtype.ext (hN a ha b hb)
  · rw [← Subgroup.subgroupOf_sup hKX hNX, Subgroup.subgroupOf_self]
  · rintro ⟨x, hx⟩
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp (hHK ▸ Set.mem_univ x)
    have hx' : h ∈ K ⊔ N := by
      rw [← mul_inv_cancel_right h k]
      exact mul_mem hx (hKX (K.inv_mem hk))
    exact ⟨⟨h, hx'⟩, hh, ⟨k, hKX hk⟩, hk, rfl⟩
  · let f : H.subgroupOf (K ⊔ N) →* H := MonoidHom.mk'
      (fun x => ⟨x.val.val, x.property⟩) (fun _ _ => rfl)
    refine isMinimax_of_injective f ?_ hH
    exact fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : H => (z : G)) h))
  · exact isMinimax_of_injective (Subgroup.subgroupOfEquivOfLe hKX).toMonoidHom
      (Subgroup.subgroupOfEquivOfLe hKX).injective hK

private theorem main_of_derivedSeries (n : ℕ) : ∀ (G : Type) [Group G] (H K : Subgroup G),
    Subgroup.derivedSeries G n = ⊥ → (H : Set G) * (K : Set G) = Set.univ → IsMinimax H →
      IsMinimax K → IsMinimax G := by
  induction n with
  | zero =>
    intro G _ H K hG _ _ _
    have : Subsingleton G := ⟨fun a b => by
      have ha : a ∈ (⊥ : Subgroup G) := by
        rw [← hG, Subgroup.derivedSeries_zero]; exact Subgroup.mem_top a
      have hb : b ∈ (⊥ : Subgroup G) := by
        rw [← hG, Subgroup.derivedSeries_zero]; exact Subgroup.mem_top b
      exact (Subgroup.mem_bot.mp ha).trans (Subgroup.mem_bot.mp hb).symm⟩
    exact isMinimax_of_subsingleton G
  | succ n ih =>
    intro G _ H K hG hHK hH hK
    set A := Subgroup.derivedSeries G n
    have hsol : Group.IsSolvable G := ⟨⟨n + 1, hG⟩⟩
    have hAab : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := by
      intro a ha b hb
      have hc : ⁅a, b⁆ ∈ Subgroup.derivedSeries G (n + 1) := by
        rw [Subgroup.derivedSeries_succ]; exact Subgroup.commutator_mem_commutator ha hb
      rw [hG, Subgroup.mem_bot] at hc
      exact commutatorElement_eq_one_iff_mul_comm.mp hc
    have hQ : IsMinimax (G ⧸ A) := by
      refine ih (G ⧸ A) (H.map (QuotientGroup.mk' A)) (K.map (QuotientGroup.mk' A)) ?_
        (product_map _ (QuotientGroup.mk'_surjective A) H K hHK)
        (isMinimax_map _ H hH) (isMinimax_map _ K hK)
      rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective A)]
      exact (Subgroup.map_eq_bot_iff _).mpr (by
        rw [QuotientGroup.ker_mk'])
    exact isMinimax_of_normal A
      (isMinimax_abelian_normal_of_product H K A hAab hsol hHK hH hK) hQ

end MathlibExt.GroupTheory.SolubleProductMinimax

@[expose] public section

namespace MathlibExt.GroupTheory.SolubleProductMinimaxKourovka9Problem54Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 9.54 (D. J. S.
Robinson). UnsolvedMath record UM-00700587 (`KOU-9.54`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

`G = HK` means that every element is a product `hk` (`(H : Set G) * K = univ`). Minimax groups are
the 12.90 entry's `IsMinimax`: a finite series `1 = G₀ ⊴ G₁ ⊴ ⋯ ⊴ Gₙ = G` each of whose factors
satisfies the maximal or the minimal condition on subgroups.
-/

open MathlibExt.GroupTheory.MinimaxFiniteImagesKourovka12Problem90Wanted
open scoped Pointwise

/-- Kourovka 9.54 (D. J. S. Robinson): a soluble group `G = HK` that is the product of two minimax
subgroups `H` and `K` (`IsMinimax`, from the 12.90 entry) is minimax. -/
def solubleProductMinimaxIsMinimax : Prop :=
  ∀ (G : Type) [Group G] (H K : Subgroup G), Group.IsSolvable G →
    (H : Set G) * (K : Set G) = Set.univ → IsMinimax H → IsMinimax K → IsMinimax G

/--
Resolved true: the Kourovka Archive answers 9.54 "Yes, it is true", citing Wilson's paper on soluble
products of minimax groups and Sysak: a soluble group that is the product of two minimax subgroups
is minimax. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 9.54
(D. J. S. Robinson); resolution: J. S. Wilson, Soluble products of minimax groups, and nearly
surjective derivations, J. Pure Appl. Algebra 53 (1988), no. 3, 297-318; Ya. P. Sysak, Radical
modules over groups of finite rank, Inst. of Math. Acad. Sci. Ukrain. SSR, Kiev, 1989 (Russian),
Kourovka Archive of Solved Problems, Problem 9.54: Yes, it is true,
https://doi.org/10.1016/0022-4049(88)90129-6.
-/
public theorem solubleProductMinimaxIsMinimax_holds : solubleProductMinimaxIsMinimax := by
  intro G _ H K hG hHK hH hK
  obtain ⟨n, hn⟩ := hG.solvable
  exact MathlibExt.GroupTheory.SolubleProductMinimax.main_of_derivedSeries n G H K hn hHK hH hK

end MathlibExt.GroupTheory.SolubleProductMinimaxKourovka9Problem54Wanted
