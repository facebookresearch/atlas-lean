/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FittingClass.Lockett
import MathlibExt.GroupTheory.FittingClass.NormalRadical
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.Group.Pi.Lemmas

/-!
# No maximal subclass of the smallest normal Fitting class

No proper Fitting subclass of the smallest normal Fitting class `𝔖_*` of finite soluble groups
is maximal in `𝔖_*`: every such subclass lies strictly inside another proper Fitting subclass.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`UM-00700553`), CC BY 4.0.

## References

* [S. Reifferscheid, *On the theory of Fitting classes of finite soluble groups*
  (Definitions 1.2.7 and 3.1.1 and Proposition 1.2.8)][reifferscheid2002fitting].
* [J. C. Beidleman and M. J. Tomkinson, *Normal S₁-Fitting classes*
  (§1, p. 201)][beidlemanTomkinson1992normal].
-/

@[expose] public section

open Subgroup Function
open MathlibExt.GroupTheory.FittingClassWithoutInjectorKourovka12Problem96Wanted

namespace MathlibExt.GroupTheory.SmallestNormalFittingClassMaximalKourovka9Problem18Wanted

/-- `X` is a Fitting class of finite soluble groups: a Fitting class of finite groups (`IsFitting`,
from the 12.96 entry: closed under normal subgroups and under products of two normal subgroups in
`X`) whose finite members are soluble. -/
def IsSolubleFittingClass (X : GroupClass) : Prop :=
  IsFitting X ∧ ∀ (G : Type) [Group G] [Finite G], X.mem G → Group.IsSolvable G

/-- `X` is a normal Fitting class (Blessenohl-Gaschütz): a Fitting class of finite soluble groups
with a non-trivial finite member such that in every finite soluble group `G` the `X`-radical `R`
(the normal subgroup in `X` that contains every normal subgroup in `X`) is `X`-maximal in `G`
(`IsXMaximalIn`, from the 12.96 entry). -/
def IsNormalFittingClass (X : GroupClass) : Prop :=
  IsSolubleFittingClass X ∧ (∃ (G : Type) (_ : Group G) (_ : Finite G), Nontrivial G ∧ X.mem G) ∧
    ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → ∀ R : Subgroup G, R.Normal → X.mem R →
      (∀ N : Subgroup G, N.Normal → X.mem N → N ≤ R) → IsXMaximalIn X R ⊤

/-- `G` lies in the smallest normal Fitting class `𝔖_*`, the intersection of all normal Fitting
classes (used for finite `G`). -/
def InSmallestNormalFittingClass (G : Type) [Group G] : Prop :=
  ∀ X : GroupClass, IsNormalFittingClass X → X.mem G

/-- Kourovka 9.18 (H. Lausch): some Fitting class `X` of finite soluble groups is maximal in `𝔖_*`:
the finite members of `X` lie in `𝔖_*`, some finite member of `𝔖_*` is not in `X`, and every
Fitting class `Y` of finite soluble groups with `X ⊆ Y ⊆ 𝔖_*` (on finite members) satisfies
`Y ⊆ X` or `𝔖_* ⊆ Y`. -/
def existsMaximalFittingSubclass : Prop :=
  ∃ X : GroupClass, IsSolubleFittingClass X ∧
    (∀ (G : Type) [Group G] [Finite G], X.mem G → InSmallestNormalFittingClass G) ∧
    (∃ (G : Type) (_ : Group G) (_ : Finite G), InSmallestNormalFittingClass G ∧ ¬ X.mem G) ∧
    ∀ Y : GroupClass, IsSolubleFittingClass Y →
      (∀ (G : Type) [Group G] [Finite G], X.mem G → Y.mem G) →
      (∀ (G : Type) [Group G] [Finite G], Y.mem G → InSmallestNormalFittingClass G) →
      (∀ (G : Type) [Group G] [Finite G], Y.mem G → X.mem G) ∨
        ∀ (G : Type) [Group G] [Finite G], InSmallestNormalFittingClass G → Y.mem G

open MathlibExt.GroupTheory.FittingClass

/-- A normal Fitting class has a finite member. -/
theorem IsNormalFittingClass.nonemptyFinite {X : GroupClass} (h : IsNormalFittingClass X) :
    NonemptyFinite X := by
  obtain ⟨K, kg, kf, _, hK⟩ := h.2.1
  exact ⟨K, kg, kf, hK⟩

/-- The upper-star radical of a normal Fitting class is the whole finite soluble group.

Source: [S. Reifferscheid, *On the theory of Fitting classes of finite soluble groups*
(Theorem 3.1.3)][reifferscheid2002fitting]. -/
theorem IsNormalFittingClass.upper_eq_top {X : GroupClass} (h : IsNormalFittingClass X)
    (G : Type) [Group G] [Finite G] [Group.IsSolvable G] : upperRad X G = ⊤ := by
  have fit := h.1.1
  have ne := h.nonemptyFinite
  obtain ⟨K, kg, kf, hnt, hk⟩ := h.2.1
  have hw : ∃ (A : Type) (_ : Group A) (_ : Finite A),
      Nontrivial A ∧ Group.IsSolvable A ∧ X.mem A :=
    ⟨K, kg, kf, hnt, h.1.2 K hk, hk⟩
  have hm (A : Type) [Group A] [Finite A] [ha : Group.IsSolvable A] :
      IsXMaximalIn X (radical X A) ⊤ :=
    h.2.2 A ha _ inferInstance (contains_rad fit ne A) (fun _ ↦ le_radical)
  exact upper_eq_top_of_maximal fit hw hm G

/-- The upper star of a normal Fitting class is normal. -/
theorem IsNormalFittingClass.upper_normal {X : GroupClass} (h : IsNormalFittingClass X) :
    IsNormalFittingClass (upperClass h.1.1 h.nonemptyFinite) := by
  let fit := h.1.1
  let ne := h.nonemptyFinite
  refine ⟨⟨upper_fitting fit ne, ?_⟩, ?_, ?_⟩
  · intro G _ _ hG
    let R := radical X (G × G)
    have hs : Group.IsSolvable R := h.1.2 _ (contains_rad fit ne _)
    let f := (MonoidHom.fst G G).comp R.subtype
    apply Group.isSolvable_of_surjective (f := f)
    intro a
    obtain ⟨b, hb, he⟩ := (show a ∈ upperRad X G by rw [hG.2]; trivial)
    exact ⟨⟨b, hb⟩, he⟩
  · obtain ⟨G, gg, gf, hnt, hG⟩ := h.2.1
    exact ⟨G, gg, gf, hnt, gf, full_of_mem fit ne hG⟩
  · intro G _ _ _ R _ hr hm
    have ht : (⊤ : Subgroup G) ≤ R := hm ⊤ normal_top ⟨inferInstance, h.upper_eq_top _⟩
    exact ⟨le_top, hr, fun W hw _ ↦ (hw.not_ge (le_top.trans ht)).elim⟩

/-- In a finite soluble group, the derived subgroup belongs to every normal Fitting class.

Source: [J. C. Beidleman and M. J. Tomkinson, *Normal S₁-Fitting classes*
(§1, p. 201)][beidlemanTomkinson1992normal]. -/
theorem derived_mem (G : Type) [Group G] [Finite G] (hg : Group.IsSolvable G) :
    InSmallestNormalFittingClass (commutator G) := by
  intro X h
  have fit := h.1.1
  have ne := h.nonemptyFinite
  have hl := derived_le_of_upper_top fit ne G (h.upper_eq_top G)
  let R := radical X G
  let D := commutator G
  exact X.iso _ _ (subgroupOfEquivOfLe hl) (fit.1 R (D.subgroupOf R) normal_subgroupOf
    (contains_rad fit ne G))

private def pExtension (X : GroupClass) (p : ℕ) : GroupClass where
  mem G _ := ∃ N : Subgroup G, N.Normal ∧ X.mem N ∧ ∀ g : G, ∃ k : ℕ, g ^ (p ^ k) ∈ N
  iso G K _ _ e := by
    rintro ⟨N, hn, hx, hp⟩
    refine ⟨N.map e.toMonoidHom, hn.map _ e.surjective,
      X.iso _ _ (N.equivMapOfInjective _ e.injective) hx, ?_⟩
    intro b
    obtain ⟨a, rfl⟩ := e.surjective b
    obtain ⟨k, hk⟩ := hp a
    exact ⟨k, a ^ (p ^ k), hk, map_pow e a _⟩

private theorem pImage {X : GroupClass} (hx : IsFitting X) {p : ℕ} {G : Type} [Group G] [Finite G]
    (H : Subgroup G) [H.Normal] (hp : (pExtension X p).mem H) :
    IsPGroup p (H.map (QuotientGroup.mk' (radical X G))) := by
  obtain ⟨N, hn, hnx, ht⟩ := hp
  rintro ⟨_, g, hg, rfl⟩
  obtain ⟨k, hk⟩ := ht ⟨g, hg⟩
  refine ⟨k, Subtype.ext ?_⟩
  change (QuotientGroup.mk' (radical X G)) g ^ (p ^ k) = 1
  rw [← map_pow]
  apply (QuotientGroup.eq_one_iff _).mpr
  exact radical_lift hx H hn hnx ⟨_, le_radical hn hnx hk, rfl⟩

private theorem pExtension_fitting {X : GroupClass} (hx : IsFitting X) (p : ℕ) :
    IsFitting (pExtension X p) := by
  constructor
  · rintro G _ _ H hH ⟨N, hn, hnx, hpow⟩
    exact ⟨N.subgroupOf H, normal_subgroupOf, mem_restriction hx N H hnx, fun a ↦ hpow a⟩
  intro G _ _ H K hH hK hHp hKp
  let R := radical X G
  let q := QuotientGroup.mk' R
  have hqK : (K.map q).Normal := hK.map q (QuotientGroup.mk'_surjective R)
  have hi : IsPGroup p ((H ⊔ K).map q) := by
    rw [Subgroup.map_sup]
    exact (pImage hx H hHp).to_sup_of_normal_right (pImage hx K hKp)
  obtain ⟨N, hn, hnx, _⟩ := hHp
  have hr : X.mem R := radical_mem hx (N := (radical X H).map H.subtype) inferInstance
    (X.iso _ _ ((radical X H).equivMapOfInjective _ H.subtype_injective) (radical_mem hx hn hnx))
  refine ⟨R.subgroupOf (H ⊔ K), normal_subgroupOf, mem_restriction hx R _ hr, ?_⟩
  intro a
  obtain ⟨k, hk⟩ := hi ⟨q a, a, a.property, rfl⟩
  refine ⟨k, ?_⟩
  change (a : G) ^ (p ^ k) ∈ R
  apply (QuotientGroup.eq_one_iff _).mp
  change q ((a : G) ^ (p ^ k)) = 1
  rw [map_pow]
  exact congrArg Subtype.val hk

private def solubles : GroupClass where
  mem G _ := Group.IsSolvable G
  iso _ _ _ _ e _h := Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective

private theorem solubles_normal : IsNormalFittingClass solubles := by
  constructor
  · refine ⟨⟨fun G _ _ N _ h ↦ ?_, ?_⟩, fun _ _ _ h ↦ h⟩
    · have hG : Group.IsSolvable G := h
      exact (inferInstance : Group.IsSolvable N)
    · intro G _ _ H K _ hK hh hk
      have hHs : Group.IsSolvable H := hh
      have hKs : Group.IsSolvable K := hk
      let U := K.subgroupOf (H ⊔ K)
      let e := subgroupOfEquivOfLe (le_sup_right : K ≤ H ⊔ K)
      have hU : Group.IsSolvable U :=
        Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
      let f := QuotientGroup.quotientInfEquivProdNormalQuotient H K
      have hQ : Group.IsSolvable ((H ⊔ K : Subgroup G) ⧸ U) :=
        Group.isSolvable_of_surjective (f := f.toMonoidHom) f.surjective
      exact Group.isSolvable_of_subgroup_quotient U
  · refine ⟨⟨Multiplicative (ZMod 2), inferInstance, inferInstance, inferInstance,
      (inferInstance : Group.IsSolvable (Multiplicative (ZMod 2)))⟩, ?_⟩
    intro G _ _ hg R _ hr hmax
    have ht : (⊤ : Subgroup G) ≤ R := hmax ⊤ normal_top (inferInstance : Group.IsSolvable _)
    exact ⟨le_top, hr, fun W hw _ ↦ (hw.not_ge (le_top.trans ht)).elim⟩

private def intermediate (X : GroupClass) (p : ℕ) : GroupClass where
  mem G _ := InSmallestNormalFittingClass G ∧ (pExtension X p).mem G
  iso _ _ _ _ e h := ⟨fun F hF ↦ F.iso _ _ e (h.1 F hF), (pExtension X p).iso _ _ e h.2⟩

private theorem intermediate_soluble {X : GroupClass} (hx : IsFitting X) (p : ℕ) :
    IsSolubleFittingClass (intermediate X p) := by
  refine ⟨⟨?_, ?_⟩, fun _ _ _ h ↦ h.1 solubles solubles_normal⟩
  · intro G _ _ N hn h
    exact ⟨fun F hF ↦ hF.1.1.1 G N hn (h.1 F hF), (pExtension_fitting hx p).1 G N hn h.2⟩
  · intro G _ _ H K hn kn h k
    exact ⟨fun F hF ↦ hF.1.1.2 G H K hn kn (h.1 F hF) (k.1 F hF),
      (pExtension_fitting hx p).2 G H K hn kn h.2 k.2⟩

private theorem mem_pExtension {X : GroupClass} {G : Type} [Group G] (h : X.mem G) (p : ℕ) :
    (pExtension X p).mem G :=
  ⟨⊤, normal_top, X.iso _ _ Subgroup.topEquiv.symm h, fun _ ↦ ⟨0, trivial⟩⟩

private theorem primeWitness {X : GroupClass} (hx : IsFitting X) (ne : NonemptyFinite X)
    (hout : ∃ (G : Type) (_ : Group G) (_ : Finite G),
      InSmallestNormalFittingClass G ∧ ¬ X.mem G) :
    ∃ p, p.Prime ∧ ∃ (G : Type) (_ : Group G) (_ : Finite G),
      (intermediate X p).mem G ∧ ¬ X.mem G := by
  classical
  obtain ⟨K, _, _, hk⟩ := ne
  let P (n : ℕ) := ∃ (G : Type) (_ : Group G) (_ : Finite G),
    Nat.card G = n ∧ InSmallestNormalFittingClass G ∧ ¬ X.mem G
  obtain ⟨B, bg, bf, hb⟩ := hout
  have hex : ∃ n, P n := ⟨_, B, bg, bf, rfl, hb⟩
  obtain ⟨G, gg, gf, he, hg, hnot⟩ := Nat.find_spec hex
  have hnt : Nontrivial G := (subsingleton_or_nontrivial G).resolve_left
    (fun hs ↦ hnot (subsingleton_mem hx hk G))
  have hs : Group.IsSolvable G := hg solubles solubles_normal
  obtain ⟨M, hn, hp⟩ := primeIndex G
  have hm : Nat.card M < Nat.card G := by
    have hne : M ≠ ⊤ := fun ht ↦ hp.ne_one (ht ▸ index_top)
    simpa using (card_lt_of_lt hne.lt_top)
  have hsm : InSmallestNormalFittingClass M := fun F hF ↦ hF.1.1.1 G M hn (hg F hF)
  have hxm : X.mem M := by
    by_contra hmm
    exact (Nat.find_min hex (he ▸ hm)) ⟨M, _, inferInstance, rfl, hsm, hmm⟩
  refine ⟨M.index, hp, G, gg, gf, ⟨hg, M, hn, hxm, fun g ↦ ⟨1, ?_⟩⟩, hnot⟩
  simpa using M.pow_index_mem g

private abbrev T := Equiv.Perm (Fin 4)
private instance topSoluble : Group.IsSolvable T := Equiv.Perm.isSolvable (by simp)

open scoped commutatorElement

private theorem movingCommutator (p : ℕ) (hp : p.Prime) :
    ∃ a b : T, ⁅a, b⁆ ≠ 1 ∧ ∃ n : ℕ, n.Coprime p ∧ ⁅a, b⁆ ^ n = 1 := by
  by_cases h : p = 3
  · subst p
    exact ⟨Equiv.swap 0 1, Equiv.swap 0 2 * Equiv.swap 1 3, by decide, 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 0 1, Equiv.swap 0 2, by decide, 3,
      (Nat.coprime_primes (by decide) hp).mpr (Ne.symm h), by decide⟩

private instance coordinateNormal (G : Type) [Group G] (i : T) :
    (MonoidHom.mulSingle (fun _ : T ↦ G) i).range.Normal := by
  constructor
  rintro _ ⟨a, rfl⟩ f
  refine ⟨f i * a * (f i)⁻¹, ?_⟩
  ext j
  by_cases h : j = i <;> simp [h]

private def axis (G : Type) [Group G] (i : T) : G →* G ≀ᵣ T :=
  (base G T).comp (MonoidHom.mulSingle (fun _ : T ↦ G) i)

private theorem shift (G : Type) [Group G] (t : T) (a : G) :
    (RegularWreathProduct.inl t : G ≀ᵣ T) * axis G 1 a =
    axis G t a * RegularWreathProduct.inl t := by
  ext j <;> simp [axis, base, Pi.mulSingle_apply, inv_mul_eq_one, eq_comm]

private theorem commutator_le_pull (G : Type) [Group G] (R : Subgroup (G ≀ᵣ T)) [R.Normal]
    {t : T} (ht : t ≠ 1) (hm : RegularWreathProduct.inl t ∈ R) :
    commutator G ≤ R.comap (axis G 1) := by
  let q := QuotientGroup.mk' R
  have hq : q (RegularWreathProduct.inl t) = 1 := (QuotientGroup.eq_one_iff _).mpr hm
  have he (a : G) : q (axis G 1 a) = q (axis G t a) := by
    simpa only [map_mul, hq, one_mul, mul_one] using congrArg q (shift G t a)
  apply commutator_le.mpr
  intro a _ b _
  change axis G 1 ⁅a, b⁆ ∈ R
  apply (QuotientGroup.eq_one_iff _).mp
  change q (axis G 1 ⁅a, b⁆) = 1
  rw [map_commutatorElement, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm, he b]
  exact (((Pi.mulSingle_commute (f := fun _ : T ↦ G) ht.symm a b).map (base G T)).map q).eq

private theorem moving_mem_radical {X : GroupClass} (hx : IsFitting X) {p : ℕ} (hp : p.Prime)
    (G : Type) [Group G] [Finite G] (he : (pExtension X p).mem (commutator (G ≀ᵣ T))) :
    ∃ t : T, t ≠ 1 ∧ RegularWreathProduct.inl t ∈ radical X (G ≀ᵣ T) := by
  obtain ⟨a, b, hne, n, hcop, ha⟩ := movingCommutator p hp
  let i : T →* G ≀ᵣ T := RegularWreathProduct.inl
  let D := commutator (G ≀ᵣ T)
  let R := radical X (G ≀ᵣ T)
  let q := QuotientGroup.mk' R
  have hm : i ⁅a, b⁆ ∈ D := by
    rw [map_commutatorElement]
    exact commutator_mem_commutator (mem_top _) (mem_top _)
  obtain ⟨k, hk⟩ := pImage hx D he ⟨q (i ⁅a, b⁆), i ⁅a, b⁆, hm, rfl⟩
  have hk' : q (i ⁅a, b⁆) ^ p ^ k = 1 := congrArg Subtype.val hk
  have hn : q (i ⁅a, b⁆) ^ n = 1 := by rw [← map_pow, ← map_pow, ha, map_one, map_one]
  refine ⟨⁅a, b⁆, hne, (QuotientGroup.eq_one_iff _).mp ?_⟩
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hcop.pow_right k)
    (orderOf_dvd_of_pow_eq_one hn) (orderOf_dvd_of_pow_eq_one hk'))

private theorem derived_le_radical {X : GroupClass} (hx : IsFitting X)
    (ne : NonemptyFinite X) {p : ℕ} (hp : p.Prime)
    (hall : ∀ (H : Type) [Group H] [Finite H], InSmallestNormalFittingClass H →
      (pExtension X p).mem H) (G : Type) [Group G] [Finite G] [Group.IsSolvable G] :
    commutator G ≤ radical X G := by
  let R := radical X (G ≀ᵣ T)
  obtain ⟨t, ht, hm⟩ := moving_mem_radical hx hp G (hall _ (derived_mem _ (soluble_wreath G T)))
  have hbase := base_inj G T
  have hnorm : (base G T).range.Normal := base_normal G T
  have hb := mem_comap_embedding hx _ hbase (contains_rad hx ne (G ≀ᵣ T))
  have ha := mem_comap_embedding hx (MonoidHom.mulSingle (fun _ : T ↦ G) 1)
    (Pi.mulSingle_injective (M := fun _ : T ↦ G) 1) hb
  exact (commutator_le_pull G R ht hm).trans
    (le_radical (inferInstance : (R.comap (axis G 1)).Normal) ha)

private theorem nontrivial_derived : Nontrivial (commutator T) := by
  obtain ⟨a, b, hab, _⟩ := movingCommutator 2 (by decide)
  exact ⟨⟨⟨⁅a, b⁆, commutator_mem_commutator (mem_top _) (mem_top _)⟩, 1,
    fun h ↦ hab (congrArg Subtype.val h)⟩⟩

private theorem normal_of_derived {X : GroupClass} (hx : IsSolubleFittingClass X)
    (ne : NonemptyFinite X)
    (hd : ∀ (G : Type) [Group G] [Finite G] [Group.IsSolvable G], commutator G ≤ radical X G) :
    IsNormalFittingClass X := by
  have hc : Nontrivial (commutator T) := nontrivial_derived
  have hnt : Nontrivial (radical X T) :=
    (inclusion_injective (hd T)).nontrivial (β := radical X T)
  refine ⟨hx, ⟨radical X T, _, inferInstance, hnt, contains_rad hx.1 ne T⟩, ?_⟩
  intro G _ _ _ R _ hr hmax
  have hle : radical X G ≤ R := sSup_le fun N hN ↦ hmax N hN.1 hN.2
  refine ⟨le_top, hr, fun W hw _ hW ↦ hw.not_ge (hmax W ?_ hW)⟩
  exact Subgroup.Normal.of_commutator_le G ((hd G).trans (hle.trans hw.le))

private def trivialClass : GroupClass where
  mem G _ := Subsingleton G
  iso _ _ _ _ e _hs := e.symm.injective.subsingleton

private theorem trivial_soluble : IsSolubleFittingClass trivialClass := by
  refine ⟨⟨fun G _ _ N _ h ↦ ?_, ?_⟩, fun G _ _ h ↦ ?_⟩
  · have hs : Subsingleton G := h
    exact N.subtype_injective.subsingleton
  · intro G _ _ H K _ _ hh hk
    have hsh : Subsingleton H := hh
    have hsk : Subsingleton K := hk
    have hH : H = ⊥ := H.eq_bot_of_subsingleton
    have hK : K = ⊥ := K.eq_bot_of_subsingleton
    change Subsingleton ↥(H ⊔ K)
    rw [hH, hK, sup_idem]
    exact (inferInstance : Subsingleton (⊥ : Subgroup G))
  · have hs : Subsingleton G := h
    exact (inferInstance : Group.IsSolvable G)

/--
Resolved false: the Kourovka Archive answers 9.18 "No, there are no such classes", citing Vorob'ev:
no Fitting class is maximal in the smallest normal Fitting class `𝔖_*`. Source: E. I. Khukhro and V.
D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue,
arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 9.18 (H. Lausch); resolution: N. T.
Vorob'ev, Dokl. Akad. Nauk Belorus. SSR 35 (1991), no. 6, 485-487 (Russian), Kourovka Archive of
Solved Problems, Problem 9.18: No, there are no such classes, https://arxiv.org/abs/1401.0300v49.
-/
public theorem existsMaximalFittingSubclass_refuted : ¬ existsMaximalFittingSubclass := by
  rintro ⟨X, hx, hsub, hout, hmax⟩
  classical
  -- The frozen definition allows the empty Fitting class. Rule it out before taking a least group.
  have hxne : NonemptyFinite X := by
    by_contra he
    have empty (K : Type) [Group K] [Finite K] (hk : X.mem K) := he ⟨K, _, inferInstance, hk⟩
    have htriv (G : Type) [Group G] [Finite G] (hG : trivialClass.mem G) :
        InSmallestNormalFittingClass G := by
      have hs : Subsingleton G := hG
      intro F hF
      obtain ⟨K, _, _, _, hk⟩ := hF.2.1
      exact subsingleton_mem hF.1.1 hk G
    rcases hmax trivialClass trivial_soluble (fun K _ _ hk ↦ (empty K hk).elim) htriv
      with hleft | hright
    · exact empty PUnit (hleft PUnit (inferInstance : Subsingleton PUnit))
    · have hs : Subsingleton (commutator T) := hright _ (derived_mem T topSoluble)
      exact not_nontrivial_iff_subsingleton.mpr hs nontrivial_derived
  obtain ⟨p, hp, G, _, _, hg, hnot⟩ := primeWitness hx.1 hxne hout
  rcases hmax (intermediate X p) (intermediate_soluble hx.1 p)
      (fun H _ _ hh ↦ ⟨hsub H hh, mem_pExtension hh p⟩) (fun _ _ _ hh ↦ hh.1) with h | h
  · exact hnot (h G hg)
  · have hn := normal_of_derived hx hxne
      (derived_le_radical hx.1 hxne hp (fun H _ _ hh ↦ (h H hh).2))
    exact hnot (hg.1 X hn)

end MathlibExt.GroupTheory.SmallestNormalFittingClassMaximalKourovka9Problem18Wanted
