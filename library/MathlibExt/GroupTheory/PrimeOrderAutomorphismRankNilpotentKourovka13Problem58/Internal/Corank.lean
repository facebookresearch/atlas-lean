/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PrimeOrderAutomorphismRankNilpotentKourovka13Problem58.Internal.Rank
public import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Schreier

/-!
# Coranks, automorphisms of coprime order and iterated commutators

`Corank.Cost X d` means that for every homomorphism from a group `H` to `G`, the preimage of `X`
together with at most `d` elements generates `H`. In a finite group of prime power order, a normal
subgroup of bounded class and corank can be replaced by a characteristic one
(`Corank.characteristic_good`). The file also covers the fixed points of an automorphism of coprime
order in subgroups and quotients, iterated commutators with a subgroup (`actSeries`), and ranks in
finite groups of prime power order.
-/

namespace MathlibExt.GroupTheory.PrimeOrderAutomorphism.Internal

open MathlibExt.GroupTheory.PrimeOrderAutomorphismRankNilpotentKourovka13Problem58Wanted
  (RankLE fixedSubgroup)

open Subgroup

open scoped commutatorElement

variable {G H : Type} [Group G] [Group H] {p r c d : ℕ}

namespace Corank

/-! ### Corank of a subgroup, and characteristic subgroups of bounded corank -/

/-- For every homomorphism to `G`, the preimage of `X` and at most `d` additional elements generate
the domain. -/
@[expose] public def Cost (X : Subgroup G) (d : ℕ) : Prop :=
  ∀ (H : Type) [Group H] (e : H →* G), ∃ s : Finset H, s.card ≤ d ∧
    closure (s : Set H) ⊔ X.comap e = ⊤

/-- In a finite group, a normal subgroup has corank at most `d` if its quotient has rank `≤ d`. -/
public lemma cost_of_rank [Finite G] (X : Subgroup G) [X.Normal] (h : RankLE (G ⧸ X) d) :
    Cost X d := by
  classical
  intro A _ e
  let f := (QuotientGroup.mk' X).comp e
  obtain ⟨s, hs, hgen⟩ := h f.range ((Group.fg_iff_subgroup_fg _).mp inferInstance)
  have hsub : ∀ a : s, a.val ∈ f.range := fun a => hgen ▸ subset_closure a.property
  choose z hz using fun a : s => (MonoidHom.mem_range.mp (hsub a))
  let t := Finset.univ.image z
  refine ⟨t, Finset.card_image_le.trans (by simpa using hs), ?_⟩
  have hmap : f.range ≤ (closure (t : Set A)).map f := by
    rw [← hgen, MonoidHom.map_closure]
    refine closure_mono fun x hx => ⟨z ⟨x, hx⟩, ?_, hz _⟩
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hk : X.comap e = f.ker := by
    ext x
    exact (QuotientGroup.eq_one_iff (N := X) (e x)).symm
  rw [hk, ← comap_map_eq]
  exact top_unique fun x _ => hmap (show f x ∈ f.range from ⟨x, rfl⟩)

/-- The quotient by a normal subgroup of corank at most `d` has rank at most `d`. -/
public lemma rank_of_cost {X : Subgroup G} [X.Normal] (h : Cost X d) :
    RankLE (G ⧸ X) d := by
  classical
  intro K hK
  let q := QuotientGroup.mk' X
  let A := K.comap q
  let f := q.comp A.subtype
  obtain ⟨s, hs, hgen⟩ := h _ A.subtype
  refine ⟨s.image f, Finset.card_image_le.trans hs, ?_⟩
  have hk : X.comap A.subtype = f.ker := by
    ext x
    exact (QuotientGroup.eq_one_iff (N := X) (A.subtype x)).symm
  have ha := congrArg (Subgroup.map f) hgen
  rw [hk, Subgroup.map_sup, (Subgroup.map_eq_bot_iff _).mpr le_rfl, sup_bot_eq,
    Subgroup.map_top, MonoidHom.range_comp, range_subtype,
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective X)] at ha
  rw [Finset.coe_image, ← MonoidHom.map_closure]
  exact ha

private lemma sum_gens (B U : Subgroup G) (V : Subgroup B) (s : Finset G) (t : Finset B)
    (hs : s.card ≤ d) (ht : t.card ≤ r) (hgen : closure (s : Set G) ⊔ B = ⊤)
    (hgen' : closure (t : Set B) ⊔ V = ⊤) (hv : V.map B.subtype ≤ U) :
    ∃ z : Finset G, z.card ≤ d + r ∧ closure (z : Set G) ⊔ U = ⊤ := by
  classical
  have ha := congrArg (Subgroup.map B.subtype) hgen'
  rw [Subgroup.map_sup, Subgroup.map_top, range_subtype, MonoidHom.map_closure] at ha
  refine ⟨s ∪ t.image B.subtype, (Finset.card_union_le _ _).trans
    (Nat.add_le_add hs (Finset.card_image_le.trans ht)), ?_⟩
  rw [Finset.coe_union, closure_union, Finset.coe_image, sup_assoc]
  exact top_unique (hgen.ge.trans (sup_le_sup le_rfl (ha.ge.trans (sup_le_sup le_rfl hv))))

/-- Corank bounds add along a chain of two subgroups. -/
public lemma extend {X : Subgroup G} {D : Subgroup X} (h : Cost X d) (k : Cost D r) :
    Cost (D.map X.subtype) (d + r) := by
  intro A _ e
  obtain ⟨s, hs, hgen⟩ := h A e
  let B := X.comap e
  let f : B →* X := (e.comp B.subtype).codRestrict X (fun x => x.property)
  obtain ⟨t, ht, hgen'⟩ := k B f
  refine sum_gens B _ (D.comap f) s t hs ht hgen hgen' ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨f x, hx, rfl⟩

/-- A subgroup that contains one of corank at most `d` has corank at most `d`. -/
public lemma Cost.mono {X Y : Subgroup G} (h : Cost X d) (hle : X ≤ Y) : Cost Y d := by
  intro A _ e
  obtain ⟨s, hs, hgen⟩ := h A e
  exact ⟨s, hs, top_unique (hgen ▸ sup_le_sup_left (Subgroup.comap_mono hle) _)⟩

/-- The preimage of a subgroup of corank at most `d` has corank at most `d`. -/
public lemma Cost.comap {X : Subgroup G} (h : Cost X d) (f : H →* G) : Cost (X.comap f) d :=
  fun _ _ e => h _ (f.comp e)

/-- Corank bounds add for the intersection of two subgroups. -/
public lemma Cost.inf {X Y : Subgroup G} (h : Cost X d) (k : Cost Y r) : Cost (X ⊓ Y) (d + r) := by
  apply (extend h (k.comap X.subtype)).mono
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x.property, hx⟩

private lemma Cost.map {X : Subgroup G} (h : Cost X d) (φ : G ≃* G) :
    Cost (X.map φ.toMonoidHom) d := by
  apply (h.comap φ.symm.toMonoidHom).mono
  exact fun x hx => ⟨φ.symm x, hx, φ.apply_symm_apply x⟩

variable {q : ℕ} [hq : Fact q.Prime]

include hq in
/-- In a finite `q`-group, a normal subgroup of corank at most `d` has index at most `q ^ d` modulo
the Frattini subgroup. -/
private lemma frattini_index [Finite G] (hG : IsPGroup q G) {K : Subgroup G} [K.Normal]
    (h : Cost K d) : (K ⊔ frattini G).index ≤ q ^ d := by
  let M := K ⊔ frattini G
  let e := QuotientGroup.mk' M
  have := hG.isNilpotent
  have hpow (x : G) : x ^ q ∈ frattini G := by
    simp only [frattini, Order.radical, Subgroup.mem_iInf]
    intro D hD
    have : D.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom D hD
    rw [← hG.isCoatom_iff_index_eq_prime.mp hD]
    exact D.pow_index_mem x
  have hcomm (x y : G) : x / y ∈ frattini G ↔ ∀ D : Subgroup G, IsCoatom D → x / y ∈ D := by
    simp only [frattini, Order.radical, Subgroup.mem_iInf, Set.mem_ofPred_eq]
  have hab (x y : G) : e x * e y = e y * e x := by
    rw [← map_mul, ← map_mul, ← div_eq_one, ← map_div]
    apply (QuotientGroup.eq_one_iff _).mpr
    apply (show frattini G ≤ M from le_sup_right)
    rw [hcomm]
    intro D hD
    have : D.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom D hD
    have : IsCyclic (G ⧸ D) := isCyclic_of_prime_card (p := q)
      ((index_eq_card D).symm.trans (hG.isCoatom_iff_index_eq_prime.mp hD))
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' D (_ / _) = 1
    rw [map_div, div_eq_one, map_mul, map_mul, mul_comm']
  let _ : CommGroup (G ⧸ M) := { (inferInstance : Group (G ⧸ M)) with
    mul_comm := by
      intro x y
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective M x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective M y
      exact hab a b }
  have he (x : G ⧸ M) : x ^ q = 1 := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective M x
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr ((show frattini G ≤ M from le_sup_right) (hpow x))
  have hr := rankLE_iff.mp (rank_of_cost (h.mono (show K ≤ M from le_sup_left))) ⊤
  have hr' := (Group.rank_congr (Subgroup.topEquiv (G := G ⧸ M)).symm).le.trans hr
  rw [index_eq_card]
  exact (Nat.le_of_dvd (pow_pos hq.out.pos _) (card_dvd_exponent_pow_rank' _ he)).trans
    (Nat.pow_le_pow_right hq.out.pos hr')

include hq in
private lemma growth [Finite G] (hG : IsPGroup q G) {K L : Subgroup G} (hlt : K < L) :
    Nat.card K * q ≤ Nat.card L := by
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp (hG.to_subgroup K)
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp (hG.to_subgroup L)
  have hh := card_lt_of_lt hlt
  rw [ha, hb] at hh
  rw [ha, hb, ← pow_succ]
  exact Nat.pow_le_pow_right hq.out.pos ((pow_lt_pow_iff_right₀ hq.out.one_lt).mp hh)

/-- The subgroup generated by the images of `K` under all automorphisms. -/
private def hull (K : Subgroup G) := ⨆ φ : G ≃* G, K.map φ.toMonoidHom

private lemma map_le_hull (K : Subgroup G) (φ : G ≃* G) : K.map φ.toMonoidHom ≤ hull K :=
  le_iSup (fun φ : G ≃* G => K.map φ.toMonoidHom) φ

private lemma le_hull (K : Subgroup G) : K ≤ hull K := by
  simpa using map_le_hull K (MulEquiv.refl G)

private lemma hull_mono {K L : Subgroup G} (h : K ≤ L) : hull K ≤ hull L :=
  iSup_le fun φ => (Subgroup.map_mono h).trans (map_le_hull L φ)

private instance instCharacteristicHull (K : Subgroup G) : (hull K).Characteristic := by
  apply characteristic_iff_map_le.mpr
  intro φ
  rw [Subgroup.map_le_iff_le_comap]
  apply iSup_le
  intro ψ
  rw [← Subgroup.map_le_iff_le_comap, Subgroup.map_map]
  exact map_le_hull K (ψ.trans φ)

/-- Properties of subgroups kept by smaller subgroups, joins and automorphic images. -/
private structure Stable (P : Subgroup G → Prop) : Prop where
  mono : ∀ {X Y}, X ≤ Y → P Y → P X
  join : ∀ {X Y}, P X → P Y → P (X ⊔ Y)
  equiv : ∀ {X}, P X → ∀ φ : G ≃* G, P (X.map φ.toMonoidHom)

private lemma Stable.commuting {P : Subgroup G → Prop} (s : Stable P) (T : Subgroup G)
    [T.Characteristic] : Stable (fun X : Subgroup G => P ⁅X, T⁆) where
  mono h := s.mono (commutator_mono h le_rfl)
  join := by
    intro X Y hx hy
    rw [commutator_sup_right]
    exact s.join hx hy
  equiv := by
    intro X hx φ
    have h := s.equiv hx φ
    rwa [map_commutator, characteristic_iff_map_eq.mp (inferInstance : T.Characteristic) φ] at h

private lemma Stable.on_hull [Finite G] {P : Subgroup G → Prop} (s : Stable P) {X : Subgroup G}
    (hx : P X) : P (hull X) := by
  classical
  let _ := Fintype.ofFinite (G ≃* G)
  let f := fun φ : G ≃* G => X.map φ.toMonoidHom
  have aux (t : Finset (G ≃* G)) : P (t.sup f) := by
    induction t using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact s.mono bot_le hx
    | @insert a t ha ih => rw [Finset.sup_insert]; exact s.join (s.equiv hx a) ih
  apply s.mono _ (aux Finset.univ)
  exact iSup_le fun φ => Finset.le_sup (f := f) (Finset.mem_univ φ)

/-- A bound for the corank may be increased. -/
public lemma Cost.weaken {K : Subgroup G} (h : Cost K r) (hle : r ≤ d) : Cost K d := by
  intro A _ e
  obtain ⟨s, hs, hgen⟩ := h A e
  exact ⟨s, hs.trans hle, hgen⟩

include hq in
/-- In a finite `q`-group, for normal `K` of corank at most `d` and stable `P` holding on
`K.lowerCentralSeries (m + 1)`, there is a normal `R ≤ K` of corank at most `d + d * d` with
`P ⁅R.lowerCentralSeries m, hull K⁆`. -/
private lemma compress [Finite G] (hG : IsPGroup q G) (K : Subgroup G) [K.Normal]
    (hK : Cost K d) {P : Subgroup G → Prop} (s : Stable P) (m : ℕ)
    (h : P (K.lowerCentralSeries (m + 1))) :
    ∃ R : Subgroup G, R.Normal ∧ R ≤ K ∧ Cost R (d + d * d) ∧
      P ⁅R.lowerCentralSeries m, hull K⁆ := by
  let T := hull K
  let W := fun D : Subgroup G => D.subgroupOf T ⊔ frattini T
  have wg (D : Subgroup G) (hd : D ≤ T) (hne : D ≠ T) :
      ∃ φ : G ≃* G, W D < W (D ⊔ K.map φ.toMonoidHom) := by
    by_contra! hh
    have ht : T ≤ (W D).map T.subtype := by
      apply iSup_le
      intro φ
      let L := D ⊔ K.map φ.toMonoidHom
      have hwl : W D ≤ W L := sup_le_sup (Subgroup.comap_mono le_sup_left) le_rfl
      have hw : W L ≤ W D := by
        by_contra hn
        exact hh φ (lt_of_le_not_ge hwl hn)
      have hl : L ≤ T := sup_le hd (map_le_hull K φ)
      have hl' : L ≤ (W D).map T.subtype := by
        have ha : L.subgroupOf T ≤ W D := le_trans le_sup_left hw
        exact (map_subgroupOf_eq_of_le hl).ge.trans (Subgroup.map_mono ha)
      exact le_sup_right.trans hl'
    have he : W D = ⊤ := by
      rw [← map_subtype_inj, Subgroup.map_top, range_subtype]
      exact le_antisymm (by rintro _ ⟨x, _, rfl⟩; exact x.property) ht
    have htop : D.subgroupOf T = ⊤ := frattini_nongenerating he
    apply hne
    rw [← map_subgroupOf_eq_of_le hd, htop, Subgroup.map_top, range_subtype]
  have aux (n e : ℕ) (D R : Subgroup G) (hr : R.Normal) (hrk : R ≤ K)
      (hd : D ≤ T) (he : Nat.card T ≤ Nat.card (W D) * q ^ n)
      (hcost : Cost R e) (hp : P ⁅R.lowerCentralSeries m, D⁆) :
      ∃ R' : Subgroup G, R'.Normal ∧ R' ≤ K ∧ Cost R' (e + d * n) ∧
        P ⁅R'.lowerCentralSeries m, T⁆ := by
    induction n generalizing D R e with
    | zero =>
      have ht : W D = ⊤ := eq_of_le_of_card_ge le_top (by simpa using he)
      have hd' : D.subgroupOf T = ⊤ := frattini_nongenerating ht
      have hdt : D = T := by
        rw [← map_subgroupOf_eq_of_le hd, hd', Subgroup.map_top, range_subtype]
      exact ⟨R, hr, hrk, by simpa using hcost, hdt ▸ hp⟩
    | succ n ih =>
      by_cases ht : D = T
      · exact ⟨R, hr, hrk, hcost.weaken (Nat.le_add_right _ _), ht ▸ hp⟩
      obtain ⟨φ, hw⟩ := wg D hd ht
      let L := K.map φ.toMonoidHom
      have hl : L.Normal := Normal.map (inferInstance : K.Normal) _ φ.surjective
      have hsize : Nat.card T ≤ Nat.card (W (D ⊔ L)) * q ^ n := by
        rw [pow_succ', ← mul_assoc] at he
        exact he.trans (Nat.mul_le_mul_right _ (growth (hG.to_subgroup T) hw))
      have hp' : P ⁅(R ⊓ L).lowerCentralSeries m, D ⊔ L⁆ := by
        have hnorm : (R ⊓ L).lowerCentralSeries m |>.Normal := by infer_instance
        rw [commutator_sup_left]
        apply s.join (s.mono (commutator_mono (lowerCentralSeries_mono m inf_le_left) le_rfl) hp)
        have hh := s.equiv h φ
        rw [map_lowerCentralSeries, lowerCentralSeries_succ] at hh
        exact s.mono (commutator_mono (lowerCentralSeries_mono m inf_le_right) le_rfl) hh
      rw [Nat.mul_succ, add_comm (d * n), ← add_assoc]
      exact ih (e + d) (D ⊔ L) (R ⊓ L) inferInstance (inf_le_left.trans hrk)
        (sup_le hd (map_le_hull K φ)) hsize (hcost.inf (hK.map φ)) hp'
  refine aux d d K K inferInstance le_rfl (le_hull K) ?_ hK h
  have hi : (W K).index ≤ q ^ d := frattini_index (hG.to_subgroup T) (hK.comap T.subtype)
  exact (W K).card_mul_index.ge.trans (Nat.mul_le_mul_left _ hi)

/-- The corank bound in `characteristic_good` for class and quotient-rank bounds `c` and `d`. -/
@[expose] public def enlarge : ℕ → ℕ → ℕ
  | 0, d => d
  | n + 1, d => enlarge n (d + d * d)

include hq in
private theorem characteristic [Finite G] (hG : IsPGroup q G) (K : Subgroup G) [K.Normal]
    (hK : Cost K d) {P : Subgroup G → Prop} (s : Stable P)
    (h : P (K.lowerCentralSeries c)) :
    ∃ R : Subgroup G, R.Characteristic ∧ R ≤ hull K ∧ Cost R (enlarge c d) ∧
      P (R.lowerCentralSeries c) := by
  induction c generalizing d P K with
  | zero => exact ⟨hull K, inferInstance, le_rfl, hK.mono (le_hull K), s.on_hull h⟩
  | succ n ih =>
    obtain ⟨D, hn, hd, hcost, hp⟩ := compress hG K hK s n h
    obtain ⟨R, hR, hr, hcost', hp'⟩ := ih D hcost (s.commuting (hull K)) hp
    refine ⟨R, hR, hr.trans (hull_mono hd), hcost', ?_⟩
    rw [lowerCentralSeries_succ]
    exact s.mono (commutator_mono le_rfl (hr.trans (hull_mono hd))) hp'

include hq in
/-- In a finite `q`-group satisfying `NilpotentByRankLE G c d`, there is a characteristic subgroup
of class at most `c` and corank at most `enlarge c d`. -/
public theorem characteristic_good [Finite G] (hG : IsPGroup q G) (h : NilpotentByRankLE G c d) :
    ∃ R : Subgroup G, R.Characteristic ∧ Cost R (enlarge c d) ∧ R.lowerCentralSeries c = ⊥ := by
  obtain ⟨K, hn, hcl, hr⟩ := h
  have hK : K.lowerCentralSeries c = ⊥ := by
    rw [← top_subtype_lowerCentralSeries,
      lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mpr hcl, Subgroup.map_bot]
  have hs : Stable (fun X : Subgroup G => X = ⊥) := by
    constructor
    · intro X Y hl hy; exact bot_unique (hy ▸ hl)
    · intro X Y hx hy; simp [hx, hy]
    · intro X hx φ; rw [hx, Subgroup.map_bot]
  obtain ⟨R, hR, _, hcost, hbot⟩ := characteristic hG K (cost_of_rank K hr) hs hK
  exact ⟨R, hR, hcost, hbot⟩

include hq in
/-- In a finite `q`-group `G`, if `H` is normal, `G ⧸ H` has rank at most `r` and
`NilpotentByRankLE H c d` holds, then `NilpotentByRankLE G c (r + enlarge c d)` holds. -/
public theorem liftGood [Finite G] (hG : IsPGroup q G) (H : Subgroup G) [H.Normal]
    (hr : RankLE (G ⧸ H) r) (h : NilpotentByRankLE H c d) :
    NilpotentByRankLE G c (r + enlarge c d) := by
  obtain ⟨K, hk, hcost, hcl⟩ := characteristic_good (hG.to_subgroup H) h
  let N := K.map H.subtype
  refine ⟨N, inferInstance, ?_, rank_of_cost (extend (cost_of_rank H hr) hcost)⟩
  rw [← lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top, ← map_subtype_inj,
    top_subtype_lowerCentralSeries, Subgroup.map_bot]
  unfold N
  rw [← map_lowerCentralSeries, hcl, Subgroup.map_bot]

end Corank

/-! ### Fixed points of an automorphism of coprime order in subgroups and quotients -/

/-- The subgroup generated by the elements `x / φ x`. -/
@[expose] public def moved (φ : G ≃* G) := closure (Set.range fun x : G => x / φ x)

/-- The elements `x / φ x` lie in `moved φ`. -/
public lemma mem_moved (φ : G ≃* G) (x : G) : x / φ x ∈ moved φ := subset_closure ⟨x, rfl⟩

/-- If the identity automorphism has `moved φ = ⊤`, the group is trivial. -/
public lemma bot_eq_top_of_moved {φ : G ≃* G} (h : orderOf φ = 1) (hm : moved φ = ⊤) :
    (⊥ : Subgroup G) = ⊤ := by
  rw [← hm, orderOf_eq_one_iff.mp h]
  refine (bot_unique ((Subgroup.closure_le _).mpr ?_)).symm
  rintro _ ⟨x, rfl⟩
  exact Subgroup.mem_bot.mpr (div_self' x)

/-- The subgroup `moved φ` is normal. -/
public instance instNormalMoved (φ : G ≃* G) : (moved φ).Normal where
  conj_mem x hx g := by
    have hle : moved φ ≤ (moved φ).comap (MulAut.conj g).toMonoidHom := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨y, rfl⟩
      change g * (y / φ y) * g⁻¹ ∈ moved φ
      have he : g * (y / φ y) * g⁻¹ = (g * y / φ (g * y)) / (g / φ g) := by
        rw [map_mul, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
          mul_inv_rev, mul_inv_rev, inv_inv]
        simp [mul_assoc]
      rw [he]
      exact (moved φ).div_mem (mem_moved φ _) (mem_moved φ _)
    exact hle hx

/-- The subgroup `moved φ` is invariant under `φ`. -/
public lemma moved_stable (φ : G ≃* G) : (moved φ).map φ.toMonoidHom = moved φ := by
  unfold moved
  rw [MonoidHom.map_closure]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨φ x, (map_div φ x (φ x)).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨_, ⟨φ.symm x, rfl⟩, ?_⟩
    simp

/-- For distinct primes `p` and `q`, in a finite `q`-group with `φ ^ p = 1`, every `φ`-stable coset
of a normal subgroup contains a fixed point. -/
public lemma fixed_fiber {q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [Finite G]
    (hG : IsPGroup q G) (hne : q ≠ p) (φ : G ≃* G) (he : φ ^ p = 1)
    (N : Subgroup G) [N.Normal] (y : G ⧸ N)
    (hy : ∀ x : G, QuotientGroup.mk' N (φ x) = y ↔ QuotientGroup.mk' N x = y) :
    ∃ x : fixedSubgroup φ, QuotientGroup.mk' N x = y := by
  let e := QuotientGroup.mk' N
  let U : Subgroup (G ≃* G) :=
    { carrier := {a | ∀ x : G, e (a x) = y ↔ e x = y}
      one_mem' := fun _ => Iff.rfl
      mul_mem' := fun {a b} ha hb x => (ha (b x)).trans (hb x)
      inv_mem' := fun {a} ha x => (ha (a.symm x)).symm.trans (by rw [MulEquiv.apply_symm_apply]) }
  have hle : zpowers φ ≤ U := zpowers_le.mpr hy
  let S : SubMulAction (zpowers φ) G :=
    { carrier := QuotientGroup.mk ⁻¹' ({y} : Set (G ⧸ N))
      smul_mem' := fun a {x} hx => (hle a.property x).mpr hx }
  have hsize : Nat.card S = Nat.card N := by
    change Nat.card (QuotientGroup.mk ⁻¹' ({y} : Set (G ⧸ N))) = _
    rw [QuotientGroup.card_preimage_mk]
    simp
  have hact : IsPGroup p (zpowers φ) := IsPGroup.of_card_dvd_pow (n := 1) (by
    rw [Nat.card_zpowers, pow_one]
    exact orderOf_dvd_of_pow_eq_one he)
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hG.to_subgroup N)
  have hnd : ¬ p ∣ Nat.card S := by
    rw [hsize, hn]
    exact fun h =>
      hne ((Nat.prime_dvd_prime_iff_eq hp.out hq.out).mp (hp.out.dvd_of_dvd_pow h)).symm
  obtain ⟨x, hx⟩ := hact.nonempty_fixed_point_of_prime_not_dvd_card S hnd
  exact ⟨⟨x, congrArg (fun a : S => a.val) (MulAction.mem_fixedPoints.mp hx ⟨φ, mem_zpowers φ⟩)⟩,
    x.property⟩

/-- For distinct primes `p` and `q`, in a finite `q`-group with `φ ^ p = 1`, if `N` is normal and
`x / φ x ∈ N` for every `x`, each coset of `N` contains a fixed point. -/
public lemma fixed_lift {q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [Finite G]
    (hG : IsPGroup q G) (hne : q ≠ p) (φ : G ≃* G) (he : φ ^ p = 1)
    (N : Subgroup G) [N.Normal] (hN : ∀ x : G, x / φ x ∈ N) :
    Function.Surjective ((QuotientGroup.mk' N).comp (fixedSubgroup φ).subtype) := by
  intro y
  apply fixed_fiber hG hne φ he N y
  intro x
  have hh : QuotientGroup.mk' N (φ x) = QuotientGroup.mk' N x := by
    symm
    rw [← div_eq_one, ← map_div]
    exact (QuotientGroup.eq_one_iff _).mpr (hN x)
  rw [hh]

/-- For distinct primes `p` and `q`, in a finite `q`-group with `φ ^ p = 1`, the automorphism `ψ`
induced modulo a `φ`-invariant normal subgroup `N` satisfies `ψ ^ p = 1`, and the fixed points of
`φ` map onto those of `ψ`. -/
public lemma quotient_fixed {q : ℕ} [Fact p.Prime] [Fact q.Prime] [Finite G] {φ : G ≃* G}
    (hG : IsPGroup q G) (hne : q ≠ p) (he : φ ^ p = 1) (N : Subgroup G) [N.Normal]
    (hN : N.map φ.toMonoidHom = N) :
    ∃ ψ : (G ⧸ N) ≃* (G ⧸ N), ψ ^ p = 1 ∧
      (∀ x, ψ (QuotientGroup.mk' N x) = QuotientGroup.mk' N (φ x)) ∧
      ∃ f : fixedSubgroup φ →* fixedSubgroup ψ, Function.Surjective f ∧
        ∀ x, (f x).val = QuotientGroup.mk' N x.val := by
  obtain ⟨ψ, hψ, heq⟩ := quotientPower φ he N hN
  let e := QuotientGroup.mk' N
  have mem (x : fixedSubgroup φ) : e x ∈ fixedSubgroup ψ := by
    change ψ (e x) = e x
    rw [heq, show φ x.val = x.val from x.property]
  refine ⟨ψ, hψ, heq, (e.comp (fixedSubgroup φ).subtype).codRestrict (fixedSubgroup ψ) mem,
    fun y => ?_, fun _ => rfl⟩
  have hh (x : G) : e (φ x) = y.val ↔ e x = y.val := by
    rw [← heq]
    have ht := ψ.injective.eq_iff (a := e x) (b := y.val)
    rwa [show ψ y.val = y.val from y.property] at ht
  obtain ⟨x, hx⟩ := fixed_fiber hG hne φ he N y.val hh
  exact ⟨x, Subtype.ext hx⟩

/-- For distinct primes `p` and `q`, in a finite `q`-group with `φ ^ p = 1`, `moved φ = ⊤` and
fixed-subgroup rank at most `r`, the automorphism `ψ` induced modulo a `φ`-invariant normal
subgroup satisfies `ψ ^ p = 1`, `moved ψ = ⊤` and the same fixed-subgroup rank bound. -/
public lemma quotient_automorphism {q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] [Finite G]
    (hG : IsPGroup q G) (hne : q ≠ p) (φ : G ≃* G) (he : φ ^ p = 1) (hm : moved φ = ⊤)
    (hr : RankLE (fixedSubgroup φ) r) (N : Subgroup G) [N.Normal]
    (hN : N.map φ.toMonoidHom = N) :
    ∃ ψ : (G ⧸ N) ≃* (G ⧸ N), ψ ^ p = 1 ∧ moved ψ = ⊤ ∧ RankLE (fixedSubgroup ψ) r ∧
      ∀ x, ψ (QuotientGroup.mk' N x) = QuotientGroup.mk' N (φ x) := by
  obtain ⟨ψ, hψ, heq, f, hf, _⟩ := quotient_fixed hG hne he N hN
  refine ⟨ψ, hψ, ?_, rankLE_surj f hf hr, heq⟩
  have ha : (moved φ).map (QuotientGroup.mk' N) ≤ moved ψ := by
    rw [Subgroup.map_le_iff_le_comap]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    change QuotientGroup.mk' N (x / φ x) ∈ moved ψ
    rw [map_div, ← heq]
    exact mem_moved ψ _
  rw [hm, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)] at ha
  exact top_unique ha

/-- If fixed points cover `G ⧸ moved φ`, the restriction `ψ` to `moved φ` has `moved ψ = ⊤`. -/
public lemma moved_again (φ : G ≃* G) (ψ : moved φ ≃* moved φ)
    (hψ : ∀ x : moved φ, (ψ x : G) = φ x)
    (hs : Function.Surjective ((QuotientGroup.mk' (moved φ)).comp (fixedSubgroup φ).subtype)) :
    moved ψ = ⊤ := by
  rw [← map_subtype_inj, Subgroup.map_top, range_subtype]
  refine le_antisymm (by rintro _ ⟨x, _, rfl⟩; exact x.property) ?_
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨x, rfl⟩
  let e := QuotientGroup.mk' (moved φ)
  obtain ⟨z, hz⟩ := hs (e x)
  have ht : x / z.val ∈ moved φ := by
    rw [← QuotientGroup.eq_one_iff]
    change e (x / z.val) = 1
    rw [map_div, div_eq_one]
    exact hz.symm
  let t : moved φ := ⟨_, ht⟩
  refine ⟨_, mem_moved ψ t, ?_⟩
  change t.val / (ψ t).val = x / φ x
  rw [hψ, show t.val = x / z.val from rfl, map_div, show φ z.val = z.val from z.property,
    div_div_div_cancel_right]

/-- The iterated commutator `⁅⁅A, K⁆, …, K⁆` with `n` entries `K`. -/
@[expose] public def actSeries (A K : Subgroup G) : ℕ → Subgroup G
  | 0 => A
  | n + 1 => ⁅actSeries A K n, K⁆

namespace IteratedAction

/-! ### Iterated commutators with a normal subgroup -/

variable {A B K L : Subgroup G}

/-- Iterated commutators of normal subgroups are normal. -/
public instance instNormalActSeries [A.Normal] [K.Normal] (n : ℕ) : (actSeries A K n).Normal := by
  induction n with
  | zero => exact inferInstanceAs A.Normal
  | succ n ih => rw [actSeries]; infer_instance

/-- Iterated commutators are monotone in both subgroups. -/
public lemma mono (h : A ≤ B) (k : K ≤ L) (n : ℕ) : actSeries A K n ≤ actSeries B L n := by
  induction n with
  | zero => exact h
  | succ n ih => exact commutator_mono ih k

/-- Commutators with `m + n` entries are `n` further commutators after the first `m`. -/
public lemma add (A K : Subgroup G) (m n : ℕ) :
    actSeries A K (m + n) = actSeries (actSeries A K m) K n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.add_succ, actSeries, actSeries, ih]

/-- The lower central series of a subgroup, as iterated commutators. -/
public lemma lcs (K : Subgroup G) (n : ℕ) : K.lowerCentralSeries n = actSeries K K n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [lowerCentralSeries_succ, actSeries, ih]

private lemma rotate {X Y Z T : Subgroup G} [T.Normal] (h1 : ⁅⁅Y, Z⁆, X⁆ ≤ T)
    (h2 : ⁅⁅Z, X⁆, Y⁆ ≤ T) : ⁅⁅X, Y⁆, Z⁆ ≤ T := by
  let e := QuotientGroup.mk' T
  have h (U : Subgroup G) : U ≤ T ↔ U.map e = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  rw [h, map_commutator, map_commutator] at h1 h2 ⊢
  exact commutator_commutator_eq_bot_of_rotate h1 h2

/-- For normal subgroups `K` and `A`, `⁅K.lowerCentralSeries n, A⁆ ≤ actSeries A K (n + 1)`. -/
public lemma lower_action [K.Normal] (n : ℕ) (A : Subgroup G) [A.Normal] :
    ⁅K.lowerCentralSeries n, A⁆ ≤ actSeries A K (n + 1) := by
  induction n generalizing A with
  | zero => rw [lowerCentralSeries_zero, commutator_comm]; exact le_rfl
  | succ n ih =>
    rw [lowerCentralSeries_succ]
    apply rotate
    · rw [commutator_comm K A, commutator_comm]
      rw [show n + 1 + 1 = 1 + (n + 1) by omega, add]
      exact ih ⁅A, K⁆
    · rw [commutator_comm A, actSeries]
      exact commutator_mono (ih A) le_rfl

/-- Homomorphisms preserve iterated commutators. -/
public lemma map_actSeries (f : G →* H) (A K : Subgroup G) (n : ℕ) :
    (actSeries A K n).map f = actSeries (A.map f) (K.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [actSeries, map_commutator, ih, actSeries]

/-- Iterated commutators of a normal subgroup `A` lie in `A`. -/
public lemma act_le (A K : Subgroup G) [A.Normal] (n : ℕ) : actSeries A K n ≤ A := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (commutator_mono ih le_rfl).trans (commutator_le_left A K)

end IteratedAction

namespace RankTools

/-! ### Generators and ranks in finite groups of prime power order -/

variable {q : ℕ} [hq : Fact q.Prime]

include hq in
/-- In a finite `q`-group, if `S` generates `X` and the Frattini subgroup of `X` has index at most
`q ^ d` in `X`, then at most `d` members of `S` generate `X`. -/
public lemma select_generators [Finite G] (hG : IsPGroup q G) (S : Set G) (X : Subgroup G)
    (hs : closure S = X) (hd : (frattini X).index ≤ q ^ d) :
    ∃ s : Finset G, s.card ≤ d ∧ (s : Set G) ⊆ S ∧ closure (s : Set G) = X := by
  classical
  let T := X.subtype ⁻¹' S
  have hT : closure T = ⊤ := by
    subst X
    exact closure_preimage_eq_top S
  let W := fun t : Finset X => closure (t : Set X) ⊔ frattini X
  have aux (n : ℕ) (t : Finset X) (ht : (t : Set X) ⊆ T)
      (he : Nat.card X ≤ Nat.card (W t) * q ^ n) :
      ∃ s : Finset X, s.card ≤ t.card + n ∧ (s : Set X) ⊆ T ∧ closure (s : Set X) = ⊤ := by
    induction n generalizing t with
    | zero =>
      have htop : W t = ⊤ := eq_of_le_of_card_ge le_top (by simpa using he)
      exact ⟨t, le_rfl, ht, frattini_nongenerating htop⟩
    | succ n ih =>
      by_cases h : T ⊆ W t
      · have htop : W t = ⊤ := top_unique (hT ▸ (Subgroup.closure_le _).mpr h)
        exact ⟨t, Nat.le_add_right _ _, ht, frattini_nongenerating htop⟩
      obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp h
      have hlt : W t < W (insert x t) := by
        apply lt_of_le_not_ge (sup_le_sup (closure_mono (by simp)) le_rfl)
        exact fun hle => hx' (hle ((show closure (↑(insert x t) : Set X) ≤ W (insert x t)
          from le_sup_left) (subset_closure (by simp))))
      have heb : Nat.card X ≤ Nat.card (W (insert x t)) * q ^ n := by
        rw [pow_succ', ← mul_assoc] at he
        exact he.trans (Nat.mul_le_mul_right _ (Corank.growth (hG.to_subgroup _) hlt))
      obtain ⟨s, hcard, hsub, hgen⟩ := ih (insert x t)
        (by rw [Finset.coe_insert]; exact Set.insert_subset hx ht) heb
      exact ⟨s, hcard.trans (by have := Finset.card_insert_le x t; omega), hsub, hgen⟩
  have h0 : W ∅ = frattini X := by simp [W]
  have hsize : Nat.card X ≤ Nat.card (W ∅) * q ^ d := by
    rw [h0]
    exact (frattini X).card_mul_index.ge.trans (Nat.mul_le_mul_left _ hd)
  obtain ⟨s, hcard, hsub, hgen⟩ := aux d ∅ (by simp) hsize
  refine ⟨s.image X.subtype, Finset.card_image_le.trans (by simpa using hcard), ?_, ?_⟩
  · rw [Finset.coe_image]
    exact Set.image_subset_iff.mpr hsub
  · rw [Finset.coe_image, ← MonoidHom.map_closure, hgen, Subgroup.map_top, range_subtype]

include hq in
/-- The Frattini subgroup of a finite `q`-group of rank at most `d` has index at most `q ^ d`. -/
public lemma index_of_rank [Finite G] (hG : IsPGroup q G) (hr : RankLE G d) :
    (frattini G).index ≤ q ^ d := by
  have hb : Corank.Cost (⊥ : Subgroup G) d := Corank.cost_of_rank _
    (rankLE_inj (QuotientGroup.quotientBot (G := G)).toMonoidHom
      (QuotientGroup.quotientBot (G := G)).injective hr)
  simpa using Corank.frattini_index hG hb

/-- The trivial subgroup has rank at most `d`. -/
public lemma rank_bot (G : Type) [Group G] (d : ℕ) : RankLE (⊥ : Subgroup G) d :=
  rankLE_iff.mpr fun X _ => (Group.rank_eq_zero X).le.trans (Nat.zero_le _)

/-- A subgroup of a subgroup of rank at most `d` has rank at most `d`. -/
public lemma rank_mono {X Y : Subgroup G} (h : X ≤ Y) (hr : RankLE Y d) : RankLE X d :=
  rankLE_inj (inclusion h) (inclusion_injective _) hr

/-- Isomorphic groups have the same rank bounds. -/
public lemma rank_iso (e : G ≃* H) (h : RankLE G d) : RankLE H d :=
  rankLE_inj e.symm.toMonoidHom e.symm.injective h

private lemma rank_extension [Finite G] (f : G →* H) (hk : RankLE f.ker r) (hi : RankLE f.range d) :
    RankLE G (d + r) := by
  have hr : RankLE (G ⧸ f.ker) d := rank_iso (QuotientGroup.quotientKerEquivRange f).symm hi
  have hk' : Corank.Cost (⊥ : Subgroup f.ker) r := Corank.cost_of_rank _
    (rank_iso (QuotientGroup.quotientBot (G := f.ker)).symm hk)
  have hc := Corank.extend (Corank.cost_of_rank f.ker hr) hk'
  rw [Subgroup.map_bot] at hc
  exact rank_iso (QuotientGroup.quotientBot (G := G)) (Corank.rank_of_cost hc)

/-- Rank bounds add for the product of two finite groups. -/
public lemma rank_prod [Finite G] [Finite H] (hg : RankLE G d) (hh : RankLE H r) :
    RankLE (G × H) (d + r) := by
  let f := MonoidHom.fst G H
  apply rank_extension f _ (rankLE_inj _ f.range.subtype_injective hg)
  apply rankLE_inj ((MonoidHom.snd G H).comp f.ker.subtype) _ hh
  intro x y he
  exact Subtype.ext (Prod.ext ((show x.val.1 = 1 from x.property).trans
    (show y.val.1 = 1 from y.property).symm) he)

/-- Rank bounds add for two subgroups of a finite group that commute with each other. -/
public lemma rank_join [Finite G] {X Y : Subgroup G} (hx : RankLE X d) (hy : RankLE Y r)
    (hcomm : ⁅X, Y⁆ = ⊥) : RankLE (X ⊔ Y : Subgroup G) (d + r) := by
  let f : X × Y →* G :=
    { toFun := fun z => z.1.val * z.2.val
      map_one' := one_mul _
      map_mul' := by
        intro a b
        change a.1.val * b.1.val * (a.2.val * b.2.val) = _
        have he := mem_centralizer_iff.mp (commutator_eq_bot_iff_le_centralizer.mp hcomm
          b.1.property) _ a.2.property
        simp only [mul_assoc, ← mul_assoc b.1.val, ← he] }
  have heq : f.range = X ⊔ Y := by
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rintro _ ⟨x, rfl⟩
      exact (X ⊔ Y).mul_mem ((show X ≤ X ⊔ Y from le_sup_left) x.1.property)
        ((show Y ≤ X ⊔ Y from le_sup_right) x.2.property)
    · exact fun x hx => ⟨(⟨x, hx⟩, 1), mul_one x⟩
    · exact fun y hy => ⟨(1, ⟨y, hy⟩), one_mul y⟩
  rw [← heq]
  exact rankLE_surj _ f.rangeRestrict_surjective (rank_prod hx hy)

/-- A bound for the rank may be increased. -/
public lemma rank_weak {X : Subgroup G} (h : RankLE X d) (hle : d ≤ r) : RankLE X r :=
  rankLE_iff.mpr fun L _ => (rankLE_iff.mp h L).trans hle

end RankTools

end MathlibExt.GroupTheory.PrimeOrderAutomorphism.Internal
