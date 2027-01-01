/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PrimeOrderAutomorphismRankNilpotentKourovka13Problem58.Internal.Corank
import MathlibExt.GroupTheory.PrimeOrderAutomorphismRankNilpotentKourovka13Problem58.Internal.OperatorGroup
import Mathlib.GroupTheory.Schreier

/-!
# Reduction to groups of one nilpotency class

Let `p` be prime. Assume `ClassReduction.Drop p r c d` and `ClassReduction.Drop p 0 c 0`. Then
every finite `q`-group `G` for a prime `q ≠ p`, with an automorphism `φ` satisfying `φ ^ p = 1`
whose fixed subgroup has rank at most `r`, satisfies
`NilpotentByRankLE G (ClassReduction.finalClass p c) (ClassReduction.finalRank p r c d)`
(`ClassReduction.from_drop`).
-/

namespace MathlibExt.GroupTheory.PrimeOrderAutomorphism.Internal

open MathlibExt.GroupTheory.PrimeOrderAutomorphismRankNilpotentKourovka13Problem58Wanted
  (RankLE fixedSubgroup)

open Subgroup

open scoped commutatorElement

variable {G H : Type} [Group G] [Group H] {p r c d : ℕ}

namespace ClassReduction

open Corank RankTools

variable {q : ℕ} [hq : Fact q.Prime] {φ : G ≃* G}

/-- The corank bound in `central_cost` for the centralizer of a normal subgroup of rank at most `d`
in a finite `q`-group. -/
private def centralCost (d : ℕ) := SamePrime.autBound d + d * d

/-- In a finite nilpotent group, a normal subgroup `X` contains an abelian subgroup normal in the
ambient group and containing its centralizer in `X`. -/
private lemma maximal_in [Group.IsNilpotent G] [Finite G] (X : Subgroup G) [X.Normal] :
    ∃ A : Subgroup G, A.Normal ∧ A ≤ X ∧ A ≤ centralizer A ∧ centralizer A ⊓ X ≤ A := by
  classical
  let S : Set (Subgroup G) := {A | A.Normal ∧ A ≤ X ∧ A ≤ centralizer A}
  have h0 : (⊥ : Subgroup G) ∈ S := ⟨inferInstance, bot_le, bot_le⟩
  obtain ⟨A, ⟨hn, hax, hab⟩, hmax⟩ := (Set.toFinite S).exists_maximal ⟨_, h0⟩
  refine ⟨A, hn, hax, hab, ?_⟩
  let e := QuotientGroup.mk' A
  let Y := centralizer (A : Set G) ⊓ X
  by_contra hh
  have hy : Y.map e ≠ ⊥ := fun he => hh (((Subgroup.map_eq_bot_iff _).mp he).trans
    (QuotientGroup.ker_mk' A).le)
  have : (Y.map e).Normal := Normal.map inferInstance e (QuotientGroup.mk'_surjective _)
  have hne := Group.IsNilpotent.inf_center_ne_bot_of_normal hy
  have hw : ∃ y ∈ (Y.map e ⊓ center (G ⧸ A) : Subgroup (G ⧸ A)), y ≠ 1 := by
    by_contra! ht
    exact hne (bot_unique fun y hy => Subgroup.mem_bot.mpr (ht y hy))
  obtain ⟨y, ⟨⟨x, hx, rfl⟩, hcen⟩, hnx⟩ := hw
  let L := zpowers x ⊔ A
  have hl : L.Normal := by
    have he : L = (zpowers (e x)).comap e := by
      rw [← MonoidHom.map_zpowers, comap_map_eq, QuotientGroup.ker_mk']
    rw [he]
    exact (normal_of_le_center (zpowers_le.mpr hcen)).comap e
  have h1 : L ≤ centralizer A := sup_le (zpowers_le.mpr hx.1) hab
  have h2 : L ≤ centralizer (zpowers x : Set G) := sup_le (le_centralizer _)
    (le_centralizer_iff.mp (zpowers_le.mpr hx.1))
  have hs : L ∈ S := ⟨hl, sup_le (zpowers_le.mpr hx.2) hax,
    sup_le (le_centralizer_iff.mp h2) (le_centralizer_iff.mp h1)⟩
  exact hnx ((QuotientGroup.eq_one_iff x).mpr (hmax hs le_sup_right
    ((show zpowers x ≤ L from le_sup_left) (mem_zpowers _))))

private lemma rank_fin [Finite G] (h : RankLE G d) (m : ℕ) : RankLE (Fin m → G) (m * d) := by
  induction m with
  | zero => exact rankLE_iff.mpr fun X _ => (Group.rank_eq_zero X).le.trans (Nat.zero_le _)
  | succ m ih =>
    rw [Nat.succ_mul]
    let f : (Fin (m + 1) → G) →* (Fin m → G) × G :=
      { toFun := fun z => (fun i => z i.succ, z 0)
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    apply rankLE_inj f _ (rank_prod ih h)
    intro x y he
    funext i
    exact Fin.cases (congrArg Prod.snd he) (fun j => congrFun (congrArg Prod.fst he) j) i

include hq in
/-- In a finite `q`-group, the centralizer of a normal subgroup of rank at most `d` has corank at
most `centralCost d`. -/
private lemma central_cost [Finite G] (hG : IsPGroup q G) (X : Subgroup G) [X.Normal]
    (h : RankLE X d) :
    Cost (centralizer (X : Set G)) (centralCost d) := by
  have := hG.isNilpotent
  obtain ⟨A, hn, hle, hab, hc⟩ := maximal_in X
  let B := centralizer (A : Set G)
  have hr := rank_mono hle h
  have hb := cost_of_rank B (SamePrime.centralizer_rank hG A
    (commutator_eq_bot_iff_le_centralizer.mpr hab) hr)
  have hba : ⁅X, B⁆ ≤ A := hc.trans' (le_inf (commutator_le_right _ _) (commutator_le_left _ _))
  obtain ⟨z, hz⟩ := generators ((Group.rank_congr (Subgroup.topEquiv (G := X)).symm).le.trans
    (rankLE_iff.mp h ⊤))
  let _ : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun x y => Subtype.ext (mem_centralizer_iff.mp (hab y.property) x x.property) }
  let f : B →* (Fin d → A) := {
    toFun := fun b i =>
      ⟨⁅(z i).val, b.val⁆, hba (commutator_mem_commutator (z i).property b.property)⟩
    map_one' := by funext i; exact Subtype.ext (commutatorElement_one_right _)
    map_mul' := by
      intro b c
      funext i
      apply Subtype.ext
      change ⁅(z i).val, b.val * c.val⁆ = ⁅(z i).val, b.val⁆ * ⁅(z i).val, c.val⁆
      have hh := mem_centralizer_iff.mp b.property _
        (hba (commutator_mem_commutator (z i).property c.property))
      rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc _ b.val, ← hh]
      simp [mul_assoc] }
  have hf : Cost f.ker (d * d) := cost_of_rank _
    (rank_iso (QuotientGroup.quotientKerEquivRange f).symm
      (rankLE_inj _ f.range.subtype_injective (rank_fin hr d)))
  apply (Corank.extend hb hf).mono
  rintro _ ⟨b, hb', rfl⟩
  have hgen : closure (X.subtype '' Set.range z) = X := by
    rw [← MonoidHom.map_closure, hz, Subgroup.map_top, range_subtype]
  apply mem_centralizer_iff.mpr
  intro x hx
  have hx' : x ∈ closure (X.subtype '' Set.range z) := hgen.ge hx
  have hc' : b.val ∈ centralizer (closure (X.subtype '' Set.range z) : Set G) := by
    rw [centralizer_closure]
    apply mem_centralizer_iff_commutator_eq_one.mpr
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact congrArg (fun a : A => a.val) (congrFun (MonoidHom.mem_ker.mp hb') i)
  exact mem_centralizer_iff.mp hc' x hx'

include hq in
/-- Let `X` be normal in a finite `q`-group `G` and `N` characteristic in `X` of corank at most
`d`. Some normal subgroup `Y` of `G` of corank at most `centralCost d` satisfies
`⁅X, Y⁆ ≤ N.map X.subtype`. -/
private lemma control_section [Finite G] (hG : IsPGroup q G) (X : Subgroup G) [X.Normal]
    (N : Subgroup X) [N.Characteristic] (h : Cost N d) :
    ∃ Y : Subgroup G, Y.Normal ∧ Cost Y (centralCost d) ∧ ⁅X, Y⁆ ≤ N.map X.subtype := by
  let U := N.map X.subtype
  let e := QuotientGroup.mk' U
  have he : Function.Surjective e := QuotientGroup.mk'_surjective _
  have hx : (X.map e).Normal := Normal.map (inferInstance : X.Normal) _ he
  let f := e.comp X.subtype
  have hk : f.ker = N := by
    ext x
    exact (QuotientGroup.eq_one_iff (N := U) x.val).trans
      (show X.subtype x ∈ N.map X.subtype ↔ x ∈ N from mem_map_iff_mem X.subtype_injective)
  have hr : RankLE (X.map e) d := by
    have hh : RankLE (X ⧸ f.ker) d := rank_iso (QuotientGroup.quotientMulEquivOfEq hk.symm)
      (rank_of_cost h)
    have ht := rank_iso (QuotientGroup.quotientKerEquivRange f) hh
    rw [show f = e.comp X.subtype from rfl, MonoidHom.range_comp, range_subtype] at ht
    exact ht
  let C := centralizer (X.map e : Set (G ⧸ U))
  refine ⟨C.comap e, inferInstance, (central_cost (hG.to_quotient U) (X.map e) hr).comap e, ?_⟩
  refine le_trans ?_ (show e.ker ≤ U from (QuotientGroup.ker_mk' U).le)
  rw [← Subgroup.map_eq_bot_iff, map_commutator, Subgroup.map_comap_eq_self_of_surjective he,
    commutator_comm, commutator_eq_bot_iff_le_centralizer]

private lemma class_map {X : Subgroup G} (f : G →* H) (hf : Function.Injective f) :
    (X.map f).lowerCentralSeries c = ⊥ ↔ X.lowerCentralSeries c = ⊥ := by
  rw [← map_lowerCentralSeries]
  exact ⟨fun he => Subgroup.map_injective hf (he.trans (Subgroup.map_bot _).symm),
    fun he => by rw [he, Subgroup.map_bot]⟩

private lemma class_mono {X Y : Subgroup G} (h : X ≤ Y) (ht : Y.lowerCentralSeries c = ⊥) :
    X.lowerCentralSeries c = ⊥ := bot_unique ((lowerCentralSeries_mono c h).trans ht.le)

/-- In a finite group with `0 < p` and `φ ^ p = 1`, a normal subgroup of corank at most `d`
contains a `φ`-invariant normal subgroup of corank at most `p * d`. -/
private lemma take_core [Finite G] (hp : 0 < p) (he : φ ^ p = 1) (Y : Subgroup G) [Y.Normal]
    (h : Cost Y d) :
    ∃ K : Subgroup G, K.Normal ∧ K.map φ.toMonoidHom = K ∧ K ≤ Y ∧ Cost K (p * d) := by
  let T (n : ℕ) := Y.comap (φ ^ n).toMonoidHom
  have aux (n : ℕ) : ∃ K : Subgroup G, K.Normal ∧ Cost K (n * d) ∧
      ∀ x : G, x ∈ K ↔ ∀ i < n, x ∈ T i := by
    induction n with
    | zero => exact ⟨⊤, inferInstance, fun _ _ _ => ⟨∅, by simp⟩, by simp⟩
    | succ n ih =>
      obtain ⟨K, hn, hc, hk⟩ := ih
      rw [Nat.succ_mul]
      refine ⟨K ⊓ T n, inferInstance, hc.inf (h.comap _), ?_⟩
      intro x
      rw [mem_inf, hk]
      exact ⟨fun hx i hi => if hh : i = n then hh.symm ▸ hx.2 else hx.1 i (by omega),
        fun hx => ⟨fun i hi => hx i (by omega), hx n (by omega)⟩⟩
  obtain ⟨K, hn, hc, hk⟩ := aux p
  have h0 : K ≤ Y := by
    intro x hx
    have h1 : (φ ^ 0) x ∈ Y := (hk x).mp hx 0 hp
    rwa [pow_zero] at h1
  refine ⟨K, hn, SamePrime.invariant φ K ?_, h0, hc⟩
  intro x hx
  rw [hk]
  intro i hi
  change (φ ^ i) (φ x) ∈ Y
  change (φ ^ i * φ) x ∈ Y
  rw [← pow_succ]
  rcases (Nat.succ_le_of_lt hi).eq_or_lt with hi' | hi'
  · rw [show i + 1 = p from hi', he]; exact h0 hx
  · exact (hk x).mp hx _ hi'

/-- The third term of the lower central series. -/
private def c3 (G : Type) [Group G] := ⁅_root_.commutator G, (⊤ : Subgroup G)⁆

private instance instNormalC3 : (c3 G).Normal :=
  inferInstanceAs (⁅_root_.commutator G, (⊤ : Subgroup G)⁆ : Subgroup G).Normal

private lemma c3_sub (X : Subgroup G) : (c3 X).map X.subtype ≤ c3 G := by
  unfold c3
  rw [map_commutator, map_commutator_eq, Subgroup.map_top]
  exact commutator_mono (commutator_mono le_top le_top) le_top

private lemma c3_mono (X : Subgroup G) (h : (c3 G).lowerCentralSeries c = ⊥) :
    (c3 X).lowerCentralSeries c = ⊥ :=
  (class_map X.subtype X.subtype_injective).mp (class_mono (c3_sub X) h)

/-- The class bound in `c3_bound` when `c3 G` has class at most `c`. -/
private def outC (p c : ℕ) := 2 + c * (ClassTwoAction.shortLength p + 1)

/-- The quotient-rank bound in `c3_bound` when `c3 G` has class at most `c`. -/
private def outD (p r c : ℕ) := r + enlarge (outC p c) (c * ClassTwoAction.fullCost p r)

include hq in
/-- For distinct primes `p` and `q`, let `G` be a finite `q`-group with `φ` of order `p`,
`moved φ = ⊤` and fixed-subgroup rank at most `r`. If `c3 G` has class at most `c`, then
`NilpotentByRankLE G (outC p c) (c * ClassTwoAction.fullCost p r)` holds. -/
private lemma c3_moved [Finite G] (hG : IsPGroup q G) (hp : p.Prime) (hne : q ≠ p)
    (ho : orderOf φ = p) (hm : moved φ = ⊤) (hr : RankLE (fixedSubgroup φ) r)
    (h : (c3 G).lowerCentralSeries c = ⊥) :
    NilpotentByRankLE G (outC p c) (c * ClassTwoAction.fullCost p r) := by
  have : Fact p.Prime := ⟨hp⟩
  let D := c3 G
  have hd : D.map φ.toMonoidHom = D := by
    have hh := characteristic_iff_map_eq.mp (inferInstance : (_root_.commutator G).Characteristic) φ
    unfold D c3
    rw [map_commutator, hh, Subgroup.map_top_of_surjective _ φ.surjective]
  have aux (n : ℕ) : ∃ K : Subgroup G, K.Normal ∧ Cost K (n * ClassTwoAction.fullCost p r) ∧
      actSeries D K (n * (ClassTwoAction.shortLength p + 1)) ≤ D.lowerCentralSeries n := by
    induction n with
    | zero => exact ⟨⊤, inferInstance, fun _ _ _ => ⟨∅, by simp⟩, by simp [actSeries]⟩
    | succ n ih =>
      obtain ⟨K, hn, hcost, hk⟩ := ih
      let A := D.lowerCentralSeries n
      have ha : A.map φ.toMonoidHom = A := by unfold A; rw [map_lowerCentralSeries, hd]
      have ht : ⁅A, D⁆.map φ.toMonoidHom = ⁅A, D⁆ := by rw [map_commutator, ha, hd]
      obtain ⟨Y, hY, hy, hact⟩ := ClassTwoAction.class_two_mod hG hne ho hm hr A ha _ ht
        (commutator_mono le_rfl (D.lowerCentralSeries_le_self n))
        (commutator_comm D A).le
      rw [Nat.succ_mul, Nat.succ_mul]
      refine ⟨K ⊓ Y, inferInstance, hcost.inf hy, ?_⟩
      rw [IteratedAction.add, lowerCentralSeries_succ]
      exact (IteratedAction.mono ((IteratedAction.mono le_rfl inf_le_left _).trans hk)
        inf_le_right _).trans hact
  obtain ⟨K, hn, hcost, hk⟩ := aux c
  refine ⟨K, hn, ?_, rank_of_cost hcost⟩
  rw [← lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top, ← map_subtype_inj,
    top_subtype_lowerCentralSeries, Subgroup.map_bot, IteratedAction.lcs, outC,
    IteratedAction.add, eq_bot_iff]
  have hle : actSeries K K 2 ≤ D := commutator_mono (commutator_mono le_top le_top) le_top
  exact (IteratedAction.mono hle le_rfl _).trans (hk.trans h.le)

include hq in
/-- For distinct primes `p` and `q`, in a finite `q`-group with `φ ^ p = 1` and fixed-subgroup rank
at most `r`, if `c3 G` has class at most `c`, then `NilpotentByRankLE G (outC p c) (outD p r c)`
holds. -/
private lemma c3_bound [Finite G] (hG : IsPGroup q G) (hp : p.Prime) (hne : q ≠ p)
    (he : φ ^ p = 1) (hr : RankLE (fixedSubgroup φ) r) (h : (c3 G).lowerCentralSeries c = ⊥) :
    NilpotentByRankLE G (outC p c) (outD p r c) := by
  have : Fact p.Prime := ⟨hp⟩
  have hs := fixed_lift hG hne φ he (moved φ) (mem_moved φ)
  apply Corank.liftGood hG (moved φ) (rankLE_surj _ hs hr)
  obtain ⟨ψ, hψ, hrψ, hval⟩ := restrictAut φ he hr _ (moved_stable φ)
  have hm := moved_again φ ψ hval hs
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hψ) with h1 | h1
  · have hbot := bot_eq_top_of_moved h1 hm
    have : Subsingleton (moved φ) := ⟨fun a b => (Subgroup.mem_bot.mp (hbot.ge (mem_top a))).trans
      (Subgroup.mem_bot.mp (hbot.ge (mem_top b))).symm⟩
    exact ⟨⊤, inferInstance, Subsingleton.elim _ _, rank_of_cost fun _ _ _ => ⟨∅, by simp⟩⟩
  exact c3_moved (hG.to_subgroup _) hp hne h1 hm hrψ (c3_mono _ h)

/-- The quotient-rank bound in `extend_derived` from bounds on the commutator subgroup. -/
private def extensionD (p r c d : ℕ) :=
  p * centralCost (enlarge c d) + enlarge (outC p c) (outD p r c)

include hq in
/-- For distinct primes `p` and `q`, in a finite `q`-group with `φ ^ p = 1` and fixed-subgroup rank
at most `r`, bounds `c, d` for the commutator subgroup give bounds `outC p c, extensionD p r c d`
for the group. -/
private lemma extend_derived [Finite G] (hG : IsPGroup q G) (hp : p.Prime) (hne : q ≠ p)
    (he : φ ^ p = 1) (hr : RankLE (fixedSubgroup φ) r)
    (h : NilpotentByRankLE (_root_.commutator G) c d) :
    NilpotentByRankLE G (outC p c) (extensionD p r c d) := by
  let D := _root_.commutator G
  obtain ⟨N, hN, hcost, hcl⟩ := characteristic_good (hG.to_subgroup D) h
  obtain ⟨Y, hY, hy, hl⟩ := control_section hG D N hcost
  obtain ⟨K, hn, hk, hky, hc⟩ := take_core hp.pos he Y hy
  have h3 : (c3 K).lowerCentralSeries c = ⊥ := by
    rw [← class_map K.subtype K.subtype_injective]
    unfold c3
    rw [map_commutator, map_commutator_eq, Subgroup.map_top, range_subtype]
    exact class_mono ((commutator_mono (commutator_mono le_top le_top) hky).trans hl)
      ((class_map D.subtype D.subtype_injective).mpr hcl)
  obtain ⟨ψ, hψ, hf, _⟩ := restrictAut φ he hr K hk
  exact liftGood hG K (rank_of_cost hc) (c3_bound (hG.to_subgroup K) hp hne hψ hf h3)

/-- `PrimePowerCase` for the primes `q ≠ p` and the groups of class at most `c + 1` only. -/
@[expose] public def Drop (p r c d : ℕ) : Prop :=
  ∀ (q : ℕ), q.Prime → q ≠ p → ∀ (G : Type) [Group G] [Finite G], IsPGroup q G →
    ∀ φ : G ≃* G, φ ^ p = 1 → RankLE (fixedSubgroup φ) r →
      (⊤ : Subgroup G).lowerCentralSeries (c + 1) = ⊥ → NilpotentByRankLE G c d

/-- The quotient-rank bound in `reduce_class` for class bounds `n` on the group and `c` on the
normal subgroup. -/
private def stepRank (p c d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => p * stepRank p c d n + enlarge c d

include hq in
/-- For distinct primes `p` and `q`, a finite `q`-group of class at most `n` with `φ ^ p = 1` and
fixed-subgroup rank at most `r` satisfies `NilpotentByRankLE G c (stepRank p c d n)` given
`Drop p r c d`. -/
private lemma reduce_class [Finite G] (hG : IsPGroup q G) (hp : p.Prime) (hne : q ≠ p)
    (he : φ ^ p = 1) (hr : RankLE (fixedSubgroup φ) r) (drop : Drop p r c d)
    (n : ℕ) (hcl : (⊤ : Subgroup G).lowerCentralSeries n = ⊥) :
    NilpotentByRankLE G c (stepRank p c d n) := by
  induction n generalizing G with
  | zero =>
    have htop : (⊤ : Subgroup G) = ⊥ := hcl
    have : Subsingleton G := ⟨fun a b => (Subgroup.mem_bot.mp (htop.le (mem_top a))).trans
      (Subgroup.mem_bot.mp (htop.le (mem_top b))).symm⟩
    exact ⟨⊤, inferInstance, Subsingleton.elim _ _, rank_of_cost fun _ _ _ => ⟨∅, by simp⟩⟩
  | succ n ih =>
    have : Fact p.Prime := ⟨hp⟩
    let Z := center G
    let e := QuotientGroup.mk' Z
    have hs : Function.Surjective e := QuotientGroup.mk'_surjective _
    have hk : e.ker = Z := QuotientGroup.ker_mk' Z
    have hz : (⊤ : Subgroup G).lowerCentralSeries n ≤ Z := by
      rw [lowerCentralSeries_succ, commutator_eq_bot_iff_le_centralizer,
        Subgroup.coe_top, centralizer_univ] at hcl
      exact hcl
    have hcl' : (⊤ : Subgroup (G ⧸ Z)).lowerCentralSeries n = ⊥ := by
      rw [← Subgroup.map_top_of_surjective e hs, ← map_lowerCentralSeries,
        Subgroup.map_eq_bot_iff, hk]
      exact hz
    obtain ⟨ψ, hψ, _, f, hf, _⟩ := quotient_fixed hG hne he Z
      (characteristic_iff_map_eq.mp (inferInstance : Z.Characteristic) φ)
    obtain ⟨N, hN, hc, hR⟩ := ih (hG.to_quotient Z) hψ (rankLE_surj f hf hr) hcl'
    have hl : N.lowerCentralSeries c = ⊥ := by
      rw [← top_subtype_lowerCentralSeries,
        lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mpr hc, Subgroup.map_bot]
    obtain ⟨K, hn, hst, hle, hcost⟩ := take_core hp.pos he (N.comap e) ((cost_of_rank N hR).comap e)
    have hkc : K.lowerCentralSeries c ≤ Z := by
      apply le_trans _ hk.le
      rw [← Subgroup.map_eq_bot_iff, map_lowerCentralSeries]
      exact class_mono (Subgroup.map_le_iff_le_comap.mpr hle) hl
    have ht : (⊤ : Subgroup K).lowerCentralSeries (c + 1) = ⊥ := by
      rw [← map_subtype_inj, top_subtype_lowerCentralSeries, Subgroup.map_bot,
        lowerCentralSeries_succ, commutator_eq_bot_iff_le_centralizer]
      exact hkc.trans (center_le_centralizer _)
    obtain ⟨δ, hδ, hrδ, _⟩ := restrictAut φ he hr K hst
    exact liftGood hG K (rank_of_cost hcost) (drop q hq.out hne K (hG.to_subgroup K) δ hδ hrδ ht)

private lemma zero_enlarge (c : ℕ) : enlarge c 0 = 0 := by
  induction c with
  | zero => rfl
  | succ c ih => simpa only [enlarge, zero_mul, add_zero] using ih

include hq in
/-- For distinct primes `p` and `q`, a finite `q`-group with `φ ^ p = 1` and no nonidentity fixed
points has class at most `c` given `Drop p 0 c 0`. -/
private lemma free_class [Finite G] (hG : IsPGroup q G) (hp : p.Prime) (hne : q ≠ p)
    (he : φ ^ p = 1) (hfix : ∀ x ∈ fixedSubgroup φ, x = 1) (drop : Drop p 0 c 0) :
    (⊤ : Subgroup G).lowerCentralSeries c = ⊥ := by
  have h0 : fixedSubgroup φ = ⊥ := bot_unique fun x hx => Subgroup.mem_bot.mpr (hfix x hx)
  have hr : RankLE (fixedSubgroup φ) 0 := by rw [h0]; exact rank_bot _ _
  have := hG.isNilpotent
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp this
  have hstep (k : ℕ) : stepRank p c 0 k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [stepRank, ih, zero_enlarge]
  obtain ⟨K, hK, hcl, hcost⟩ := reduce_class hG hp hne he hr drop n hn
  rw [hstep] at hcost
  have htop : K = ⊤ := by
    have hh := (Group.rank_congr (Subgroup.topEquiv (G := G ⧸ K)).symm).le.trans
      (rankLE_iff.mp hcost ⊤)
    have hu : Subsingleton (G ⧸ K) := (Group.rank_eq_zero_iff).mp (Nat.eq_zero_of_le_zero hh)
    exact top_unique fun x _ => (QuotientGroup.eq_one_iff x).mp (Subsingleton.elim _ _)
  have hbot : K.lowerCentralSeries c = ⊥ := by
    rw [← top_subtype_lowerCentralSeries,
      lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mpr hcl, Subgroup.map_bot]
  rwa [htop] at hbot

/-- The quotient-rank bound in `near` when the commutator subgroup has class at most `c`. -/
private def smallRank (p r c d : ℕ) := enlarge (outC p c) (outD p r c) +
  enlarge c (stepRank p c d (outC p c))

include hq in
/-- For distinct primes `p` and `q`, in a finite `q`-group with `φ ^ p = 1` and fixed-subgroup rank
at most `r`, if the commutator subgroup has class at most `c` and `Drop p r c d` holds, then
`NilpotentByRankLE G c (smallRank p r c d)` holds. -/
private lemma near [Finite G] (hG : IsPGroup q G) (hp : p.Prime) (hne : q ≠ p)
    (he : φ ^ p = 1) (hr : RankLE (fixedSubgroup φ) r) (drop : Drop p r c d)
    (h : (_root_.commutator G).lowerCentralSeries c = ⊥) :
    NilpotentByRankLE G c (smallRank p r c d) := by
  have hh : (c3 G).lowerCentralSeries c = ⊥ := class_mono (commutator_le_left _ _) h
  obtain ⟨K, hK, hcost, hcl⟩ := characteristic_good hG (c3_bound hG hp hne he hr hh)
  obtain ⟨ψ, hψ, hf, _⟩ := restrictAut φ he hr K (characteristic_iff_map_eq.mp hK φ)
  have ht : (⊤ : Subgroup K).lowerCentralSeries (outC p c) = ⊥ := by
    rw [← map_subtype_inj, top_subtype_lowerCentralSeries, Subgroup.map_bot]; exact hcl
  exact liftGood hG K (rank_of_cost hcost) (reduce_class (hG.to_subgroup K) hp hne hψ hf drop _ ht)

/-- The intersection of the normal subgroups of corank at most `b`. -/
private def residual (G : Type) [Group G] (b : ℕ) := sInf {X : Subgroup G | X.Normal ∧ Cost X b}

private lemma res_le {X : Subgroup G} [X.Normal] (h : Cost X d) : residual G d ≤ X :=
  sInf_le (show X ∈ {X : Subgroup G | X.Normal ∧ Cost X d} from ⟨inferInstance, h⟩)

private instance instCharacteristicResidual (G : Type) [Group G] (b : ℕ) :
    (residual G b).Characteristic := by
  apply characteristic_iff_map_le.mpr
  intro α
  apply le_sInf
  rintro Y ⟨hn, hc⟩
  rw [Subgroup.map_le_iff_le_comap]
  exact res_le (hc.comap α.toMonoidHom)

/-- The corank at which the residual is taken. -/
private def threshold (p r c d : ℕ) := centralCost (enlarge c (smallRank p r c d))

include hq in
/-- For distinct primes `p` and `q`, in a finite `q`-group with `φ ^ p = 1` and fixed-subgroup rank
at most `r`, `Drop p r c d` implies that the third lower central term of
`residual G (threshold p r c d)` has class at most `c`. -/
private lemma residual_class [Finite G] (hG : IsPGroup q G) (hp : p.Prime) (hne : q ≠ p)
    (he : φ ^ p = 1) (hr : RankLE (fixedSubgroup φ) r) (drop : Drop p r c d) :
    (c3 (residual G (threshold p r c d))).lowerCentralSeries c = ⊥ := by
  let R := residual G (threshold p r c d)
  have := hG.isNilpotent
  let m := Group.nilpotencyClass G
  have aux (n i : ℕ) (hi : m ≤ i + 2 + n) :
      (R.lowerCentralSeries (i + 2)).lowerCentralSeries c = ⊥ := by
    induction n generalizing i with
    | zero =>
      have hh : R.lowerCentralSeries (i + 2) = ⊥ := by
        apply bot_unique
        exact (lowerCentralSeries_mono _ (show R ≤ ⊤ from le_top)).trans
          (lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hi).le
      rw [hh]; exact bot_unique (lowerCentralSeries_le_self _ _)
    | succ n ih =>
      let X := R.lowerCentralSeries (i + 1)
      have hx : ⁅X, X⁆ ≤ R.lowerCentralSeries (i + 1 + 2) := by
        have hx1 : X ≤ R.lowerCentralSeries 1 := R.lowerCentralSeries_antitone (by omega)
        exact (commutator_mono hx1 le_rfl).trans (IteratedAction.lower_action 1 X)
      have hb : (_root_.commutator X).lowerCentralSeries c = ⊥ := by
        rw [← class_map X.subtype X.subtype_injective, map_commutator_eq, range_subtype]
        exact class_mono hx (ih (i + 1) (by omega))
      obtain ⟨ψ, hψ, hf, _⟩ := restrictAut φ he hr X
        (characteristic_iff_map_eq.mp (inferInstance : X.Characteristic) φ)
      have hX := near (hG.to_subgroup X) hp hne hψ hf drop hb
      obtain ⟨N, hN, hcost, hcl⟩ := characteristic_good (hG.to_subgroup X) hX
      obtain ⟨Y, hY, hy, hl⟩ := control_section hG X N hcost
      have hy' : R ≤ Y := res_le hy
      exact class_mono ((commutator_mono le_rfl hy').trans hl)
        ((class_map X.subtype X.subtype_injective).mpr hcl)
  rw [← class_map R.subtype R.subtype_injective]
  have hx : (c3 R).map R.subtype = R.lowerCentralSeries 2 := top_subtype_lowerCentralSeries R 2
  rw [hx]
  exact aux m 0 (by omega)

include hq in
/-- For distinct primes `p` and `q`, let `G` be a finite `q`-group with `φ ^ p = 1` and
fixed-subgroup rank at most `r`. Given `Drop p r c d`, the subgroup
`residual G (threshold p r c d)` satisfies `NilpotentByRankLE` with bounds `outC p c` and
`outD p r c`. -/
private lemma residual_good [Finite G] (hG : IsPGroup q G) (hp : p.Prime) (hne : q ≠ p)
    (he : φ ^ p = 1) (hr : RankLE (fixedSubgroup φ) r) (drop : Drop p r c d) :
    NilpotentByRankLE (residual G (threshold p r c d)) (outC p c) (outD p r c) := by
  let R := residual G (threshold p r c d)
  obtain ⟨ψ, hψ, hf, _⟩ := restrictAut φ he hr R
    (characteristic_iff_map_eq.mp (inferInstance : R.Characteristic) φ)
  exact c3_bound (hG.to_subgroup R) hp hne hψ hf (residual_class hG hp hne he hr drop)

/-- The intersection of a finite set of subgroups. -/
private def meet (s : Finset (Subgroup G)) : Subgroup G := s.inf id

private lemma meet_iff {s : Finset (Subgroup G)} {x : G} : x ∈ meet s ↔ ∀ X ∈ s, x ∈ X := by
  simp [meet, Finset.inf_eq_iInf, Subgroup.mem_iInf]

private lemma meet_cost (s : Finset (Subgroup G)) (h : ∀ X ∈ s, X.Normal ∧ Cost X d) :
    (meet s).Normal ∧ Cost (meet s) (s.card * d) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [meet, Finset.inf_empty]
    exact ⟨inferInstance, fun _ _ _ => ⟨∅, by simp⟩⟩
  | @insert X s hx ih =>
    obtain ⟨hn, hc⟩ := ih fun Y hy => h Y (Finset.mem_insert_of_mem hy)
    obtain ⟨hn', hc'⟩ := h X (by simp)
    have h1 : meet (insert X s) = meet s ⊓ X := by rw [meet, Finset.inf_insert, inf_comm]; rfl
    rw [h1, Finset.card_insert_of_notMem hx, Nat.succ_mul]
    exact ⟨inferInstance, hc.inf hc'⟩

include hq in
/-- In a finite `q`-group, a subgroup `F` of rank at most `r` meets some normal subgroup of corank
at most `r * b` inside `residual G b`. -/
private lemma separate [Finite G] (hG : IsPGroup q G) (F : Subgroup G) (hr : RankLE F r) (b : ℕ) :
    ∃ X : Subgroup G, X.Normal ∧ Cost X (r * b) ∧ F ⊓ X ≤ residual G b := by
  classical
  let S : Set (Subgroup G) := {X | X.Normal ∧ Cost X b}
  let T : Set (Finset (Subgroup G)) := {s | (s : Set (Subgroup G)) ⊆ S ∧ F ⊓ meet s ≤ residual G b}
  have ht : T.Nonempty := by
    let t := S.toFinite.toFinset
    have he : (t : Set (Subgroup G)) = S := S.toFinite.coe_toFinset
    refine ⟨t, he.le, ?_⟩
    apply le_sInf
    intro X hx
    exact fun x hm => meet_iff.mp hm.2 X (he.ge hx)
  obtain ⟨s, ⟨hs, hm⟩, hmin⟩ := (Set.toFinite T).exists_minimal ht
  have witness (X : s) : ∃ a ∈ F, a ∉ X.val ∧ ∀ Y ∈ s, Y ≠ X.val → a ∈ Y := by
    have hw : ¬ F ⊓ meet (s.erase X.val) ≤ residual G b := by
      intro hle
      have ht' : s.erase X.val ∈ T := ⟨fun _ hx => hs (Finset.mem_of_mem_erase hx), hle⟩
      have h := hmin ht' (Finset.erase_subset _ _)
      exact Finset.notMem_erase _ _ (h X.property)
    obtain ⟨a, ⟨ha, hb⟩, hn⟩ := Set.not_subset.mp hw
    have hh : ∀ Y ∈ s, Y ≠ X.val → a ∈ Y := fun Y hy ne =>
      meet_iff.mp hb Y (Finset.mem_erase.mpr ⟨ne, hy⟩)
    refine ⟨a, ha, fun hx => hn (hm ⟨ha, meet_iff.mpr ?_⟩), hh⟩
    intro Y hy
    by_cases he : Y = X.val
    · rwa [he]
    exact hh Y hy he
  choose a ha hnot hw using witness
  let V := closure (Set.range a)
  have hv : V ≤ F := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, rfl⟩; exact ha x
  obtain ⟨t, hcard, hsub, hgen⟩ := select_generators hG _ V rfl
    (index_of_rank (hG.to_subgroup V) (rank_mono hv hr))
  have hat (X : s) : a X ∈ t := by
    by_contra hmiss
    have hle : V ≤ X.val := by
      rw [← hgen, Subgroup.closure_le]
      intro y hy
      obtain ⟨Y, rfl⟩ := hsub hy
      exact hw Y X.val X.property (fun eq => hmiss (Subtype.ext eq ▸ hy))
    exact hnot X (hle (subset_closure ⟨X, rfl⟩))
  have hinj : Function.Injective a := by
    intro X Y heq
    by_contra hne
    exact hnot X (heq.symm ▸ hw Y X.val X.property (fun eq => hne (Subtype.ext eq)))
  have hsc : s.card ≤ r := by
    have hlt := Nat.card_le_card_of_injective (fun x : s => (⟨a x, hat x⟩ : t))
      (fun _ _ hh => hinj (congrArg (fun z : t => z.val) hh))
    exact le_trans (by simpa using hlt : s.card ≤ t.card) hcard
  obtain ⟨hn, hcost⟩ := meet_cost (d := b) s (fun _ hx => hs hx)
  exact ⟨meet s, hn, hcost.weaken (Nat.mul_le_mul_right _ hsc), hm⟩

private lemma good_inj [Finite H] (f : G →* H) (hf : Function.Injective f)
    (h : NilpotentByRankLE H c d) : NilpotentByRankLE G c d := by
  have := Finite.of_injective f hf
  obtain ⟨K, hn, ht, hr⟩ := h
  have hk : K.lowerCentralSeries c = ⊥ := by
    rw [← top_subtype_lowerCentralSeries,
      lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top.mpr ht, Subgroup.map_bot]
  refine ⟨K.comap f, inferInstance, ?_, rank_of_cost ((cost_of_rank K hr).comap f)⟩
  rw [← lowerCentralSeries_eq_bot_iff_upperCentralSeries_eq_top, ← map_subtype_inj,
    top_subtype_lowerCentralSeries, Subgroup.map_bot, ← class_map f hf]
  exact class_mono (Subgroup.map_comap_le _ _) hk

/-- The class bound in `up` from a bound at index `n` of the lower central series. -/
private def upClass (p a : ℕ) : ℕ → ℕ
  | 0 => a
  | n + 1 => outC p (upClass p a n)

/-- The quotient-rank bound in `up` from bounds at index `n` of the lower central series. -/
private def upRank (p r a b : ℕ) : ℕ → ℕ
  | 0 => b
  | n + 1 => extensionD p r (upClass p a n) (upRank p r a b n)

private lemma lcs_shift (G : Type) [Group G] (n : ℕ) :
    ((⊤ : Subgroup (_root_.commutator G)).lowerCentralSeries n).map (_root_.commutator G).subtype ≤
      (⊤ : Subgroup G).lowerCentralSeries (n + 1) := by
  rw [top_subtype_lowerCentralSeries]
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [lowerCentralSeries_succ, lowerCentralSeries_succ (⊤ : Subgroup G) (n + 1)]
    exact commutator_mono ih le_top

include hq in
/-- For distinct primes `p` and `q`, in a finite `q`-group with `φ ^ p = 1` and fixed-subgroup rank
at most `r`, bounds `a, b` for `lowerCentralSeries` at index `n` give bounds
`upClass p a n, upRank p r a b n` for the group. -/
private lemma up [Finite G] (hG : IsPGroup q G) (hp : p.Prime) (hne : q ≠ p)
    (he : φ ^ p = 1) (hr : RankLE (fixedSubgroup φ) r) (a b n : ℕ)
    (h : NilpotentByRankLE ((⊤ : Subgroup G).lowerCentralSeries n) a b) :
    NilpotentByRankLE G (upClass p a n) (upRank p r a b n) := by
  induction n generalizing G with
  | zero =>
    exact good_inj (Subgroup.topEquiv (G := G)).symm.toMonoidHom
      (Subgroup.topEquiv (G := G)).symm.injective h
  | succ n ih =>
    let D := _root_.commutator G
    let X := (⊤ : Subgroup D).lowerCentralSeries n
    let Y := (⊤ : Subgroup G).lowerCentralSeries (n + 1)
    let f := D.subtype.comp X.subtype
    have hmem (x : X) : f x ∈ Y := lcs_shift G n (mem_map_of_mem D.subtype x.property)
    have hg : NilpotentByRankLE X a b := good_inj (f.codRestrict Y hmem)
      (fun _ _ hh => Subtype.ext (Subtype.ext (congrArg (fun y : Y => y.val) hh))) h
    obtain ⟨ψ, hψ, hf, _⟩ := restrictAut φ he hr D
      (characteristic_iff_map_eq.mp (inferInstance : D.Characteristic) φ)
    exact extend_derived hG hp hne he hr (ih (hG.to_subgroup D) hψ hf hg)

/-- The class bound in `from_drop`. -/
public def finalClass (p c : ℕ) := upClass p (outC p c) c

/-- The quotient-rank bound in `from_drop`. -/
public def finalRank (p r c d : ℕ) := p * (r * threshold p r c d) +
  enlarge (finalClass p c) (upRank p r (outC p c) (outD p r c) c)

include hq in
/-- For distinct primes `p` and `q`, the hypotheses `Drop p r c d` and `Drop p 0 c 0` give bounds
`finalClass p c, finalRank p r c d` for every finite `q`-group with `φ ^ p = 1` and fixed-subgroup
rank at most `r`. -/
public theorem from_drop [Finite G] (hG : IsPGroup q G) (hp : p.Prime) (hne : q ≠ p)
    (he : φ ^ p = 1) (hr : RankLE (fixedSubgroup φ) r)
    (drop : Drop p r c d) (free : Drop p 0 c 0) :
    NilpotentByRankLE G (finalClass p c) (finalRank p r c d) := by
  have : Fact p.Prime := ⟨hp⟩
  let b := threshold p r c d
  let R := residual G b
  have hR : NilpotentByRankLE R (outC p c) (outD p r c) := residual_good hG hp hne he hr drop
  obtain ⟨X, hX, hcost, hx⟩ := separate hG (fixedSubgroup φ) hr b
  obtain ⟨K, hn, hk, hle, hc⟩ := take_core hp.pos he X hcost
  obtain ⟨ψ, hψ, hrψ, hval⟩ := restrictAut φ he hr K hk
  let N := R.comap K.subtype
  have hN : N.map ψ.toMonoidHom = N := by
    apply SamePrime.invariant
    intro x hz
    change (ψ x).val ∈ R
    rw [hval]
    exact (characteristic_iff_map_eq.mp (inferInstance : R.Characteristic) φ).le
      (mem_map_of_mem φ.toMonoidHom (show x.val ∈ R from hz))
  obtain ⟨δ, hδ, _, f, hf, hfv⟩ := quotient_fixed (hG.to_subgroup K) hne hψ N hN
  have hfix : ∀ x ∈ fixedSubgroup δ, x = 1 := by
    intro x h
    obtain ⟨y, hy⟩ := hf ⟨x, h⟩
    have hu : y.val.val ∈ fixedSubgroup φ := by
      change φ y.val.val = y.val.val
      rw [← hval, show ψ y.val = y.val from y.property]
    have hv : y.val ∈ N := hx ⟨hu, hle y.val.property⟩
    exact (congrArg (fun z : fixedSubgroup δ => z.val) hy.symm).trans
      ((hfv y).trans ((QuotientGroup.eq_one_iff _).mpr hv))
  have hnil := free_class ((hG.to_subgroup K).to_quotient N) hp hne hδ hfix free
  let Z := (⊤ : Subgroup K).lowerCentralSeries c
  have hz : Z ≤ N := by
    let e := QuotientGroup.mk' N
    refine le_trans ?_ (show e.ker ≤ N from (QuotientGroup.ker_mk' _).le)
    unfold Z
    rw [← Subgroup.map_eq_bot_iff, map_lowerCentralSeries,
      Subgroup.map_top_of_surjective e (QuotientGroup.mk'_surjective _)]
    exact hnil
  let j := (K.subtype.comp Z.subtype).codRestrict R (fun x => hz x.property)
  have hj : Function.Injective j := fun _ _ hh => Subtype.ext (Subtype.ext
    (congrArg (fun z : R => z.val) hh))
  have hgood := up (hG.to_subgroup K) hp hne hψ hrψ (outC p c) (outD p r c) c (good_inj j hj hR)
  exact liftGood hG K (rank_of_cost hc) hgood

end ClassReduction

end MathlibExt.GroupTheory.PrimeOrderAutomorphism.Internal
