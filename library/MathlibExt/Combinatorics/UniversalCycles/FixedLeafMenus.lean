/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.PacketMenus
public import MathlibExt.Combinatorics.UniversalCycles.AssignedLeafMenus
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Terminal planting with a density tolerance independent of the leaf size
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem half_pool {V : Type*} [DecidableEq V] (Y F : Finset V) {a n : ℕ}
    (large : n ≤ a * Y.card) (cost : 2 * a * F.card ≤ n) : n ≤ 2 * a * (Y \ F).card := by
  have cut := Finset.card_sdiff_add_card_inter Y F
  have inter := Finset.card_le_card (Finset.inter_subset_right (s₁ := Y) (s₂ := F))
  have le := Nat.mul_le_mul_left (2*a) (show Y.card ≤ (Y \ F).card + F.card by omega)
  rw [Nat.mul_add] at le
  have double := (Nat.mul_le_mul_left 2 large).trans_eq (Nat.mul_assoc ..).symm; omega

private theorem near_sub {V : Type*} [DecidableEq V] (a b : Finset V) (s : Finset V)
    (H : Finset (Finset V)) (r : ℕ) (sub : a ⊆ b) :
    ((a.powersetCard r \ H).filter (s ⊆ ·)).card ≤ ((b.powersetCard r \ H).filter (s ⊆ ·)).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.sdiff_subset_sdiff_left _
    (fun _ he ↦ Finset.mem_powersetCard.mpr ⟨(Finset.mem_powersetCard.mp he).1.trans sub,
      (Finset.mem_powersetCard.mp he).2⟩)))

private theorem one_leaf (r q a : ℕ) (hr : 0 < r) (rq : r ≤ q) (ha : 0 < a) :
    ∃ d : ℕ, 0 < d ∧ ∀ M, ∃ N h : ℕ, 0 < N ∧ ∀ n ≥ N, ∀ D Y : Finset (Fin n),
      ∀ H : Finset (Finset (Fin n)), D.card ≤ M → Disjoint Y D → n ≤ a * Y.card →
      (∀ s : Finset (Fin n), s.card = r-1 →
        (((D ∪ Y).powersetCard r \ H).filter (s ⊆ ·)).card ≤ n/d) →
      ∃ T ⊆ Y, ∃ A ⊆ H, T.card ≤ h ∧ A.card ≤ h ∧ (∀ e ∈ A, e ⊆ D ∪ T ∧ ¬e ⊆ D) ∧
        HasPathPartition r q A ∧ ∀ L ⊆ D.powersetCard r, q ∣ L.card →
          HasPathPartition r q (A ∪ L) := by
  classical
  obtain ⟨d,N,h,_,dp,np,plant⟩ := plant_assigned_leaf_menus r q (q*r) 1 (2*a) hr rq (by decide)
    (by omega)
  refine ⟨d,dp,fun M ↦ ?_⟩
  let count := 2 ^ (M.choose r)
  let s := r*h
  let cap := count*(s+h)
  refine ⟨max N (2*a*(count*s)),cap,np.trans_le (le_max_left ..),?_⟩
  intro n large D Y H ds sep room miss
  let K := D.powersetCard r
  let J := K.powersetCard q
  have limit : J.card ≤ count := by
    apply (Finset.card_le_card (show J ⊆ K.powerset from fun e he ↦ Finset.mem_powerset.mpr
      (Finset.mem_powersetCard.mp he).1)).trans
    rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by decide)
      ((Finset.card_powersetCard ..).le.trans (Nat.choose_le_choose r ds))
  let Spec (z A : Finset (Finset (Fin n))) (T : Finset (Fin n)) :=
    A ⊆ H ∧ A.card ≤ h ∧ (∀ e ∈ A, e ⊆ D ∪ T ∧ ¬e ⊆ D) ∧
      HasPathPartition r q A ∧ HasPathPartition r q (A ∪ z)
  let Good (z : Finset (Finset (Fin n))) (T : Finset (Fin n)) := ∃ A, Spec z A T
  have pick (z) (hz : z ∈ J) (F : Finset (Fin n)) (_hf : F ⊆ Y) (price : F.card ≤ J.card*s) :
      ∃ T ⊆ Y \ F, T.card ≤ s ∧ Good z T := by
    let R := z.biUnion id
    obtain ⟨zk,card⟩ := Finset.mem_powersetCard.mp hz
    have root : R ⊆ D := fun v hv ↦ by
      obtain ⟨e,he,hit⟩ := Finset.mem_biUnion.mp hv
      exact (Finset.mem_powersetCard.mp (zk he)).1 hit
    have size : R.card ≤ q*r := (Finset.card_biUnion_le_card_mul z id r
      (fun e he ↦ (Finset.mem_powersetCard.mp (zk he)).2.le)).trans_eq (congrArg (· * r) card)
    have fit : n ≤ 2*a*(Y \ F).card := half_pool Y F room ((Nat.mul_le_mul_left (2*a)
      (price.trans (Nat.mul_le_mul_right s limit))).trans ((le_max_right ..).trans large))
    obtain ⟨T,A,each,_⟩ := plant n ((le_max_left ..).trans large) Unit (fun _ ↦ R)
      (fun _ ↦ Y \ F) (fun _ ↦ H) (by
        simp only [Fintype.card_unit,Nat.one_mul]; omega)
      (fun _ ↦ ⟨size,sep.mono Finset.sdiff_subset root,fit⟩) (fun _ u uc ↦
        (near_sub _ _ u H r (Finset.union_subset_union root Finset.sdiff_subset)).trans (miss u uc))
    obtain ⟨ty,tc,ah,ac,area,part,absorb⟩ := each ()
    refine ⟨T (),ty,tc,A (),ah,ac,fun e he ↦ ?_,part,absorb z (fun e he ↦
      Finset.mem_powersetCard.mpr ⟨fun v hv ↦ Finset.mem_biUnion.mpr ⟨e,he,hv⟩,
        (Finset.mem_powersetCard.mp (zk he)).2⟩) (card ▸ dvd_rfl)⟩
    have loc := area e he
    obtain ⟨v,ve,vr⟩ := Finset.not_subset.mp loc.2
    exact ⟨loc.1.trans (Finset.union_subset_union_left root),fun ed ↦ Finset.disjoint_left.mp sep
      (Finset.sdiff_subset (ty ((Finset.mem_union.mp (loc.1 ve)).resolve_left vr))) (ed ve)⟩
  obtain ⟨T,valid,dis,sz⟩ := disjoint_packet_supports J Y s Good pick
  let A (z : Finset (Finset (Fin n))) := if hz : z ∈ J then ((valid z hz).2.2).choose else ∅
  have spec (z) (hz : z ∈ J) : Spec z (A z) (T z) := by
    simpa only [A,dite_eq_left hz] using ((valid z hz).2.2).choose_spec
  have apart : (↑J : Set (Finset (Finset (Fin n)))).PairwiseDisjoint A := by
    intro z hz w hw ne; apply Finset.disjoint_left.mpr; intro e ez ew
    obtain ⟨u,ue,ud⟩ := Finset.not_subset.mp ((spec z hz).2.2.1 e ez).2
    have letter (i) (hi : i ∈ J) (ei : e ∈ A i) : u ∈ T i :=
      (Finset.mem_union.mp (((spec i hi).2.2.1 e ei).1 ue)).resolve_left ud
    exact Finset.disjoint_left.mp (dis hz hw ne) (letter z hz ez) (letter w hw ew)
  have menu := combine_packet_menus r q (hr.trans_le rq) K A apart (fun z hz ↦
    ⟨Finset.disjoint_left.mpr (fun e he hK ↦ ((spec z hz).2.2.1 e he).2
      (Finset.mem_powersetCard.mp hK).1),(spec z hz).2.2.2⟩)
  refine ⟨J.biUnion T,fun v hv ↦ ?_,J.biUnion A,fun e he ↦ ?_,?_,?_,fun e he ↦ ?_,?_,menu⟩
  · obtain ⟨z,hz,vt⟩ := Finset.mem_biUnion.mp hv; exact (valid z hz).1 vt
  · obtain ⟨z,hz,ea⟩ := Finset.mem_biUnion.mp he; exact (spec z hz).1 ea
  · exact sz.trans (Nat.mul_le_mul limit (Nat.le_add_right ..))
  · exact (Finset.card_biUnion_le_card_mul J A h (fun z hz ↦ (spec z hz).2.1)).trans
      (Nat.mul_le_mul limit (Nat.le_add_left ..))
  · obtain ⟨z,hz,ea⟩ := Finset.mem_biUnion.mp he; obtain ⟨inc,old⟩ := (spec z hz).2.2.1 e ea
    exact ⟨inc.trans (Finset.union_subset_union_right (fun v hv ↦ Finset.mem_biUnion.mpr
      ⟨z,hz,hv⟩)),old⟩
  · simpa only [Finset.union_empty] using menu ∅ (Finset.empty_subset _) (by simp)

/-- **A missing-degree tolerance independent of the assigned leaf size.** Fix positive
population and pool factors $b,a$ and path parameters $1\le r\le q$. Choose the deletion
denominator $d$ before the maximum terminal size $M$. With at most $bn$ sheets and a
disjoint personal pool $Y_i$ of size at least $n/a$ for each prescribed leaf $D_i$, assume
at most $n/d$ missing extensions per root on $D_i\cup Y_i$. For sufficiently large $n$
there are universal path absorbers in the true hosts on these very leaves. Both edge
count and auxiliary support size are bounded; each letter is used by only boundedly
many auxiliary supports. Size, reuse, and the threshold may depend on $M$, but the
required density does not. Different sheets may use identical leaves or overlapping pools.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: rooted absorbers; threshold ordering for prescribed terminal
supports)][glockKuhnLoOsthus2023]. -/
public theorem fixed_density_leaf_menus (r q b a : ℕ) (hr : 0 < r) (rq : r ≤ q)
    (hb : 0 < b) (ha : 0 < a) : ∃ d : ℕ, 0 < d ∧ ∀ M, ∃ N h c : ℕ, 0 < N ∧ ∀ n ≥ N,
    ∀ (I : Type) [Fintype I] (D Y : I → Finset (Fin n)) (H : I → Finset (Finset (Fin n))),
      Fintype.card I ≤ b * n → (∀ i, (D i).card ≤ M ∧ Disjoint (Y i) (D i) ∧ n ≤ a * (Y i).card) →
      (∀ i (s : Finset (Fin n)), s.card = r - 1 →
        (((D i ∪ Y i).powersetCard r \ H i).filter (s ⊆ ·)).card ≤ n / d) →
      ∃ (T : I → Finset (Fin n)) (A : I → Finset (Finset (Fin n))),
        (∀ i, T i ⊆ Y i ∧ (T i).card ≤ h ∧ A i ⊆ H i ∧ (A i).card ≤ h ∧
          (∀ e ∈ A i, e ⊆ D i ∪ T i ∧ ¬e ⊆ D i) ∧ HasPathPartition r q (A i) ∧
          ∀ L ⊆ (D i).powersetCard r, q ∣ L.card → HasPathPartition r q (A i ∪ L)) ∧
        ∀ v, (Finset.univ.filter fun i ↦ v ∈ T i).card ≤ c := by
  classical
  obtain ⟨d,dp,install⟩ := one_leaf r q (2*a) hr rq (by omega)
  refine ⟨d,dp,fun M ↦ ?_⟩
  obtain ⟨N,h,np,leaf⟩ := install M
  refine ⟨N,h,2*a*b*(h+1),np,?_⟩
  intro n big I fi D Y H count data density
  let Good (i : I) (T : Finset (Fin n)) := T ⊆ Y i ∧ ∃ A ⊆ H i, A.card ≤ h ∧
    (∀ e ∈ A, e ⊆ D i ∪ T ∧ ¬e ⊆ D i) ∧ HasPathPartition r q A ∧
      ∀ L ⊆ (D i).powersetCard r, q ∣ L.card → HasPathPartition r q (A ∪ L)
  obtain ⟨T,ok,reuse⟩ := select_thin_supports n (2*a) b h hb count Good (fun i F cheap ↦ by
    obtain ⟨T,ty,A,ah,tc,ac,supp,part,menu⟩ := leaf n big (D i) (Y i \ F) (H i) (data i).1
      ((data i).2.1.mono_left Finset.sdiff_subset) (half_pool _ _ (data i).2.2 cheap)
      (fun s sc ↦ (near_sub _ _ s _ _ (Finset.union_subset_union_right Finset.sdiff_subset)).trans
        (density i s sc))
    exact ⟨T,tc,Finset.disjoint_left.mpr (fun v hv ↦ (Finset.mem_sdiff.mp (ty hv)).2),
      ty.trans Finset.sdiff_subset,A,ah,ac,supp,part,menu⟩)
  choose A inside card support part absorb using fun i ↦ (ok i).2.2
  exact ⟨T,A,fun i ↦ ⟨(ok i).2.1,(ok i).1,inside i,card i,support i,part i,absorb i⟩,reuse⟩

end MathlibExt.Combinatorics.UniversalCycles
