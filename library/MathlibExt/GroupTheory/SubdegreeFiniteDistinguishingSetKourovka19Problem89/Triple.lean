/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Sampling

/-!
# Bases from orbits on triples

Suppose a faithful doubly transitive action of finite degree `n` is not triply
transitive. Choose an orbit on distinct triples with at most half the points
completing each ordered pair. Double counting gives many pairs that distinguish
any two points. A matching in a bipartite graph gives lists with distinct entries
in each column. For natural numbers `s` and `k` with `1 < s`, `n ^ 2 * s < 2 ^ k`,
and `4 * (s ^ 2 * k) ≤ n`, sampling gives a base of size at most `2 * n / s`.
-/

namespace DistinguishingSet

open Finset MulAction

variable {Y : Type*} [Fintype Y]

-- A maximum matching meets every edge in at least one of its columns.
omit [Fintype Y] in
open Classical in
private theorem matching {d m : ℕ} (E : Finset (Y × Y)) (hd : 0 < d)
    (h : 2 * m * d ≤ #E)
    (h₁ : ∀ x, #{e ∈ E | e.1 = x} ≤ d) (h₂ : ∀ y, #{e ∈ E | e.2 = y} ≤ d) :
    ∃ u v : Fin m ↪ Y, ∀ i, (u i, v i) ∈ E := by
  let L := E.powerset.filter fun S : Finset (Y × Y) =>
    Set.InjOn Prod.fst (S : Set (Y × Y)) ∧ Set.InjOn Prod.snd (S : Set (Y × Y))
  obtain ⟨S, hS, hmax⟩ := L.exists_max_image card ⟨∅, by simp [L]⟩
  simp only [L, mem_filter, mem_powerset] at hS
  let row (e : Y × Y) := E.filter fun p => p.1 = e.1
  let col (e : Y × Y) := E.filter fun p => p.2 = e.2
  have cover : E ⊆ S.biUnion (fun e => row e ∪ col e) := by
    intro p hp
    by_contra hn
    have free (e) (he : e ∈ S) : p.1 ≠ e.1 ∧ p.2 ≠ e.2 := by
      constructor
      · exact fun h => hn (mem_biUnion.mpr ⟨e, he, mem_union_left _ (mem_filter.mpr ⟨hp, h⟩)⟩)
      · exact fun h => hn (mem_biUnion.mpr ⟨e, he, mem_union_right _ (mem_filter.mpr ⟨hp, h⟩)⟩)
    have hnot : p ∉ S := fun h => (free p h).1 rfl
    have add {f : Y × Y → Y} (hf : Set.InjOn f (S : Set (Y × Y)))
        (hfree : ∀ e ∈ S, f p ≠ f e) : Set.InjOn f ↑(insert p S) := by
      intro a ha b hb hab
      rcases mem_insert.mp ha with rfl | haS <;> rcases mem_insert.mp hb with rfl | hbS
      · rfl
      · exact (hfree _ hbS hab).elim
      · exact (hfree _ haS hab.symm).elim
      · exact hf haS hbS hab
    have hi : insert p S ∈ L :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hp hS.1),
        add hS.2.1 (fun e he => (free e he).1), add hS.2.2 (fun e he => (free e he).2)⟩
    exact (Nat.not_succ_le_self #S) (by simpa [card_insert_of_notMem hnot] using hmax _ hi)
  have bound : #E ≤ 2 * #S * d := by
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum fun e _ => (card_union_le _ _).trans
      (Nat.add_le_add (h₁ e.1) (h₂ e.2))).trans_eq ?_
    rw [sum_const, smul_eq_mul]
    ring
  have hm : m ≤ #S := Nat.le_of_mul_le_mul_left
    (Nat.le_of_mul_le_mul_right (h.trans bound) hd) (by decide : 0 < 2)
  obtain ⟨f⟩ : Nonempty (Fin m ↪ S) := Function.Embedding.nonempty_of_card_le (by simpa using hm)
  let u : Fin m ↪ Y := ⟨fun i => (f i).val.1,
    fun i j h => f.injective (Subtype.ext (hS.2.1 (f i).property (f j).property h))⟩
  let v : Fin m ↪ Y := ⟨fun i => (f i).val.2,
    fun i j h => f.injective (Subtype.ext (hS.2.2 (f i).property (f j).property h))⟩
  exact ⟨u, v, fun i => hS.1 (f i).property⟩

variable (G : Type*) [Group G] [MulAction G Y]

-- The two distinguished positions have constant fiber size off the diagonal.
open Classical in
private theorem pair_count (h₂ : IsMultiplyPretransitive G Y 2)
    {A : Type*} [Fintype A] [MulAction G A] (R : Y → Y → A → Prop)
    (hdiag : ∀ x y a, R x y a → x ≠ y)
    (hinv : ∀ (g : G) x y a, R x y a → R (g • x) (g • y) (g • a))
    {x y : Y} (hxy : x ≠ y) :
    (∑ u, ∑ v, ∑ a, if R u v a then 1 else 0) =
      Fintype.card Y * (Fintype.card Y - 1) * #{a | R x y a} := by
  have row (u v : Y) :
      (∑ a, if R u v a then 1 else 0) = if v = u then 0 else #{a | R x y a} := by
    split
    · next h =>
      exact sum_eq_zero fun a _ => ite_eq_right fun ha => hdiag _ _ _ ha h.symm
    · next h =>
      obtain ⟨g, hx, hy⟩ := is_two_pretransitive_iff.mp h₂ hxy (Ne.symm h)
      rw [card_filter]
      symm
      apply Fintype.sum_equiv (MulAction.toPerm g)
      intro a
      have e : R x y a ↔ R u v (g • a) :=
        ⟨fun ha => by simpa [hx, hy] using hinv g _ _ _ ha,
         fun ha => by simpa [← hx, ← hy] using hinv g⁻¹ _ _ _ ha⟩
      simp only [MulAction.toPerm_apply, e]
  simp_rw [row]
  have tot (u : Y) :
      (∑ v, if v = u then 0 else #{a | R x y a}) =
        (Fintype.card Y - 1) * #{a | R x y a} := by
    rw [sum_ite, sum_const_zero, zero_add, sum_const, smul_eq_mul]
    rw [show {v ∈ (univ : Finset Y) | ¬v = u} = (univ : Finset Y).erase u by ext; simp,
      card_erase_of_mem (mem_univ _), card_univ]
  simp_rw [tot]
  rw [sum_const, card_univ, smul_eq_mul, mul_assoc]

-- Count triples with each choice of the two distinguished positions.
open Classical in
private theorem degrees (h₂ : IsMultiplyPretransitive G Y 2)
    (R : Y → Y → Y → Prop)
    (hdis : ∀ x u v, R x u v → x ≠ u ∧ x ≠ v ∧ u ≠ v)
    (hi : ∀ (g : G) x u v, R x u v → R (g • x) (g • u) (g • v))
    {x y : Y} (hxy : x ≠ y) :
    ∀ u : Y, #{v | R x u v} ≤ #{z | R z x y} ∧ #{v | R x v u} ≤ #{z | R z x y} := by
  have h : 1 < Fintype.card Y := Fintype.one_lt_card_iff_nontrivial.mpr ⟨x, y, hxy⟩
  have hp : 0 < Fintype.card Y * (Fintype.card Y - 1) := Nat.mul_pos (by omega) (by omega)
  have ha := pair_count G h₂ (fun u v z => R z u v) (fun u v z hz => (hdis z u v hz).2.2)
    (fun g u v z => hi g z u v) hxy
  intro u
  by_cases hx : x = u
  · subst u
    have h₁ (v) : ¬R x x v := fun hv => (hdis _ _ _ hv).1 rfl
    have h₂' (v) : ¬R x v x := fun hv => (hdis _ _ _ hv).2.1 rfl
    simp [h₁, h₂']
  have hb := pair_count G h₂ R (fun a b c h => (hdis a b c h).1) hi hx
  have hc := pair_count G h₂ (fun a b c => R a c b) (fun a b c h => (hdis a c b h).2.1)
    (fun g a b c => hi g a c b) hx
  have rot : (∑ u, ∑ v, ∑ z, if R z u v then 1 else 0) =
      ∑ z, ∑ u, ∑ v, if R z u v then 1 else 0 := by
    rw [sum_comm (s := univ) (t := univ) (f := fun z u => ∑ v, if R z u v then 1 else 0)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [rot] at ha
  have rot' : (∑ a, ∑ b, ∑ c, if R a c b then 1 else 0) =
      ∑ a, ∑ b, ∑ c, if R a b c then 1 else 0 := sum_congr rfl fun _ _ => sum_comm
  rw [rot'] at hc
  exact ⟨Nat.le_of_mul_le_mul_left (hb.symm.trans ha).le hp,
    Nat.le_of_mul_le_mul_left (hc.symm.trans ha).le hp⟩

open Classical in
private theorem distinguishing_pairs (h₂ : IsMultiplyPretransitive G Y 2)
    (R : Y → Y → Y → Prop)
    (hdis : ∀ x u v, R x u v → x ≠ u ∧ x ≠ v ∧ u ≠ v)
    (hi : ∀ (g : G) x u v, R x u v → R (g • x) (g • u) (g • v))
    {x y : Y} (hxy : x ≠ y) {m : ℕ} (hm : 4 * m ≤ Fintype.card Y)
    (hd : 0 < #{z | R z x y}) (hs : 2 * #{z | R z x y} ≤ Fintype.card Y) :
    ∃ u v : Fin m ↪ Y, ∀ i (g : G), g • x = y → g • u i = u i → g • v i ≠ v i := by
  let W (a b : Y) (p : Y × Y) := R a p.1 p.2 ∧ ¬R b p.1 p.2
  let dec (a b : Y) (p : Y × Y) : Decidable (W a b p) := Classical.propDecidable _
  have hW (g : G) (a b : Y) (p : Y × Y) (h : W a b p) : W (g • a) (g • b) (g • p) := by
    refine ⟨hi g _ _ _ h.1, fun h' => h.2 ?_⟩
    change R (g • b) (g • p.1) (g • p.2) at h'
    simpa using hi g⁻¹ _ _ _ h'
  have ha := pair_count G h₂ W (fun a b p h e => h.2 (e ▸ h.1)) hW hxy
  have hb := pair_count G h₂ (fun u v (p : Y × Y) => W p.1 p.2 (u, v))
    (fun u v p h => (hdis _ _ _ h.1).2.2) (fun g u v p h => hW g _ _ _ h) hxy
  have hp : 1 < Fintype.card Y := Fintype.one_lt_card_iff_nontrivial.mpr ⟨x, y, hxy⟩
  have he : #{p | W x y p} = #{p : Y × Y | W p.1 p.2 (x, y)} := by
    apply Nat.eq_of_mul_eq_mul_left
      (show 0 < Fintype.card Y * (Fintype.card Y - 1) from Nat.mul_pos (by omega) (by omega))
    rw [← ha, ← hb]
    have hsum := sum_comm (s := (univ : Finset (Y × Y))) (t := (univ : Finset (Y × Y)))
      (f := fun p q => if W p.1 p.2 q then 1 else 0)
    simpa only [Fintype.sum_prod_type] using hsum
  let S := univ.filter fun z => R z x y
  let E := univ.filter (W x y)
  have hcard : 2 * m * #S ≤ #E := by
    have eq : {p ∈ (univ : Finset (Y × Y)) | W p.1 p.2 (x, y)} = S ×ˢ Sᶜ := by
      ext p
      simp [S, W]
    unfold E
    rw [he, eq, card_product, card_compl, mul_comm]
    exact Nat.mul_le_mul_left _ (by unfold S; omega)
  have deg := degrees G h₂ R hdis hi hxy
  obtain ⟨u, v, huv⟩ := matching E hd hcard
    (fun a => (card_le_card_of_injOn Prod.snd (fun p hp => mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp hp).2 ▸ (mem_filter.mp (mem_filter.mp hp).1).2.1⟩)
      (fun _ hp _ hq e => Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e)).trans
        (deg a).1)
    (fun a => (card_le_card_of_injOn Prod.fst (fun p hp => mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp hp).2 ▸ (mem_filter.mp (mem_filter.mp hp).1).2.1⟩)
      (fun _ hp _ hq e => Prod.ext e ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm))).trans
        (deg a).2)
  refine ⟨u, v, fun i g hg hu hv => ?_⟩
  obtain ⟨hx, hy⟩ := (mem_filter.mp (huv i)).2
  exact hy (by simpa only [hg, hu, hv] using hi g x (u i) (v i) hx)

/-- In a faithful doubly transitive action of finite degree `n` which is not triply transitive,
there is a base of size at most `2 * n / s` whenever `1 < s`, `n ^ 2 * s < 2 ^ k` and
`4 * (s ^ 2 * k) ≤ n`. -/
public theorem triple_base [FaithfulSMul G Y] {s k : ℕ}
    (h₂ : IsMultiplyPretransitive G Y 2) (h₃ : ¬IsMultiplyPretransitive G Y 3)
    (hs : 1 < s) (hsize : Fintype.card Y ^ 2 * s < 2 ^ k)
    (hm : 4 * (s ^ 2 * k) ≤ Fintype.card Y) :
    ∃ B : Finset Y, s * #B ≤ 2 * Fintype.card Y ∧ fixingSubgroup G (B : Set Y) = ⊥ := by
  classical
  have ex : ∃ a b : Fin 3 ↪ Y, ∀ g : G, g • a ≠ b := by
    by_contra! h
    exact h₃ ⟨h⟩
  obtain ⟨a, b, hab⟩ := ex
  let R (t : Fin 3 ↪ Y) (x u v : Y) :=
    ∃ g : G, g • t 0 = x ∧ g • t 1 = u ∧ g • t 2 = v
  have dis (t : Fin 3 ↪ Y) (x u v : Y) (h : R t x u v) : x ≠ u ∧ x ≠ v ∧ u ≠ v := by
    obtain ⟨g, rfl, rfl, rfl⟩ := h
    have f := (MulAction.injective (β := Y) g).comp t.injective
    exact ⟨f.ne (by decide : (0 : Fin 3) ≠ 1), f.ne (by decide : (0 : Fin 3) ≠ 2),
      f.ne (by decide : (1 : Fin 3) ≠ 2)⟩
  have hi (t : Fin 3 ↪ Y) (g : G) (x u v : Y) (h : R t x u v) : R t (g • x) (g • u) (g • v) := by
    obtain ⟨f, rfl, rfl, rfl⟩ := h
    exact ⟨g * f, mul_smul _ _ _, mul_smul _ _ _, mul_smul _ _ _⟩
  apply base_of_pairs G hs hsize
  intro x y hxy
  let S (t : Fin 3 ↪ Y) := univ.filter fun z => R t z x y
  have pos (t : Fin 3 ↪ Y) : 0 < #(S t) := by
    obtain ⟨g, hx, hy⟩ := is_two_pretransitive_iff.mp h₂ (t.injective.ne (by decide :
      (1 : Fin 3) ≠ 2)) hxy
    exact card_pos.mpr ⟨g • t 0, mem_filter.mpr ⟨mem_univ _, g, rfl, hx, hy⟩⟩
  have hd : Disjoint (S a) (S b) := by
    rw [disjoint_left]
    intro z hza hzb
    obtain ⟨g, h₀, h₁, h₂'⟩ := (mem_filter.mp hza).2
    obtain ⟨f, k₀, k₁, k₂⟩ := (mem_filter.mp hzb).2
    apply hab (f⁻¹ * g)
    ext i
    rw [smul_apply, mul_smul, inv_smul_eq_iff]
    fin_cases i <;>
      first | exact h₀.trans k₀.symm | exact h₁.trans k₁.symm | exact h₂'.trans k₂.symm
  have hle := card_le_univ (S a ∪ S b)
  rw [card_union_of_disjoint hd] at hle
  obtain ⟨t, ht⟩ : ∃ t, 2 * #(S t) ≤ Fintype.card Y := by
    by_cases h : #(S a) ≤ #(S b)
    · exact ⟨a, by omega⟩
    · exact ⟨b, by omega⟩
  exact distinguishing_pairs G h₂ (R t) (dis t) (hi t) hxy hm (pos t) ht

end DistinguishingSet
