/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.GroupAction.Primitive
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Ring
import MathlibExt.GroupTheory.SubdegreeFiniteDistinguishingSetKourovka19Problem89.Sampling

/-!
# Separating points in primitive actions

Two points are separated at a coordinate if no element fixing that coordinate
takes one point to the other. The number of separating coordinates is an invariant
distance. In a finite primitive action its diameter is at most the square of the
distance between any distinct pair. We obtain this by applying Rudio's theorem to
successive balls. When the action is not doubly transitive, a second application
bounds the degree in terms of the diameter.
-/

namespace DistinguishingSet

open Finset MulAction
open scoped Pointwise

variable (G : Type*) [Group G] {Y : Type*} [Fintype Y] [MulAction G Y]

private noncomputable def sep (x y : Y) : Finset Y := by
  classical
  exact univ.filter fun z => ¬∃ g : G, g • z = z ∧ g • x = y

private lemma mem_sep {x y z : Y} :
    z ∈ sep G x y ↔ ¬∃ g : G, g • z = z ∧ g • x = y := by
  classical
  simp [sep]

private lemma sep_triangle (x y z : Y) :
    #(sep G x z) ≤ #(sep G x y) + #(sep G y z) := by
  classical
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro a ha
  rw [mem_union, mem_sep, mem_sep]
  by_contra! h
  obtain ⟨⟨g, hga, hg⟩, f, hfa, hf⟩ := h
  exact mem_sep G |>.mp ha <| ⟨f * g, by rw [mul_smul, hga, hfa], by rw [mul_smul, hg, hf]⟩

private lemma sep_invariant (g : G) (x y : Y) :
    #(sep G (g • x) (g • y)) = #(sep G x y) := by
  have h (t : G) (a b c : Y) (hc : c ∈ sep G a b) : t • c ∈ sep G (t • a) (t • b) := by
    rw [mem_sep] at hc ⊢
    rintro ⟨f, hfc, hfa⟩
    exact hc ⟨t⁻¹ * (f * t), by rw [mul_smul, mul_smul, hfc, inv_smul_smul],
      by rw [mul_smul, mul_smul, hfa, inv_smul_smul]⟩
  symm
  refine card_bij' (fun z _ => g • z) (fun z _ => g⁻¹ • z) (h g x y) ?_
    (fun _ _ => inv_smul_smul _ _) (fun _ _ => smul_inv_smul _ _)
  intro z hz
  simpa using h g⁻¹ _ _ z hz

variable [IsPreprimitive G Y]

-- Crossing the ith ball produces a separator whose distance to b lies in
-- (iδ, (i+1)δ]. The intervals are disjoint.
private theorem diameter_bound {a b : Y} (hab : a ≠ b) (c d : Y) :
    #(sep G c d) ≤ #(sep G a b) ^ 2 := by
  classical
  let δ := #(sep G a b)
  by_contra! h
  have witness (i : Fin (δ + 1)) :
      ∃ z ∈ sep G a b, i.val * δ < #(sep G z b) ∧ #(sep G z b) ≤ (i.val + 1) * δ := by
    let U := {y : Y | #(sep G c y) ≤ i.val * δ}
    have hu : U.Nonempty := by
      refine ⟨c, ?_⟩
      have hz : sep G c c = ∅ := eq_empty_of_forall_notMem fun z hz =>
        (mem_sep G).mp hz ⟨1, one_smul _ _, one_smul _ _⟩
      change #(sep G c c) ≤ _
      simp [hz]
    have hn : U ≠ Set.univ := by
      intro hall
      have hd : #(sep G c d) ≤ i.val * δ := show d ∈ U from hall.symm ▸ Set.mem_univ d
      rw [sq] at h
      exact h.not_ge (hd.trans (Nat.mul_le_mul_right δ (Nat.le_of_lt_succ i.isLt)))
    obtain ⟨g, hga, hgb⟩ := IsPreprimitive.exists_mem_smul_and_notMem_smul
      (G := G) U.toFinite hu hn hab
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hga hgb
    have hlo : #(sep G (g • c) a) ≤ i.val * δ := by
      simpa only [← sep_invariant G g c (g⁻¹ • a), smul_inv_smul] using
        (show #(sep G c (g⁻¹ • a)) ≤ _ from hga)
    have hhi : i.val * δ < #(sep G (g • c) b) := by
      have h' : i.val * δ < #(sep G c (g⁻¹ • b)) := Nat.lt_of_not_ge hgb
      rwa [← sep_invariant G g c (g⁻¹ • b), smul_inv_smul] at h'
    refine ⟨g • c, ?_, hhi, ?_⟩
    · rw [mem_sep]
      rintro ⟨f, hf, hfa⟩
      have eq := sep_invariant G f (g • c) a
      rw [hf, hfa] at eq
      exact hhi.not_ge (eq.le.trans hlo)
    · rw [add_mul, one_mul]
      exact (sep_triangle G _ a _).trans (Nat.add_le_add_right hlo _)
  choose z hz hlow hhigh using witness
  have mono : StrictMono (fun i => #(sep G (z i) b)) := by
    intro i j hij
    exact lt_of_le_of_lt ((hhigh i).trans (Nat.mul_le_mul_right δ hij)) (hlow j)
  have hi : Function.Injective (fun i => (⟨z i, hz i⟩ : sep G a b)) :=
    fun _ _ he => mono.injective (congrArg (fun t : sep G a b => #(sep G t.val b)) he)
  have he := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin, Fintype.card_coe] at he
  exact Nat.not_succ_le_self δ he

-- The complement of a suborbit cannot be too small. If x is the base point
-- and y is another point in the complement, move x into the complement and
-- y out of it. Acting next by the stabilizer of x covers the entire suborbit.
private theorem suborbit_bound (h₂ : ¬IsMultiplyPretransitive G Y 2) (x c : Y)
    (B : Finset Y) (hB : ∀ y, y ∈ B ↔ x ∈ sep G c y) :
    Fintype.card Y ≤ #B + #B ^ 2 + 1 := by
  classical
  have outside (y : Y) : y ∉ B ↔ ∃ g : G, g • x = x ∧ g • c = y := by
    rw [hB, mem_sep, not_not]
  by_cases he : c = x
  · have hsub : (univ : Finset Y) ⊆ B ∪ {x} := by
      intro y _
      rw [mem_union, mem_singleton]
      refine or_iff_not_imp_left.mpr fun hy => ?_
      obtain ⟨g, hg, h⟩ := (outside y).mp hy
      exact h.symm.trans (he ▸ hg)
    have h := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_univ, card_singleton] at h
    omega
  have hx : x ∈ B := by
    rw [hB, mem_sep]
    exact fun ⟨g, hx, hc⟩ => he (smul_left_cancel g (hc.trans hx.symm))
  have hy : ∃ y ∈ B, x ≠ y := by
    by_contra! hall
    apply h₂
    rw [is_two_pretransitive_iff]
    intro a b d e hab hde
    obtain ⟨g, hg⟩ := exists_smul_eq G a x
    obtain ⟨f, hf⟩ := exists_smul_eq G d x
    obtain ⟨r, hr, hr'⟩ := (outside (g • b)).mp fun h =>
      hab (smul_left_cancel g (hg.trans (hall _ h)))
    obtain ⟨s, hs, hs'⟩ := (outside (f • e)).mp fun h =>
      hde (smul_left_cancel f (hf.trans (hall _ h)))
    refine ⟨f⁻¹ * s * r⁻¹ * g, ?_, ?_⟩
    · simp only [mul_smul, hg, inv_smul_eq_iff, hf]
      rw [← hr, inv_smul_smul, hr, hs]
    · simp only [mul_smul, ← hr', inv_smul_smul, hs']
  obtain ⟨y, hy, hxy⟩ := hy
  have hn : (B : Set Y) ≠ Set.univ := by
    intro h
    exact (outside c).mpr ⟨1, one_smul _ _, one_smul _ _⟩ (show c ∈ (B : Set Y) from
      h.symm ▸ Set.mem_univ _)
  obtain ⟨g, hg, hg'⟩ := IsPreprimitive.exists_mem_smul_and_notMem_smul
    (G := G) B.finite_toSet ⟨x, hx⟩ hn hxy
  rw [Set.mem_smul_set_iff_inv_smul_mem] at hg hg'
  obtain ⟨s, hs, hs'⟩ := (outside _).mp hg'
  choose r hr using fun z : Y => exists_smul_eq G x z
  have cover : univ ⊆ B ∪ B.biUnion (fun z => B.image (fun w => r z • w)) := by
    intro w _
    rw [mem_union]
    refine or_iff_not_imp_left.mpr fun hw => ?_
    obtain ⟨t, ht, ht'⟩ := (outside _).mp hw
    have stable (k : G) (hk : k • x = x) {z : Y} (hz : z ∈ B) : k • z ∈ B := by
      rw [hB, mem_sep]
      rintro ⟨l, hl, hl'⟩
      exact (outside z).mpr ⟨k⁻¹ * l, by rw [mul_smul, hl, inv_smul_eq_iff, hk],
        by rw [mul_smul, hl', inv_smul_smul]⟩ hz
    let a := t * s⁻¹ * g⁻¹
    have ha : a • x ∈ B := by
      unfold a
      rw [mul_smul]
      exact stable _ (by rw [mul_smul, ← hs, inv_smul_smul, ht, hs]) hg
    have haw : a • y = w := by simp only [a, mul_smul, ← hs', inv_smul_smul, ht']
    refine mem_biUnion.mpr ⟨a • x, ha, mem_image.mpr ⟨(r (a • x))⁻¹ • w, ?_, smul_inv_smul _ _⟩⟩
    rw [← haw, ← mul_smul]
    exact stable _ (by rw [mul_smul, inv_smul_eq_iff, hr]) hy
  have h := (card_le_card cover).trans (card_union_le _ _)
  rw [card_univ] at h
  refine h.trans ((Nat.add_le_add_left (card_biUnion_le.trans ?_) _).trans (Nat.le_succ _))
  exact (sum_le_sum fun _ _ => card_image_le).trans_eq (by simp [sq])

private theorem separation_bound (h₂ : ¬IsMultiplyPretransitive G Y 2)
    {a b : Y} (hab : a ≠ b) :
    Fintype.card Y ≤ 3 * #(sep G a b) ^ 4 := by
  classical
  let δ := #(sep G a b)
  let B (x : Y) := univ.filter fun y => x ∈ sep G a y
  have hsum : ∑ x, #(B x) ≤ ∑ _x : Y, δ ^ 2 := by
    simp only [B, card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro y _
    simpa using diameter_bound G hab a y
  obtain ⟨x, _, hx⟩ := exists_le_of_sum_le (show (univ : Finset Y).Nonempty from
    ⟨a, mem_univ _⟩) hsum
  have hb := suborbit_bound G h₂ x a (B x) fun y => by simp [B]
  have hd : 0 < δ := card_pos.mpr ⟨a, (mem_sep G).mpr fun ⟨_, h, h'⟩ => hab (h.symm.trans h')⟩
  have h4 : δ ^ 2 ≤ δ ^ 4 := Nat.pow_le_pow_right hd (by decide)
  have hb2 : #(B x) ^ 2 ≤ δ ^ 4 :=
    (Nat.pow_le_pow_left hx 2).trans_eq (by rw [← pow_mul])
  have h1 : 0 < δ ^ 4 := pow_pos hd _
  change Fintype.card Y ≤ 3 * δ ^ 4
  omega

/-- In a faithful finite primitive action which is not doubly transitive, let
`n` be the degree. If `1 < s`, `n ^ 2 * s < 2 ^ k`, and `3 * (s ^ 2 * k) ^ 4 < n`,
there is a base of size at most `2 * n / s` and every nonidentity element moves
at least `s ^ 2 * k` points. -/
public theorem orbital_estimate [FaithfulSMul G Y] [DecidableEq Y] {s k : ℕ}
    (h₂ : ¬IsMultiplyPretransitive G Y 2) (hs : 1 < s)
    (hsize : Fintype.card Y ^ 2 * s < 2 ^ k)
    (hn : 3 * (s ^ 2 * k) ^ 4 < Fintype.card Y) :
    (∃ B : Finset Y, s * #B ≤ 2 * Fintype.card Y ∧ fixingSubgroup G (B : Set Y) = ⊥) ∧
      ∀ g : G, g ≠ 1 → s ^ 2 * k ≤ #{x : Y | g • x ≠ x} := by
  have bound (a b : Y) (hab : a ≠ b) : s ^ 2 * k ≤ #(sep G a b) := by
    by_contra! h
    exact hn.not_ge ((separation_bound G h₂ hab).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.le _)))
  constructor
  · apply base_of_pairs G hs hsize
    intro a b hab
    obtain ⟨e⟩ : Nonempty (Fin (s ^ 2 * k) ↪ sep G a b) :=
      Function.Embedding.nonempty_of_card_le (by simpa using bound a b hab)
    let f := e.trans (Function.Embedding.subtype _)
    exact ⟨f, f, fun i g hg hi => False.elim ((mem_sep G).mp (e i).property ⟨g, hi, hg⟩)⟩
  · intro g hg
    obtain ⟨a, ha⟩ : ∃ a : Y, a ≠ g • a := by
      by_contra! h
      exact hg (FaithfulSMul.eq_of_smul_eq_smul fun x : Y => (h x).symm.trans (one_smul _ x).symm)
    refine (bound _ _ ha).trans (card_le_card fun z hz => mem_filter.mpr ⟨mem_univ _, ?_⟩)
    exact fun h => (mem_sep G).mp hz ⟨g, h, rfl⟩

end DistinguishingSet
