/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Group.OrderIso
public import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Group

/-!
# Local translations on an ordered free group

An uncountable bi-ordered group with a countable order-dense sequence cannot have the order
type of an ordered abelian group if, in fixed injective coordinates in a free group, every
increasing permutation agrees with $x\mapsto axb$ on some nonempty open interval.

## References

* [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
  (Theorem 1.1, p. 385; proof, pp. 387–388)][hollandMeklerShelah1985].
-/

open Set

namespace MathlibExt.GroupTheory.LocalTranslations

private theorem countable_of_pairwise_commute {G : Type*} [Group G] [IsFreeGroup G]
    {s : Set G} (h : ∀ x ∈ s, ∀ y ∈ s, Commute x y) : s.Countable := by
  by_cases hs : ∃ g ∈ s, g ≠ 1
  · obtain ⟨g, hg, hn⟩ := hs
    obtain ⟨z, hz⟩ := IsFreeGroup.isCyclic_centralizer hn
    refine (countable_range fun i : ℤ ↦ (z : G) ^ i).mono ?_
    intro x hx
    have hm : x ∈ Subgroup.centralizer {g} :=
      Subgroup.mem_centralizer_singleton_iff.mpr (h x hx g hg).eq
    obtain ⟨n, he⟩ := hz ⟨x, hm⟩
    exact ⟨n, congrArg Subtype.val he⟩
  · exact (countable_singleton (1 : G)).mono fun x hx ↦ by
      by_contra hne
      exact hs ⟨x, hx, hne⟩

private theorem affine_unique {G : Type*} [Group G] [IsFreeGroup G] {s : Set G}
    (hs : ¬s.Countable) {a b c d : G} (h : ∀ x ∈ s, a * x * b = c * x * d) :
    a = c ∧ b = d := by
  obtain ⟨p, hp⟩ := (show s.Nonempty from Set.nonempty_iff_ne_empty.mpr fun he ↦
    hs (by rw [he]; exact countable_empty))
  have split (x : G) (hx : x ∈ s) : x * (b * d⁻¹) = (a⁻¹ * c) * x := calc
    _ = a⁻¹ * (a * x * b) * d⁻¹ := by group
    _ = _ := by rw [h x hx]; group
  by_cases hbd : b = d
  · exact ⟨mul_right_cancel (mul_right_cancel (hbd ▸ h p hp)), hbd⟩
  · have hn : b * d⁻¹ ≠ 1 := fun he ↦ hbd (mul_inv_eq_one.mp he)
    have comm (x : G) (hx : x ∈ s) : Commute (p⁻¹ * x) (b * d⁻¹) := by
      change (p⁻¹ * x) * (b * d⁻¹) = (b * d⁻¹) * (p⁻¹ * x)
      calc
        _ = p⁻¹ * ((a⁻¹ * c) * x) := by rw [mul_assoc, split x hx]
        _ = p⁻¹ * ((a⁻¹ * c) * p) * (p⁻¹ * x) := by group
        _ = _ := by rw [← split p hp]; group
    apply False.elim <| hs <| countable_of_injective_of_countable_image
      (f := fun x ↦ p⁻¹ * x) (mul_right_injective _).injOn ?_
    apply countable_of_pairwise_commute
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact IsFreeGroup.commute_trans (comm x hx) (comm y hy).symm hn

private abbrev Box := ℕ × ℕ
private abbrev Frame := Box × Box × Box × Box × Box

private def box {G : Type*} [LinearOrder G] (d : ℕ → G) (q : Box) : Set G :=
  Ioo (d q.1) (d q.2)

private theorem refine_box {G : Type*} [LinearOrder G] (d : ℕ → G)
    (hd : ∀ u v : G, u < v → ∃ n, d n ∈ Ioo u v) (t : G ≃o G) {p u v : G}
    (hp : p ∈ Ioo u v) : ∃ q, t p ∈ box d q ∧ MapsTo t.symm (box d q) (Ioo u v) := by
  obtain ⟨i, hi, hip⟩ := hd _ _ (t.strictMono hp.1)
  obtain ⟨j, hpj, hj⟩ := hd _ _ (t.strictMono hp.2)
  exact ⟨(i, j), ⟨hip, hpj⟩, fun _ hx ↦
    ⟨t.lt_symm_apply.mpr (hi.trans hx.1), t.symm_apply_lt.mpr (hx.2.trans hj)⟩⟩

-- Alternating a map and its inverse through five basic intervals ensures that, after
-- normalizing by another map with the same frame, two normalized maps can be composed.
private def Fits {G K : Type*} [Group K] [LinearOrder G] (embed : G → K) (d : ℕ → G) (t : G ≃o G)
    (q : Frame) : Prop :=
  let (l, v₀, k, v₁, i) := q
  (box d l).Nonempty ∧ MapsTo t (box d l) (box d v₀) ∧ MapsTo t.symm (box d v₀) (box d k) ∧
    MapsTo t (box d k) (box d v₁) ∧ MapsTo t.symm (box d v₁) (box d i) ∧
    ∃ a b : K, ∀ x ∈ box d i, embed (t x) = a * embed x * b

private theorem exists_frame {G K : Type*} [Group K] [LinearOrder G] (embed : G → K) (d : ℕ → G)
    (hd : ∀ u v : G, u < v → ∃ n, d n ∈ Ioo u v) (t : G ≃o G) {u p v : G} {a b : K}
    (hp : p ∈ Ioo u v) (ht : ∀ x ∈ Ioo u v, embed (t x) = a * embed x * b) :
    ∃ q, Fits embed d t q := by
  obtain ⟨i, hi, hI⟩ := refine_box d hd (OrderIso.refl G) hp
  obtain ⟨v₁, hv₁, hvI⟩ := refine_box d hd t hi
  obtain ⟨k, hk, hkv⟩ := refine_box d hd t.symm hv₁
  obtain ⟨v₀, hv₀, hvK⟩ := refine_box d hd t (show p ∈ box d k by simpa using hk)
  obtain ⟨l, hl, hlv⟩ := refine_box d hd t.symm hv₀
  exact ⟨(l, v₀, k, v₁, i), ⟨_, hl⟩, hlv, hvK, hkv, hvI, a, b, fun x hx ↦ ht x (hI hx)⟩

private theorem not_countable_interval {G : Type*} [Group G] [LinearOrder G] [MulLeftMono G]
    [MulRightMono G] [Uncountable G] (d : ℕ → G) (hd : ∀ u v : G, u < v → ∃ n, d n ∈ Ioo u v)
    {u v : G} (huv : u < v) : ¬(Ioo u v).Countable := by
  intro hc
  apply (not_countable_univ (α := G))
  refine (countable_iUnion (fun n : ℕ ↦ hc.image (fun z ↦ d n * z))).mono ?_
  intro x _
  obtain ⟨n, hl, hr⟩ := hd (x * v⁻¹) (x * u⁻¹) (mul_lt_mul_right (inv_lt_inv_iff.mpr huv) x)
  apply mem_iUnion.mpr
  refine ⟨n, (d n)⁻¹ * x, ⟨?_, ?_⟩, by group⟩
  · exact (lt_inv_mul_iff_mul_lt).mpr ((lt_mul_inv_iff_mul_lt).mp hr)
  · exact (inv_mul_lt_iff_lt_mul).mpr ((mul_inv_lt_iff_lt_mul).mp hl)

private theorem countable_affine_family {G K P : Type*} [Group K] [IsFreeGroup K] {l k : Set G}
    (embed : G → K) (hembed : Function.Injective embed)
    (hl : ¬l.Countable) (hlk : l ⊆ k) (r : P → G → G) (A B : P → K)
    (haff : ∀ i x, x ∈ k → embed (r i x) = A i * embed x * B i) (hmap : ∀ i, MapsTo (r i) l k)
    (hcomm : ∀ i j x, r i (r j x) = r j (r i x)) (hinj : ∀ x, Function.Injective fun i ↦ r i x) :
    Countable P := by
  have coeff (i j : P) : A i * A j = A j * A i ∧ B j * B i = B i * B j := by
    apply affine_unique (s := embed '' l) (fun h ↦ hl (countable_of_injective_of_countable_image
      hembed.injOn h))
    rintro _ ⟨x,hx,rfl⟩
    have he := congrArg embed (hcomm i j x)
    rw [haff i _ (hmap j hx), haff j _ (hmap i hx), haff i _ (hlk hx), haff j _ (hlk hx)] at he
    simpa only [mul_assoc] using he
  have hA : (range A).Countable := countable_of_pairwise_commute (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact (coeff i j).1)
  have hB : (range B).Countable := countable_of_pairwise_commute (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact (coeff j i).2)
  obtain ⟨x, hx⟩ := (show l.Nonempty from nonempty_iff_ne_empty.mpr fun he ↦
    hl (by rw [he]; exact countable_empty))
  apply countable_univ_iff.mp
  apply MapsTo.countable_of_injOn (f := fun i ↦ (A i, B i)) (t := range A ×ˢ range B)
  · exact fun i _ ↦ ⟨mem_range_self i, mem_range_self i⟩
  · intro i _ j _ hij
    apply hinj x
    change r i x = r j x
    have hAi : A i = A j := congrArg Prod.fst hij
    have hBi : B i = B j := congrArg Prod.snd hij
    apply hembed
    rw [haff i x (hlk hx), haff j x (hlk hx), hAi, hBi]
  · exact hA.prod hB

private theorem countable_frame {G K P : Type*} [Group G] [Group K] [IsFreeGroup K] [LinearOrder G]
    [MulLeftMono G] [MulRightMono G] [Uncountable G] (embed : G → K)
    (hembed : Function.Injective embed) (d : ℕ → G)
    (hd : ∀ u v : G, u < v → ∃ n, d n ∈ Ioo u v) (t : P → G ≃o G) (o : P)
    (hr : ∀ i j x, (t o).symm (t i ((t o).symm (t j x))) =
      (t o).symm (t j ((t o).symm (t i x))))
    (hinj : ∀ x, Function.Injective fun i ↦ t i x) (q : Frame) (hf : ∀ i, Fits embed d (t i) q) :
    Countable P := by
  classical
  obtain ⟨l, v₀, k, v₁, j⟩ := q
  choose a b hab using fun i ↦ (hf i).2.2.2.2.2
  obtain ⟨p, hp⟩ := (hf o).1
  let r (i : P) (x : G) := (t o).symm (t i x)
  have maps (i : P) : MapsTo (r i) (box d k) (box d j) :=
    ((hf o).2.2.2.2.1).comp (hf i).2.2.2.1
  have maps' (i : P) : MapsTo (r i) (box d l) (box d k) :=
    ((hf o).2.2.1).comp (hf i).2.1
  have sub {s₁ s₂ : Set G} (h : MapsTo (r o) s₁ s₂) : s₁ ⊆ s₂ := fun _ hx ↦ by
    simpa [r] using h hx
  apply countable_affine_family embed hembed (not_countable_interval d hd (hp.1.trans hp.2))
    (sub (maps' o)) r (fun i ↦ (a o)⁻¹ * a i) (fun i ↦ b i * (b o)⁻¹) _ maps' hr
  · exact fun x ↦ (t o).symm.injective.comp (hinj x)
  · intro i x hx
    have he := hab o (r i x) (maps i hx)
    rw [show t o (r i x) = t i x from (t o).apply_symm_apply _, hab i x (sub (maps o) hx)] at he
    calc
      _ = (a o)⁻¹ * (a o * embed (r i x) * b o) * (b o)⁻¹ := by group
      _ = _ := by rw [← he]; group

/-- **An affine-interval obstruction via a free ambient group.** Suppose an uncountable
bi-ordered group has a countable order-dense sequence and is injected into a free group. If
every increasing permutation agrees on some open interval between distinct endpoints with a
left and a right multiplication in those coordinates, its order has no abelian realization. -/
public theorem not_orderIso_commGroup_of_embedded_affine {G K : Type*} [Group G] [Group K]
    [IsFreeGroup K] [LinearOrder G] [MulLeftMono G] [MulRightMono G] [Uncountable G]
    (embed : G → K) (hembed : Function.Injective embed) (d : ℕ → G)
    (hd : ∀ u v : G, u < v → ∃ n, d n ∈ Ioo u v)
    (hlocal : ∀ t : G ≃o G, ∃ u v : G, u < v ∧ ∃ a b : K,
      ∀ x ∈ Ioo u v, embed (t x) = a * embed x * b)
    {A : Type*} [CommGroup A] [LinearOrder A] [IsOrderedMonoid A] : ¬Nonempty (G ≃o A) := by
  classical
  rintro ⟨e⟩
  let t (g : A) := (e.trans (OrderIso.mulRight g)).trans e.symm
  have hf (g : A) : ∃ q, Fits embed d (t g) q := by
    obtain ⟨u, v, huv, a, b, ht⟩ := hlocal (t g)
    obtain ⟨n, hn⟩ := hd u v huv
    exact exists_frame embed d hd (t g) hn ht
  let S (q : Frame) := {g : A | Fits embed d (t g) q}
  have small (q : Frame) : (S q).Countable := by
    rcases (S q).eq_empty_or_nonempty with he | ⟨o, ho⟩
    · rw [he]; exact countable_empty
    apply countable_frame embed hembed d hd (fun g : S q ↦ t g.val) ⟨o, ho⟩ _ _ q
      (fun i ↦ i.property)
    · intro i j x
      simp [t, mul_comm, mul_left_comm]
    · intro x i j hij
      change e.symm (e x * i.val) = e.symm (e x * j.val) at hij
      exact Subtype.ext (mul_left_cancel (e.symm.injective hij))
  have hA : Countable A := countable_univ_iff.mp ((countable_iUnion small).mono
    (fun g _ ↦ mem_iUnion.mpr (hf g)))
  exact not_countable (α := G) e.injective.countable

/-- **An affine-interval obstruction to an abelian group order.** Suppose an uncountable
bi-ordered free group has a countable order-dense subset. If every increasing permutation
agrees on some nonempty open interval with a map $x\mapsto axb$, its order is not isomorphic
to that of an ordered abelian group.

Source: The commutative-law case of [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
(Theorem 1.1, pp. 385–388)][hollandMeklerShelah1985], with the interval hypothesis needed here. -/
public theorem not_orderIso_commGroup_of_affine_interval {G : Type*} [Group G] [IsFreeGroup G]
    [LinearOrder G] [MulLeftMono G] [MulRightMono G] [Uncountable G] (d : ℕ → G)
    (hd : ∀ u v : G, u < v → ∃ n, d n ∈ Ioo u v)
    (hlocal : ∀ t : G ≃o G, ∃ u v : G, u < v ∧ ∃ a b : G, ∀ x ∈ Ioo u v, t x = a * x * b)
    {A : Type*} [CommGroup A] [LinearOrder A] [IsOrderedMonoid A] : ¬Nonempty (G ≃o A) :=
  not_orderIso_commGroup_of_embedded_affine id Function.injective_id d hd hlocal

end MathlibExt.GroupTheory.LocalTranslations
