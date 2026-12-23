/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Tactic.Group
import MathlibExt.GroupTheory.MinimalNormal

/-!
# Products of divisible abelian `p`-groups of finite rank

For a fixed prime `p`, consider the class of divisible abelian `p`-groups with finite socle.
If two subgroups `A` and `B` of `G` belong to this class and `G = AB`, must `G` belong to it too?

We prove that the answer is yes. Taking pairs whose product lies in a normal subgroup transfers
the descending chain condition from subgroups of the direct product to normal subgroups of `G`.
The same applies in any quotient. In a nontrivial centreless quotient, choose a minimal normal
subgroup `F` inside the abelian derived subgroup. If `ab ∈ F`, then `a` centralises `F`: otherwise
`d ↦ ⁅a, d⁆` maps `F` onto itself, so `a⁻¹` and `b` are conjugate and hence equal. This makes
multiplication on the pairs above `F` a homomorphism. Thus `F` has finite, nontrivial `p`-torsion,
which is central by divisibility, a contradiction. Finally `G` modulo its centre is centreless:
a factor element central modulo the centre commutes with the other factor by taking roots.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ProductDivisibleAbelianPGroupsKourovka1Problem78Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.78 (N. F.
Sesekin) (not read; unverified). UnsolvedMath record UM-00700068 (`KOU-1.78`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

The two factors are subgroups `A` and `B` with `G = AB` (every element is a product `ab`). Divisible
means that every element has an `n`-th root for every `n ≥ 1`. The rank of an abelian `p`-group is
the dimension over `𝔽_p` of its socle `{x | x ^ p = 1}`, so finite rank means that this socle is
finite.
-/

/-- `G` is a divisible abelian `p`-group of finite rank: all elements commute, every element `g`
satisfies `g ^ (p ^ k) = 1` for some `k` (for prime `p`, every element has `p`-power order), every
element has an `n`-th root for every `n ≥ 1`, and only finitely many elements satisfy `x ^ p = 1`
(for prime `p`, the rank is the dimension of this socle over `𝔽_p`). -/
def IsDivisibleAbelianPGroupFiniteRank (p : ℕ) (G : Type*) [Group G] : Prop :=
  (∀ x y : G, x * y = y * x) ∧ IsPGroup p G ∧ (∀ (x : G) (n : ℕ), 0 < n → ∃ y : G, y ^ n = x) ∧
    {x : G | x ^ p = 1}.Finite

/-- Kourovka 1.78 (N. F. Sesekin): if a group `G` is the product `G = AB` of two subgroups `A` and
`B` that are divisible abelian `p`-groups of finite rank, then `G` is itself a divisible abelian
`p`-group of finite rank. -/
def productOfDivisibleAbelianPGroups : Prop :=
  ∀ p : ℕ, p.Prime → ∀ (G : Type) [Group G] (A B : Subgroup G),
    IsDivisibleAbelianPGroupFiniteRank p A → IsDivisibleAbelianPGroupFiniteRank p B →
    (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) → IsDivisibleAbelianPGroupFiniteRank p G

open scoped commutatorElement
open MathlibExt.GroupTheory.CentralizerDimensionSocleQuotientKourovka19Problem101Wanted

section Proof

variable {p : ℕ} {X Y : Type} [CommGroup X] [CommGroup Y] {G : Type} [Group G]

-- A finite family in the socle of an image lifts to a finite subgroup `K`. Its image has
-- exponent dividing `p`, so its size is at most the size of the kernel of `x ↦ x ^ p` on `K`.
private lemma finite_socle_image (hp : 0 < p) (hX : IsPGroup p X)
    (hfin : {x : X | x ^ p = 1}.Finite) (f : X →* G) (hf : Function.Surjective f) :
    {y : G | y ^ p = 1}.Finite := by
  classical
  let S := {x : X | x ^ p = 1}
  have : Finite S := hfin.to_subtype
  rw [← Set.finite_coe_iff]
  by_contra! hinf
  let e : Fin (Nat.card S + 1) ↪ {y : G | y ^ p = 1} :=
    Fin.valEmbedding.trans (Infinite.natEmbedding _)
  choose u hu using fun i => hf (e i)
  let K := Subgroup.closure (Set.range u)
  have : Finite K := CommGroup.finite_of_fg_isMulTorsion K fun x => by
    obtain ⟨k, hk⟩ := hX.to_subgroup K x
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨_, pow_pos hp k, hk⟩
  let π := f.comp K.subtype
  let P : K →* K := powMonoidHom p
  have hK : K ≤ (f.comp (powMonoidHom p)).ker := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, rfl⟩
    change f (u i ^ p) = 1
    rw [map_pow, hu]
    exact (e i).property
  have hle : P.range ≤ π.ker := by
    rintro _ ⟨x, rfl⟩
    exact hK x.property
  have : Finite π.range := Finite.of_surjective π.rangeRestrict π.rangeRestrict_surjective
  have hbound : Nat.card π.range ≤ Nat.card P.ker := by
    apply Nat.le_of_mul_le_mul_right _ (Finite.card_pos (α := π.ker))
    rw [mul_comm _ (Nat.card π.ker), Subgroup.card_ker_mul_card_range π,
      ← Subgroup.card_ker_mul_card_range P]
    exact Nat.mul_le_mul_left _ (Subgroup.card_le_of_le hle)
  let lift : Fin (Nat.card S + 1) → π.range := fun i =>
    ⟨e i, ⟨⟨u i, Subgroup.subset_closure (Set.mem_range_self i)⟩, hu i⟩⟩
  have hlift : Function.Injective lift := fun _ _ h =>
    e.injective (Subtype.ext (congrArg (fun t : π.range => t.val) h))
  let incl : P.ker → S := fun x => ⟨x.val, congrArg K.subtype (MonoidHom.mem_ker.mp x.property)⟩
  have hincl : Function.Injective incl := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun t : S => t.val) h))
  have h := (Nat.card_le_card_of_injective lift hlift).trans
    (hbound.trans (Nat.card_le_card_of_injective incl hincl))
  rw [Nat.card_fin] at h
  exact Nat.not_succ_le_self _ h

private lemma exists_socle (hG : IsPGroup p G) {x : G} (hx : x ≠ 1) :
    ∃ y : G, y ≠ 1 ∧ y ^ p = 1 := by
  obtain ⟨k, hk⟩ := hG x
  induction k generalizing x with
  | zero => simp [hx] at hk
  | succ k ih =>
    rw [pow_succ', pow_mul] at hk
    by_cases h : x ^ p = 1
    · exact ⟨x, hx, h⟩
    · exact ih h hk

-- Modulo the intersection, every term of a strictly descending chain would meet the finite
-- socle nontrivially. Some nonidentity element would then lie in every term.
private lemma subgroup_dcc (hp : 0 < p) (hX : IsPGroup p X)
    (hfin : {x : X | x ^ p = 1}.Finite) :
    WellFounded ((· < ·) : Subgroup X → Subgroup X → Prop) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  refine ⟨?_⟩
  rintro ⟨H, hH⟩
  have hanti : Antitone H := antitone_nat_of_succ_le fun i => (hH i).le
  let K := ⨅ i, H i
  let q := QuotientGroup.mk' K
  let S := {y : X ⧸ K | y ^ p = 1}
  have : Finite S := (finite_socle_image hp hX hfin q (QuotientGroup.mk'_surjective K)).to_subtype
  have hmeet (i : ℕ) : ∃ y : S, y.val ≠ 1 ∧ y.val ∈ (H i).map q := by
    obtain ⟨x, hx, hx'⟩ := Set.exists_of_ssubset (show (H (i + 1) : Set X) ⊂ H i from hH i)
    have hne : q x ≠ 1 := fun h => hx' (Subgroup.mem_iInf.mp ((QuotientGroup.eq_one_iff x).mp h) _)
    let z : (H i).map q := ⟨q x, x, hx, rfl⟩
    obtain ⟨y, hy, hyp⟩ := exists_socle ((hX.to_subgroup (H i)).map q)
      (x := z) (fun h => hne (congrArg Subtype.val h))
    exact ⟨⟨y, congrArg Subtype.val hyp⟩, fun h => hy (Subtype.ext h), y.property⟩
  choose y hy hmem using hmeet
  obtain ⟨z, hz⟩ := Finite.exists_infinite_fiber y
  have hfreq (i : ℕ) : z.val ∈ (H i).map q := by
    obtain ⟨j, hj, hij⟩ := (Set.infinite_coe_iff.mp hz).exists_gt i
    have he : y j = z := hj
    exact Subgroup.map_mono (hanti hij.le) (he ▸ hmem j : z.val ∈ (H j).map q)
  obtain ⟨x, _, hx⟩ := Subgroup.mem_map.mp (hfreq 0)
  have hxK : x ∈ K := by
    apply Subgroup.mem_iInf.mpr
    intro i
    obtain ⟨w, hw, hwx⟩ := Subgroup.mem_map.mp (hfreq i)
    have h : w⁻¹ * x ∈ K := QuotientGroup.eq.mp (hwx.trans hx.symm)
    simpa using (H i).mul_mem hw (Subgroup.mem_iInf.mp h i)
  obtain ⟨i, hi, _⟩ := (Set.infinite_coe_iff.mp hz).exists_gt 0
  have he : y i = z := hi
  exact hy i (by rw [he, ← hx]; exact (QuotientGroup.eq_one_iff x).mpr hxK)

private lemma prod_pgroup (hX : IsPGroup p X) (hY : IsPGroup p Y) : IsPGroup p (X × Y) := by
  rintro ⟨x, y⟩
  obtain ⟨i, hi⟩ := hX x
  obtain ⟨j, hj⟩ := hY y
  refine ⟨i + j, Prod.ext ?_ ?_⟩
  · change x ^ p ^ (i + j) = 1
    rw [pow_add, pow_mul, hi, one_pow]
  · change y ^ p ^ (i + j) = 1
    rw [add_comm, pow_add, pow_mul, hj, one_pow]

private lemma prod_socle (hX : {x : X | x ^ p = 1}.Finite) (hY : {y : Y | y ^ p = 1}.Finite) :
    {z : X × Y | z ^ p = 1}.Finite := by
  exact (hX.prod hY).subset fun z hz => ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩

-- Multiplication need not be a homomorphism, but the preimage of a normal subgroup is a
-- subgroup of the direct product: modulo `F` the two components are mutual inverses.
private def pairs (u : X →* G) (v : Y →* G) (F : Subgroup G) [F.Normal] : Subgroup (X × Y) where
  carrier := {z | u z.1 * v z.2 ∈ F}
  one_mem' := by simp
  mul_mem' := by
    rintro ⟨a, b⟩ ⟨c, d⟩ hab hcd
    change u (a * c) * v (b * d) ∈ F
    rw [mul_comm b d, map_mul, map_mul]
    have h := F.mul_mem (Subgroup.Normal.conj_mem (u c * v d) hcd (u a)) hab
    simpa [mul_assoc] using h
  inv_mem' := by
    rintro ⟨a, b⟩ hab
    change u a⁻¹ * v b⁻¹ ∈ F
    simpa [mul_assoc] using Subgroup.Normal.conj_mem _ (F.inv_mem hab) (u a)⁻¹

private lemma exists_minimal_normal (u : X →* G) (v : Y →* G)
    (hfac : ∀ g, ∃ a b, g = u a * v b)
    (wf : WellFounded ((· < ·) : Subgroup (X × Y) → Subgroup (X × Y) → Prop))
    (hD : commutator G ≠ ⊥) : ∃ F : Subgroup G, IsMinimalNormal F ∧ F ≤ commutator G := by
  let S : Set (Subgroup (X × Y)) := {P | ∃ (F : Subgroup G) (_ : F.Normal),
    F ≠ ⊥ ∧ F ≤ commutator G ∧ P = pairs u v F}
  obtain ⟨_, ⟨F, hF, hne, hle, rfl⟩, hmin⟩ := wf.has_min S
    ⟨_, commutator G, inferInstance, hD, le_rfl, rfl⟩
  refine ⟨F, ⟨hF, hne, ?_⟩, hle⟩
  intro N hN hn
  by_cases h : N = ⊥
  · exact Or.inl h
  right
  have he : pairs u v N = pairs u v F := by
    have hs : pairs u v N ∈ S := ⟨N, hN, h, hn.trans hle, rfl⟩
    exact (show pairs u v N ≤ pairs u v F from fun _ hz => hn hz).eq_or_lt.resolve_right
      (hmin _ hs)
  refine le_antisymm hn ?_
  intro g hg
  obtain ⟨a, b, rfl⟩ := hfac g
  exact (show (a, b) ∈ pairs u v N by rw [he]; exact hg)

-- The two facts used here are private to ProductLocallyCyclicTorsionFreeKourovka2Problem70.
-- In this version of Itô's argument, conjugation by `u x` changes only the second input of
-- a mixed commutator, and conjugation by `v y` only the first. Thus the two actions commute.
private lemma ito (u : X →* G) (v : Y →* G) (hfac : ∀ g, ∃ a b, g = u a * v b) :
    ∀ x ∈ commutator G, ∀ y ∈ commutator G, x * y = y * x := by
  have left (x : X) (b : Y) : ∃ c : Y, ∀ a : X,
      u x * ⁅u a, v b⁆ * (u x)⁻¹ = ⁅u a, v c⁆ := by
    obtain ⟨r, s, h⟩ := hfac (u x * v b * (u x)⁻¹)⁻¹
    have he : u x * v b * (u x)⁻¹ = v s⁻¹ * u r⁻¹ := by
      rw [map_inv, map_inv, ← mul_inv_rev, ← h, inv_inv]
    refine ⟨s⁻¹, fun a => ?_⟩
    rw [conjugate_commutatorElement, ((Commute.all x a).map u).mul_inv_cancel, he,
      commutatorElement_mul_right_eq_mul_conj, ((Commute.all a r⁻¹).map u).commutator_eq,
      mul_one, mul_inv_cancel_right]
  have right (y : Y) (a : X) : ∃ c : X, ∀ b : Y,
      v y * ⁅u a, v b⁆ * (v y)⁻¹ = ⁅u c, v b⁆ := by
    obtain ⟨r, s, h⟩ := hfac (v y * u a * (v y)⁻¹)
    refine ⟨r, fun b => ?_⟩
    rw [conjugate_commutatorElement, ((Commute.all y b).map v).mul_inv_cancel, h,
      commutatorElement_mul_left_eq_conj_mul, ((Commute.all s b).map v).commutator_eq,
      mul_one, mul_inv_cancel, one_mul]
  let S := {g : G | ∃ a b, g = ⁅u a, v b⁆}
  have hS : S.Pairwise Commute := by
    rintro _ ⟨x, y, rfl⟩ _ ⟨a, b, rfl⟩ _
    obtain ⟨c, hc⟩ := left x⁻¹ b
    obtain ⟨d, hd⟩ := right y⁻¹ a
    have h : u x⁻¹ * (v y⁻¹ * ⁅u a, v b⁆ * (v y⁻¹)⁻¹) * (u x⁻¹)⁻¹ =
        v y⁻¹ * (u x⁻¹ * ⁅u a, v b⁆ * (u x⁻¹)⁻¹) * (v y⁻¹)⁻¹ := by
      rw [hd, hc, hc, hd]
    rw [map_inv, map_inv] at h
    apply mul_inv_eq_iff_eq_mul.mp
    calc
      ⁅u x, v y⁆ * ⁅u a, v b⁆ * ⁅u x, v y⁆⁻¹ =
          u x * v y * ((u x)⁻¹ * ((v y)⁻¹ * ⁅u a, v b⁆ * ((v y)⁻¹)⁻¹) * ((u x)⁻¹)⁻¹) *
            (u x * v y)⁻¹ := by rw [commutatorElement_def (u x) (v y)]; group
      _ = ⁅u a, v b⁆ := by rw [h]; group
  have hle : commutator G ≤ Subgroup.closure S := by
    rw [commutator_def, Subgroup.commutator_le]
    intro g _ h _
    obtain ⟨a, b, rfl⟩ := hfac g
    obtain ⟨c, d, rfl⟩ := hfac h
    obtain ⟨e, he⟩ := left a b
    obtain ⟨f, hf⟩ := left c d
    rw [commutatorElement_mul_left_eq_conj_mul, commutatorElement_mul_right_eq_mul_conj,
      commutatorElement_mul_right_eq_mul_conj, ((Commute.all b d).map v).commutator_eq,
      ((Commute.all a c).map u).commutator_eq, mul_one, mul_inv_cancel_right, one_mul,
      ← commutatorElement_inv (u c) (v b), hf]
    have hconj : u a * ⁅u c, v b⁆⁻¹ * (u a)⁻¹ = ⁅u c, v e⁆⁻¹ := by
      rw [← he]; group
    rw [hconj]
    exact (Subgroup.closure S).mul_mem
      ((Subgroup.closure S).inv_mem (Subgroup.subset_closure ⟨c, e, rfl⟩))
      (Subgroup.subset_closure ⟨a, f, rfl⟩)
  have := Subgroup.isMulCommutative_closure hS
  exact fun _ hx _ hy => setLike_mul_comm (hle hx) (hle hy)

private lemma conj_conj_comm (hD : ∀ x ∈ commutator G, ∀ y ∈ commutator G, x * y = y * x)
    (g h : G) {d : G} (hd : d ∈ commutator G) :
    g * (h * d * h⁻¹) * g⁻¹ = h * (g * d * g⁻¹) * h⁻¹ := by
  have hc : ⁅g⁻¹, h⁻¹⁆ ∈ commutator G :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hfix : Commute ⁅g⁻¹, h⁻¹⁆ d := hD _ hc d hd
  calc
    _ = h * g * (⁅g⁻¹, h⁻¹⁆ * d * ⁅g⁻¹, h⁻¹⁆⁻¹) * (h * g)⁻¹ := by
      rw [commutatorElement_def]; group
    _ = _ := by rw [hfix.mul_inv_cancel]; group

-- On a minimal normal subgroup of the abelian derived group, each commutator map is either
-- trivial or onto: conjugation by any two group elements commutes there.
private lemma commutator_dichotomy {F : Subgroup G} (hF : IsMinimalNormal F)
    (hle : F ≤ commutator G) (hD : ∀ x ∈ commutator G, ∀ y ∈ commutator G, x * y = y * x)
    (a : G) : (∀ d ∈ F, Commute a d) ∨ ∀ f ∈ F, ∃ d : G, ⁅a, d⁆ = f := by
  have hn := hF.1
  have hmem (x : F) : ⁅a, x.val⁆ ∈ F :=
    F.mul_mem (hn.conj_mem _ x.property a) (F.inv_mem x.property)
  let δ : F →* G :=
    { toFun := fun x => ⁅a, x.val⁆
      map_one' := commutatorElement_one_right a
      map_mul' := fun x y => by
        rw [Subgroup.coe_mul, commutatorElement_mul_right_eq_mul_conj,
          mul_assoc ⁅a, x.val⁆ x.val, hD x.val (hle x.property) _ (hle (hmem y)),
          ← mul_assoc, mul_inv_cancel_right] }
  have hnormal : δ.range.Normal := by
    constructor
    rintro _ ⟨x, rfl⟩ g
    refine ⟨⟨_, hn.conj_mem _ x.property g⟩, ?_⟩
    change ⁅a, g * x.val * g⁻¹⁆ = g * ⁅a, x.val⁆ * g⁻¹
    rw [commutatorElement_def, conj_conj_comm hD a g (hle x.property), commutatorElement_def]
    group
  have hsub : δ.range ≤ F := by
    rintro _ ⟨x, rfl⟩
    exact hmem x
  rcases hF.2.2 _ hnormal hsub with h | h
  · left
    intro d hd
    have hδ : δ ⟨d, hd⟩ ∈ δ.range := ⟨_, rfl⟩
    rw [h] at hδ
    exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp hδ)
  · right
    intro f hf
    obtain ⟨d, hd⟩ := MonoidHom.mem_range.mp (h.symm ▸ hf : f ∈ δ.range)
    exact ⟨d, hd⟩

-- If a product `u a * v b` is a commutator `⁅u a, d⁆`, then `v b` is conjugate to `(u a)⁻¹`.
-- Factoring the conjugator shows they are equal, since the two factors are abelian.
private lemma commute_pairs (u : X →* G) (v : Y →* G) (hfac : ∀ g, ∃ a b, g = u a * v b)
    {F : Subgroup G} (hF : IsMinimalNormal F) (hle : F ≤ commutator G)
    (hD : ∀ x ∈ commutator G, ∀ y ∈ commutator G, x * y = y * x)
    {a : X} {b : Y} (hab : u a * v b ∈ F) : ∀ f ∈ F, Commute (u a) f := by
  rcases commutator_dichotomy hF hle hD (u a) with h | h
  · exact h
  obtain ⟨d, hd⟩ := h _ hab
  obtain ⟨x, y, hxy⟩ := hfac d⁻¹
  have hd' : d = (v y)⁻¹ * (u x)⁻¹ := by rw [← mul_inv_rev, ← hxy, inv_inv]
  have he : (u a)⁻¹ = v b := by
    have hconj : d * (u a)⁻¹ * d⁻¹ = v b := by
      apply mul_left_cancel (a := u a)
      simpa [commutatorElement_def, mul_assoc] using hd
    calc
      (u a)⁻¹ = (u x)⁻¹ * (u a)⁻¹ * ((u x)⁻¹)⁻¹ :=
        ((Commute.all x a).map u).inv_left.inv_right.mul_inv_cancel.symm
      _ = v y * (d * (u a)⁻¹ * d⁻¹) * (v y)⁻¹ := by rw [hd']; group
      _ = v b := by rw [hconj, ((Commute.all y b).map v).mul_inv_cancel]
  intro f _
  obtain ⟨r, s, rfl⟩ := hfac f
  refine ((Commute.all a r).map u).mul_right ?_
  simpa [← he] using ((Commute.all b s).map v).inv_left

-- Conjugation permutes the finite socle, and every homomorphism from a divisible group to
-- a finite group is trivial.
private lemma commute_socle {F : Subgroup G} [F.Normal] (hfin : {x : F | x ^ p = 1}.Finite)
    (u : X →* G) (hdiv : ∀ (x : X) (m : ℕ), 0 < m → ∃ y : X, y ^ m = x)
    {z : F} (hz : z ^ p = 1) (a : X) : Commute (u a) z.val := by
  let S := {x : F | x ^ p = 1}
  have : Finite S := hfin.to_subtype
  let ρ : G →* MulAut F := MulAut.conjNormal
  let act : G →* Equiv.Perm S :=
    { toFun := fun g => Equiv.Perm.subtypePerm (p := fun x : F => x ^ p = 1)
        (ρ g).toEquiv (fun x => by
          change (ρ g x) ^ p = 1 ↔ x ^ p = 1
          rw [← map_pow, map_eq_one_iff _ (ρ g).injective])
      map_one' := by
        ext x
        change (ρ 1 x.val).val = x.val.val
        rw [map_one]; rfl
      map_mul' := fun g h => by
        ext x
        change (ρ (g * h) x.val).val = (ρ g (ρ h x.val)).val
        rw [map_mul]; rfl }
  obtain ⟨b, rfl⟩ := hdiv a (Nat.card (Equiv.Perm S)) Finite.card_pos
  have h : act (u (b ^ Nat.card (Equiv.Perm S))) = 1 := by
    rw [map_pow, map_pow, pow_card_eq_one']
  have he := congrArg (fun σ : Equiv.Perm S => (σ ⟨z, hz⟩).val.val) h
  exact mul_inv_eq_iff_eq_mul.mp he

private lemma centerless_trivial (hp : 0 < p) (hX : IsDivisibleAbelianPGroupFiniteRank p X)
    (hY : IsDivisibleAbelianPGroupFiniteRank p Y) (u : X →* G) (v : Y →* G)
    (hfac : ∀ g, ∃ a b, g = u a * v b) (hz : ∀ z ∈ Subgroup.center G, z = 1) :
    ∀ g : G, g = 1 := by
  intro g
  by_contra hg
  have hD : commutator G ≠ ⊥ := by
    intro hd
    apply hg (hz g (Subgroup.mem_center_iff.mpr ?_))
    intro t
    have hm : ⁅t, g⁆ ∈ commutator G :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
    rw [hd] at hm
    exact commutatorElement_eq_one_iff_mul_comm.mp (Subgroup.mem_bot.mp hm)
  have hcomm := ito u v hfac
  have hP := prod_pgroup hX.2.1 hY.2.1
  have hfin := prod_socle hX.2.2.2 hY.2.2.2
  obtain ⟨F, hF, hle⟩ := exists_minimal_normal u v hfac (subgroup_dcc hp hP hfin) hD
  have hn := hF.1
  let P := pairs u v F
  have hcross (x y : P) : Commute (v x.val.2) (u y.val.1) := by
    have h := commute_pairs u v hfac hF hle hcomm (a := y.val.1) (b := y.val.2) y.property
      (u x.val.1 * v x.val.2) x.property
    simpa using ((((Commute.all y.val.1 x.val.1).map u).inv_right).mul_right h).symm
  let π : P →* F :=
    { toFun := fun x => ⟨u x.val.1 * v x.val.2, x.property⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun x y => by
        apply Subtype.ext
        change u (x.val.1 * y.val.1) * v (x.val.2 * y.val.2) = _
        rw [map_mul, map_mul]
        exact (hcross x y).symm.mul_mul_mul_comm _ _ }
  have hπ : Function.Surjective π := by
    rintro ⟨f, hf⟩
    obtain ⟨a, b, rfl⟩ := hfac f
    exact ⟨⟨(a, b), hf⟩, rfl⟩
  have hfinP : {x : P | x ^ p = 1}.Finite := by
    apply (hfin.preimage (f := P.subtype) Subtype.val_injective.injOn).subset
    exact fun _ h => congrArg P.subtype h
  have hS := finite_socle_image hp (hP.to_subgroup P) hfinP π hπ
  obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hF.2.1
  obtain ⟨z, hne, hzp⟩ := exists_socle ((hP.to_subgroup P).of_surjective π hπ) hx
  apply hne (Subtype.ext (hz z.val (Subgroup.mem_center_iff.mpr ?_)))
  intro t
  obtain ⟨a, b, rfl⟩ := hfac t
  exact (commute_socle hS u hX.2.2.1 hzp a).mul_left (commute_socle hS v hY.2.2.1 hzp b)

-- An element central modulo the centre commutes with any divisible subgroup if the element
-- itself has finite order. Lift the second argument to a root of that order.
private lemma commute_of_central_mod_center {z : G} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1)
    (hc : QuotientGroup.mk' (Subgroup.center G) z ∈ Subgroup.center (G ⧸ Subgroup.center G))
    (u : X →* G) (hdiv : ∀ (x : X) (m : ℕ), 0 < m → ∃ y : X, y ^ m = x) (x : X) :
    Commute (u x) z := by
  obtain ⟨y, rfl⟩ := hdiv x n hn
  have h : ⁅u y, z⁆ ∈ Subgroup.center G := by
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (Subgroup.center G) ⁅u y, z⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact Subgroup.mem_center_iff.mp hc _
  have hcomm (g : G) : Commute g ⁅u y, z⁆ := Subgroup.mem_center_iff.mp h g
  rw [map_pow, commute_iff_eq, ← commutatorElement_eq_one_iff_mul_comm,
    ← (hcomm _).commutatorElement_pow_left, (hcomm _).commutatorElement_pow_right, hz]
  simp

private lemma quotient_centerless (hp : 0 < p) (hX : IsDivisibleAbelianPGroupFiniteRank p X)
    (hY : IsDivisibleAbelianPGroupFiniteRank p Y) (u : X →* G) (v : Y →* G)
    (hfac : ∀ g, ∃ a b, g = u a * v b) :
    ∀ z ∈ Subgroup.center (G ⧸ Subgroup.center G), z = 1 := by
  let q := QuotientGroup.mk' (Subgroup.center G)
  intro z hz
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) z
  obtain ⟨a, b, rfl⟩ := hfac g
  change q (u a * v b) ∈ Subgroup.center _ at hz
  rw [map_mul] at hz
  have ha : q (u a) ∈ Subgroup.center (G ⧸ Subgroup.center G) := by
    apply Subgroup.mem_center_iff.mpr
    intro t
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) t
    obtain ⟨x, y, rfl⟩ := hfac w
    change Commute (q (u x * v y)) (q (u a))
    rw [map_mul]
    refine (((Commute.all x a).map u).map q).mul_left ?_
    have h : Commute (q (v y)) (q (u a) * q (v b)) := Subgroup.mem_center_iff.mp hz _
    simpa using h.mul_right (((Commute.all y b).map v).map q).inv_right
  have hb : q (v b) ∈ Subgroup.center (G ⧸ Subgroup.center G) := by
    simpa using (Subgroup.center _).mul_mem ((Subgroup.center _).inv_mem ha) hz
  obtain ⟨i, hi⟩ := hX.2.1 a
  obtain ⟨j, hj⟩ := hY.2.1 b
  have hua : u a ^ (p ^ i) = 1 := by rw [← map_pow, hi, map_one]
  have hvb : v b ^ (p ^ j) = 1 := by rw [← map_pow, hj, map_one]
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Subgroup.mem_center_iff.mpr
  intro t
  obtain ⟨x, y, rfl⟩ := hfac t
  exact (((Commute.all x a).map u).mul_left
    (commute_of_central_mod_center (pow_pos hp i) hua ha v hY.2.2.1 y)).mul_right
    ((commute_of_central_mod_center (pow_pos hp j) hvb hb u hX.2.2.1 x).mul_left
      ((Commute.all y b).map v))

end Proof

/--
For a prime `p`, suppose each element of `G` can be written as `a * b` with `a ∈ A` and `b ∈ B`.
If the subgroups `A` and `B` are divisible abelian `p`-groups of finite rank, then so is `G`.
The Archive records an affirmative answer.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.78 (N. F.
Sesekin) (not read; unverified); resolution: N. F. Sesekin, Siberian Math. J. 9 (1968), 1070-1072.
-/
public theorem productOfDivisibleAbelianPGroups_holds : productOfDivisibleAbelianPGroups := by
  intro p hp G _ A B hA hB hfac
  let : CommGroup A := { (inferInstance : Group A) with mul_comm := hA.1 }
  let : CommGroup B := { (inferInstance : Group B) with mul_comm := hB.1 }
  have hprod : ∀ g : G, ∃ a : A, ∃ b : B, g = A.subtype a * B.subtype b := by
    intro g
    obtain ⟨a, ha, b, hb, rfl⟩ := hfac g
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  let q := QuotientGroup.mk' (Subgroup.center G)
  have hq : ∀ g, ∃ a b, g = (q.comp A.subtype) a * (q.comp B.subtype) b := by
    intro g
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) g
    obtain ⟨a, b, rfl⟩ := hprod x
    exact ⟨a, b, map_mul q _ _⟩
  have hc := centerless_trivial hp.pos hA hB _ _ hq
    (quotient_centerless hp.pos hA hB _ _ hprod)
  have hcomm (x y : G) : Commute x y :=
    Subgroup.mem_center_iff.mp ((QuotientGroup.eq_one_iff y).mp (hc (q y))) x
  let f : A × B →* G :=
    { toFun := fun z => z.1.val * z.2.val
      map_one' := one_mul _
      map_mul' := fun x y => (hcomm _ _).mul_mul_mul_comm _ _ }
  have hf : Function.Surjective f := fun g => by
    obtain ⟨a, b, h⟩ := hprod g
    exact ⟨(a, b), h.symm⟩
  have hP := prod_pgroup hA.2.1 hB.2.1
  refine ⟨hcomm, hP.of_surjective f hf, ?_,
    finite_socle_image hp.pos hP (prod_socle hA.2.2.2 hB.2.2.2) f hf⟩
  intro g n hn
  obtain ⟨⟨a, b⟩, rfl⟩ := hf g
  obtain ⟨x, hx⟩ := hA.2.2.1 a n hn
  obtain ⟨y, hy⟩ := hB.2.2.1 b n hn
  exact ⟨f (x, y), by rw [← map_pow]; exact congrArg f (Prod.ext hx hy)⟩

end MathlibExt.GroupTheory.ProductDivisibleAbelianPGroupsKourovka1Problem78Wanted
