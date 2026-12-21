/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.GroupTheory.Complement
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Frattini
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Closed complements in profinite groups

`compactElementarySylowNormalComplemented_holds` proves that every closed normal subgroup
has a closed complement when all closed pro-`p` subgroups are elementary abelian.

A dense normal subgroup of an infinite profinite group has no closed complement, so only closed
normal subgroups and closed complements are considered.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.58 (V. S.
Charin) (not read; unverified); resolution: M. I. Kabenyuk, On the complementability of subgroups in compact groups,
Siberian Math. J. 13 (1972), 654-657 (not read; unverified). UnsolvedMath record UM-00700206 (`KOU-3.58`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CompactGroupElementarySylowComplementKourovka3Problem58Wanted

/-- The pro-`p` index condition for the subgroup `P` of the topological group `G`: for every
open normal subgroup `N`, the index of `P ∩ N` in `P` (`Subgroup.index`, which is `0` for an
infinite index) is a power of `p`. For prime `p` this says that the image of `P` in `G / N` is a
finite `p`-group for every such `N`. For `p = 0` it does not: in `(ℚ, +)` with the discrete
topology every proper subgroup has infinite index, so `P = G` meets the condition (indices
`0 = 0 ^ 1` and `1 = 0 ^ 0`), while its image in `G / {0}` is infinite. For a closed subgroup of a
profinite group and a prime `p` the condition says that `P` is a pro-`p` subgroup; in a general
topological group it is weaker: for `P = G = (ℝ, +)` it holds for every prime, since `ℝ` is its
only open subgroup. -/
def IsProPSubgroup {G : Type*} [Group G] [TopologicalSpace G] (p : ℕ) (P : Subgroup G) : Prop :=
  ∀ N : Subgroup G, IsOpen (N : Set G) → N.Normal → ∃ k : ℕ, (N.subgroupOf P).index = p ^ k

/-- Every Sylow `p`-subgroup of the profinite group `G` is a direct product of cyclic groups of
order `p`, for every prime `p`: every closed pro-`p` subgroup (each lies in a Sylow `p`-subgroup,
a maximal one) is abelian with `x ^ p = 1` for every `x`, which for a compact group is the same
as being a topological direct product of cyclic groups of order `p`. -/
def HasElementaryAbelianSylowSubgroups (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ p : ℕ, p.Prime → ∀ P : Subgroup G, IsClosed (P : Set G) → IsProPSubgroup p P →
    (∀ x ∈ P, ∀ y ∈ P, x * y = y * x) ∧ ∀ x ∈ P, x ^ p = 1

/-- Kourovka 3.58 (V. S. Charin): in a compact `0`-dimensional (Hausdorff, totally disconnected)
group all of whose Sylow `p`-subgroups are direct products of cyclic groups of order `p`, every
closed normal subgroup has a closed complement. -/
def compactElementarySylowNormalComplemented : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G], HasElementaryAbelianSylowSubgroups G →
    ∀ N : Subgroup G, IsClosed (N : Set G) → N.Normal →
      ∃ K : Subgroup G, IsClosed (K : Set G) ∧ N.IsComplement' K

section Helpers

open Subgroup
open scoped IsMulCommutative

variable {G : Type} [Group G] {p : ℕ}

private lemma split_linear [Fact p.Prime] {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    [Module (ZMod p) X] [Module (ZMod p) Y] (u : X →+ Y) (hu : Function.Injective u) :
    ∃ v : Y →+ X, ∀ x, v (u x) = x := by
  let f := u.toZModLinearMap p
  have hf : Function.Injective f := hu
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  exact ⟨r.toAddMonoidHom, fun x => LinearMap.congr_fun hr x⟩

private lemma retract [Fact p.Prime] {A S : Subgroup G} (i : A ≤ S)
    [IsMulCommutative A] [IsMulCommutative S] (hp : ∀ s : S, s ^ p = 1) :
    ∃ r : S →* A, ∀ a : A, r (inclusion i a) = a := by
  let : Module (ZMod p) (Additive S) :=
    AddCommGroup.zmodModule fun s => congrArg Additive.ofMul (hp s.toMul)
  let : Module (ZMod p) (Additive A) :=
    AddCommGroup.zmodModule fun a => congrArg Additive.ofMul (show a.toMul ^ p = 1 from
      inclusion_injective i (by rw [map_pow, hp, map_one]))
  obtain ⟨r, hr⟩ := split_linear (p := p) (inclusion i).toAdditive (by
    intro a b hab
    exact Additive.toMul.injective (inclusion_injective i (show inclusion i a.toMul =
      inclusion i b.toMul from hab)))
  exact ⟨r.toMultiplicative, fun a =>
    congrArg Additive.toMul (hr (Additive.ofMul a))⟩

-- Average the local retraction over left cosets, transporting values by conjugation.
private lemma transfer [Finite G] {A S : Subgroup G} [A.Normal] [IsMulCommutative A]
    [IsMulCommutative S]
    (i : A ≤ S) (r : S →* A) (hr : ∀ a : A, r (inclusion i a) = a) :
    ∃ d : G → A, (∀ g h, d (g * h) = d g * MulAut.conjNormal g (d h)) ∧
      ∀ a : A, d a = a ^ S.index := by
  classical
  let := Fintype.ofFinite (G ⧸ S)
  let c (g : G) (q : G ⧸ S) : S := ⟨(g • q).out⁻¹ * (g * q.out), by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul,
      MulAction.Quotient.mk_smul_out]⟩
  let t (g : G) (q : G ⧸ S) := MulAut.conjNormal (g • q).out (r (c g q))
  refine ⟨fun g => ∏ q, t g q, ?_, ?_⟩
  · intro g h
    have hc (q) : c (g * h) q = c g (h • q) * c h q := by
      apply Subtype.ext
      simp [c, mul_smul, mul_assoc]
    dsimp only
    rw [← Equiv.prod_comp (MulAction.toPerm h) (t g), map_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q _
    change t (g * h) q = t g (h • q) * MulAut.conjNormal g (t h q)
    dsimp only [t]
    rw [hc, map_mul, map_mul, mul_smul]
    congr 1
    have he : (g • h • q).out = g * (h • q).out * (c g (h • q) : G)⁻¹ := by
      simp [c, mul_assoc]
    have ht (s : S) (a : A) : MulAut.conjNormal (s : G) a = a := by
      apply Subtype.ext
      rw [MulAut.conjNormal_apply, mul_inv_eq_iff_eq_mul]
      exact congrArg (fun x : S => (x : G)) (show s * inclusion i a = inclusion i a * s from
        mul_comm s (inclusion i a))
    rw [he, map_mul, MulAut.mul_apply, ← Subgroup.coe_inv, ht, map_mul, MulAut.mul_apply]
  · intro a
    have ha (q : G ⧸ S) : t a q = a := by
      have hq : (a : G) • q = q := by
        rw [← MulAction.Quotient.mk_smul_out, smul_eq_mul]
        exact (QuotientGroup.eq.mpr (show q.out⁻¹ * ((a : G) * q.out) ∈ S from
          i (by
            rw [← mul_assoc]
            simpa using (show A.Normal from inferInstance).conj_mem a a.property q.out⁻¹)))
          |>.symm.trans
            (QuotientGroup.out_eq' q)
      have he : c a q = inclusion i ((MulAut.conjNormal q.out).symm a) := by
        apply Subtype.ext
        simp [c, hq, MulAut.conjNormal_symm_apply, mul_assoc]
      simp [t, he, hr, hq]
    simp [ha, Subgroup.index, Nat.card_eq_fintype_card]

-- A Sylow subgroup of the Frattini subgroup is normal. The transferred cocycle
-- restricts to a bijection there, so its kernel supplements the Frattini subgroup.
private lemma trivial_frattini [Finite G]
    (h : ∀ p : ℕ, p.Prime → ∀ S : Subgroup G, IsPGroup p S →
      IsMulCommutative S ∧ ∀ s : S, s ^ p = 1) : frattini G = ⊥ := by
  by_contra hn
  have : Nontrivial (frattini G) := (nontrivial_iff_ne_bot _).mpr hn
  have hn1 : Nat.card (frattini G) ≠ 1 := fun h1 =>
    not_subsingleton _ (Nat.card_eq_one_iff_unique.mp h1).1
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn1
  have : Fact p.Prime := ⟨hp⟩
  let P : Sylow p (frattini G) := Classical.arbitrary _
  let A := P.1.map (frattini G).subtype
  have : A.Normal := normalizer_eq_top_iff.mp
    (frattini_nongenerating (Sylow.normalizer_sup_eq_top P))
  have hA : IsPGroup p A := P.isPGroup.map _
  obtain ⟨S, i⟩ := hA.exists_le_sylow
  obtain ⟨hc, he⟩ := h p hp S.1 S.isPGroup
  have : IsMulCommutative A := (h p hp A hA).1
  obtain ⟨r, hr⟩ := retract i he
  obtain ⟨d, hm, ha⟩ := transfer i r hr
  have h1 : d 1 = 1 := by simpa using ha 1
  let K : Subgroup G := {
    carrier := {g | d g = 1}
    one_mem' := h1
    mul_mem' := fun {g k} (hg : d g = 1) (hk : d k = 1) => by
      change d (g * k) = 1
      rw [hm, hg, hk, map_one, one_mul]
    inv_mem' := fun {g} (hg : d g = 1) => by
      simpa [hg, h1] using (hm g⁻¹ g).symm }
  let e := hA.powEquiv' S.not_dvd_index
  have hk : K = ⊤ := by
    apply frattini_nongenerating
    apply top_unique
    intro g _
    obtain ⟨a, ea⟩ := e.surjective (d g)
    have eq : d a = d g := (ha a).trans ea
    have hmem : (a : G)⁻¹ * g ∈ K := by
      change d _ = 1
      rw [hm, ← eq, ← hm, inv_mul_cancel, h1]
    rw [sup_comm]
    exact mem_sup_of_normal_left.mpr ⟨a, map_subtype_le _ a.property, _, hmem,
      mul_inv_cancel_left _ _⟩
  apply P.ne_bot_of_dvd_card hd
  apply (map_eq_bot_iff_of_injective P.1 (frattini G).subtype_injective).mp
  apply bot_unique
  intro a ha'
  let b : A := ⟨a, ha'⟩
  have hb : d b = 1 := show (b : G) ∈ K by rw [hk]; trivial
  have : b = 1 := e.injective (show b ^ S.1.index = 1 ^ S.1.index by rw [← ha, hb, one_pow])
  exact congrArg Subtype.val this

variable [TopologicalSpace G] [CompactSpace G] {H : Type} [Group H]

-- Compactness keeps every fiber occupied along a descending chain.
private lemma minimal_lift [TopologicalSpace H] [T2Space H] (f : G →* H) (hf : Continuous f)
    (D : Subgroup G) (hd : IsClosed (D : Set G)) (B : Subgroup H) (hb : D.map f = B) :
    ∃ K : Subgroup G, IsClosed (K : Set G) ∧ K ≤ D ∧ K.map f = B ∧
      ∀ L : Subgroup K, IsClosed (L : Set K) →
        (∀ x : K, ∃ y ∈ L, f y = f x) → L = ⊤ := by
  let s := {K : Subgroup G | IsClosed (K : Set G) ∧ K.map f = B}
  have chain : ∀ c ⊆ s, IsChain (· ≥ ·) c → ∀ y ∈ c,
      ∃ m ∈ s, ∀ z ∈ c, m ≤ z := by
    intro c hcs hc y hy
    have : Nonempty c := ⟨⟨y, hy⟩⟩
    refine ⟨sInf c, ⟨?_, le_antisymm ?_ ?_⟩, fun _ hz => sInf_le hz⟩
    · rw [coe_sInf]
      exact isClosed_biInter fun z hz => (hcs hz).1
    · exact (map_mono (sInf_le hy)).trans_eq (hcs hy).2
    · intro b h
      let t (z : c) := (z.val : Set G) ∩ {x | f x = b}
      have ht (z : c) : IsClosed (t z) :=
        (hcs z.property).1.inter (isClosed_eq hf continuous_const)
      have hne (z : c) : (t z).Nonempty := by
        have h' := (hcs z.property).2.ge h
        obtain ⟨x, hx, he⟩ := h'
        exact ⟨x, hx, he⟩
      have dir : Directed (· ⊇ ·) t := by
        intro u v
        rcases hc.total u.property v.property with h | h
        · exact ⟨v, Set.inter_subset_inter_left _ h, le_rfl⟩
        · exact ⟨u, le_rfl, Set.inter_subset_inter_left _ h⟩
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
        t dir hne (fun z => (ht z).isCompact) ht
      rw [Set.mem_iInter] at hx
      exact ⟨x, mem_sInf.mpr fun z hz => (hx ⟨z, hz⟩).1, (hx ⟨y, hy⟩).2⟩
  obtain ⟨K, hkd, ⟨hk, he⟩, hm⟩ := zorn_ge_nonempty₀ s chain D ⟨hd, hb⟩
  refine ⟨K, hk, hkd, he, ?_⟩
  intro L hl hs
  have le : L.map K.subtype ≤ K := map_subtype_le _
  have eq : (L.map K.subtype).map f = B := by
    rw [← he]
    refine le_antisymm (map_mono le) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, ey⟩ := hs ⟨x, hx⟩
    exact ⟨y, ⟨y, hy, rfl⟩, ey⟩
  have hle := hm (show L.map K.subtype ∈ s from
    ⟨hk.isClosedMap_subtype_val _ hl, eq⟩) le
  apply top_unique
  intro x _
  obtain ⟨y, hy, ey⟩ := hle x.property
  exact (Subtype.ext ey : y = x) ▸ hy

variable [IsTopologicalGroup G]

private lemma finite_image [TopologicalSpace H] [DiscreteTopology H] [Finite H]
    (h : HasElementaryAbelianSylowSubgroups G) (f : G →* H) (hf : Continuous f)
    (hs : Function.Surjective f) : frattini H = ⊥ := by
  apply trivial_frattini
  intro p hp B hB
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨K, hk, _, he, hm⟩ := minimal_lift f hf (B.comap f)
    ((isClosed_discrete (s := (B : Set H))).preimage hf) B
    (map_comap_eq_self_of_surjective hs B)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk.isCompact
  have hK : IsProPSubgroup p K := by
    intro U hu hn
    let V := U.subgroupOf K
    have hv : IsOpen (V : Set K) := hu.preimage continuous_subtype_val
    have : DiscreteTopology (K ⧸ V) := QuotientGroup.discreteTopology hv
    have : Finite (K ⧸ V) := finite_of_compact_of_discrete
    let S : Sylow p (K ⧸ V) := Classical.arbitrary _
    let L := S.1.comap (QuotientGroup.mk' V)
    have hl : IsClosed (L : Set K) :=
      (isClosed_discrete (s := (S.1 : Set (K ⧸ V)))).preimage QuotientGroup.continuous_mk
    -- A subgroup of index prime to p still covers the p-group.
    have hnd : ¬ p ∣ L.index := by
      rw [show L.index = S.1.index from
        S.1.index_comap_of_surjective (QuotientGroup.mk'_surjective V)]
      exact S.not_dvd_index
    have hb : IsPGroup p (K.map f) := he.symm ▸ hB
    have htop : L.map (f.subgroupMap K) = ⊤ := by
      apply index_eq_one.mp
      obtain ⟨n, en⟩ := hb.index (L.map (f.subgroupMap K))
      rw [en]
      cases n with
      | zero => exact pow_zero _
      | succ n =>
        exact (hnd ((dvd_pow_self _ (Nat.succ_ne_zero n)).trans
          (en ▸ L.index_map_dvd (f.subgroupMap_surjective K)))).elim
    have el : L = ⊤ := hm L hl fun x => by
      have hx : f.subgroupMap K x ∈ L.map (f.subgroupMap K) := by rw [htop]; trivial
      obtain ⟨y, hy, ey⟩ := hx
      exact ⟨y, hy, congrArg Subtype.val ey⟩
    have es : S.1 = ⊤ := by
      apply comap_injective (QuotientGroup.mk'_surjective V)
      rw [comap_top]
      exact el
    obtain ⟨k, ek⟩ := IsPGroup.iff_card.mp S.isPGroup
    rw [es, card_top] at ek
    exact ⟨k, V.index_eq_card.trans ek⟩
  obtain ⟨hc, he'⟩ := h p hp K hk hK
  have lift (b : B) : ∃ x ∈ K, f x = b := he.ge b.property
  constructor
  · refine ⟨⟨fun a b => Subtype.ext ?_⟩⟩
    obtain ⟨x, hx, ex⟩ := lift a
    obtain ⟨y, hy, ey⟩ := lift b
    rw [coe_mul, coe_mul, ← ex, ← ey, ← map_mul, hc x hx y hy, map_mul]
  · intro b
    obtain ⟨x, hx, ex⟩ := lift b
    apply Subtype.ext
    rw [coe_pow, ← ex, ← map_pow, he' x hx, map_one, coe_one]

omit [CompactSpace G] [IsTopologicalGroup G] in
private lemma inherited (h : HasElementaryAbelianSylowSubgroups G)
    (K : Subgroup G) (hk : IsClosed (K : Set G)) : HasElementaryAbelianSylowSubgroups K := by
  intro p hp P hc hP
  have hm : IsProPSubgroup p (P.map K.subtype) := by
    intro U hu hn
    obtain ⟨k, ek⟩ := hP (U.subgroupOf K) (hu.preimage continuous_subtype_val) inferInstance
    refine ⟨k, ?_⟩
    rw [← index_comap_of_surjective _ (K.subtype.subgroupMap_surjective P)]
    exact ek
  obtain ⟨ha, hb⟩ := h p hp _ (hk.isClosedMap_subtype_val _ hc) hm
  exact ⟨fun x hx y hy => Subtype.ext (ha x ⟨x, hx, rfl⟩ y ⟨y, hy, rfl⟩),
    fun x hx => Subtype.ext (hb x ⟨x, hx, rfl⟩)⟩

-- In every finite quotient the kernel of a minimal lift lies in every maximal subgroup.
private lemma kernel_trivial [T2Space G] [TotallyDisconnectedSpace G]
    (h : HasElementaryAbelianSylowSubgroups G) (f : G →* H)
    (hm : ∀ L : Subgroup G, IsClosed (L : Set G) →
      (∀ x : G, ∃ y ∈ L, f y = f x) → L = ⊤) (x : G) (hx : f x = 1) : x = 1 := by
  by_contra hne
  obtain ⟨U, hu⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isClosed_singleton (x := x)).isOpen_compl (show (1 : G) ∈ ({x} : Set G)ᶜ from Ne.symm hne)
  let V := U.toSubgroup
  have : DiscreteTopology (G ⧸ V) := QuotientGroup.discreteTopology U.isOpen
  have : Finite (G ⧸ V) := finite_of_compact_of_discrete
  let q := QuotientGroup.mk' V
  have hq : Continuous q := QuotientGroup.continuous_mk
  have hs := QuotientGroup.mk'_surjective V
  have hle : f.ker ≤ (frattini (G ⧸ V)).comap q := by
    simp only [frattini, Order.radical, comap_iInf, le_iInf_iff]
    intro M hM
    let L := M.comap q
    have hc : IsCoatom L := isCoatom_comap_of_surjective hs hM
    by_contra hn
    have he : L ⊔ f.ker = ⊤ := hc.2 _ (lt_of_le_not_ge le_sup_left
      (fun hle => hn (le_sup_right.trans hle)))
    apply hc.1
    apply hm L ((isClosed_discrete (s := (M : Set (G ⧸ V)))).preimage hq)
    intro g
    have hg : g ∈ L ⊔ f.ker := by rw [he]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_of_normal_right.mp hg
    exact ⟨a, ha, by rw [map_mul, MonoidHom.mem_ker.mp hb, mul_one]⟩
  have hxq : q x ∈ frattini (G ⧸ V) := hle hx
  rw [finite_image h q hq hs, mem_bot] at hxq
  exact hu ((QuotientGroup.eq_one_iff x).mp hxq) rfl

end Helpers

/--
Resolved true: Kabenyuk proves that in a compact `0`-dimensional group whose Sylow `p`-subgroups are
direct products of cyclic groups of order `p` every normal subgroup is complementable; the Kourovka
Archive answers 3.58 "Yes, it is". Normal subgroups and complements are taken closed. Source: E. I.
Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 3.58 (V. S. Charin) (not read; unverified);
resolution: M. I. Kabenyuk, On the complementability of subgroups in compact groups, Siberian Math.
J. 13 (1972), 654-657, Kourovka Archive of Solved Problems, Problem 3.58: Yes, it is,
https://doi.org/10.1007/BF00971059 (not read; unverified).
-/
public theorem compactElementarySylowNormalComplemented_holds :
    compactElementarySylowNormalComplemented := by
  intro G _ _ _ _ _ _ h N hc hn
  let q := QuotientGroup.mk' N
  have : IsClosed (N : Set G) := hc
  obtain ⟨K, hk, _, he, hm⟩ := minimal_lift q QuotientGroup.continuous_mk ⊤
    (by simp) ⊤ (Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective N))
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk.isCompact
  refine ⟨K, hk, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_⟩
  · apply Subgroup.disjoint_def.mpr
    intro x hx hy
    exact congrArg Subtype.val (kernel_trivial (inherited h K hk) (q.comp K.subtype) hm
      ⟨x, hy⟩ ((QuotientGroup.eq_one_iff x).mpr hx))
  · apply Set.eq_univ_iff_forall.mpr
    intro x
    have hx : q x ∈ K.map q := by rw [he]; trivial
    obtain ⟨y, hy, ey⟩ := hx
    exact ⟨x / y, QuotientGroup.eq_iff_div_mem.mp ey.symm, y, hy, div_mul_cancel _ _⟩

end MathlibExt.GroupTheory.CompactGroupElementarySylowComplementKourovka3Problem58Wanted
