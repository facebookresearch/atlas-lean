/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FiniteGroupFormationShared
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Sylow

/-!
# Local products of non-local formations

This module proves `existsNonLocalFormationsLocalProduct_holds` (Kourovka Notebook Problem 9.58).

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 9.58 (A. N.
Skiba and L. A. Shemetkov). UnsolvedMath record UM-00700591 (`KOU-9.58`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.NonLocalFormationsLocalProductKourovka9Problem58Wanted

open MathlibExt.GroupTheory.FiniteModularLatticeFormationsKourovka13Problem51Wanted
open MathlibExt.GroupTheory.FiniteGroupFormationShared

/-- The product `𝔉𝔊` of classes of finite groups: `G ∈ 𝔉𝔊` iff the `𝔊`-residual of `G` lies in
`𝔉`. -/
def formationProduct (𝔉 𝔊 : FiniteGroupClass) : FiniteGroupClass :=
  fun G _ _ => 𝔉 (residual 𝔊 G)

/-- Kourovka 9.58 (A. N. Skiba, L. A. Shemetkov): there are non-local formations `𝔉` and `𝔊` of
finite groups (formations containing the trivial group) whose product `𝔉𝔊` is local. -/
def existsNonLocalFormationsLocalProduct : Prop :=
  ∃ 𝔉 𝔊 : FiniteGroupClass, IsFormation 𝔉 ∧ 𝔉 Unit ∧ ¬ IsLocalFormation 𝔉 ∧
    IsFormation 𝔊 ∧ 𝔊 Unit ∧ ¬ IsLocalFormation 𝔊 ∧ IsLocalFormation (formationProduct 𝔉 𝔊)

section Helpers

open Subgroup

variable {G H : Type} [Group G] [Group H] [Finite G] [Finite H]

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev squares (G : Type) [Group G] : Subgroup G :=
  closure (Set.range fun x : G => x ^ 2)

omit [Finite G] in
private theorem square_mem (x : G) : x ^ 2 ∈ squares G :=
  subset_closure ⟨x, rfl⟩

omit [Finite G] [Finite H] in
private theorem squares_map (f : G →* H) (hf : Function.Surjective f) :
    (squares G).map f = squares H := by
  rw [MonoidHom.map_closure]
  congr 1
  ext x
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
    exact ⟨f g, (map_pow f g 2).symm⟩
  · rintro ⟨h, rfl⟩
    obtain ⟨g, rfl⟩ := hf h
    exact ⟨g ^ 2, ⟨g, rfl⟩, map_pow f g 2⟩

private theorem squares_normal (G : Type) [Group G] : (squares G).Normal := by
  have : (squares G).Characteristic :=
    characteristic_iff_map_eq.mpr fun e => squares_map e.toMonoidHom e.surjective
  infer_instance

private def leftFactor : FiniteGroupClass :=
  fun G _ _ => ∃ n : ℕ, ∀ x : G, x ^ (2 ^ n) ∈ center G ∧ (x ^ (2 ^ n)) ^ 3 = 1

private def rightFactor : FiniteGroupClass :=
  fun G _ _ => ¬ 2 ∣ Nat.card (squares G)

private def normalSylowTwo (G : Type) [Group G] : Prop :=
  ∃ P : Sylow 2 G, P.Normal

private def productClass : FiniteGroupClass :=
  fun G _ _ => normalSylowTwo (squares G)

private theorem leftUnit : leftFactor Unit :=
  ⟨0, fun _ => ⟨mem_center_iff.mpr fun _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

private theorem rightUnit : rightFactor Unit := by
  change ¬ 2 ∣ Nat.card (squares Unit)
  simp

private theorem twoGroup_left (h : IsPGroup 2 G) : leftFactor G := by
  obtain ⟨n, hn⟩ := h.exists_card_eq
  exact ⟨n, fun x => by rw [← hn, pow_card_eq_one']; simp⟩

omit [Finite G] in
private theorem left_larger {n m : ℕ} (h : n ≤ m)
    (hn : ∀ x : G, x ^ (2 ^ n) ∈ center G ∧ (x ^ (2 ^ n)) ^ 3 = 1) (x : G) :
    x ^ (2 ^ m) ∈ center G ∧ (x ^ (2 ^ m)) ^ 3 = 1 := by
  rw [← Nat.add_sub_of_le h, pow_add, pow_mul]
  refine ⟨(center G).pow_mem (hn x).1 _, ?_⟩
  rw [← pow_mul, mul_comm (2 ^ (m - n)) 3, pow_mul, (hn x).2, one_pow]

omit [Finite G] in
private theorem quotient_pair_injective (N M : Subgroup G) [N.Normal] [M.Normal] :
    Function.Injective
      ((QuotientGroup.map (N ⊓ M) N (MonoidHom.id G) inf_le_left).prod
        (QuotientGroup.map (N ⊓ M) M (MonoidHom.id G) inf_le_right)) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm _ bot_le
  intro x hx
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (N ⊓ M) x
  exact (QuotientGroup.eq_one_iff a).2
    ⟨(QuotientGroup.eq_one_iff a).1 (congrArg Prod.fst (MonoidHom.mem_ker.mp hx)),
      (QuotientGroup.eq_one_iff a).1 (congrArg Prod.snd (MonoidHom.mem_ker.mp hx))⟩

private theorem leftFormation : IsFormation leftFactor := by
  constructor
  · intro A B _ _ _ _ f hf h
    obtain ⟨n, hn⟩ := h
    refine ⟨n, ?_⟩
    intro b
    obtain ⟨a, rfl⟩ := hf b
    rw [← map_pow, ← map_pow]
    refine ⟨mem_center_iff.mpr ?_, by rw [(hn a).2, map_one]⟩
    intro b
    obtain ⟨a', rfl⟩ := hf b
    rw [← map_mul, ← map_mul, mem_center_iff.mp (hn a).1 a']
  · intro A _ _ N M _ _ hN hM
    obtain ⟨n, hn⟩ := hN
    obtain ⟨m, hm⟩ := hM
    let f := QuotientGroup.map (N ⊓ M) N (MonoidHom.id A) inf_le_left
    let g := QuotientGroup.map (N ⊓ M) M (MonoidHom.id A) inf_le_right
    have hinj : Function.Injective (f.prod g) := quotient_pair_injective N M
    refine ⟨max n m, fun x => ?_⟩
    have hf := left_larger (le_max_left n m) hn (f x)
    have hg := left_larger (le_max_right n m) hm (g x)
    refine ⟨mem_center_iff.mpr fun y => hinj ?_, hinj ?_⟩
    · apply Prod.ext
      · change f (y * x ^ (2 ^ max n m)) = f (x ^ (2 ^ max n m) * y)
        simpa only [map_mul, map_pow] using mem_center_iff.mp hf.1 (f y)
      · change g (y * x ^ (2 ^ max n m)) = g (x ^ (2 ^ max n m) * y)
        simpa only [map_mul, map_pow] using mem_center_iff.mp hg.1 (g y)
    · apply Prod.ext
      · change f ((x ^ (2 ^ max n m)) ^ 3) = f 1
        simpa only [map_pow, map_one] using hf.2
      · change g ((x ^ (2 ^ max n m)) ^ 3) = g 1
        simpa only [map_pow, map_one] using hg.2

private theorem left_normalSylow (h : leftFactor G) : normalSylowTwo G := by
  classical
  obtain ⟨n, hn⟩ := h
  let C := center G
  let q := QuotientGroup.mk' C
  have hp : IsPGroup 2 (G ⧸ C) := by
    intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective C x
    exact ⟨n, by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).2 (hn a).1⟩
  let P : Sylow 2 G := Classical.choice Sylow.nonempty
  have htop : P.map q = ⊤ :=
    top_le_iff.mp (hp.to_subgroup ⊤ |>.le_sylow_of_normal
      (P.mapSurjective (QuotientGroup.mk'_surjective C)))
  have hsup : (P : Subgroup G) ⊔ C = ⊤ := by
    have he := congrArg (comap q) htop
    simpa [q, sup_comm] using he
  refine ⟨P, normalizer_eq_top_iff.mp ?_⟩
  exact top_unique (hsup ▸ sup_le le_normalizer (center_le_normalizer _))

omit [Finite G] [Finite H] in
private theorem squares_map_le (f : G →* H) : squares G ≤ (squares H).comap f := by
  apply (closure_le _).mpr
  rintro _ ⟨x, rfl⟩
  change f (x ^ 2) ∈ squares H
  rw [map_pow]
  exact square_mem (f x)

private def squaresHom (f : G →* H) : squares G →* squares H :=
  (f.domRestrict (squares G)).codRestrict (squares H) fun x => squares_map_le f x.property

omit [Finite G] [Finite H] in
private theorem squares_pair_injective {K : Type} [Group K] (f : G →* H) (g : G →* K)
    (hf : Function.Injective (f.prod g)) :
    Function.Injective ((squaresHom f).prod (squaresHom g)) := by
  intro x y h
  apply Subtype.ext
  exact hf (congrArg (fun z : squares H × squares K => (z.1.val, z.2.val)) h)

private theorem rightFormation : IsFormation rightFactor := by
  constructor
  · intro A B _ _ _ _ f hf h
    change ¬ 2 ∣ Nat.card (squares B)
    rw [← squares_map f hf]
    exact fun hd => h (hd.trans (card_map_dvd _ _))
  · intro A _ _ N M _ _ hN hM
    let f := QuotientGroup.map (N ⊓ M) N (MonoidHom.id A) inf_le_left
    let g := QuotientGroup.map (N ⊓ M) M (MonoidHom.id A) inf_le_right
    let e := (squaresHom f).prod (squaresHom g)
    have he : Function.Injective e := squares_pair_injective f g (quotient_pair_injective N M)
    intro hd
    have h := hd.trans (card_dvd_of_injective e he)
    rw [Nat.card_prod] at h
    exact (Nat.prime_two.dvd_mul.mp h).elim hN hM

private theorem right_of_odd (h : ¬ 2 ∣ Nat.card G) : rightFactor G :=
  fun hd => h (hd.trans (card_subgroup_dvd_card (squares G)))

omit [Finite G] [Finite H] in
private theorem squaresHom_surjective (f : G →* H) (hf : Function.Surjective f) :
    Function.Surjective (squaresHom f) := by
  intro y
  have hy : y.val ∈ (squares G).map f := by
    rw [squares_map f hf]
    exact y.property
  obtain ⟨x, hx, he⟩ := hy
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

private theorem right_odd_extension (f : G →* H) (hf : Function.Surjective f)
    (hk : ¬ 2 ∣ Nat.card f.ker) (hh : rightFactor H) : rightFactor G := by
  intro hd
  have hs := squaresHom_surjective f hf
  have hm := Subgroup.card_ker_mul_card_of_surjective hs
  rw [← hm] at hd
  have hk' : ¬ 2 ∣ Nat.card (squaresHom f).ker := by
    let e : (squaresHom f).ker →* f.ker :=
      ((squares G).subtype.comp (squaresHom f).ker.subtype).codRestrict f.ker
        fun x => congrArg Subtype.val x.property
    have he : Function.Injective e := by
      intro x y h
      have hval := congrArg (fun z : f.ker => (z : G)) h
      exact Subtype.ext (Subtype.ext hval)
    exact fun hd => hk (hd.trans (card_dvd_of_injective e he))
  exact (Nat.prime_two.dvd_mul.mp hd).elim hk' hh

omit [Finite H] in
private theorem normalSylow_image (f : G →* H) (hf : Function.Surjective f)
    (h : normalSylowTwo G) : normalSylowTwo H := by
  obtain ⟨P, hP⟩ := h
  exact ⟨P.mapSurjective hf, hP.map f hf⟩

omit [Finite G] in
private theorem normalSylow_of_injective (f : G →* H) (hf : Function.Injective f)
    (h : normalSylowTwo H) : normalSylowTwo G := by
  obtain ⟨P, hP⟩ := h
  have := hP
  let Q : Sylow 2 G := Classical.choice Sylow.nonempty
  obtain ⟨P', hP'⟩ := (Q.isPGroup.map f).exists_le_sylow
  have := P.unique_of_normal hP
  have heq : P' = P := Subsingleton.elim _ _
  have hle : (Q : Subgroup G) ≤ (P : Subgroup H).comap f :=
    map_le_iff_le_comap.mp (heq ▸ hP')
  have hp := P.isPGroup.comap_of_injective f hf
  have he := Q.maximal_isPGroup.eq_of_ge hp hle
  exact ⟨Q, he ▸ inferInstanceAs (((P : Subgroup H).comap f).Normal)⟩

private theorem normalSylow_prod {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
    (hA : normalSylowTwo A) (hB : normalSylowTwo B) : normalSylowTwo (A × B) := by
  obtain ⟨P, hP⟩ := hA
  obtain ⟨Q, hQ⟩ := hB
  have := hP
  have := hQ
  let K := (P : Subgroup A).prod (Q : Subgroup B)
  have hp : IsPGroup 2 K := by
    obtain ⟨n, hn⟩ := P.isPGroup.exists_card_eq
    obtain ⟨m, hm⟩ := Q.isPGroup.exists_card_eq
    apply IsPGroup.of_card (n := n + m)
    rw [Nat.card_congr (Subgroup.prodEquiv (P : Subgroup A) (Q : Subgroup B)).toEquiv,
      Nat.card_prod, hn, hm, pow_add]
  have hi : ¬ 2 ∣ K.index := by
    rw [show K = (P : Subgroup A).prod (Q : Subgroup B) from rfl, index_prod]
    exact Nat.prime_two.not_dvd_mul P.not_dvd_index Q.not_dvd_index
  exact ⟨hp.toSylow hi, inferInstanceAs K.Normal⟩

private theorem productFormation : IsFormation productClass := by
  constructor
  · intro A B _ _ _ _ f hf h
    exact normalSylow_image (squaresHom f) (squaresHom_surjective f hf) h
  · intro A _ _ N M _ _ hN hM
    let f := QuotientGroup.map (N ⊓ M) N (MonoidHom.id A) inf_le_left
    let g := QuotientGroup.map (N ⊓ M) M (MonoidHom.id A) inf_le_right
    let e := (squaresHom f).prod (squaresHom g)
    exact normalSylow_of_injective e (squares_pair_injective f g (quotient_pair_injective N M))
      (normalSylow_prod hN hM)

omit [Finite G] in
private theorem quotientMap_surjective (N M : Subgroup G) [N.Normal] [M.Normal] (h : N ≤ M) :
    Function.Surjective (QuotientGroup.map N M (MonoidHom.id G) h) :=
  QuotientGroup.map_surjective_of_surjective _ _ _ QuotientGroup.mk_surjective _

private theorem exists_right_kernel (G : Type) [Group G] [Finite G] :
    ∃ (R : Subgroup G) (_ : R.Normal), rightFactor (G ⧸ R) ∧ R = residual rightFactor G := by
  classical
  let good (n : ℕ) := ∃ (R : Subgroup G) (_ : R.Normal), rightFactor (G ⧸ R) ∧ Nat.card R = n
  have hex : ∃ n, good n := by
    have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
    exact ⟨_, ⊤, inferInstance, right_of_odd (by simp), rfl⟩
  obtain ⟨R, hR, hr, hc⟩ := Nat.find_spec hex
  have := hR
  have hmin (N : Subgroup G) [N.Normal] (hn : rightFactor (G ⧸ N)) : R ≤ N := by
    have h := Nat.find_min' hex ⟨R ⊓ N, inferInstance, rightFormation.2 _ R N hr hn, rfl⟩
    rw [← hc] at h
    exact inf_eq_left.mp (eq_of_le_of_card_ge inf_le_left h)
  refine ⟨R, hR, hr, le_antisymm ?_ ?_⟩
  · exact le_iInf fun N => le_iInf fun hN => le_iInf fun hn => hmin N hn
  · exact iInf_le_of_le R (iInf_le_of_le hR (iInf_le _ hr))

-- The image of a Sylow subgroup of the preimage covers the given 2-group. Its normalizer
-- then generates the ambient group together with the Frattini subgroup.
private theorem sylowLift (N : Subgroup G) [N.Normal] (hN : frattini G ≤ N)
    (h' : IsPGroup 2 ((N.map
      (QuotientGroup.mk' (frattini G))) : Subgroup (G ⧸ frattini G))) :
    ∃ (P : Subgroup G) (_ : P.Normal), IsPGroup 2 P ∧ P ≤ N ∧ ¬ 2 ∣ P.relIndex N := by
  let S : Sylow 2 N := Classical.choice Sylow.nonempty
  let P := S.map N.subtype
  let π := QuotientGroup.mk' (frattini G)
  let f := π.subgroupMap N
  have hf : Function.Surjective f := fun ⟨_, x, hx, e⟩ => ⟨⟨x, hx⟩, Subtype.ext e⟩
  have hs : (S.mapSurjective hf : Subgroup (N.map π)) = ⊤ :=
    top_le_iff.mp ((h'.to_subgroup ⊤).le_sylow_of_normal (S.mapSurjective hf))
  have hsup : P ⊔ frattini G = N := by
    apply le_antisymm (sup_le (map_subtype_le _) hN)
    intro x hx
    have he : f ⟨x, hx⟩ ∈ S.map f := by
      change f ⟨x, hx⟩ ∈ (S.mapSurjective hf : Subgroup (N.map π))
      rw [hs]
      exact mem_top _
    obtain ⟨y, hy, hyx⟩ := he
    have hyP : y.val ∈ P := ⟨y, hy, rfl⟩
    have hphi : y.val⁻¹ * x ∈ frattini G := by
      apply (QuotientGroup.eq_one_iff _).1
      change π (y.val⁻¹ * x) = 1
      have heq : π y.val = π x := congrArg (fun z : N.map π => z.val) hyx
      rw [map_mul, map_inv, heq, inv_mul_cancel]
    simpa using mul_mem_sup hyP hphi
  have hn : normalizer (P : Set G) = ⊤ := by
    apply frattini_nongenerating
    calc
      normalizer (P : Set G) ⊔ frattini G =
          normalizer (P : Set G) ⊔ (P ⊔ frattini G) := by
        rw [← sup_assoc, sup_eq_left.mpr le_normalizer]
      _ = normalizer (P : Set G) ⊔ N := congrArg _ hsup
      _ = ⊤ := Sylow.normalizer_sup_eq_top S
  exact ⟨P, normalizer_eq_top_iff.mp hn, S.isPGroup.map N.subtype,
    map_subtype_le _, by
      rw [relIndex, subgroupOf, comap_map_eq_self_of_injective N.subtype_injective]
      exact S.not_dvd_index⟩

private theorem product_iff_extension :
    productClass G ↔ ∃ (P : Subgroup G) (_ : P.Normal), IsPGroup 2 P ∧ rightFactor (G ⧸ P) := by
  constructor
  · rintro ⟨S, hS⟩
    let N := squares G
    let P := S.map N.subtype
    have := squares_normal G
    have := S.characteristic_of_normal hS
    have : P.Normal := inferInstance
    refine ⟨P, inferInstance, S.isPGroup.map N.subtype, ?_⟩
    change ¬ 2 ∣ Nat.card (squares (G ⧸ P))
    rw [← squares_map _ (QuotientGroup.mk'_surjective P), ← relIndex_ker,
      QuotientGroup.ker_mk', relIndex, subgroupOf,
      comap_map_eq_self_of_injective N.subtype_injective]
    exact S.not_dvd_index
  · rintro ⟨P, hP, hp, hq⟩
    have := hP
    let N := squares G
    let f := (QuotientGroup.mk' P).domRestrict N
    have hk : IsPGroup 2 f.ker := by
      rw [show f.ker = P.subgroupOf N from by simp [f, MonoidHom.ker_domRestrict]]
      exact hp.comap_of_injective N.subtype Subtype.coe_injective
    have hi : ¬ 2 ∣ f.ker.index := by
      rw [index_ker, MonoidHom.domRestrict_range, squares_map _ (QuotientGroup.mk'_surjective P)]
      exact hq
    exact ⟨hk.toSylow hi, inferInstanceAs f.ker.Normal⟩

omit [Finite G] in
private theorem card_quotientMap_ker (P N : Subgroup G) [P.Normal] [N.Normal] (h : P ≤ N) :
    Nat.card (QuotientGroup.map P N (MonoidHom.id G) h).ker = P.relIndex N := by
  suffices (QuotientGroup.map P N (MonoidHom.id G) h).ker = N.map (QuotientGroup.mk' P) by
    rw [this, ← relIndex_ker, QuotientGroup.ker_mk']
  ext x
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective P x
  constructor
  · intro hg
    exact ⟨g, (QuotientGroup.eq_one_iff g).mp hg, rfl⟩
  · rintro ⟨a, ha, he⟩
    change QuotientGroup.mk' P a = QuotientGroup.mk' P g at he
    change QuotientGroup.map P N (MonoidHom.id G) h (QuotientGroup.mk' P g) = 1
    rw [← he]
    exact (QuotientGroup.eq_one_iff a).mpr ha

-- The left factor has a normal Sylow 2-subgroup. Its odd-order quotient can be absorbed
-- into the right factor, which is closed under odd-order kernel extensions.
private theorem same_product : formationProduct leftFactor rightFactor G ↔ productClass G := by
  obtain ⟨R, hR, hr, he⟩ := exists_right_kernel G
  have := hR
  change leftFactor (residual rightFactor G) ↔ productClass G
  rw [← he, product_iff_extension]
  constructor
  · intro h
    obtain ⟨S, hS⟩ := left_normalSylow h
    let P := S.map R.subtype
    have := S.characteristic_of_normal hS
    have : P.Normal := inferInstance
    have hPR : P ≤ R := map_subtype_le _
    let f := QuotientGroup.map P R (MonoidHom.id G) hPR
    have hf := quotientMap_surjective P R hPR
    have hk : ¬ 2 ∣ Nat.card f.ker := by
      rw [card_quotientMap_ker P R hPR, relIndex, subgroupOf,
        comap_map_eq_self_of_injective R.subtype_injective]
      exact S.not_dvd_index
    exact ⟨P, inferInstance, S.isPGroup.map R.subtype, right_odd_extension f hf hk hr⟩
  · rintro ⟨P, hP, hp, hq⟩
    apply twoGroup_left
    exact hp.to_le (he ▸ iInf_le_of_le P (iInf_le_of_le hP (iInf_le _ hq)))

private theorem product_saturated (h : productClass (G ⧸ frattini G)) : productClass G := by
  obtain ⟨Q, hQ, hq, hr⟩ := product_iff_extension.mp h
  have := hQ
  let π := QuotientGroup.mk' (frattini G)
  let N := Q.comap π
  have hphi : frattini G ≤ N := QuotientGroup.le_comap_mk' _ _
  have hmap : N.map π = Q := map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective _) _
  have hN : IsPGroup 2 (N.map π) := hmap.symm ▸ hq
  obtain ⟨P, hP, hp, hPN, hi⟩ := sylowLift N hphi hN
  have := hP
  let f := QuotientGroup.map P N (MonoidHom.id G) hPN
  have hf := quotientMap_surjective P N hPN
  have hk : ¬ 2 ∣ Nat.card f.ker := by
    exact fun hd => hi ((card_quotientMap_ker P N hPN) ▸ hd)
  have e : G ⧸ N ≃* (G ⧸ frattini G) ⧸ Q :=
    (QuotientGroup.quotientQuotientEquivQuotient (frattini G) N hphi).symm.trans
      (QuotientGroup.quotientMulEquivOfEq hmap)
  exact product_iff_extension.mpr ⟨P, hP, hp,
    right_odd_extension f hf hk (rightFormation.1 _ _ e.symm.toMonoidHom e.symm.surjective hr)⟩

private theorem productLocal : IsLocalFormation (formationProduct leftFactor rightFactor) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro A B _ _ _ _ f hf h
    exact same_product.mpr (productFormation.1 _ _ f hf (same_product.mp h))
  · intro A _ _ N M _ _ hN hM
    exact same_product.mpr (productFormation.2 _ N M (same_product.mp hN) (same_product.mp hM))
  · exact same_product.mpr (product_iff_extension.mpr ⟨⊥, inferInstance, IsPGroup.of_bot,
      rightFormation.1 _ _ QuotientGroup.quotientBot.symm.toMonoidHom
        QuotientGroup.quotientBot.symm.surjective rightUnit⟩)
  · intro A _ _ h
    exact same_product.mpr (product_saturated (same_product.mp h))

private theorem prime_pow_mem_frattini {p : ℕ} [Fact p.Prime] (h : IsPGroup p G) (g : G) :
    g ^ p ∈ frattini G := by
  have := h.isNilpotent
  rw [frattini, Order.radical, Subgroup.mem_iInf]
  simp only [Subgroup.mem_iInf, Set.mem_ofPred_eq]
  intro M hM
  change IsCoatom M at hM
  have := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM
  have hc : Nat.card (G ⧸ M) = p :=
    M.index_eq_card.symm.trans (h.isCoatom_iff_index_eq_prime.mp hM)
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' M (g ^ p) = 1
  rw [map_pow, ← hc]
  exact pow_card_eq_one'

private theorem leftNonlocal : ¬ IsLocalFormation leftFactor := by
  intro h
  let C := Multiplicative (ZMod 9)
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : IsPGroup 3 C := IsPGroup.of_card (n := 2) (Nat.card_zmod 9)
  have hq : leftFactor (C ⧸ frattini C) := by
    refine ⟨0, fun x => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (frattini C) x
    simp only [pow_zero, pow_one]
    exact ⟨mem_center_iff.mpr (fun y => mul_comm y _),
      by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).2 (prime_pow_mem_frattini hp a)⟩
  obtain ⟨n, hn⟩ := h.2.2 C hq
  have hd := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [pow_mul]
    exact (hn (Multiplicative.ofAdd (1 : ZMod 9))).2 :
      (Multiplicative.ofAdd (1 : ZMod 9)) ^ (2 ^ n * 3) = 1)
  change addOrderOf (1 : ZMod 9) ∣ 2 ^ n * 3 at hd
  rw [ZMod.addOrderOf_one] at hd
  have h3 : 3 ∣ 2 ^ n := Nat.dvd_of_mul_dvd_mul_right (by decide : 0 < 3)
    (by simpa using hd : 3 * 3 ∣ 2 ^ n * 3)
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h3)

private theorem rightNonlocal : ¬ IsLocalFormation rightFactor := by
  intro h
  let C := Multiplicative (ZMod 4)
  have hp : IsPGroup 2 C := IsPGroup.of_card (n := 2) (Nat.card_zmod 4)
  have hq : rightFactor (C ⧸ frattini C) := by
    have he : squares (C ⧸ frattini C) = ⊥ := by
      apply le_antisymm _ bot_le
      apply (closure_le _).2
      rintro _ ⟨x, rfl⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (frattini C) x
      change (QuotientGroup.mk' (frattini C) a) ^ 2 ∈ (⊥ : Subgroup (C ⧸ frattini C))
      rw [mem_bot, ← map_pow]
      exact (QuotientGroup.eq_one_iff _).2 (prime_pow_mem_frattini hp a)
    change ¬ 2 ∣ Nat.card (squares (C ⧸ frattini C))
    simp [he]
  have hn := h.2.2 C hq
  let x : C := Multiplicative.ofAdd 1
  let y : squares C := ⟨x ^ 2, square_mem x⟩
  have hy : orderOf y = 2 := by
    apply orderOf_eq_prime
    · apply Subtype.ext
      change (x ^ 2) ^ 2 = 1
      decide
    · intro h1
      exact (by decide : x ^ 2 ≠ 1) (congrArg Subtype.val h1)
  exact hn (hy ▸ orderOf_dvd_natCard y)

end Helpers

/--
Resolved true: the Kourovka Archive answers 9.58 "Yes, it can", citing Vedernikov's paper on local
formations and Vorob'ev: there are non-local formations `𝔉`, `𝔊` of finite groups whose product `𝔉𝔊`
is local. Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 9.58
(A. N. Skiba and L. A. Shemetkov); resolution: V. A. Vedernikov, Local formations of finite groups,
Math. Notes 46 (1989), 910-913; N. T. Vorob'ev, in: Proc. 7th Regional Sci. Session Math., Zielona
Góra, 1989, 79-86, zbMATH review Zbl 0729.20010 of Vedernikov's paper: an affirmative answer to
Question 9.58; Kourovka Archive of Solved Problems, Problem 9.58: Yes, it can,
https://doi.org/10.1007/BF01158624.
-/
public theorem existsNonLocalFormationsLocalProduct_holds :
    existsNonLocalFormationsLocalProduct
    := by
  exact ⟨leftFactor, rightFactor, leftFormation, leftUnit, leftNonlocal,
    rightFormation, rightUnit, rightNonlocal, productLocal⟩

end MathlibExt.GroupTheory.NonLocalFormationsLocalProductKourovka9Problem58Wanted
