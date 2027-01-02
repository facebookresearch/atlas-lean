/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Sylow
import MathlibExt.GroupTheory.TwoAutomorphismSquare.IsolatedInvolution
import MathlibExt.GroupTheory.TwoAutomorphismSquare.WeakClosure
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Squares of 2-automorphisms that fix a Sylow 2-subgroup

Let `G` be a finite group whose only normal subgroup of odd order is trivial, and let `φ` be an
automorphism of `G` of `2`-power order that restricts to the identity on a Sylow `2`-subgroup of
`G`. We prove that `φ ^ 2` is an inner automorphism
(`twoAutomorphismCentralizingSylowSquareInner_holds`). The supporting results are in the modules of
the folder `TwoAutomorphismSquare`.

Problem record from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record UM-00700986,
`KOU-14.1`), CC BY 4.0.
-/

namespace MathlibExt.GroupTheory.TwoAutomorphismSquareInnerKourovka14Problem1Wanted

@[expose] public section

/-- **Kourovka Problem 14.1.** The proposition that the following holds for every finite group $G$
whose only normal subgroup of odd order is the trivial one. Let $\varphi$ be an automorphism of $G$
whose order is $2^k$ for some $k \ge 0$, and suppose that $G$ has a Sylow $2$-subgroup on which
$\varphi$ is the identity. Then there is $g \in G$ with $\varphi(\varphi(a)) = g a g^{-1}$ for all
$a \in G$. -/
def twoAutomorphismCentralizingSylowSquareInner : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    (∀ N : Subgroup G, N.Normal → Odd (Nat.card N) → N = ⊥) →
    ∀ φ : MulAut G, (∃ k : ℕ, orderOf φ = 2 ^ k) →
      (∃ S : Sylow 2 G, ∀ s ∈ (S : Subgroup G), φ s = s) → ∃ g : G, φ ^ 2 = MulAut.conj g

end

open MathlibExt.GroupTheory.TwoAutomorphismSquare
open Subgroup SemidirectProduct
open scoped IsMulCommutative

/-! ### Adjusting a central element of a Sylow subgroup -/

-- Multiplying the conjugates of `f` over the cosets of `T` in the normalizer of its Thompson
-- subgroup gives a power of `f` modulo the kernel of a homomorphism `π` to a commutative group.
private theorem exists_commute_normalizer_thompson {H A : Type*} [Group H] [Finite H] [CommGroup A]
    (π : H →* A) {T : Subgroup H} (hT : IsSylowTwo T ⊤) {f : H} (hf : f ∈ T)
    (hfT : ∀ s ∈ T, Commute s f) :
    ∃ z ∈ π.ker, f * z ∈ T ∧ ∀ g ∈ normalizer (thompson T : Set H), Commute g (f * z) := by
  have hTM : T ≤ normalizer (thompson T : Set H) :=
    le_normalizer.trans (normalizer_le_normalizer_thompson T)
  -- the normalizer acts by conjugation on the centre of the Thompson subgroup
  let c : normalizer (thompson T : Set H) → MulAut (center (thompson T)) := fun m =>
    centerCongr ((thompson T).normalizerMonoidHom m)
  have hc : ∀ m z, ((c m z : thompson T) : H) = m * z * (m : H)⁻¹ := fun _ _ => rfl
  let f' : center (thompson T) := ⟨⟨f, mem_thompson_of_forall_commute hf hfT⟩,
    mem_center_iff.mpr fun q => Subtype.ext (hfT q (thompson_le T q.2))⟩
  let T' : Subgroup (normalizer (thompson T : Set H)) := T.subgroupOf _
  have hout : ∀ m : normalizer (thompson T : Set H), c (m : _ ⧸ T').out f' = c m f' := by
    intro m
    obtain ⟨t, ht⟩ := QuotientGroup.mk_out_eq_mul T' m
    have h : Commute ((t : normalizer (thompson T : Set H)) : H) f := hfT _ t.2
    refine Subtype.ext (Subtype.ext ?_)
    rw [hc, hc, ht, coe_mul, mul_inv_rev]
    change m * (t : normalizer (thompson T : Set H)) * f * _ = m * f * (m : H)⁻¹
    rw [mul_assoc (m : H), h.eq]
    group
  have := Fintype.ofFinite (normalizer (thompson T : Set H) ⧸ T')
  obtain ⟨p, hp⟩ : ∃ p, p = ∏ q : _ ⧸ T', c q.out f' := ⟨_, rfl⟩
  have hpc : ∀ m, c m p = p := by
    intro m
    rw [hp, map_prod]
    refine Fintype.prod_equiv (MulAction.toPerm m) _ _ fun q => ?_
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective q
    change c m (c (n : _ ⧸ T').out f') = c ((m * n : normalizer _) : _ ⧸ T').out f'
    rw [hout, hout]
    exact Subtype.ext (Subtype.ext (by simp [hc, mul_assoc]))
  have hπ : π p = π f ^ T'.index := by
    have h1 : ∀ q : _ ⧸ T', π.comp ((thompson T).subtype.comp (center (thompson T)).subtype)
        (c q.out f') = π f := fun q => by
      change π (_ * f * _⁻¹) = π f
      rw [map_mul, map_mul, map_inv, mul_comm (π _) (π f), mul_inv_cancel_right]
    change π.comp ((thompson T).subtype.comp (center (thompson T)).subtype) p = _
    rw [hp, map_prod, Finset.prod_congr rfl fun q _ => h1 q, Finset.prod_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card]
    rfl
  have hidx : Odd T'.index := by
    have := hT.odd_relIndex
    rw [relIndex_top_right] at this
    exact this.of_dvd_nat (relIndex_dvd_index_of_le hTM)
  obtain ⟨k, hk⟩ := hT.isPGroup ⟨f, hf⟩
  obtain ⟨j, hj⟩ := exists_pow_eq_self_of_coprime (x := f) (n := T'.index)
    (Nat.Coprime.coprime_dvd_right (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk))
      ((Nat.coprime_two_right.mpr hidx).pow_right k))
  refine ⟨f⁻¹ * (p : H) ^ j, ?_, ?_, fun g hg => ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, hπ, ← map_pow, ← map_pow, hj, inv_mul_cancel]
  · rw [mul_inv_cancel_left]
    exact pow_mem (thompson_le T p.1.2) j
  · rw [mul_inv_cancel_left]
    exact Commute.pow_right (mul_inv_eq_iff_eq_mul.mp (congrArg
      (fun z : center (thompson T) => ((z : thompson T) : H)) (hpc ⟨g, hg⟩))) j

/-! ### Elements that act by an automorphism -/

section Action
variable {G : Type*} [Group G] {E : Type*} [Group E] {i : G →* E} {x : E} {γ : MulAut G}

private theorem pow_mul_map (h : ∀ g, x * i g = i (γ g) * x) (n : ℕ) (g : G) :
    x ^ n * i g = i ((γ ^ n) g) * x ^ n := by
  induction n generalizing g with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, ← pow_succ, pow_succ γ,
      MulAut.mul_apply]

private theorem map_mul_pow_mul_inv (h : ∀ g, x * i g = i (γ g) * x) (n : ℕ) (g : G) :
    i g * x ^ n * (i g)⁻¹ = i (g * ((γ ^ n) g)⁻¹) * x ^ n := by
  rw [← map_inv, mul_assoc, pow_mul_map h, map_inv, map_mul, mul_assoc]

end Action

/-! ### Extensions by a cyclic group of automorphisms -/

section Extension
variable {G : Type*} [Group G]

private abbrev Ext (γ : MulAut G) := G ⋊[(zpowers γ).subtype] zpowers γ

private instance finiteExt [Finite G] (γ : MulAut G) : Finite (Ext γ) :=
  Finite.of_equiv _ (SemidirectProduct.equivProd (φ := (zpowers γ).subtype)).symm

private def gen (γ : MulAut G) : Ext γ := inr ⟨γ, mem_zpowers γ⟩

private theorem gen_mul_inl (γ : MulAut G) (g : G) : gen γ * inl g = inl (γ g) * gen γ := by
  have h := inl_aut (φ := (zpowers γ).subtype) ⟨γ, mem_zpowers γ⟩ g
  change inl (γ g) = _ at h
  rw [h, map_inv, gen, inv_mul_cancel_right]

private theorem gen_pow_eq_one {γ : MulAut G} {n : ℕ} : gen γ ^ n = 1 ↔ γ ^ n = 1 := by
  rw [gen, ← map_pow, ← map_one (inr : zpowers γ →* Ext γ), inr_injective.eq_iff, Subtype.ext_iff]
  rfl

private theorem commute_inr_gen {γ : MulAut G} (c : zpowers γ) : Commute (inr c) (gen γ) :=
  Commute.map (mul_comm c _) inr

variable [Finite G]

-- If `γ` fixes the Sylow subgroup `S` pointwise, `S` and `γ` generate a Sylow subgroup.
private theorem exists_isSylowTwo_ext {γ : MulAut G} {k : ℕ} (hγ : γ ^ 2 ^ k = 1) (S : Sylow 2 G)
    (hS : ∀ s ∈ S, γ s = s) :
    ∃ T : Subgroup (Ext γ), IsSylowTwo T ⊤ ∧ gen γ ∈ T ∧ (∀ s ∈ T, Commute s (gen γ)) ∧
      ∀ g : G, inl g ∈ T ↔ g ∈ S := by
  obtain ⟨S', hS'⟩ : ∃ S', S' = (S : Subgroup G).map (inl : G →* Ext γ) := ⟨_, rfl⟩
  have hγS : ∀ s ∈ S', Commute s (gen γ) := by
    rw [hS']
    rintro _ ⟨s, hs, rfl⟩
    change inl s * gen γ = gen γ * inl s
    rw [gen_mul_inl, hS s hs]
  have hp : IsPGroup 2 (S' ⊔ zpowers (gen γ) : Subgroup (Ext γ)) :=
    IsPGroup.to_sup_of_normal_right' (hS' ▸ S.isPGroup.map _)
      (isPGroup_zpowers (gen_pow_eq_one.mpr hγ)) fun s hs =>
        centralizer_le_normalizer _ fun _ hz => (commute_of_mem_zpowers (hγS s hs) hz).symm
  have hN : (inl : G →* Ext γ).range.Normal := by
    rw [range_inl_eq_ker_rightHom]; infer_instance
  have htop : (inl : G →* Ext γ).range ⊔ (S' ⊔ zpowers (gen γ)) = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    rw [← inl_left_mul_inr_right x]
    refine mul_mem (mem_sup_left ⟨_, rfl⟩) (mem_sup_right (mem_sup_right ?_))
    obtain ⟨n, hn⟩ := mem_zpowers_iff.mp x.right.2
    have hn' : x.right = (⟨γ, mem_zpowers γ⟩ : zpowers γ) ^ n := Subtype.ext hn.symm
    rw [hn', map_zpow]
    exact zpow_mem (mem_zpowers _) n
  refine ⟨S' ⊔ zpowers (gen γ), ⟨le_top, hp, ?_⟩, mem_sup_right (mem_zpowers _), fun s hs => ?_,
    fun g => ⟨fun hg => ?_, fun hg => mem_sup_left (hS' ▸ mem_map_of_mem _ hg)⟩⟩
  · rw [← htop, relIndex_sup_right_of_le_normalizer (by rw [normalizer_eq_top]; exact le_top)]
    refine (isSylowTwo_top S).odd_relIndex.of_dvd_nat ?_
    rw [← relIndex_map_map_of_injective _ _ (inl_injective (φ := (zpowers γ).subtype)), ← hS',
      ← MonoidHom.range_eq_map]
    exact relIndex_dvd_of_le_left _ le_sup_left
  · have h1 : S' ⊔ zpowers (gen γ) ≤ centralizer {gen γ} :=
      sup_le (fun a ha => mem_centralizer_singleton_iff.mpr (hγS a ha))
        (zpowers_le_centralizer_singleton _)
    exact mem_centralizer_singleton_iff.mp (h1 hs)
  · exact (isSylowTwo_top S).le_of_isPGroup le_top (hp.comap_of_injective inl inl_injective)
      (fun s hs => mem_sup_left (hS' ▸ mem_map_of_mem _ hs)) (mem_comap.mpr hg)

private theorem sq_eq_one_of_weaklyClosed
    (hO : ∀ N : Subgroup G, N.Normal → Odd (Nat.card N) → N = ⊥) {γ : MulAut G} {k : ℕ}
    (hγ : γ ^ 2 ^ k = 1) (S : Sylow 2 G) (hS : ∀ s ∈ S, γ s = s)
    (hW : ∀ g, g * ((γ ^ 2) g)⁻¹ ∈ S → (γ ^ 2) g = g) : γ ^ 2 = 1 := by
  by_contra hne
  obtain ⟨T, hT, hfT, hTf, hTS⟩ := exists_isSylowTwo_ext hγ S hS
  obtain ⟨r, hr⟩ : ∃ r, orderOf γ = 2 ^ (r + 2) := by
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hγ)
    refine ⟨m - 2, ?_⟩
    have : ¬ m ≤ 1 := fun h => hne <| orderOf_dvd_iff_pow_eq_one.mp <| by
      simpa [hm] using pow_dvd_pow 2 h
    rw [hm, show m - 2 + 2 = m by omega]
  -- `gen γ ^ 2` is weakly closed in `T`
  have hWf : ∀ h : Ext γ, h * gen γ ^ 2 * h⁻¹ ∈ T → h * gen γ ^ 2 * h⁻¹ = gen γ ^ 2 := by
    intro h hh
    have h1 : h * gen γ ^ 2 * h⁻¹ = inl (h.left * ((γ ^ 2) h.left)⁻¹) * gen γ ^ 2 := by
      rw [← map_mul_pow_mul_inv (gen_mul_inl γ)]
      conv_lhs => rw [← inl_left_mul_inr_right h, mul_inv_rev, mul_assoc (inl _) (inr _),
        ((commute_inr_gen h.right).pow_right 2).eq]
      group
    rw [h1] at hh ⊢
    have h2 := mul_mem hh (inv_mem (pow_mem hfT 2))
    rw [mul_inv_cancel_right, hTS] at h2
    rw [hW _ h2, mul_inv_cancel, map_one, one_mul]
  -- the involution among the powers of `γ` is a square, and central modulo a subgroup of odd order
  obtain ⟨x, hx⟩ : ∃ x, x = gen γ ^ 2 ^ r := ⟨_, rfl⟩
  have hx2 : x ^ 2 = (gen γ ^ 2) ^ 2 ^ r := by rw [hx, ← pow_mul, ← pow_mul, mul_comm]
  have hx4 : x ^ 4 = 1 := by
    rw [hx, ← pow_mul, gen_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one, hr, pow_add]
    norm_num
  obtain ⟨N, hN1, hN2, hN3⟩ := IsIsolated.centralModOdd (x := x)
    { pow_four := hx4
      odd_mul_conj := by
        rw [hx2]
        exact odd_orderOf_mul_conj_of_weaklyClosed hT (pow_mem hfT 2)
          (fun s hs => (hTf s hs).pow_right 2) hWf _ (by rw [← hx2, ← pow_mul]; exact hx4)
      commute_sylow := ⟨T, hT, fun s hs => hx ▸ (hTf s hs).pow_right _⟩ }
  have hbot := hO (N.comap inl) (hN1.comap _)
    (hN2.of_dvd_nat (card_comap_dvd_of_injective N _ inl_injective))
  have hx2' : x ^ 2 = gen γ ^ 2 ^ (r + 1) := by rw [hx, ← pow_mul, pow_succ]
  -- hence it is trivial
  have hfin : γ ^ 2 ^ (r + 1) = 1 := by
    ext g
    have h1 : x ^ 2 * (inl g * x ^ 2 * (inl g)⁻¹) = inl ((γ ^ 2 ^ (r + 1)) g * g⁻¹) := by
      calc x ^ 2 * (inl g * x ^ 2 * (inl g)⁻¹) = x ^ 2 * inl g * x ^ 2 * (inl g)⁻¹ := by group
        _ = inl ((γ ^ 2 ^ (r + 1)) g) * x ^ 4 * (inl g)⁻¹ := by
            rw [hx2', pow_mul_map (gen_mul_inl γ), ← hx2']; group
        _ = _ := by rw [hx4, mul_one, map_mul, map_inv]
    have h2 : (γ ^ 2 ^ (r + 1)) g * g⁻¹ ∈ N.comap (inl : G →* Ext γ) := by
      rw [mem_comap, ← h1]; exact hN3 (inl g)
    rw [hbot, mem_bot] at h2
    exact mul_inv_eq_one.mp h2
  have h1 := orderOf_dvd_of_pow_eq_one hfin
  rw [hr, Nat.pow_dvd_pow_iff_le_right (by norm_num)] at h1
  omega

end Extension

@[expose] public section

/-- **Glauberman's theorem on squares of $2$-automorphisms (Kourovka Problem 14.1).** Let $\varphi$
be an automorphism of a finite group $G$. Assume that

* no normal subgroup of $G$ has odd order, except the trivial one;
* the order of $\varphi$ is $2^k$ for some $k \ge 0$;
* $\varphi$ is the identity on at least one Sylow $2$-subgroup of $G$.

Then $\varphi^2$ is an inner automorphism: there is $g \in G$ with
$\varphi(\varphi(a)) = g a g^{-1}$ for all $a \in G$.

Source: Kourovka Problem 14.1 (R. Zh. Aleev)
(not read; unverified); solution credited to G. Glauberman, Math. Z. 107 (1968), 1-20
(not read; unverified). -/
theorem twoAutomorphismCentralizingSylowSquareInner_holds :
    twoAutomorphismCentralizingSylowSquareInner := by
  rintro G _ _ hO φ ⟨k, hk⟩ ⟨S, hS⟩
  obtain ⟨T, hT, hfT, hTf, hTS⟩ :=
    exists_isSylowTwo_ext (by rw [← hk, pow_orderOf_eq_one]) S hS
  -- replace `φ` by its product `γ` with an inner automorphism
  obtain ⟨_, hz, h1, h2⟩ := exists_commute_normalizer_thompson
    (rightHom : Ext φ →* zpowers φ) hT hfT hTf
  rw [← range_inl_eq_ker_rightHom] at hz
  obtain ⟨z, rfl⟩ := hz
  obtain ⟨x, hx⟩ : ∃ x, x = gen φ * inl z := ⟨_, rfl⟩
  rw [← hx] at h1 h2
  have hxT : ∀ s ∈ T, Commute s x := fun s hs =>
    h2 s (normalizer_le_normalizer_thompson T (le_normalizer hs))
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = φ * MulAut.conj z := ⟨_, rfl⟩
  have hxγ : ∀ g, x * inl g = inl (γ g) * x := by
    intro g
    have h3 : γ g = φ (z * g * z⁻¹) := by rw [hγ]; rfl
    calc x * inl g = gen φ * inl (z * g * z⁻¹) * inl z := by
          rw [hx, map_mul, map_mul, map_inv]; group
      _ = inl (γ g) * x := by rw [gen_mul_inl, h3, hx, mul_assoc]
  obtain ⟨m, hm⟩ := hT.isPGroup ⟨x, h1⟩
  have hγm : γ ^ 2 ^ m = 1 := by
    ext g
    have h3 := pow_mul_map hxγ (2 ^ m) g
    rw [show x ^ 2 ^ m = 1 from congrArg Subtype.val hm, one_mul, mul_one] at h3
    exact (inl_injective h3).symm
  have hγS : ∀ s ∈ S, γ s = s := fun s hs => by
    have h3 := hxγ s
    rw [← (hxT _ ((hTS s).mpr hs)).eq] at h3
    exact (inl_injective (mul_right_cancel h3)).symm
  have hγ2 : γ ^ 2 = 1 := by
    refine sq_eq_one_of_weaklyClosed hO hγm S hγS fun g hg => ?_
    have h3 := map_mul_pow_mul_inv hxγ 2 g
    have h4 := conj_sq_eq_of_mem hT h1 hxT (fun g hg => (h2 g hg).pow_right 2)
      (h3 ▸ mul_mem ((hTS _).mpr hg) (pow_mem h1 2))
    rw [h3, mul_eq_right, ← map_one inl, inl_injective.eq_iff] at h4
    exact (mul_inv_eq_one.mp h4).symm
  have hφz : MulAut.conj (φ z) * φ = φ * MulAut.conj z := by
    ext g
    simp
  refine ⟨(z * φ z)⁻¹, ?_⟩
  rw [map_inv, map_mul, mul_inv_rev, eq_inv_mul_iff_mul_eq, eq_inv_iff_mul_eq_one, ← hγ2, hγ,
    pow_two, pow_two, ← mul_assoc, hφz, mul_assoc]

end

end MathlibExt.GroupTheory.TwoAutomorphismSquareInnerKourovka14Problem1Wanted
