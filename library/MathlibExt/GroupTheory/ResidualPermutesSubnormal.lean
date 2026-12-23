/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.IsSubnormal
public import MathlibExt.GroupTheory.FiniteGroupFormationShared
import Mathlib.Algebra.GroupWithZero.Action.Pi
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Permutability of residuals of subnormal subgroups

Let `R` be the residual, for a local formation `𝔉`, of a subnormal subgroup `H` of a finite group.
Problem 9.73 asks for a proof that `R` permutes with every subnormal subgroup `K`, in the sense
that `R K = K R`, when `𝔉` consists of soluble groups and contains every finite nilpotent group.
Kamornikov proved this, and also dropped the assumption on solubility.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 9.73 (L. A.
Shemetkov) (not read; unverified). UnsolvedMath record UM-00700606 (`KOU-9.73`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Formations of finite groups are `FiniteGroupClass` predicates with `IsFormation` (closed under
homomorphic images and finite subdirect products). "Local" is the shared
`FiniteGroupFormationShared.IsLocalFormation`: a formation containing the trivial group that is
saturated (`G / Φ(G) ∈ 𝔉 → G ∈ 𝔉`); by the Gaschütz-Lubeseder-Schmid theorem a non-empty formation
of finite groups is local iff it is saturated. `R` is the shared `residual` of `H`, mapped into the
ambient group. The theorem does not assume that the groups in `𝔉` are soluble.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.ResidualPermutesSubnormalKourovka9Problem73Wanted

open MathlibExt.GroupTheory.FiniteModularLatticeFormationsKourovka13Problem51Wanted
open MathlibExt.GroupTheory.FiniteGroupFormationShared
open scoped Pointwise

/-- **Permutability of residuals (statement).** The statement that the residual of a subnormal
subgroup permutes with every subnormal subgroup, in the following sense. Let `𝔉` be a local
formation of finite groups that contains every finite nilpotent group, let `G` be a finite group,
and let `H` and `K` be subnormal subgroups of `G`. If `R` is the image in `G` of the `𝔉`-residual
of `H`, then `R K = K R` as sets. The groups in `𝔉` need not be soluble.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 9.73 (L. A.
Shemetkov) (not read; unverified), without its assumption that the groups in `𝔉` are soluble. -/
def residualPermutesSubnormal : Prop :=
  ∀ 𝔉 : FiniteGroupClass, IsLocalFormation 𝔉 →
    (∀ (N : Type) [Group N] [Finite N], Group.IsNilpotent N → 𝔉 N) →
    ∀ (G : Type) [Group G] [Finite G] (H K : Subgroup G), H.IsSubnormal → K.IsSubnormal →
      (((residual 𝔉 H).map H.subtype : Subgroup G) : Set G) * (K : Set G) =
        (K : Set G) * (((residual 𝔉 H).map H.subtype : Subgroup G) : Set G)

open Subgroup Function QuotientGroup
open scoped commutatorElement

variable {𝔉 : FiniteGroupClass} {G Q : Type} [Group G] [Group Q]

private instance instFiniteSemidirectProduct {N : Type} [Group N] [Finite N] [Finite G]
    (φ : G →* MulAut N) : Finite (N ⋊[φ] G) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

/-! ### Residuals -/

section Residual

variable [Finite G] [Finite Q]

private instance instNormalResidual (𝔉 : FiniteGroupClass) (G : Type) [Group G] [Finite G] :
    (residual 𝔉 G).Normal := by
  unfold residual
  exact normal_iInf_normal fun _ => normal_iInf_normal fun h => normal_iInf_normal fun _ => h

private lemma residual_le_ker (h : IsLocalFormation 𝔉) (q : G →* Q) (hq : Surjective q)
    (hQ : 𝔉 Q) : residual 𝔉 G ≤ q.ker := by
  let e := quotientKerEquivOfSurjective q hq
  have hf := h.1.1 _ _ e.symm.toMonoidHom e.symm.surjective hQ
  exact iInf_le_of_le q.ker (iInf_le_of_le q.normal_ker (iInf_le _ hf))

private lemma mem_quotient_residual (h : IsLocalFormation 𝔉) (G : Type) [Group G] [Finite G] :
    𝔉 (G ⧸ residual 𝔉 G) := by
  let S := {N : Subgroup G | ∃ _ : N.Normal, 𝔉 (G ⧸ N)}
  have hs : S.Nonempty := by
    let f : Unit →* G ⧸ (⊤ : Subgroup G) := 1
    refine ⟨⊤, inferInstance, h.1.1 _ _ f ?_ h.2.1⟩
    intro x
    obtain ⟨g, rfl⟩ := mk'_surjective (⊤ : Subgroup G) x
    exact ⟨(), ((eq_one_iff g).mpr (mem_top g)).symm⟩
  obtain ⟨M, ⟨hM, hm⟩, hmin⟩ := (Set.toFinite S).exists_minimal hs
  have he : residual 𝔉 G = M := by
    refine le_antisymm (iInf_le_of_le M (iInf_le_of_le hM (iInf_le _ hm))) ?_
    refine le_iInf fun N => le_iInf fun hN => le_iInf fun hn => ?_
    exact (hmin (y := M ⊓ N) ⟨inferInstance, h.1.2 G M N hm hn⟩ inf_le_left).trans inf_le_right
  subst M
  exact hm

private lemma mem_of_residual_le_ker (h : IsLocalFormation 𝔉) (q : G →* Q) (hq : Surjective q)
    (hle : residual 𝔉 G ≤ q.ker) : 𝔉 Q :=
  h.1.1 _ _ _ (lift_surjective_of_surjective _ q hq hle) (mem_quotient_residual h G)

private lemma mem_of_residual_le_bot (h : IsLocalFormation 𝔉) (hb : residual 𝔉 G ≤ ⊥) : 𝔉 G :=
  mem_of_residual_le_ker h (MonoidHom.id _) surjective_id (hb.trans bot_le)

private lemma residual_map (h : IsLocalFormation 𝔉) (q : G →* Q) (hq : Surjective q) :
    (residual 𝔉 G).map q = residual 𝔉 Q := by
  have := (instNormalResidual 𝔉 G).map q hq
  refine le_antisymm (map_le_iff_le_comap.mpr ?_) ?_
  · rw [← ker_mk' (residual 𝔉 Q), MonoidHom.comap_ker]
    exact residual_le_ker h _ ((mk'_surjective _).comp hq) (mem_quotient_residual h Q)
  · let N := (residual 𝔉 G).map q
    have hf : 𝔉 (Q ⧸ N) := by
      apply mem_of_residual_le_ker h ((mk' N).comp q) ((mk'_surjective N).comp hq)
      intro g hg
      exact (eq_one_iff _).mpr ⟨g, hg, rfl⟩
    exact iInf_le_of_le N (iInf_le_of_le (inferInstance : N.Normal) (iInf_le _ hf))

private lemma residual_le_ker_of_comm (h : IsLocalFormation 𝔉)
    (hn : ∀ (N : Type) [Group N] [Finite N], Group.IsNilpotent N → 𝔉 N) {D : Type} [CommGroup D]
    [Finite D] (q : G →* D) : residual 𝔉 G ≤ q.ker := by
  rw [← q.ker_rangeRestrict]
  exact residual_le_ker h _ q.rangeRestrict_surjective (hn _ inferInstance)

-- By saturation, it is enough to compare the residual with its supplements that contain `N`.
private lemma residual_le_of_supplement (h : IsLocalFormation 𝔉) (N : Subgroup G) [N.Normal]
    (hs : ∀ C : Subgroup G, N ≤ C → residual 𝔉 G ⊔ C = ⊤ → residual 𝔉 G ≤ C) :
    residual 𝔉 G ≤ N := by
  have hfr : residual 𝔉 (G ⧸ N) ≤ frattini (G ⧸ N) := by
    rw [← residual_map h (mk' N) (mk'_surjective N)]
    refine le_iInf fun C => le_iInf fun hc => map_le_iff_le_comap.mpr ?_
    have hC := isCoatom_comap_of_surjective (mk'_surjective N) (show IsCoatom C from hc)
    by_contra hle
    refine hle (hs _ ?_ (hC.2 _ (lt_of_le_not_ge le_sup_right (hle ∘ le_sup_left.trans))))
    intro g hg
    change mk' N g ∈ C
    rw [mk'_apply, (eq_one_iff _).mpr hg]
    exact C.one_mem
  have hf := h.2.2 (G ⧸ N) (mem_of_residual_le_ker h (mk' _) (mk'_surjective _) (by
    rw [ker_mk']; exact hfr))
  exact iInf_le_of_le N (iInf_le_of_le (inferInstance : N.Normal) (iInf_le _ hf))

-- For a supplement `C` of the residual `R`, compare two maps from `R ⋊ C` to a quotient of `G`.
private lemma equivariant_eq_one (h : IsLocalFormation 𝔉) (q : G →* Q) (hq : Surjective q)
    (hker : residual 𝔉 G ≤ q.ker) (f : residual 𝔉 G →* Q)
    (he : ∀ g r, f (MulAut.conjNormal g r) = q g * f r * (q g)⁻¹) (r : residual 𝔉 G) :
    f r = 1 := by
  let R := residual 𝔉 G
  let D := f.ker.map R.subtype
  have hD : D.Normal := by
    constructor
    rintro _ ⟨x, hx, rfl⟩ g
    refine ⟨MulAut.conjNormal g x, ?_, rfl⟩
    change f (MulAut.conjNormal g x) = 1
    rw [he, show f x = 1 from hx, mul_one, mul_inv_cancel]
  suffices R ≤ D by
    obtain ⟨x, hx, ex⟩ := this r.property
    have : x = r := Subtype.ext ex
    exact this ▸ MonoidHom.mem_ker.mp hx
  apply residual_le_of_supplement h D
  intro C hd hs
  have hform (g : G) : ∃ x : R, ∃ y : C, (x * y : G) = g := by
    obtain ⟨x, hx, y, hy, hg⟩ := mem_sup_of_normal_left.mp
      (show g ∈ residual 𝔉 G ⊔ C by rw [hs]; exact mem_top g)
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, hg⟩
  let φ : C →* MulAut R := MulAut.conjNormal.comp C.subtype
  let π : R ⋊[φ] C →* G := SemidirectProduct.lift R.subtype C.subtype (fun _ => rfl)
  have hπ : Surjective π := fun g => by
    obtain ⟨x, y, hg⟩ := hform g
    exact ⟨⟨x, y⟩, hg⟩
  let a : R ⋊[φ] C →* Q := SemidirectProduct.lift f (q.comp C.subtype) (by
    intro g
    exact MonoidHom.ext fun x => he g x)
  let b : R ⋊[φ] C →* Q := (q.comp C.subtype).comp SemidirectProduct.rightHom
  have hf : 𝔉 Q := mem_of_residual_le_ker h q hq hker
  have hqc : Surjective (q.comp C.subtype) := by
    intro z
    obtain ⟨g, rfl⟩ := hq z
    obtain ⟨x, y, rfl⟩ := hform g
    exact ⟨y, by rw [map_mul, MonoidHom.mem_ker.mp (hker x.property), one_mul]; rfl⟩
  have ha : Surjective a := by
    intro z
    obtain ⟨y, rfl⟩ := hqc z
    exact ⟨SemidirectProduct.inr y, SemidirectProduct.lift_inr ..⟩
  have hb : Surjective b := hqc.comp SemidirectProduct.rightHom_surjective
  rw [← residual_map h π hπ]
  rintro _ ⟨x, hx, rfl⟩
  have ha' : f x.left * q x.right = 1 := residual_le_ker h a ha hf hx
  have hb' : q x.right = 1 := residual_le_ker h b hb hf hx
  rw [hb', mul_one] at ha'
  exact C.mul_mem (hd (show (x.left : G) ∈ D from ⟨x.left, ha', rfl⟩)) x.right.property

end Residual

/-! ### Subnormal subgroups of finite groups -/

section Subnormal

private lemma card_lt_of_lt_top [Finite G] {A : Subgroup G} (ha : A < ⊤) :
    Nat.card A < Nat.card G := by
  simpa only [card_top] using card_lt_of_lt ha

private lemma card_quotient_lt [Finite G] {N : Subgroup G} (hn : N ≠ ⊥) :
    Nat.card (G ⧸ N) < Nat.card G := by
  rw [← index_eq_card, ← N.index_mul_card]
  exact lt_mul_of_one_lt_right (Nat.pos_of_ne_zero N.index_ne_zero)
    ((one_lt_card_iff_ne_bot N).mpr hn)

-- A minimal normal subgroup normalizes every subnormal subgroup. Inside any proper
-- normal overgroup of the latter, use the conjugates of a smaller minimal normal subgroup.
private lemma exists_le_normalizer {G : Type} [Group G] [Finite G]
    (D : Subgroup G) [D.Normal] (hd : D ≠ ⊥) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≤ D ∧
      ∀ H : Subgroup G, H.IsSubnormal → N ≤ normalizer (H : Set G) := by
  let S := {N : Subgroup G | N.Normal ∧ N ≠ ⊥ ∧ N ≤ D}
  obtain ⟨N, ⟨hn, hne, hnd⟩, hmin⟩ := (Set.toFinite S).exists_minimal
    ⟨D, inferInstance, hd, le_rfl⟩
  refine ⟨N, hn, hne, hnd, ?_⟩
  intro H hH
  obtain rfl | ⟨A, ha, hha, hat⟩ := hH.lt_normal
  · exact le_normalizer_of_normal
  by_cases hna : N ≤ A
  · have hn' : N.subgroupOf A ≠ ⊥ := by
      intro he
      apply hne
      rw [← map_subgroupOf_eq_of_le hna, he, Subgroup.map_bot]
    obtain ⟨B, _, hb, hbn, hnorm⟩ := exists_le_normalizer (N.subgroupOf A) hn'
    let U := B.map A.subtype
    have hub : U ≤ N := map_le_iff_le_comap.mpr hbn
    have hu : U ≠ ⊥ := by
      intro he
      exact hb (map_subtype_inj.mp (he.trans (Subgroup.map_bot _).symm))
    have hle : normalClosure (U : Set G) ≤ N := normalClosure_le_normal hub
    have hne' : normalClosure (U : Set G) ≠ ⊥ := ne_bot_of_le_ne_bot hu le_normalClosure
    refine (hmin ⟨inferInstance, hne', hle.trans hnd⟩ hle).trans ?_
    rw [normalClosure, Subgroup.closure_le]
    intro x hx
    obtain ⟨u, hu', hxu⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g, rfl⟩ := isConj_iff.mp hxu
    let e := MulAut.conj g
    let J := H.comap e.toMonoidHom
    have hj : J ≤ A := by
      intro y hy
      exact (mem_normalizer_iff.mp (show g ∈ normalizer (A : Set G) by
        rw [normalizer_eq_top]; exact mem_top g) y).mpr (hha hy)
    have hju : U ≤ normalizer (J : Set G) := by
      have hj' : J.IsSubnormal := hH.comap _
      have ht := (map_mono (hnorm _ (hj'.subgroupOf (K := A)))).trans
        ((J.subgroupOf A).le_normalizer_map A.subtype)
      rwa [map_subgroupOf_eq_of_le hj] at ht
    have ht := (map_mono hju).trans (J.le_normalizer_map e.toMonoidHom)
    rw [show J.map e.toMonoidHom = H from map_comap_eq_self_of_surjective e.surjective H] at ht
    exact ht (show e u ∈ U.map e.toMonoidHom from ⟨u, hu', rfl⟩)
  · have he : N ⊓ A = ⊥ := by
      by_contra hne'
      exact hna ((hmin ⟨inferInstance, hne', inf_le_left.trans hnd⟩ inf_le_left).trans inf_le_right)
    apply le_normalizer_iff_commutator_le_right.mpr
    calc
      ⁅N, H⁆ ≤ ⁅N, A⁆ := commutator_mono le_rfl hha
      _ ≤ N ⊓ A := le_inf (commutator_le_left _ _) (commutator_le_right _ _)
      _ ≤ H := he ▸ bot_le
termination_by Nat.card G
decreasing_by exact card_lt_of_lt_top hat

private lemma isSubnormal_sup {G : Type} [Group G] [Finite G] {H K : Subgroup G}
    (hH : H.IsSubnormal) (hK : K.IsSubnormal) :
    (H ⊔ K).IsSubnormal := by
  by_cases htop : (⊤ : Subgroup G) = ⊥
  · rw [show H ⊔ K = ⊤ from top_unique (htop ▸ bot_le)]
    exact .top
  obtain ⟨N, hn, hne, -, hnorm⟩ := exists_le_normalizer ⊤ htop
  have hq := isSubnormal_sup (hH.quotient (K := N)) (hK.quotient (K := N))
  rw [← Subgroup.map_sup] at hq
  have hu := hq.comap (mk' N)
  rw [comap_map_eq, ker_mk'] at hu
  apply IsSubnormal.step _ _ le_sup_left hu
  rw [normal_subgroupOf_iff_le_normalizer le_sup_left]
  refine sup_le le_normalizer ?_
  intro g hg
  rw [mem_normalizer_iff_map_conj_eq, Subgroup.map_sup,
    mem_normalizer_iff_map_conj_eq.mp (hnorm H hH hg),
    mem_normalizer_iff_map_conj_eq.mp (hnorm K hK hg)]
termination_by Nat.card G
decreasing_by exact card_quotient_lt hne

end Subnormal

/-! ### Subnormal subgroups that permute -/

section Permute

/-- `A` has no nontrivial abelian quotient of exponent dividing `q`. -/
private def QPerfect (q : ℕ) (A : Subgroup G) : Prop :=
  ∀ M : Subgroup G, ⁅A, A⁆ ≤ M → (∀ x ∈ A, x ^ q ∈ M) → A ≤ M

private lemma QPerfect.map {q : ℕ} {A : Subgroup G} (h : QPerfect q A) (f : G →* Q) :
    QPerfect q (A.map f) := by
  intro M hc hp
  rw [← map_commutator, map_le_iff_le_comap] at hc
  refine map_le_iff_le_comap.mpr (h _ hc fun x hx => ?_)
  rw [mem_comap, map_pow]
  exact hp _ ⟨x, hx, rfl⟩

private lemma QPerfect.subgroupOf {q : ℕ} {A J : Subgroup G} (h : QPerfect q A) (hle : A ≤ J) :
    QPerfect q (A.subgroupOf J) := by
  intro M hc hp
  have he := map_subgroupOf_eq_of_le hle
  rw [← map_le_map_iff_of_injective J.subtype_injective, he]
  refine h _ ?_ fun x hx => ⟨⟨x, hle hx⟩ ^ q, hp ⟨x, hle hx⟩ hx, rfl⟩
  rw [← he, ← map_commutator]
  exact map_mono hc

private lemma commutator_mul_central {u v z w : G} (hzv : Commute z v) (hzw : Commute z w)
    (hwu : Commute w u) : ⁅u * z, v * w⁆ = ⁅u, v⁆ := by
  rw [commutatorElement_def, commutatorElement_def]
  calc
    u * z * (v * w) * (u * z)⁻¹ * (v * w)⁻¹ = u * (z * (v * w)) * z⁻¹ * u⁻¹ * w⁻¹ * v⁻¹ := by group
    _ = u * v * (w * u⁻¹) * w⁻¹ * v⁻¹ := by rw [(hzv.mul_right hzw).eq]; group
    _ = u * v * u⁻¹ * v⁻¹ := by rw [hwu.inv_right.eq]; group

-- If `A` is `q`-perfect, a central subgroup `Z` of exponent `q` between `A` and `B` can be left
-- out. Take a maximal subnormal subgroup `Y` with `A ≤ Y ⊆ A * B`. The `q`-perfect subgroups of
-- `Y * Z` generate a subgroup of `Y`, and this forces `Y * Z` to be the whole group.
private lemma mem_mul_of_central [Finite G] {A B Z : Subgroup G} (hA : A.IsSubnormal)
    (hB : B.IsSubnormal) (hAB : A ⊔ B = ⊤) (hz : Z ≤ center G) {q : ℕ} (hq : QPerfect q A)
    (hzq : ∀ z ∈ Z, z ^ q = 1) (hcov : ∀ g, ∃ a ∈ A, ∃ z ∈ Z, ∃ b ∈ B, a * z * b = g) (g : G) :
    g ∈ (A * B : Set G) := by
  have hZ : Z.Normal := ⟨fun z hzz g => by
    rw [mem_center_iff.mp (hz hzz) g, mul_inv_cancel_right]; exact hzz⟩
  let S := {Y : Subgroup G | Y.IsSubnormal ∧ A ≤ Y ∧ (Y : Set G) ⊆ A * B}
  obtain ⟨Y, ⟨hY, hAY, hYB⟩, hmax⟩ := (Set.toFinite S).exists_maximal
    ⟨A, hA, le_rfl, fun a ha => ⟨a, ha, 1, B.one_mem, mul_one a⟩⟩
  have hYn : Y ⊔ Z ≤ normalizer (Y : Set G) :=
    sup_le le_normalizer (hz.trans (center_le_normalizer _))
  have hc (z : G) (hzz : z ∈ Z) (x : G) : Commute z x := (mem_center_iff.mp (hz hzz) x).symm
  have hcomm : ⁅Y ⊔ Z, Y ⊔ Z⁆ ≤ Y := by
    refine commutator_le.mpr fun x hx y hy => ?_
    obtain ⟨u, hu, z, hzz, rfl⟩ := mem_sup_of_normal_right.mp hx
    obtain ⟨v, hv, w, hw, rfl⟩ := mem_sup_of_normal_right.mp hy
    rw [commutator_mul_central (hc z hzz v) (hc z hzz w) (hc w hw u)]
    exact commutator_le_self Y (commutator_mem_commutator hu hv)
  have hpow : ∀ x ∈ Y ⊔ Z, x ^ q ∈ Y := by
    intro x hx
    obtain ⟨y, hy, z, hzz, rfl⟩ := mem_sup_of_normal_right.mp hx
    rw [(hc z hzz y).symm.mul_pow, hzq z hzz, mul_one]
    exact Y.pow_mem hy q
  have htop : Y ⊔ Z = ⊤ := by
    have hYZ := isSubnormal_sup hY hZ.isSubnormal
    obtain h | ⟨L, hlt, hL, hN⟩ := IsSubnormal.iff_eq_top_or_exists.mp hYZ
    · exact h
    exfalso
    have hN' := (normal_subgroupOf_iff_le_normalizer hlt.le).mp hN
    let T := sSup {X : Subgroup G | X ≤ Y ⊔ Z ∧ QPerfect q X}
    have hAT : A ≤ T := le_sSup ⟨hAY.trans le_sup_left, hq⟩
    have hTY : T ≤ Y := sSup_le fun X hX =>
      hX.2 Y ((commutator_mono hX.1 hX.1).trans hcomm) fun x hx => hpow x (hX.1 hx)
    have hTn : L ≤ normalizer (T : Set G) := by
      refine le_normalizer_iff.mpr fun g hg t ht => ?_
      suffices T ≤ T.comap (MulAut.conj g).toMonoidHom from this ht
      refine sSup_le fun X hX => map_le_iff_le_comap.mp (le_sSup ⟨?_, hX.2.map _⟩)
      rw [map_le_iff_le_comap]
      exact fun x hx => le_normalizer_iff.mp hN' g hg x (hX.1 hx)
    have hT : T.IsSubnormal := .step _ (Y ⊔ Z) (hTY.trans le_sup_left) hYZ
      (normal_subgroupOf_of_le_normalizer (hlt.le.trans hTn))
    have hmem : T ⊔ L ⊓ B ∈ S := by
      refine ⟨isSubnormal_sup hT (hL.inf hB), hAT.trans le_sup_left, ?_⟩
      rw [coe_mul_of_right_le_normalizer_left T (L ⊓ B) (inf_le_left.trans hTn)]
      rintro _ ⟨t, ht, x, hx, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := hYB (hTY ht)
      exact ⟨a, ha, b * x, B.mul_mem hb hx.2, (mul_assoc a b x).symm⟩
    have hYT : Y ≤ T ⊔ L ⊓ B := by
      intro y hy
      obtain ⟨a, ha, b, hb, rfl⟩ := hYB hy
      refine mul_mem_sup (hAT ha) ⟨hlt.le (mem_sup_left ?_), hb⟩
      exact (Y.mul_mem_cancel_left (hAY ha)).mp hy
    have hXY : L ⊓ B ≤ Y := le_sup_right.trans (hmax hmem hYT)
    refine hlt.not_ge fun g hg => ?_
    obtain ⟨a, ha, z, hzz, b, hb, rfl⟩ := hcov g
    have haz : a * z ∈ Y ⊔ Z := mul_mem_sup (hAY ha) hzz
    exact mul_mem haz (mem_sup_left (hXY ⟨(L.mul_mem_cancel_left (hlt.le haz)).mp hg, hb⟩))
  have hYnorm : Y.Normal := normalizer_eq_top_iff.mp (top_unique (htop ▸ hYn))
  obtain ⟨y, hy, b, hb, rfl⟩ := mem_sup_of_normal_left.mp
    (sup_le_sup_right hAY B (hAB ▸ mem_top g))
  obtain ⟨a, ha, c, hc, rfl⟩ := hYB hy
  exact ⟨a, ha, c * b, B.mul_mem hc hb, (mul_assoc a c b).symm⟩

-- Let `A` and `B` generate `G`. At each prime `q`, either one of them is `q`-perfect, or every
-- element of `G` is, modulo `B`, some `y` with a power `y ^ n` in `A` for a fixed `n` prime to
-- `q`. Then `G = A * B`: divide out normal subgroups until a central element of prime order is
-- the only possible obstruction.
private lemma mem_mul_of_forall_prime (G : Type) [Group G] [Finite G] (A B : Subgroup G)
    (hA : A.IsSubnormal) (hB : B.IsSubnormal) (hAB : A ⊔ B = ⊤)
    (h : ∀ q : ℕ, q.Prime → QPerfect q A ∨ QPerfect q B ∨
      ∃ n, ¬ q ∣ n ∧ ∀ g : G, ∃ y, y ^ n ∈ A ∧ y⁻¹ * g ∈ B) :
    ∀ g, g ∈ (A * B : Set G) := by
  by_cases ht : (⊤ : Subgroup G) = ⊥
  · intro g
    have hg : g ∈ (⊥ : Subgroup G) := ht ▸ mem_top g
    exact ⟨1, A.one_mem, 1, B.one_mem, by rw [mem_bot.mp hg]; exact mul_one 1⟩
  -- By induction, the equality holds modulo each nontrivial normal subgroup.
  have cover (M : Subgroup G) (_ : M.Normal) (hne : M ≠ ⊥) (g : G) :
      ∃ a ∈ A, ∃ m ∈ M, ∃ b ∈ B, a * m * b = g := by
    have hs := mk'_surjective M
    have htop : A.map (mk' M) ⊔ B.map (mk' M) = ⊤ := by
      rw [← Subgroup.map_sup, hAB, map_top_of_surjective _ hs]
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ :=
      mem_mul_of_forall_prime (G ⧸ M) _ _ hA.quotient hB.quotient htop (fun q hq => by
        rcases h q hq with h | h | ⟨n, hn, h⟩
        · exact .inl (h.map _)
        · exact .inr (.inl (h.map _))
        · refine .inr (.inr ⟨n, hn, fun x => ?_⟩)
          obtain ⟨g, rfl⟩ := hs x
          obtain ⟨y, hy, hyg⟩ := h g
          exact ⟨mk' M y, ⟨y ^ n, hy, map_pow _ _ _⟩, ⟨y⁻¹ * g, hyg, by rw [map_mul, map_inv]⟩⟩)
        (mk' M g)
    have hm : (a * b)⁻¹ * g ∈ M := by
      apply (eq_one_iff _).mp
      change mk' M ((a * b)⁻¹ * g) = 1
      rw [map_mul, map_inv, map_mul]
      exact inv_mul_eq_one.mpr hab
    exact ⟨a, ha, b * ((a * b)⁻¹ * g) * b⁻¹, ‹M.Normal›.conj_mem _ hm b, b, hb, by group⟩
  obtain ⟨N, hN, hne, -, hnorm⟩ := exists_le_normalizer (⊤ : Subgroup G) ht
  have hNA := hnorm A hA
  have hNB := hnorm B hB
  let W := (N ⊓ A) ⊔ (N ⊓ B)
  have hAN : ⁅A, N⁆ ≤ N ⊓ A :=
    le_inf (commutator_le_right A N) (le_normalizer_iff_commutator_le_left.mp hNA)
  have hBN : ⁅B, N⁆ ≤ N ⊓ B :=
    le_inf (commutator_le_right B N) (le_normalizer_iff_commutator_le_left.mp hNB)
  have hWN : W ≤ N := sup_le inf_le_left inf_le_left
  have hW : W.Normal := by
    rw [← normalizer_eq_top_iff, ← top_le_iff, ← hAB]
    exact sup_le
      (le_normalizer_iff_commutator_le_right.mpr
        ((commutator_mono le_rfl hWN).trans (hAN.trans le_sup_left)))
      (le_normalizer_iff_commutator_le_right.mpr
        ((commutator_mono le_rfl hWN).trans (hBN.trans le_sup_right)))
  by_cases hb : W = ⊥
  · -- `N` meets `A` and `B` trivially, so it is central. Use a subgroup `Z` of prime order.
    have hNA' : N ⊓ A = ⊥ := bot_unique (le_sup_left.trans hb.le)
    have hNB' : N ⊓ B = ⊥ := bot_unique (le_sup_right.trans hb.le)
    have hc : N ≤ center G := by
      rw [← commutator_top_right_eq_bot_iff_le_center, ← hAB, commutator_sup_left,
        commutator_comm N A, commutator_comm N B, bot_unique (hAN.trans hNA'.le),
        bot_unique (hBN.trans hNB'.le), sup_bot_eq]
    have : Nontrivial N := nontrivial_iff_ne_bot N |>.mpr hne
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := N)).ne'
    have : Fact q.Prime := ⟨hq⟩
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' q hqd
    let Z := zpowers (z : G)
    have hZc : Z ≤ center G := (zpowers_le.mpr z.property).trans hc
    have hZ : Z.Normal := ⟨fun x hx g => by
      rw [mem_center_iff.mp (hZc hx) g, mul_inv_cancel_right]; exact hx⟩
    have hzo : orderOf (z : G) = q := by rw [orderOf_coe, hz]
    have hZq : ∀ x ∈ Z, x ^ q = 1 := by
      rintro _ ⟨k, rfl⟩
      change ((z : G) ^ k) ^ q = 1
      rw [← zpow_natCast, zpow_comm, zpow_natCast, ← hzo, pow_orderOf_eq_one, one_zpow]
    have hcov := cover Z hZ (by
      rw [Ne, zpowers_eq_bot]
      intro h1
      rw [h1, orderOf_one] at hzo
      exact hq.one_lt.ne hzo)
    rcases h q hq with h | h | ⟨n, hn, h⟩
    · exact mem_mul_of_central hA hB hAB hZc h hZq hcov
    · intro g
      obtain ⟨b, hb, a, ha, he⟩ := mem_mul_of_central hB hA (sup_comm A B ▸ hAB) hZc h hZq
        (fun x => by
          obtain ⟨a, ha, w, hw, b, hb, he⟩ := hcov x⁻¹
          exact ⟨b⁻¹, B.inv_mem hb, w⁻¹, Z.inv_mem hw, a⁻¹, A.inv_mem ha, by
            rw [← inv_inv x, ← he]; group⟩) g⁻¹
      exact ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, by
        change a⁻¹ * b⁻¹ = g
        rw [← mul_inv_rev, show b * a = g⁻¹ from he, inv_inv]⟩
    · intro g
      obtain ⟨a, ha, w, hw, b, hb, rfl⟩ := hcov g
      obtain ⟨v, hv, rfl⟩ : ∃ v ∈ Z, v ^ n = w := by
        obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime
          ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn).symm hq.one_lt
        refine ⟨w ^ m, Z.pow_mem hw m, ?_⟩
        rw [← pow_mul, mul_comm, ← Nat.div_add_mod (n * m) q, hm, pow_add, pow_mul, hZq w hw,
          one_pow, one_mul, pow_one]
      obtain ⟨y, hy, hyb⟩ := h v
      have hcy : Commute y (y⁻¹ * v) := by
        change y * (y⁻¹ * v) = y⁻¹ * v * y
        rw [mul_inv_cancel_left, mul_assoc, ← mem_center_iff.mp (hZc hv) y, inv_mul_cancel_left]
      refine ⟨a * y ^ n, A.mul_mem ha hy, (y⁻¹ * v) ^ n * b, B.mul_mem (B.pow_mem hyb n) hb, ?_⟩
      change a * y ^ n * ((y⁻¹ * v) ^ n * b) = a * v ^ n * b
      rw [← mul_assoc, mul_assoc a, ← hcy.mul_pow, mul_inv_cancel_left]
  · intro g
    obtain ⟨a, ha, m, hm, b, hbb, rfl⟩ := cover W hW hb g
    have hle : N ⊓ A ≤ normalizer (↑(N ⊓ B) : Set G) :=
      (le_inf (inf_le_left.trans le_normalizer) (inf_le_left.trans hNB)).trans
        inf_normalizer_le_normalizer_inf
    obtain ⟨u, hu, v, hv, rfl⟩ := (coe_mul_of_left_le_normalizer_right _ _ hle).subset hm
    exact ⟨a * u, A.mul_mem ha hu.2, v * b, B.mul_mem hv.2 hbb, by
      change a * u * (v * b) = a * (u * v) * b
      simp only [mul_assoc]⟩
termination_by Nat.card G
decreasing_by exact card_quotient_lt hne

-- Apply the previous lemma to the join of `A` and `B`.
private lemma mul_comm_of_forall_prime [Finite G] {A B : Subgroup G} (hA : A.IsSubnormal)
    (hB : B.IsSubnormal) (h : ∀ q : ℕ, q.Prime → QPerfect q A ∨ QPerfect q B ∨
      ∃ n, ¬ q ∣ n ∧ ∀ g ∈ A ⊔ B, ∃ y, y ^ n ∈ A ∧ y⁻¹ * g ∈ B) :
    (A : Set G) * B = B * A := by
  let J := A ⊔ B
  have ha : A ≤ J := le_sup_left
  have hb : B ≤ J := le_sup_right
  have htop : A.subgroupOf J ⊔ B.subgroupOf J = ⊤ := by
    rw [← subgroupOf_sup ha hb, subgroupOf_self]
  have key := mem_mul_of_forall_prime J _ _ hA.subgroupOf hB.subgroupOf htop fun q hq => by
    rcases h q hq with h | h | ⟨n, hn, h⟩
    · exact .inl (h.subgroupOf ha)
    · exact .inr (.inl (h.subgroupOf hb))
    · refine .inr (.inr ⟨n, hn, fun g => ?_⟩)
      obtain ⟨y, hy, hyg⟩ := h g g.property
      have hyJ : y ∈ J := by simpa using J.mul_mem g.property (J.inv_mem (hb hyg))
      exact ⟨⟨y, hyJ⟩, hy, hyg⟩
  have he : (A : Set G) * B = J := by
    refine Set.Subset.antisymm ?_ fun g hg => ?_
    · rintro _ ⟨a, ha', b, hb', rfl⟩
      exact J.mul_mem (ha ha') (hb hb')
    · obtain ⟨a, ha', b, hb', he⟩ := key ⟨g, hg⟩
      exact ⟨a, ha', b, hb', congrArg Subtype.val he⟩
  rw [he, ← inv_coe_set (H := J), ← he, mul_inv_rev, inv_coe_set, inv_coe_set]

private lemma coe_sup_of_mul_comm {A B : Subgroup G} (h : (A : Set G) * B = B * A) :
    (↑(A ⊔ B) : Set G) = A * B := by
  let C : Subgroup G :=
    { carrier := A * B
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, mul_one 1⟩
      mul_mem' := fun {x y} hx hy => by
        have := Set.mul_mem_mul hx hy
        rwa [mul_assoc, ← mul_assoc (B : Set G), ← h, mul_assoc, coe_mul_coe, ← mul_assoc,
          coe_mul_coe] at this
      inv_mem' := fun {x} hx => by
        have := Set.inv_mem_inv.mpr hx
        rwa [mul_inv_rev, inv_coe_set, inv_coe_set, ← h] at this }
  refine Set.Subset.antisymm (sup_le (c := C) ?_ ?_) ?_
  · exact fun a ha => ⟨a, ha, 1, B.one_mem, mul_one a⟩
  · exact fun b hb => ⟨1, A.one_mem, b, hb, one_mul b⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact mul_mem_sup ha hb

-- Take a minimal one among the normal subgroups whose index in `N` involves only primes
-- satisfying `P`.
private lemma exists_qPerfect [Finite G] (P : ℕ → Prop) (N : Subgroup G) [N.Normal] :
    ∃ M : Subgroup G, M.Normal ∧ M ≤ N ∧ (∀ q : ℕ, q.Prime → q ∣ M.relIndex N → P q) ∧
      ∀ q : ℕ, q.Prime → P q → QPerfect q M := by
  let S := {M : Subgroup G | M.Normal ∧ M ≤ N ∧ ∀ q : ℕ, q.Prime → q ∣ M.relIndex N → P q}
  obtain ⟨M, ⟨hM, hMN, hi⟩, hmin⟩ := (Set.toFinite S).exists_minimal
    ⟨N, inferInstance, le_rfl, fun q hq hd =>
      absurd (relIndex_self (H := N) ▸ hd) hq.not_dvd_one⟩
  refine ⟨M, hM, hMN, hi, fun q hq hPq X hc hp => ?_⟩
  let V := ⁅M, M⁆ ⊔ normalClosure {x | ∃ y ∈ M, y ^ q = x}
  have hV : ∀ y ∈ M, y ^ q ∈ V := fun y hy => mem_sup_right (subset_normalClosure ⟨y, hy, rfl⟩)
  have hVM : V ≤ M := sup_le (commutator_le_left M M) (normalClosure_le_normal (by
    rintro _ ⟨y, hy, rfl⟩
    exact M.pow_mem hy q))
  have hVX : V ≤ X := by
    refine sup_le hc ?_
    rw [normalClosure, closure_le]
    intro x hx
    obtain ⟨_, ⟨y, hy, rfl⟩, hxy⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨g, rfl⟩ := isConj_iff.mp hxy
    rw [← conj_pow]
    exact hp _ (hM.conj_mem y hy g)
  refine (hmin (y := V) ⟨inferInstance, hVM.trans hMN, fun r hr hd => ?_⟩ hVM).trans hVX
  rw [← relIndex_mul_relIndex V M N hVM hMN] at hd
  rcases hr.dvd_mul.mp hd with hd | hd
  · have : Fact r.Prime := ⟨hr⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := M ⧸ V.subgroupOf M) r hd
    obtain ⟨y, rfl⟩ := mk'_surjective _ x
    have hxq : mk' (V.subgroupOf M) y ^ q = 1 := by
      rw [← map_pow]
      exact (eq_one_iff _).mpr (hV y y.property)
    exact (Nat.prime_dvd_prime_iff_eq hr hq).mp (hx ▸ orderOf_dvd_of_pow_eq_one hxq) ▸ hPq
  · exact hi r hr hd

-- Write `K` as a product of a normal subgroup that is `q`-perfect for all `q ≠ p` and a normal
-- `p`-perfect subgroup. The first one permutes with `Y`, which gives the condition at `p`.
private lemma mul_comm_of_section [Finite G] {p : ℕ} {Y S K : Subgroup G} (hY : Y.IsSubnormal)
    (hS : S.IsSubnormal) (hSY : S ≤ Y) {n : ℕ} (hn : ¬ p ∣ n) (hpow : ∀ y ∈ Y, y ^ n ∈ S)
    (hYp : QPerfect p Y) (hSq : ∀ q : ℕ, q.Prime → q ≠ p → QPerfect q S) (hK : K.IsSubnormal) :
    (S : Set G) * K = K * S := by
  obtain ⟨K₁, hK₁, -, hi₁, hq₁⟩ := exists_qPerfect (· ≠ p) (⊤ : Subgroup K)
  obtain ⟨K₂, hK₂, -, hi₂, hq₂⟩ := exists_qPerfect (· = p) (⊤ : Subgroup K)
  have h₁ := hK₁.isSubnormal.trans' hK
  have h₂ := hK₂.isSubnormal.trans' hK
  have hY₁ := mul_comm_of_forall_prime hY h₁ fun q hq => by
    by_cases hqp : q = p
    · exact .inl (hqp ▸ hYp)
    · exact .inr (.inl ((hq₁ q hq hqp).map _))
  have hS₁ := mul_comm_of_forall_prime hS h₁ fun q hq => by
    by_cases hqp : q = p
    · refine .inr (.inr ⟨n, hqp ▸ hn, fun g hg => ?_⟩)
      obtain ⟨y, hy, k, hk, rfl⟩ := (coe_sup_of_mul_comm hY₁).subset (sup_le_sup_right hSY _ hg)
      exact ⟨y, hpow y hy, by simpa using hk⟩
    · exact .inl (hSq q hq hqp)
  have hS₂ := mul_comm_of_forall_prime hS h₂ fun q hq => by
    by_cases hqp : q = p
    · exact .inr (.inl ((hq₂ q hq hqp).map _))
    · exact .inl (hSq q hq hqp)
  have htop : K₁ ⊔ K₂ = ⊤ := by
    rw [← index_eq_one]
    by_contra hne
    obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hne
    rw [relIndex_top_right] at hi₁ hi₂
    exact hi₁ q hq (hd.trans (index_dvd_of_le le_sup_left))
      (hi₂ q hq (hd.trans (index_dvd_of_le le_sup_right)))
  have hK' : (K : Set G) = K₁.map K.subtype * K₂.map K.subtype := by
    rw [coe_map, coe_map, ← Set.image_mul, ← mul_normal, htop, ← coe_map,
      ← MonoidHom.range_eq_map, range_subtype]
  rw [hK', ← mul_assoc, hS₁, mul_assoc, hS₂, ← mul_assoc]

end Permute

/-! ### Equivariant maps on the residual -/

section Equivariant

variable [Finite G] [Finite Q]

-- The pairs in `G × Q` whose conjugations agree on `f` form a group; use its two projections.
private lemma eq_one_of_matching (h : IsLocalFormation 𝔉) (hQ : 𝔉 Q) (f : residual 𝔉 G →* Q)
    (h₁ : ∀ g, ∃ e, ∀ r, f (MulAut.conjNormal g r) = e * f r * e⁻¹)
    (h₂ : ∀ e, ∃ g, ∀ r, f (MulAut.conjNormal g r) = e * f r * e⁻¹) (r : residual 𝔉 G) :
    f r = 1 := by
  let D : Subgroup (G × Q) :=
    { carrier := {x | ∀ r, f (MulAut.conjNormal x.1 r) = x.2 * f r * x.2⁻¹}
      one_mem' := fun r => by simp
      mul_mem' := fun {x y} hx hy r => by
        rw [Prod.fst_mul, map_mul, MulAut.mul_apply, hx, hy, Prod.snd_mul]
        group
      inv_mem' := fun {x} hx r => by
        have := hx (MulAut.conjNormal x.1⁻¹ r)
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply] at this
        rw [Prod.fst_inv, Prod.snd_inv, this]
        group }
  let π₁ : D →* G := (MonoidHom.fst G Q).comp D.subtype
  let π₂ : D →* Q := (MonoidHom.snd G Q).comp D.subtype
  have hπ₁ : Surjective π₁ := fun g => (h₁ g).elim fun e he => ⟨⟨(g, e), he⟩, rfl⟩
  have hπ₂ : Surjective π₂ := fun e => (h₂ e).elim fun g hg => ⟨⟨(g, e), hg⟩, rfl⟩
  have hmap := residual_map h π₁ hπ₁
  let i : residual 𝔉 D →* residual 𝔉 G := (π₁.comp (residual 𝔉 D).subtype).codRestrict _
    fun x => hmap.le ⟨x, x.property, rfl⟩
  obtain ⟨x, hx, hxr⟩ := hmap.ge r.property
  exact (congrArg f (Subtype.ext hxr.symm : r = i ⟨x, hx⟩)).trans
    (equivariant_eq_one h π₂ hπ₂ (residual_le_ker h π₂ hπ₂ hQ) (f.comp i)
      (fun g x => g.property (i x)) ⟨x, hx⟩)

-- Move the image of `f` down the lower central series of `P`. Each step is a central section,
-- on which `P` acts trivially.
private lemma eq_one_of_nilpotent (h : IsLocalFormation 𝔉) (hQ : 𝔉 Q) (P : Subgroup Q) [P.Normal]
    (hP : Group.IsNilpotent P) (j : G →* Q) (hj : j.range ⊔ P = ⊤) (f : residual 𝔉 G →* Q)
    (hf : ∀ r, f r ∈ P) (hfj : ∀ g r, f (MulAut.conjNormal g r) = j g * f r * (j g)⁻¹)
    (r : residual 𝔉 G) : f r = 1 := by
  have key (n : ℕ) : ∀ r, f r ∈ P.lowerCentralSeries n := by
    induction n with
    | zero => exact hf
    | succ n ih =>
      let q := mk' (P.lowerCentralSeries (n + 1))
      have hs : Surjective q := mk'_surjective _
      refine fun r => (eq_one_iff _).mp (eq_one_of_matching h (h.1.1 _ _ q hs hQ) (q.comp f)
        (fun g => ⟨q (j g), fun r => ?_⟩) (fun e => ?_) r)
      · simp only [MonoidHom.comp_apply, hfj, map_mul, map_inv]
      · obtain ⟨x, rfl⟩ := hs e
        obtain ⟨z, hz, _, ⟨g, rfl⟩, rfl⟩ := mem_sup_of_normal_left.mp
          (show x ∈ P ⊔ j.range by rw [sup_comm, hj]; exact mem_top x)
        refine ⟨g, fun r => ?_⟩
        have hc : q ⁅z, f (MulAut.conjNormal g r)⁆ = 1 := (eq_one_iff _).mpr (by
          rw [lowerCentralSeries_succ, commutator_comm]
          exact commutator_mem_commutator hz (ih _))
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at hc
        calc
          q (f (MulAut.conjNormal g r)) = q z * q (f (MulAut.conjNormal g r)) * (q z)⁻¹ :=
            eq_mul_inv_of_mul_eq hc.symm
          _ = q (z * j g) * q (f r) * (q (z * j g))⁻¹ := by
            rw [hfj]
            simp only [map_mul, map_inv, mul_inv_rev, mul_assoc]
  obtain ⟨n, hn⟩ := (isNilpotent_iff_lowerCentralSeries P).mp hP
  exact mem_bot.mp (hn ▸ key n r)

end Equivariant

/-! ### Wreath products in a local formation -/

section Wreath

-- A supplement of the derived subgroup of a nilpotent normal subgroup is the whole group.
private lemma eq_top_of_supplement {P C : Subgroup G} [P.Normal] (hP : Group.IsNilpotent P)
    (hs : C ⊔ ⁅P, P⁆ = ⊤) : C = ⊤ := by
  have key (n : ℕ) : C ⊔ P.lowerCentralSeries (n + 1) = ⊤ := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      let q := mk' (P.lowerCentralSeries (n + 2))
      have hc : ∀ z ∈ P.lowerCentralSeries (n + 1), ∀ x ∈ P, Commute (q z) (q x) := by
        intro z hz x hx
        rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
        exact (eq_one_iff _).mpr (commutator_mem_commutator hz hx)
      have hd : ∀ x ∈ P, ∃ c ∈ C ⊓ P, ∃ z ∈ P.lowerCentralSeries (n + 1), c * z = x := by
        intro x hx
        obtain ⟨c, hcC, z, hz, rfl⟩ := mem_sup_of_normal_right.mp
          (show x ∈ C ⊔ P.lowerCentralSeries (n + 1) by rw [ih]; exact mem_top x)
        exact ⟨c, ⟨hcC, (P.mul_mem_cancel_right (P.lowerCentralSeries_le_self _ hz)).mp hx⟩, z, hz,
          rfl⟩
      rw [← top_le_iff, ← hs]
      refine sup_le le_sup_left (commutator_le.mpr fun x hx y hy => ?_)
      obtain ⟨a, ha, z, hz, rfl⟩ := hd x hx
      obtain ⟨b, hb, w, hw, rfl⟩ := hd y hy
      have he : q ⁅a * z, b * w⁆ = q ⁅a, b⁆ := by
        rw [map_commutatorElement, map_mul, map_mul, map_commutatorElement]
        exact commutator_mul_central (hc z hz b hb.2)
          (hc z hz w (P.lowerCentralSeries_le_self _ hw)) (hc w hw a ha.2)
      have hm := (C ⊔ P.lowerCentralSeries (n + 2)).mul_mem
        (mem_sup_left (commutator_le_self C (commutator_mem_commutator ha.1 hb.1)))
        (mem_sup_right (QuotientGroup.eq.mp he.symm))
      rwa [mul_inv_cancel_left] at hm
  obtain ⟨n, hn⟩ := (isNilpotent_iff_lowerCentralSeries P).mp hP
  have := key n
  rwa [bot_unique ((P.lowerCentralSeries_antitone (Nat.le_succ n)).trans hn.le), sup_bot_eq] at this

private lemma inl_conj {N : Type} [CommGroup N] {φ : G →* MulAut N} (e : N ⋊[φ] G) (n : N) :
    SemidirectProduct.inl (φ e.right n) = e * SemidirectProduct.inl n * e⁻¹ := by
  refine SemidirectProduct.ext ?_ ?_
  · change φ e.right n = e.left * φ e.right n * φ (e.right * 1) (φ e.right⁻¹ e.left⁻¹)
    rw [mul_one, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply, mul_comm,
      inv_mul_cancel_left]
  · change 1 = e.right * 1 * e.right⁻¹
    rw [mul_one, mul_inv_cancel]

/-- The wreath product of `D` with `Q`, for the action of `Q` on `X`. -/
private abbrev Wreath (Q X D : Type) [Group Q] [MulAction Q X] [CommGroup D] :=
  (X → D) ⋊[mulAutArrow (G := Q) (A := X) (M := D)] Q

/-- The homomorphism to `D` that multiplies the coordinates in the base group and is trivial on
`Q`. -/
private def total (Q X D : Type) [Group Q] [MulAction Q X] [CommGroup D] [Fintype X] :
    Wreath Q X D →* D where
  toFun e := ∏ x, e.left x
  map_one' := by simp
  map_mul' a b := by
    simp only [SemidirectProduct.mul_left, Pi.mul_apply, Finset.prod_mul_distrib]
    congr 1
    exact Fintype.prod_equiv (MulAction.toPerm a.right⁻¹) _ _ fun x => rfl

variable [Finite Q]

private lemma isNilpotent_comap_rightHom {p : ℕ} (hp : p.Prime) {X D : Type} [Finite X]
    [MulAction Q X] [CommGroup D] [Finite D] (hD : ∀ d : D, d ^ p = 1) {V : Subgroup Q}
    (hV : IsPGroup p V) :
    Group.IsNilpotent (V.comap (SemidirectProduct.rightHom : Wreath Q X D →* Q)) := by
  have := Fact.mk hp
  refine (hV.comap_of_ker_isPGroup _ ?_).isNilpotent
  rintro ⟨e, he⟩
  refine ⟨1, Subtype.ext ?_⟩
  change e ^ p ^ 1 = 1
  rw [show e = SemidirectProduct.inl e.left from SemidirectProduct.ext rfl he, pow_one,
    ← map_pow, show e.left ^ p = 1 from funext fun x => hD _, map_one]

-- The residual is contained in the functions of total product one. If a normal subgroup `V` is
-- transitive on `X`, these lie in the derived subgroup of the preimage `P` of `V`, and
-- saturation applies.
private lemma wreath_mem (h : IsLocalFormation 𝔉)
    (hn : ∀ (N : Type) [Group N] [Finite N], Group.IsNilpotent N → 𝔉 N) {X D : Type}
    [Finite X] [MulAction Q X] [CommGroup D] [Finite D] (hQ : 𝔉 Q) (V : Subgroup Q) [V.Normal]
    (x₀ : X) (htr : ∀ x : X, ∃ v ∈ V, v • x₀ = x)
    (hP : Group.IsNilpotent (V.comap (SemidirectProduct.rightHom : Wreath Q X D →* Q))) :
    𝔉 (Wreath Q X D) := by
  classical
  let _ := Fintype.ofFinite X
  let π : Wreath Q X D →* Q := SemidirectProduct.rightHom
  let P := V.comap π
  have hle : residual 𝔉 (Wreath Q X D) ≤ ⁅P, P⁆ := by
    intro e he
    have h₁ : e.right = 1 := residual_le_ker h π SemidirectProduct.rightHom_surjective hQ he
    have h₂ : ∏ x, e.left x = 1 := residual_le_ker_of_comm h hn (total Q X D) he
    let U := ⁅P, P⁆.comap (SemidirectProduct.inl : (X → D) →* Wreath Q X D)
    have hU (x : X) (d : D) : Pi.mulSingle x d * (Pi.mulSingle x₀ d)⁻¹ ∈ U := by
      obtain ⟨v, hv, rfl⟩ := htr x
      have hv' : (Pi.mulSingle (v • x₀) d : X → D) = mulAutArrow v (Pi.mulSingle x₀ d) := by
        ext y
        change (Pi.mulSingle (v • x₀) d : X → D) y = (Pi.mulSingle x₀ d : X → D) (v⁻¹ • y)
        simp only [Pi.mulSingle_apply, inv_smul_eq_iff]
      have hm : ⁅(SemidirectProduct.inr v : Wreath Q X D),
          SemidirectProduct.inl (Pi.mulSingle x₀ d)⁆ ∈ ⁅P, P⁆ :=
        commutator_mem_commutator (show v ∈ V from hv) (show (1 : Q) ∈ V from V.one_mem)
      rw [commutatorElement_def, ← inl_conj, ← map_inv, ← map_mul] at hm
      rw [hv']
      exact hm
    have hmem : e.left ∈ U := by
      have := U.prod_mem (t := Finset.univ) fun x _ => hU x (e.left x)
      have h₃ : ∏ x, (Pi.mulSingle x₀ (e.left x) : X → D) = 1 :=
        (map_prod (MonoidHom.mulSingle (fun _ : X => D) x₀) _ _).symm.trans (by rw [h₂, map_one])
      rwa [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.univ_prod_mulSingle, h₃,
        inv_one, mul_one] at this
    have he' : e = SemidirectProduct.inl e.left := SemidirectProduct.ext rfl h₁
    exact he' ▸ hmem
  refine mem_of_residual_le_bot h (residual_le_of_supplement h ⊥ fun C _ hs => ?_)
  rw [eq_top_of_supplement (P := P) hP (top_unique (hs.ge.trans
    (sup_le (hle.trans le_sup_right) le_sup_left)))]
  exact le_top

end Wreath

/-! ### Points with trivial stabilizer -/

section FreePoint

/-- `G` maps to a finite group `E` in `𝔉` that acts on a finite set `X`. The image of `G` and a
normal `p`-subgroup `V` of `E` generate `E`, the group `V` is transitive on `X`, and some point
of `X` is fixed by no nontrivial element of `G`. -/
private def HasFreePoint (𝔉 : FiniteGroupClass) (p : ℕ) (G : Type) [Group G] : Prop :=
  ∃ (E X : Type) (_ : Group E) (_ : Finite E) (_ : Finite X) (_ : MulAction E X)
    (V : Subgroup E) (_ : V.Normal) (j : G →* E) (x₀ : X), 𝔉 E ∧ IsPGroup p V ∧
      (∀ x y : X, ∃ v ∈ V, v • x = y) ∧ j.range ⊔ V = ⊤ ∧ ∀ g, j g • x₀ = x₀ → g = 1

variable [Finite G] [Finite Q]

-- Let `x₀` have trivial stabilizer in `G ⧸ T`. The value at `g • x₀` of the function attached to
-- `r` is `l` of the conjugate of `r` by `g⁻¹`. This maps the residual equivariantly to a wreath
-- product in `𝔉`, so the functions are trivial. Evaluate them at `x₀`.
private lemma eq_one_of_hasFreePoint (h : IsLocalFormation 𝔉)
    (hn : ∀ (N : Type) [Group N] [Finite N], Group.IsNilpotent N → 𝔉 N) {p : ℕ} (hp : p.Prime)
    {T : Subgroup G} [T.Normal] (hR : residual 𝔉 G ≤ T) (hT : HasFreePoint 𝔉 p (G ⧸ T))
    {D : Type} [CommGroup D] [Finite D] (hD : ∀ d : D, d ^ p = 1) (l : T →* D)
    (r : residual 𝔉 G) : l (inclusion hR r) = 1 := by
  classical
  obtain ⟨E, X, _, _, _, _, V, _, i, x₀, hE, hV, htr, hi, hfree⟩ := hT
  let j : G →* E := i.comp (mk' T)
  have hP := isNilpotent_comap_rightHom hp (X := X) hD hV
  let c (g : G) : residual 𝔉 G →* D :=
    (l.comp (inclusion hR)).comp (MulAut.conjNormal g⁻¹ : MulAut (residual 𝔉 G)).toMonoidHom
  have hc (g k : G) (he : j g • x₀ = j k • x₀) : c g = c k := by
    have ht : g⁻¹ * k ∈ T := (eq_one_iff _).mp (hfree _ (by
      change j (g⁻¹ * k) • x₀ = x₀
      rw [map_mul, mul_smul, ← he, map_inv, inv_smul_smul]))
    ext s
    let t : T := ⟨g⁻¹ * k, ht⟩
    have : inclusion hR (MulAut.conjNormal k⁻¹ s) =
        t⁻¹ * inclusion hR (MulAut.conjNormal g⁻¹ s) * t := Subtype.ext (by
      change k⁻¹ * s * k⁻¹⁻¹ = (g⁻¹ * k)⁻¹ * (g⁻¹ * s * g⁻¹⁻¹) * (g⁻¹ * k)
      group)
    change l (inclusion hR (MulAut.conjNormal g⁻¹ s)) = l (inclusion hR (MulAut.conjNormal k⁻¹ s))
    rw [this, map_mul, map_mul, map_inv l, mul_comm, mul_inv_cancel_left]
  let f : residual 𝔉 G →* (X → D) :=
    MonoidHom.pi fun x => if hx : ∃ g, j g • x₀ = x then c hx.choose else 1
  have hf (g : G) (s : residual 𝔉 G) : f s (j g • x₀) = c g s := by
    have hx : ∃ k, j k • x₀ = j g • x₀ := ⟨g, rfl⟩
    change (if hx : ∃ k, j k • x₀ = j g • x₀ then c hx.choose else 1) s = c g s
    rw [dite_eq_left hx, hc _ _ hx.choose_spec]
  have hf' (g : G) (s : residual 𝔉 G) :
      f (MulAut.conjNormal g s) = mulAutArrow (j g) (f s) := by
    ext x
    change f (MulAut.conjNormal g s) x = f s ((j g)⁻¹ • x)
    by_cases hx : ∃ k, j k • x₀ = x
    · obtain ⟨k, rfl⟩ := hx
      rw [hf, ← map_inv, ← mul_smul, ← map_mul, hf]
      change l (inclusion hR (MulAut.conjNormal k⁻¹ (MulAut.conjNormal g s))) =
        l (inclusion hR (MulAut.conjNormal (g⁻¹ * k)⁻¹ s))
      rw [← MulAut.mul_apply, ← map_mul, mul_inv_rev, inv_inv]
    · have hx' : ¬ ∃ k, j k • x₀ = (j g)⁻¹ • x := fun ⟨k, hk⟩ =>
        hx ⟨g * k, by rw [map_mul, mul_smul, hk, smul_inv_smul]⟩
      change (if hx : ∃ k, j k • x₀ = x then c hx.choose else 1) _ =
        (if hx : ∃ k, j k • x₀ = (j g)⁻¹ • x then c hx.choose else 1) _
      rw [dite_eq_right hx, dite_eq_right hx']
      rfl
  have hgen : ((SemidirectProduct.inr : E →* Wreath E X D).comp j).range ⊔
      V.comap SemidirectProduct.rightHom = ⊤ := by
    rw [← top_le_iff]
    intro e _
    obtain ⟨_, ⟨q, rfl⟩, v, hv, he⟩ := mem_sup_of_normal_right.mp
      (show e.right ∈ i.range ⊔ V by rw [hi]; exact mem_top _)
    obtain ⟨g, rfl⟩ := mk'_surjective T q
    rw [← mul_inv_cancel_left (SemidirectProduct.inr (j g)) e]
    refine mul_mem_sup ⟨g, rfl⟩ ?_
    change (j g)⁻¹ * e.right ∈ V
    rw [← he]
    change (j g)⁻¹ * (j g * v) ∈ V
    rwa [inv_mul_cancel_left]
  have key := eq_one_of_nilpotent h (wreath_mem h hn hE V x₀ (htr x₀) hP) _ hP
    (SemidirectProduct.inr.comp j) hgen (SemidirectProduct.inl.comp f) (fun _ => V.one_mem)
    (fun g s => by
      rw [MonoidHom.comp_apply, hf']
      exact inl_conj (SemidirectProduct.inr (j g)) (f s)) r
  have hone : f r = 1 := SemidirectProduct.inl_injective (key.trans (map_one _).symm)
  have := hf 1 r
  rw [hone, Pi.one_apply] at this
  rw [this]
  change _ = l (inclusion hR (MulAut.conjNormal 1⁻¹ r))
  rw [inv_one, map_one, MulAut.one_apply]

-- A function invariant under left translation by an element of order `p` has fibres of
-- cardinality divisible by `p`.
private lemma prod_eq_one_of_orderOf_eq [Fintype G] {Z : Type} [CommGroup Z] {p : ℕ}
    (hZ : ∀ z : Z, z ^ p = 1) {u : G} (hu : orderOf u = p) (a : G → Z)
    (ha : ∀ x, a (u * x) = a x) : ∏ x, a x = 1 := by
  classical
  have hs (n : ℕ) (x : G) : a (u ^ n * x) = a x := by
    induction n with
    | zero => rw [pow_zero, one_mul]
    | succ n ih => rw [pow_succ', mul_assoc, ha, ih]
  rw [← Equiv.prod_comp (Equiv.inv G), Finset.prod_comp (fun z => z) fun x => a (Equiv.inv G x)]
  refine Finset.prod_eq_one fun z _ => ?_
  let F : Set G := {x | a x⁻¹ = z}
  have hF : F * (zpowers u : Set G) = F := by
    refine Set.Subset.antisymm ?_ fun x hx => ⟨x, hx, 1, one_mem _, mul_one x⟩
    rintro _ ⟨x, hx, s, hsu, rfl⟩
    obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.mpr (inv_mem hsu)
    change a (x * s)⁻¹ = z
    rw [mul_inv_rev, ← hn]
    exact (hs n x⁻¹).trans hx
  have hd := card_mul_eq_card_subgroup_mul_card_quotient (zpowers u) F
  rw [hF, Nat.card_zpowers, hu, Nat.card_eq_fintype_card, Fintype.card_subtype] at hd
  obtain ⟨k, hk⟩ : p ∣ Finset.card {x | a (Equiv.inv G x) = z} := ⟨_, by
    convert hd using 2
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl⟩
  rw [hk, pow_mul, hZ, one_pow]

-- For a faithful action on `W`, the identity is a point of `W → W` with trivial stabilizer.
-- The translations and the action of `G` generate a group in `𝔉` because `W` embeds
-- equivariantly in a member of `𝔉`.
private lemma hasFreePoint_of_faithful (h : IsLocalFormation 𝔉) {p : ℕ} (hG : 𝔉 G) {W : Type}
    [CommGroup W] [Finite W] [MulDistribMulAction G W] (hW : ∀ w : W, w ^ p = 1) (hQ : 𝔉 Q)
    (i : W →* Q) (hi : Injective i) (ρ : Q →* G) (hρ : Surjective ρ)
    (hiρ : ∀ e w, i (ρ e • w) = e * i w * e⁻¹) (hfree : ∀ g : G, (∀ w : W, g • w = w) → g = 1) :
    HasFreePoint 𝔉 p G := by
  let φ : G →* MulAut (W → W) := MulDistribMulAction.toMulAut G (W → W)
  let E := (W → W) ⋊[φ] G
  let _ : MulAction E (W → W) :=
    { smul := fun e x => e.left * e.right • x
      one_smul := fun x => by
        change (1 : W → W) * (1 : G) • x = x
        rw [one_smul, one_mul]
      mul_smul := fun a b x => by
        change a.left * a.right • b.left * (a.right * b.right) • x =
          a.left * a.right • (b.left * b.right • x)
        rw [smul_mul', mul_smul, mul_assoc] }
  have hker (r : residual 𝔉 E) : r.val.right = 1 :=
    residual_le_ker h SemidirectProduct.rightHom SemidirectProduct.rightHom_surjective hG r.property
  have hconj (e : E) (r : residual 𝔉 E) :
      (MulAut.conjNormal e r).val.left = e.right • r.val.left := by
    have hr : r.val = SemidirectProduct.inl r.val.left := SemidirectProduct.ext rfl (hker r)
    rw [MulAut.conjNormal_apply, hr, ← inl_conj]
    rfl
  have hE : 𝔉 E := by
    refine mem_of_residual_le_bot h fun r hr => ?_
    refine mem_bot.mpr (SemidirectProduct.ext (funext fun w => hi ?_) (hker ⟨r, hr⟩))
    let f : residual 𝔉 E →* Q :=
      { toFun := fun s => i (s.val.left w)
        map_one' := map_one i
        map_mul' := fun s t => by
          change i (s.val.left w * (s.val.right • t.val.left) w) = _
          rw [hker, one_smul, map_mul] }
    refine (eq_one_of_matching h hQ f (fun e => ?_) (fun e => ?_) ⟨r, hr⟩).trans (map_one i).symm
    · obtain ⟨g, hg⟩ := hρ e.right
      refine ⟨g, fun s => ?_⟩
      change i ((MulAut.conjNormal e s).val.left w) = g * i (s.val.left w) * g⁻¹
      rw [hconj, ← hiρ, hg]
      rfl
    · refine ⟨SemidirectProduct.inr (ρ e), fun s => ?_⟩
      change i ((MulAut.conjNormal _ s).val.left w) = e * i (s.val.left w) * e⁻¹
      rw [hconj, ← hiρ]
      rfl
  refine ⟨E, W → W, inferInstance, inferInstance, inferInstance, inferInstance,
    (SemidirectProduct.inl : (W → W) →* E).range, ?_, SemidirectProduct.inr, id, hE, ?_, ?_, ?_, ?_⟩
  · rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  · rintro ⟨_, m, rfl⟩
    refine ⟨1, Subtype.ext ?_⟩
    change (SemidirectProduct.inl m : E) ^ p ^ 1 = 1
    rw [pow_one, ← map_pow, show m ^ p = 1 from funext fun x => hW _, map_one]
  · intro x y
    refine ⟨SemidirectProduct.inl (y * x⁻¹), ⟨_, rfl⟩, ?_⟩
    change y * x⁻¹ * (1 : G) • x = y
    rw [one_smul, inv_mul_cancel_right]
  · rw [← top_le_iff]
    intro e _
    rw [sup_comm, ← SemidirectProduct.inl_left_mul_inr_right e]
    exact mul_mem_sup ⟨_, rfl⟩ ⟨_, rfl⟩
  · intro g hg
    refine hfree g fun w => ?_
    have := congrFun hg w
    change (1 : W → W) w * g • w = w at this
    rwa [Pi.one_apply, one_mul] at this

-- In the regular wreath product of `ZMod p` with `G`, take a minimal subgroup `L` that maps onto
-- `G` and contains a function of total product `≠ 1`. Then `L` is in `𝔉` by saturation, and `G`
-- acts faithfully on the functions in `L`: an element of order `p` moves the chosen function.
private lemma hasFreePoint (h : IsLocalFormation 𝔉)
    (hn : ∀ (N : Type) [Group N] [Finite N], Group.IsNilpotent N → 𝔉 N) {p : ℕ} (hp : p.Prime)
    (hG : 𝔉 G) (hO : ∀ N : Subgroup G, N.Normal → ¬ p ∣ Nat.card N → N = ⊥) :
    HasFreePoint 𝔉 p G := by
  classical
  have := Fact.mk hp
  let Z := Multiplicative (ZMod p)
  let _ := Fintype.ofFinite G
  have hZ : ∀ z : Z, z ^ p = 1 := fun z => ZModModule.char_nsmul_eq_zero p z.toAdd
  obtain ⟨z, hz⟩ : ∃ z : Z, z ≠ 1 := exists_ne 1
  let π : Wreath G G Z →* G := SemidirectProduct.rightHom
  let S := {L : Subgroup (Wreath G G Z) | L.map π = ⊤ ∧
    ∃ a : G → Z, SemidirectProduct.inl a ∈ L ∧ ∏ x, a x ≠ 1}
  obtain ⟨L, ⟨hL, a, haL, ha⟩, hmin⟩ := (Set.toFinite S).exists_minimal
    ⟨⊤, map_top_of_surjective _ SemidirectProduct.rightHom_surjective, Pi.mulSingle 1 z,
      mem_top _, by rwa [Fintype.prod_pi_mulSingle']⟩
  let ρ : L →* G := π.comp L.subtype
  have hρ : Surjective ρ := fun g => by
    obtain ⟨e, he, rfl⟩ := hL.ge (mem_top g)
    exact ⟨⟨e, he⟩, rfl⟩
  have hLF : 𝔉 L := by
    refine mem_of_residual_le_bot h (residual_le_of_supplement h ⊥ fun C _ hs => ?_)
    have hsup (e : L) : ∃ c ∈ C, ρ c = ρ e ∧ total G G Z c = total G G Z e := by
      obtain ⟨r, hr, c, hc, rfl⟩ := mem_sup_of_normal_left.mp
        (show e ∈ residual 𝔉 L ⊔ C by rw [hs]; exact mem_top e)
      have h₁ : ρ r = 1 := residual_le_ker h ρ hρ hG hr
      have h₂ : total G G Z r = 1 :=
        residual_le_ker_of_comm h hn ((total G G Z).comp L.subtype) hr
      exact ⟨c, hc, by rw [map_mul, h₁, one_mul], by
        rw [Subgroup.coe_mul, map_mul, h₂, one_mul]⟩
    have hC : C.map L.subtype ∈ S := by
      constructor
      · refine top_unique fun g _ => ?_
        obtain ⟨e, rfl⟩ := hρ g
        obtain ⟨c, hc, hce, -⟩ := hsup e
        exact ⟨c, ⟨c, hc, rfl⟩, hce⟩
      · obtain ⟨c, hc, hce, hct⟩ := hsup ⟨_, haL⟩
        exact ⟨c.val.left, ⟨c, hc, SemidirectProduct.ext rfl hce⟩, hct.trans_ne ha⟩
    intro e _
    obtain ⟨c, hc, he⟩ := hmin hC (map_subtype_le C) e.property
    exact Subtype.ext he ▸ hc
  let W := L.comap (SemidirectProduct.inl : (G → Z) →* Wreath G G Z)
  have hst (g : G) (w : G → Z) (hw : w ∈ W) : mulAutArrow g w ∈ W := by
    obtain ⟨e, rfl⟩ := hρ g
    change SemidirectProduct.inl _ ∈ L
    exact (inl_conj e.val w).symm ▸ L.mul_mem (L.mul_mem e.property hw) (L.inv_mem e.property)
  let _ : MulDistribMulAction G W :=
    { smul := fun g w => ⟨mulAutArrow g w, hst g w w.property⟩
      one_smul := fun w => Subtype.ext (by
        change mulAutArrow (1 : G) w.val = w
        rw [map_one, MulAut.one_apply])
      mul_smul := fun g k w => Subtype.ext (by
        change mulAutArrow (g * k) w.val = mulAutArrow g (mulAutArrow k w.val)
        rw [map_mul, MulAut.mul_apply])
      smul_one := fun g => Subtype.ext (map_one (mulAutArrow g))
      smul_mul := fun g v w => Subtype.ext (map_mul (mulAutArrow g) v.val w.val) }
  refine hasFreePoint_of_faithful h hG (W := W) (fun w => Subtype.ext (funext fun x => hZ _)) hLF
    ((SemidirectProduct.inl.comp W.subtype).codRestrict L fun w => w.property)
    (fun v w hvw => Subtype.ext (SemidirectProduct.inl_injective (congrArg Subtype.val hvw))) ρ hρ
    (fun e w => Subtype.ext (inl_conj e.val w.val)) fun g hg => ?_
  let N := (MulDistribMulAction.toMulAut G W).ker
  have hN : N = ⊥ := hO N inferInstance fun hd => by
    obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' p hd
    have hfix : (u : G) • (⟨a, haL⟩ : W) = ⟨a, haL⟩ := DFunLike.congr_fun u.property _
    refine ha (prod_eq_one_of_orderOf_eq hZ (u := (u : G)) (by rw [orderOf_coe, hu]) a fun x => ?_)
    have : a ((u : G)⁻¹ * (u * x)) = a (u * x) := congrFun (congrArg Subtype.val hfix) (u * x)
    rw [← this, inv_mul_cancel_left]
  exact mem_bot.mp (hN ▸ (MulEquiv.ext hg : g ∈ N))

end FreePoint

/-! ### The main result -/

-- Choose `S` minimal among the normal subgroups of `G` whose index in the residual is prime to
-- `p`. Then choose `T` maximal among the normal subgroups that contain the residual and in which
-- the index of `S` is prime to `p`. Every homomorphism from `T` to an abelian group of exponent
-- `p` is trivial on the residual, hence on `T`.
private lemma exists_section (h : IsLocalFormation 𝔉)
    (hn : ∀ (N : Type) [Group N] [Finite N], Group.IsNilpotent N → 𝔉 N) {p : ℕ} (hp : p.Prime)
    (G : Type) [Group G] [Finite G] :
    ∃ T S : Subgroup G, T.Normal ∧ S.Normal ∧ S ≤ T ∧ S ≤ residual 𝔉 G ∧
      ¬ p ∣ S.relIndex (residual 𝔉 G) ∧ QPerfect p T ∧
        (∀ q : ℕ, q.Prime → q ≠ p → QPerfect q S) ∧ ∃ n, ¬ p ∣ n ∧ ∀ y ∈ T, y ^ n ∈ S := by
  obtain ⟨S, hS, hSR, hSi, hSq⟩ := exists_qPerfect (· ≠ p) (residual 𝔉 G)
  have hSp : ¬ p ∣ S.relIndex (residual 𝔉 G) := fun hd => hSi p hp hd rfl
  let U := {T : Subgroup G | T.Normal ∧ residual 𝔉 G ≤ T ∧ ¬ p ∣ S.relIndex T}
  obtain ⟨T, ⟨hT, hRT, hTi⟩, hmax⟩ := (Set.toFinite U).exists_maximal
    ⟨residual 𝔉 G, inferInstance, le_rfl, hSp⟩
  have hpow : ∀ y ∈ T, y ^ S.relIndex T ∈ S := fun y hy => pow_relIndex_mem S hy
  refine ⟨T, S, hT, hS, hSR.trans hRT, hSR, hSp, ?_, hSq, _, hTi, hpow⟩
  intro X hc hX
  have hquot : 𝔉 (G ⧸ T) :=
    mem_of_residual_le_ker h (mk' T) (mk'_surjective T) (by rw [ker_mk']; exact hRT)
  have hfree : HasFreePoint 𝔉 p (G ⧸ T) := hasFreePoint h hn hp hquot fun N hN hNp => by
    have hle : T ≤ N.comap (mk' T) := fun t ht => by
      rw [mem_comap, mk'_apply, (eq_one_iff t).mpr ht]
      exact N.one_mem
    have hi : T.relIndex (N.comap (mk' T)) = Nat.card N := by
      have := relIndex_ker (K := N.comap (mk' T)) (mk' T)
      rwa [ker_mk', map_comap_eq_self_of_surjective (mk'_surjective T)] at this
    have hle' := hmax (y := N.comap (mk' T)) ⟨inferInstance, hRT.trans hle, by
      rw [← relIndex_mul_relIndex S T _ (hSR.trans hRT) hle, hi, hp.dvd_mul]
      exact not_or.mpr ⟨hTi, hNp⟩⟩ hle
    rw [← card_eq_one, ← hi, relIndex_eq_one]
    exact hle'
  have hXn : (X.subgroupOf T).Normal := ⟨fun x hx t => by
    have := X.mul_mem (hc (commutator_mem_commutator t.property x.property)) hx
    change (t : G) * x * (t : G)⁻¹ ∈ X
    rwa [commutatorElement_def, coe_subtype, inv_mul_cancel_right] at this⟩
  let q := mk' (X.subgroupOf T)
  let _ : CommGroup (T ⧸ X.subgroupOf T) :=
    { (inferInstance : Group (T ⧸ X.subgroupOf T)) with
      mul_comm := fun a b => by
        obtain ⟨a, rfl⟩ := mk'_surjective _ a
        obtain ⟨b, rfl⟩ := mk'_surjective _ b
        rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
        exact (eq_one_iff _).mpr (hc (commutator_mem_commutator a.property b.property)) }
  have hD (t : T) : q t ^ p = 1 := by
    rw [← map_pow]
    exact (eq_one_iff _).mpr (hX t t.property)
  have hRX : residual 𝔉 G ≤ X := fun r hr => (eq_one_iff (N := X.subgroupOf T) _).mp
    (eq_one_of_hasFreePoint h hn hp hRT hfree
      (fun d => by obtain ⟨t, rfl⟩ := mk'_surjective _ d; exact hD t) q ⟨r, hr⟩)
  intro y hy
  have h₁ : q ⟨y, hy⟩ ^ S.relIndex T = 1 := by
    rw [← map_pow]
    exact (eq_one_iff _).mpr (hRX (hSR (hpow y hy)))
  have h₂ := pow_gcd_eq_one.mpr ⟨h₁, hD ⟨y, hy⟩⟩
  rw [((Nat.Prime.coprime_iff_not_dvd hp).mpr hTi).symm.gcd_eq_one, pow_one] at h₂
  exact (eq_one_iff (N := X.subgroupOf T) _).mp h₂

/-- **Residuals of subnormal subgroups permute (Kamornikov).** Let `𝔉` be a local formation of
finite groups that contains every finite nilpotent group, and let `H` and `K` be subnormal
subgroups of a finite group `G`. The image in `G` of the `𝔉`-residual of `H` permutes with `K`:
the products of these two subgroups, as sets, are the same in both orders. The groups in `𝔉` need
not be soluble, while Problem 9.73 is about formations of soluble groups.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 9.73 (L. A.
Shemetkov) (not read; unverified); resolution: S. F. Kamornikov, Permutable subnormal subgroups of
finite groups, Dokl. Akad. Nauk BSSR 33 (1989), no. 5, 396-399 (Russian), summary in the zbMATH
review Zbl 0692.20014. -/
theorem residualPermutesSubnormal_holds : residualPermutesSubnormal := by
  intro 𝔉 h hn G _ _ H K hH hK
  let R := residual 𝔉 H
  let S := {X : Subgroup H | X ≤ R ∧
    (X.map H.subtype : Set G) * K = K * (X.map H.subtype : Set G)}
  obtain ⟨X, ⟨hXR, hX⟩, hmax⟩ := (Set.toFinite S).exists_maximal ⟨⊥, bot_le, by simp⟩
  suffices R ≤ X by rwa [le_antisymm hXR this] at hX
  rw [← relIndex_eq_one]
  by_contra hne
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
  obtain ⟨T, L, hT, hL, hLT, hLR, hLp, hTp, hLq, n, hn, hpow⟩ := exists_section h hn hp H
  have hperm := mul_comm_of_section (Y := T.map H.subtype) (S := L.map H.subtype)
    (hT.isSubnormal.trans' hH) (hL.isSubnormal.trans' hH) (map_mono hLT) hn
    (by rintro _ ⟨y, hy, rfl⟩; exact ⟨y ^ n, hpow y hy, map_pow _ _ _⟩) (hTp.map _)
    (fun q hq hqp => (hLq q hq hqp).map _) hK
  have hmem : L ⊔ X ∈ S := by
    refine ⟨sup_le hLR hXR, ?_⟩
    rw [coe_map, normal_mul, Set.image_mul, ← coe_map, ← coe_map, mul_assoc, hX, ← mul_assoc,
      hperm, mul_assoc]
  exact hLp (hd.trans (relIndex_dvd_of_le_left R (le_sup_left.trans (hmax hmem le_sup_right))))

end MathlibExt.GroupTheory.ResidualPermutesSubnormalKourovka9Problem73Wanted
