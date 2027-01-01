/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Gluing
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.LocalGlobal
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.LocalStructure
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.WildInertia
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.ProEll
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Rigidity
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.FixedFieldValuation
public import MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.TameInertia
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Topology.Algebra.ClopenNhdofOne
public import Mathlib.GroupTheory.Sylow

/-!
# Subgroups of local type in decomposition groups

Let `K` be a global function field with separable closure `K'`, `A` a nontrivial valuation subring
of `K'` and `ℓ` an odd prime different from the characteristic of `K`. The decomposition group of
`A` contains a closed subgroup of local type at `ℓ` that contains a nontrivial element of the
inertia group of `A`. Its transfer rigidity comes from Kummer theory: for a closed subgroup `U` of
the decomposition group of `A` that fixes a primitive `ℓ`-th root of unity, every homomorphism
`U → ℤ/ℓ` with open kernel is a combination of two Kummer characters.
-/

@[expose] public section

namespace MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal

section TransferRigid

open Polynomial in
private theorem geom_sum_X_eq_sub_one_pow {ℓ : ℕ} [Fact ℓ.Prime] :
    (∑ i ∈ Finset.range ℓ, (X : (ZMod ℓ)[X]) ^ i) = (X - 1) ^ (ℓ - 1) := by
  have hℓ := (Fact.out : ℓ.Prime)
  have h1 : (X - 1 : (ZMod ℓ)[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ZMod ℓ)
  apply mul_left_cancel₀ h1
  rw [← pow_succ', Nat.sub_add_cancel hℓ.one_le, mul_comm, geom_sum_mul, sub_pow_char, one_pow]

open Polynomial in
-- For an odd prime `ℓ`, a topological group `T` is transfer rigid at `ℓ` if, for every nontrivial
-- homomorphism `χ : T → ℤ/ℓ` with open kernel, every homomorphism `ker χ → ℤ/ℓ` with open kernel is
-- a combination of two homomorphisms that depend only on `χ`.
private theorem isTransferRigid_of_span {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) {T : Type*} [Group T]
    [TopologicalSpace T] [IsTopologicalGroup T]
    (h : ∀ χ : T →* Multiplicative (ZMod ℓ), IsOpen (χ.ker : Set T) → ∀ g : T, χ g ≠ 1 →
      ∃ ψ₁ ψ₂ : χ.ker →* Multiplicative (ZMod ℓ), ∀ ψ : χ.ker →* Multiplicative (ZMod ℓ),
        IsOpen (ψ.ker : Set χ.ker) → ∃ a b : ZMod ℓ, ∀ u, Multiplicative.toAdd (ψ u) =
          a * Multiplicative.toAdd (ψ₁ u) + b * Multiplicative.toAdd (ψ₂ u)) :
    IsTransferRigid ℓ T := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  intro χ hχ g hg ψ hψ t
  obtain ⟨ψ₁, ψ₂, hspan⟩ := h χ hχ g hg
  -- conjugation by `g` on `χ.ker`
  let c : χ.ker → χ.ker := fun u => ⟨g * u * g⁻¹, χ.normal_ker.conj_mem _ u.2 _⟩
  have hc_cont : Continuous c :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  let cHom : χ.ker →* χ.ker :=
    { toFun := c
      map_one' := Subtype.ext (by simp [c])
      map_mul' := fun u v => Subtype.ext (by simp only [c, Subgroup.coe_mul]; group) }
  have hiter : ∀ (n : ℕ) (u : χ.ker), ((c^[n] u : χ.ker) : T) = g ^ n * u * (g ^ n)⁻¹ := by
    intro n
    induction n with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      rw [Function.iterate_succ_apply, ih]
      simp only [c]
      group
  -- additive versions of characters
  let toF : (χ.ker →* Multiplicative (ZMod ℓ)) → (χ.ker → ZMod ℓ) :=
    fun φ u => Multiplicative.toAdd (φ u)
  let gens : Set (χ.ker → ZMod ℓ) :=
    {f | ∃ φ : χ.ker →* Multiplicative (ZMod ℓ), IsOpen (φ.ker : Set χ.ker) ∧ toF φ = f}
  let V := Submodule.span (ZMod ℓ) gens
  let W := Submodule.span (ZMod ℓ)
    ((({toF ψ₁, toF ψ₂} : Finset (χ.ker → ZMod ℓ))) : Set (χ.ker → ZMod ℓ))
  have hVW : V ≤ W := Submodule.span_le.mpr fun f ⟨φ, hφ, hf⟩ => by
    obtain ⟨a, b, hab⟩ := hspan φ hφ
    rw [← hf]
    have : toF φ = a • toF ψ₁ + b • toF ψ₂ := funext fun u => hab u
    rw [this]
    exact W.add_mem (W.smul_mem a (Submodule.subset_span (by simp)))
      (W.smul_mem b (Submodule.subset_span (by simp)))
  have : FiniteDimensional (ZMod ℓ) W := FiniteDimensional.span_of_finite _ (Set.toFinite _)
  have : FiniteDimensional (ZMod ℓ) V := Submodule.finiteDimensional_of_le hVW
  have hrank : Module.finrank (ZMod ℓ) V ≤ 2 :=
    (Submodule.finrank_mono hVW).trans ((finrank_span_finset_le_card _).trans
      (Finset.card_le_two))
  -- the elements of `V` are invariant under conjugation by `χ.ker`
  have hV_inv : ∀ f ∈ V, ∀ k u : χ.ker, f (k * u * k⁻¹) = f u := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨φ, -, rfl⟩ := hf
      intro k u
      change Multiplicative.toAdd (φ (k * u * k⁻¹)) = Multiplicative.toAdd (φ u)
      simp only [map_mul, map_inv, toAdd_mul, toAdd_inv]
      ring
    | zero => intro k u; rfl
    | add f₁ f₂ _ _ h₁ h₂ => intro k u; simp only [Pi.add_apply, h₁, h₂]
    | smul a f _ hf => intro k u; simp only [Pi.smul_apply, hf]
  -- the operator `P f = f ∘ c` on `V`
  let P : (χ.ker → ZMod ℓ) →ₗ[ZMod ℓ] (χ.ker → ZMod ℓ) := LinearMap.funLeft (ZMod ℓ) (ZMod ℓ) c
  have hPV : ∀ f ∈ V, P f ∈ V := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨φ, hφ, rfl⟩ := hf
      refine Submodule.subset_span ⟨φ.comp cHom, ?_, rfl⟩
      exact hφ.preimage hc_cont
    | zero => rw [map_zero]; exact V.zero_mem
    | add f₁ f₂ _ _ h₁ h₂ => rw [map_add]; exact V.add_mem h₁ h₂
    | smul a f _ hf => rw [map_smul]; exact V.smul_mem a hf
  let PV : Module.End (ZMod ℓ) V := P.restrict hPV
  have hPVn : ∀ (n : ℕ) (x : V), ((PV ^ n) x : χ.ker → ZMod ℓ) = (x : χ.ker → ZMod ℓ) ∘ c^[n] := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ, mul_apply_eq_comp, ih, Function.iterate_succ']
      rfl
  have hgℓ : g ^ ℓ ∈ χ.ker := by
    rw [MonoidHom.mem_ker, map_pow]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_one, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hPVℓ : PV ^ ℓ = 1 := by
    ext x u
    rw [hPVn, Function.comp_apply, one_apply_eq_self]
    have : c^[ℓ] u = ⟨g ^ ℓ, hgℓ⟩ * u * ⟨g ^ ℓ, hgℓ⟩⁻¹ := Subtype.ext (by rw [hiter]; rfl)
    rw [this, hV_inv x x.2]
  -- `N = PV - 1` is nilpotent, hence `N ^ 2 = 0`
  set N := PV - 1 with hNdef
  have hN : N ^ ℓ = 0 := by
    have e1 : aeval PV ((X - 1 : (ZMod ℓ)[X]) ^ ℓ) = aeval PV (X ^ ℓ - 1 : (ZMod ℓ)[X]) := by
      rw [sub_pow_char, one_pow]
    simp only [map_pow, map_sub, aeval_X, map_one, hPVℓ, sub_self] at e1
    exact e1
  have hN2 : N ^ 2 = 0 := by
    have hker := Module.End.ker_pow_le_ker_pow_finrank N ℓ
    rw [hN, LinearMap.ker_zero] at hker
    have hr : N ^ Module.finrank (ZMod ℓ) V = 0 := LinearMap.ker_eq_top.mp (top_le_iff.mp hker)
    calc N ^ 2 = N ^ (2 - Module.finrank (ZMod ℓ) V) * N ^ Module.finrank (ZMod ℓ) V := by
          rw [← pow_add, Nat.sub_add_cancel hrank]
      _ = 0 := by rw [hr, mul_zero]
  have hsum : ∑ i ∈ Finset.range ℓ, PV ^ i = 0 := by
    have e2 := congrArg (aeval PV) (geom_sum_X_eq_sub_one_pow (ℓ := ℓ))
    simp only [map_sum, map_pow, aeval_X, map_sub, map_one] at e2
    rw [e2]
    obtain ⟨m, hm⟩ : ∃ m, ℓ - 1 = m + 2 := ⟨ℓ - 3, by
      have := hℓ.two_le
      omega⟩
    rw [hm, pow_add, ← hNdef, hN2, mul_zero]
  -- evaluate at `ψ` and `t`
  have hψV : toF ψ ∈ V := Submodule.subset_span ⟨ψ, hψ, rfl⟩
  have key : ((∑ i ∈ Finset.range ℓ, PV ^ i) ⟨toF ψ, hψV⟩ : V) = 0 := by
    rw [hsum]
    rfl
  have key2 := congrArg (fun x : V => (x : χ.ker → ZMod ℓ) t) key
  simp only [LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_zero,
    Pi.zero_apply] at key2
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod, toAdd_one, ← key2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hPVn, Function.comp_apply]
  change Multiplicative.toAdd (ψ _) = Multiplicative.toAdd (ψ _)
  congr 2
  exact Subtype.ext (hiter i t).symm

private theorem toAdd_eq_mul_of_ker_le {S : Type*} [Group S] {ℓ : ℕ} [Fact ℓ.Prime]
    (ψ κ : S →* Multiplicative (ZMod ℓ)) {g : S} (hg : ψ g ≠ 1) (hκg : κ g ≠ 1)
    (hle : ψ.ker ≤ κ.ker) :
    ∃ c : ZMod ℓ, ∀ u, Multiplicative.toAdd (ψ u) = c * Multiplicative.toAdd (κ u) := by
  have hψ0 : Multiplicative.toAdd (ψ g) ≠ 0 := fun h => hg (Multiplicative.toAdd.injective h)
  have hκ0 : Multiplicative.toAdd (κ g) ≠ 0 := fun h => hκg (Multiplicative.toAdd.injective h)
  set m : ZMod ℓ := -Multiplicative.toAdd (κ g) / Multiplicative.toAdd (ψ g) with hm
  have hm0 : m ≠ 0 := div_ne_zero (neg_ne_zero.mpr hκ0) hψ0
  let ρ : S →* Multiplicative (ZMod ℓ) := κ * ψ ^ m.val
  have hρ : ∀ u, Multiplicative.toAdd (ρ u) =
      Multiplicative.toAdd (κ u) + m * Multiplicative.toAdd (ψ u) := fun u => by
    simp [ρ, toAdd_mul, toAdd_pow, nsmul_eq_mul]
  have hρg : ρ g = 1 := Multiplicative.toAdd.injective (by
    rw [hρ, hm, toAdd_one, div_mul_cancel₀ _ hψ0, add_neg_cancel])
  have hleρ : ψ.ker ≤ ρ.ker := fun u hu => by
    rw [MonoidHom.mem_ker] at hu ⊢
    have hκu : κ u = 1 := hle hu
    simp [ρ, hu, hκu]
  refine ⟨(-m)⁻¹, fun u => ?_⟩
  have h1 := congrArg Multiplicative.toAdd (eq_one_of_ker_le ψ ρ hg hleρ hρg u)
  rw [hρ, toAdd_one] at h1
  have h2 : Multiplicative.toAdd (κ u) = -m * Multiplicative.toAdd (ψ u) := by
    linear_combination h1
  rw [h2, ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr hm0), one_mul]

end TransferRigid

section Minimal

private theorem exists_minimal_closed_subgroup {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] {ι : Type*} (X : ι → Set G) (hX : ∀ i, IsClosed (X i))
    (H₀ : Subgroup G) (hH₀c : IsClosed (H₀ : Set G))
    (hH₀ : ∀ i, ((H₀ : Set G) ∩ X i).Nonempty) :
    ∃ T : Subgroup G, T ≤ H₀ ∧ IsClosed (T : Set G) ∧ (∀ i, ((T : Set G) ∩ X i).Nonempty) ∧
      ∀ T' : Subgroup G, T' ≤ T → IsClosed (T' : Set G) →
        (∀ i, ((T' : Set G) ∩ X i).Nonempty) → T' = T := by
  let P : Subgroup G → Prop := fun T => IsClosed (T : Set G) ∧ ∀ i, ((T : Set G) ∩ X i).Nonempty
  let s : Set (Subgroup G)ᵒᵈ := {T | P (OrderDual.ofDual T)}
  have hch : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ s, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hc y hy
    let T₀ : Subgroup G := ⨅ T ∈ c, OrderDual.ofDual T
    have hT₀ : (T₀ : Set G) = ⋂ T ∈ c, ((OrderDual.ofDual T : Subgroup G) : Set G) := by
      simp [T₀, Subgroup.coe_iInf]
    refine ⟨OrderDual.toDual T₀, ⟨?_, fun i => ?_⟩, fun z hz => ?_⟩
    · change IsClosed (T₀ : Set G)
      rw [hT₀]
      exact isClosed_biInter fun T hT => (hcs hT).1
    · have : Nonempty c := ⟨⟨y, hy⟩⟩
      let Y : c → Set G := fun T => ((OrderDual.ofDual T.1 : Subgroup G) : Set G) ∩ X i
      have hYc : ∀ T, IsClosed (Y T) := fun T => (hcs T.2).1.inter (hX i)
      have hdir : Directed (· ⊇ ·) Y := by
        intro T₁ T₂
        rcases eq_or_ne T₁ T₂ with h | h
        · exact ⟨T₁, le_rfl, h ▸ le_rfl⟩
        rcases hc T₁.2 T₂.2 (fun h' => h (Subtype.ext h')) with h12 | h21
        · exact ⟨T₂, Set.inter_subset_inter_left _ h12, le_rfl⟩
        · exact ⟨T₁, le_rfl, Set.inter_subset_inter_left _ h21⟩
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Y hdir
        (fun T => (hcs T.2).2 i) (fun T => (hYc T).isCompact) hYc
      rw [Set.mem_iInter] at hx
      refine ⟨x, ?_, (hx ⟨y, hy⟩).2⟩
      change x ∈ (T₀ : Set G)
      rw [hT₀, Set.mem_iInter₂]
      exact fun T hT => (hx ⟨T, hT⟩).1
    · change T₀ ≤ OrderDual.ofDual z
      exact iInf₂_le z hz
  obtain ⟨m, hm, hmax⟩ := zorn_le_nonempty₀ s hch (OrderDual.toDual H₀) ⟨hH₀c, hH₀⟩
  refine ⟨OrderDual.ofDual m, hm, hmax.1.1, hmax.1.2, fun T' hT' hT'c hT'X => ?_⟩
  exact le_antisymm hT' (hmax.2 (y := OrderDual.toDual T') ⟨hT'c, hT'X⟩ hT')

private theorem isProPowElement_of_minimal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (T : Subgroup G) (hTc : IsClosed (T : Set G))
    (f : T →* Multiplicative (ZMod ℓ × ZMod ℓ)) (hf : Function.Surjective f)
    (Y : Set G) (hY : ∀ y ∈ Y, ∀ e : ℕ, (e : ZMod ℓ) = 1 → y ^ e ∈ Y)
    (hTY : ((T : Set G) ∩ Y).Nonempty)
    (hmin : ∀ V : Subgroup G, V ≤ T → IsClosed (V : Set G) → ((V : Set G) ∩ Y).Nonempty →
      (∀ v, ∃ x : T, (x : G) ∈ V ∧ f x = v) → V = T) :
    ∀ t : T, IsProPowElement ℓ t := by
  classical
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTc.isCompact
  intro t U hU
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU U.one_mem
  obtain ⟨s, hsT, hsY⟩ := hTY
  set s₀ : T := ⟨s, hsT⟩
  set q := (QuotientGroup.mk s₀ : T ⧸ N.toSubgroup)
  obtain ⟨a, m, hmℓ, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd (orderOf_pos q).ne' ℓ
    hℓ.out.ne_one
  have hm0 : (m : ZMod ℓ) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  set e := m * ((m : ZMod ℓ)⁻¹).val with hedef
  have he : (e : ZMod ℓ) = 1 := by
    rw [hedef, Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hm0]
  have hq' : (q ^ e) ^ (ℓ ^ a) = 1 := by
    rw [← pow_mul, show e * ℓ ^ a = (ℓ ^ a * m) * ((m : ZMod ℓ)⁻¹).val by rw [hedef]; ring,
      pow_mul, ← hn, pow_orderOf_eq_one, one_pow]
  have hPg : IsPGroup ℓ (Subgroup.zpowers (q ^ e)) := by
    rintro ⟨g, hg⟩
    obtain ⟨z, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    refine ⟨a, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      hq', one_zpow, OneMemClass.coe_one]
  obtain ⟨P, hP⟩ := hPg.exists_le_sylow
  set V : Subgroup T := (P : Subgroup (T ⧸ N.toSubgroup)).comap (QuotientGroup.mk' N.toSubgroup)
  have hVo : IsOpen (V : Set T) := Subgroup.isOpen_mono (fun x hx => by
    change (QuotientGroup.mk x : T ⧸ N.toSubgroup) ∈ (P : Subgroup _)
    rw [(QuotientGroup.eq_one_iff x).mpr hx]
    exact one_mem _) N.isOpen
  set V' : Subgroup G := V.map T.subtype
  have hV'T : V' ≤ T := fun x hx => by
    obtain ⟨y, -, rfl⟩ := Subgroup.mem_map.mp hx
    exact y.2
  have hVc : IsClosed (V : Set T) := Subgroup.isClosed_of_isOpen V hVo
  have hV'c : IsClosed (V' : Set G) := by
    rw [Subgroup.coe_map]
    exact hTc.isClosedEmbedding_subtypeVal.isClosedMap _ hVc
  have hs'V : s₀ ^ e ∈ V := by
    change (QuotientGroup.mk (s₀ ^ e) : T ⧸ N.toSubgroup) ∈ (P : Subgroup _)
    rw [QuotientGroup.mk_pow]
    exact hP (Subgroup.mem_zpowers _)
  have hV'Y : ((V' : Set G) ∩ Y).Nonempty := ⟨s ^ e, ⟨s₀ ^ e, hs'V, rfl⟩, hY s hsY e he⟩
  have hVf : ∀ v, ∃ x : T, (x : G) ∈ V' ∧ f x = v := by
    have hidx : (V.map f).index = 1 := by
      have h1 : (V.map f).index ∣ V.index := Subgroup.index_map_dvd _ hf
      have h2 : V.index = (P : Subgroup (T ⧸ N.toSubgroup)).index :=
        Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)
      have h3 : ¬ ℓ ∣ (P : Subgroup (T ⧸ N.toSubgroup)).index := P.not_dvd_index
      have hcard : Nat.card (Multiplicative (ZMod ℓ × ZMod ℓ)) = ℓ ^ 2 := by
        rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, sq]
      have h4 : (V.map f).index ∣ ℓ ^ 2 := hcard ▸ Subgroup.index_dvd_card _
      have hcop : Nat.Coprime (V.map f).index ℓ :=
        Nat.Coprime.coprime_dvd_left h1 (h2 ▸ (Nat.coprime_comm.mp
          ((Nat.Prime.coprime_iff_not_dvd hℓ.out).mpr h3)))
      exact Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right 2 hcop) h4
    rw [Subgroup.index_eq_one] at hidx
    intro v
    have hv : v ∈ V.map f := hidx ▸ Subgroup.mem_top v
    obtain ⟨x, hx, hxv⟩ := Subgroup.mem_map.mp hv
    exact ⟨x, ⟨x, hx, rfl⟩, hxv⟩
  have hV'eq := hmin V' hV'T hV'c hV'Y hVf
  have hVtop : ∀ x : T, x ∈ V := fun x => by
    have : (x : G) ∈ V' := by rw [hV'eq]; exact x.2
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp this
    rwa [show y = x from Subtype.ext hyx] at hy
  have hq : (QuotientGroup.mk t : T ⧸ N.toSubgroup) ∈ (P : Subgroup _) := hVtop t
  obtain ⟨k, hk⟩ := P.isPGroup ⟨_, hq⟩
  refine ⟨k, hN ?_⟩
  have : (QuotientGroup.mk (t ^ ℓ ^ k) : T ⧸ N.toSubgroup) = 1 := by
    rw [QuotientGroup.mk_pow]
    exact congrArg Subtype.val hk
  exact (QuotientGroup.eq_one_iff _).mp this

end Minimal

section Field

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] [IsSepClosure K K']

open scoped Pointwise
open AlgebraicCurve

private theorem exists_rootOfUnity_fixed (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤)
    (U : Subgroup Gal(K'/K)) (hUD : U ≤ A.decompositionSubgroup K) {u : K'}
    (hu : ∀ t ∈ U, t u = u) (hu1 : A.valuation u = 1) :
    ∃ (ω : K') (n : ℕ), n ≠ 0 ∧ (n : K') ∉ A.nonunits ∧ ω ^ n = 1 ∧ (∀ t ∈ U, t ω = ω) ∧
      A.valuation (u - ω) < 1 := by
  have huA : u ∈ A := (A.valuation_le_one_iff u).mp hu1.le
  set u' : A := ⟨u, huA⟩
  have hres0 : IsLocalRing.residue A u' ≠ 0 := by
    rw [Ne, IsLocalRing.residue_eq_zero_iff, A.valuation_lt_one_iff]
    exact fun h => lt_irrefl _ (hu1 ▸ h)
  obtain ⟨ω, n, hn, hnA, hωn, hωres⟩ := exists_pow_eq_one_residue_eq (F := F) (K := K) A hA _ hres0
  have hsub : A.valuation (u - ω) < 1 := by
    have : IsLocalRing.residue A (u' - ω) = 0 := by rw [map_sub, hωres, sub_self]
    rw [IsLocalRing.residue_eq_zero_iff, A.valuation_lt_one_iff] at this
    exact this
  refine ⟨ω, n, hn, hnA, by exact_mod_cast congrArg Subtype.val hωn, fun t ht => ?_, hsub⟩
  have htD := hUD ht
  have htωA : t (ω : K') ∈ A := (A.subMulAction K).smul_mem ⟨t, htD⟩ ω.2
  have h1 : (⟨t ω, htωA⟩ : A) ^ n = 1 := Subtype.ext (by
    rw [SubmonoidClass.coe_pow, ← map_pow]
    have := congrArg Subtype.val hωn
    rw [SubmonoidClass.coe_pow] at this
    rw [this, OneMemClass.coe_one, map_one])
  have hres : IsLocalRing.residue A ⟨t ω, htωA⟩ = IsLocalRing.residue A ω := by
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, A.valuation_lt_one_iff]
    change A.valuation (t (ω : K') - ω) < 1
    have e : t (ω : K') - ω = t ((ω : K') - u) + (u - ω) := by
      rw [map_sub, hu t ht]
      ring
    have h2 : t ((ω : K') - u) ∈ A.nonunits := (apply_mem_nonunits_iff A htD _).mpr (by
      rw [ValuationSubring.mem_nonunits_iff, ← Valuation.map_neg, neg_sub]
      exact hsub)
    rw [ValuationSubring.mem_nonunits_iff] at h2
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h2 hsub)
  exact congrArg Subtype.val (eq_of_pow_eq_one_of_residue_eq hn hnA h1 hωn hres)

private theorem exists_pow_eq_fixed (A : ValuationSubring K') (U : Subgroup Gal(K'/K))
    (hUD : U ≤ A.decompositionSubgroup K) {ℓ : ℕ} (hℓ0 : ℓ ≠ 0) (hℓA : (ℓ : K') ∉ A.nonunits)
    {ζ : K'} (hζ : IsPrimitiveRoot ζ ℓ) (hUζ : ∀ t ∈ U, t ζ = ζ) {x : K'}
    (hx : ∀ t ∈ U, t x = x) (hx1 : A.valuation (x - 1) < 1) :
    ∃ y : K', y ^ ℓ = x ∧ ∀ t ∈ U, t y = y := by
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have hℓK : (ℓ : K') ≠ 0 := fun h => hℓA (by
    rw [h, ValuationSubring.mem_nonunits_iff, map_zero]
    exact zero_lt_one)
  have : NeZero (ℓ : K') := ⟨hℓK⟩
  have : NeZero ℓ := ⟨hℓ0⟩
  obtain ⟨y, hy⟩ := IsSepClosed.exists_pow_nat_eq x ℓ
  refine ⟨y, hy, fun t ht => ?_⟩
  obtain ⟨β, hβ, htβ⟩ := exists_pow_eq_apply_eq_of_sub_one_mem_nonunits A (hUD ht) hℓ0 hℓA hζ
    (hx t ht) ((ValuationSubring.mem_nonunits_iff A).mpr hx1)
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_sub, Valuation.map_neg, map_one] at hx1
    exact lt_irrefl _ hx1
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_pow hℓ0] at hβ
    exact hx0 hβ.symm
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one
    (show (y / β) ^ ℓ = 1 by rw [div_pow, hy, hβ, div_self hx0])
  have hyβ : y = ζ ^ j * β := by rw [hj, div_mul_cancel₀ _ hβ0]
  rw [hyβ, map_mul, map_pow, hUζ t ht, htβ]

private theorem exists_eq_pow_mul_pow_of_pow_eq_one (U : Subgroup Gal(K'/K)) {ℓ : ℕ}
    (hℓ : ℓ.Prime) {ω₁ ω₂ : K'} {n₁ n₂ : ℕ} (hn₁ : n₁ ≠ 0) (hn₂ : n₂ ≠ 0)
    (hnK : ((n₁ * n₂ : ℕ) : K') ≠ 0) (h₁ : ω₁ ^ n₁ = 1) (h₂ : ω₂ ^ n₂ = 1)
    (hU₁ : ∀ t ∈ U, t ω₁ = ω₁) (hU₂ : ∀ t ∈ U, t ω₂ = ω₂)
    (hnot : ∀ y : K', (∀ t ∈ U, t y = y) → y ^ ℓ ≠ ω₂) :
    ∃ b : ℕ, ∃ y : K', (∀ t ∈ U, t y = y) ∧ ω₁ = ω₂ ^ b * y ^ ℓ := by
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have : NeZero ((n₁ * n₂ : ℕ) : K') := ⟨hnK⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hN : n₁ * n₂ ≠ 0 := mul_ne_zero hn₁ hn₂
  have : NeZero (n₁ * n₂) := ⟨hN⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K' (n₁ * n₂)
  have hω₁N : ω₁ ^ (n₁ * n₂) = 1 := by rw [pow_mul, h₁, one_pow]
  have hω₂N : ω₂ ^ (n₁ * n₂) = 1 := by rw [mul_comm, pow_mul, h₂, one_pow]
  obtain ⟨i, -, hi⟩ := hξ.eq_pow_of_pow_eq_one hω₁N
  obtain ⟨j, -, hj⟩ := hξ.eq_pow_of_pow_eq_one hω₂N
  have hξ0 : ξ ≠ 0 := hξ.ne_zero hN
  set γ : K' := ω₁ ^ (Nat.gcdA i j) * ω₂ ^ (Nat.gcdB i j) with hγdef
  have hγ : γ = ξ ^ Nat.gcd i j := by
    rw [hγdef, ← hi, ← hj, ← zpow_natCast, ← zpow_natCast ξ j, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ hξ0, ← Nat.gcd_eq_gcd_ab, zpow_natCast]
  have hγU : ∀ t ∈ U, t γ = γ := fun t ht => by
    simp only [hγdef, map_mul, map_zpow₀, hU₁ t ht, hU₂ t ht]
  obtain ⟨e₁, he₁⟩ := Nat.gcd_dvd_left i j
  obtain ⟨e₂, he₂⟩ := Nat.gcd_dvd_right i j
  have hω₁γ : ω₁ = γ ^ e₁ := by rw [hγ, ← pow_mul, ← he₁, hi]
  have hω₂γ : ω₂ = γ ^ e₂ := by rw [hγ, ← pow_mul, ← he₂, hj]
  have he₂ℓ : (e₂ : ZMod ℓ) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    obtain ⟨q, hq⟩ := h0
    exact hnot (γ ^ q) (fun t ht => by rw [map_pow, hγU t ht])
      (by rw [← pow_mul, mul_comm, ← hq, hω₂γ])
  set b : ℕ := ((e₁ : ZMod ℓ) * (e₂ : ZMod ℓ)⁻¹).val with hbdef
  have hb : ((b * e₂ : ℕ) : ZMod ℓ) = e₁ := by
    rw [Nat.cast_mul, hbdef, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ he₂ℓ, mul_one]
  obtain ⟨q, hq⟩ : (ℓ : ℤ) ∣ (e₁ : ℤ) - ((b * e₂ : ℕ) : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [← hb]
    push_cast
    ring
  have hγ0 : γ ≠ 0 := by rw [hγ]; exact pow_ne_zero _ hξ0
  refine ⟨b, γ ^ q, fun t ht => by rw [map_zpow₀, hγU t ht], ?_⟩
  have hexp : ((e₁ : ℕ) : ℤ) = ((b * e₂ : ℕ) : ℤ) + q * ℓ := by linarith [hq]
  calc ω₁ = γ ^ ((e₁ : ℕ) : ℤ) := by rw [zpow_natCast, hω₁γ]
    _ = γ ^ (((b * e₂ : ℕ) : ℤ) + q * ℓ) := by rw [hexp]
    _ = ω₂ ^ b * (γ ^ q) ^ ℓ := by
      rw [zpow_add₀ hγ0, zpow_natCast, zpow_mul, zpow_natCast, mul_comm b e₂, pow_mul, ← hω₂γ]

private theorem exists_valuation_eq_mul_pow (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤)
    (U : Subgroup Gal(K'/K)) {ℓ : ℕ} (hℓ : ℓ.Prime) {z₁ z : K'} (hz₁0 : z₁ ≠ 0) (hz0 : z ≠ 0)
    (hz₁U : ∀ t ∈ U, t z₁ = z₁) (hzU : ∀ t ∈ U, t z = z)
    (hnot : ∀ y : K', y ≠ 0 → (∀ t ∈ U, t y = y) → A.valuation y ^ ℓ ≠ A.valuation z₁) :
    ∃ a : ℕ, ∃ y : K', y ≠ 0 ∧ (∀ t ∈ U, t y = y) ∧
      A.valuation z = A.valuation z₁ ^ a * A.valuation y ^ ℓ := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  set w := A.valuation
  obtain ⟨π, hπ0, hπ⟩ := exists_valuation_algebraMap_lt_one (K := K) A hA
  obtain ⟨N₁, hN₁, k₁, h₁⟩ := exists_valuation_pow_eq_zpow (F := F) A hA hπ0 hπ hz₁0
  obtain ⟨N₂, hN₂, k₂, h₂⟩ := exists_valuation_pow_eq_zpow (F := F) A hA hπ0 hπ hz0
  set ϖ := w (algebraMap K K' π)
  have hϖ0 : ϖ ≠ 0 := (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hπ0)
  have hM₁ : w z₁ ^ (N₁ * N₂) = ϖ ^ (k₁ * N₂) := by
    rw [pow_mul, h₁, zpow_mul, zpow_natCast]
  have hM₂ : w z ^ (N₁ * N₂) = ϖ ^ (k₂ * N₁) := by
    rw [mul_comm N₁, pow_mul, h₂, zpow_mul, zpow_natCast]
  have hM0 : N₁ * N₂ ≠ 0 := (Nat.mul_pos hN₁ hN₂).ne'
  set c₁ : ℤ := k₁ * N₂
  set c₂ : ℤ := k₂ * N₁
  set δ : K' := z₁ ^ (Int.gcdA c₁ c₂) * z ^ (Int.gcdB c₁ c₂) with hδdef
  have hδ0 : δ ≠ 0 := mul_ne_zero (zpow_ne_zero _ hz₁0) (zpow_ne_zero _ hz0)
  have hδU : ∀ t ∈ U, t δ = δ := fun t ht => by
    simp only [hδdef, map_mul, map_zpow₀, hz₁U t ht, hzU t ht]
  have hpow : ∀ (x : A.ValueGroup) (m : ℤ) (n : ℕ), (x ^ m) ^ n = (x ^ n) ^ m :=
    fun x m n => by rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have hδM : w δ ^ (N₁ * N₂) = ϖ ^ (Int.gcd c₁ c₂ : ℤ) := by
    rw [hδdef, map_mul, map_zpow₀, map_zpow₀, mul_pow, hpow, hpow, hM₁, hM₂, ← zpow_mul,
      ← zpow_mul, ← zpow_add₀ hϖ0, Int.gcd_eq_gcd_ab]
  have hinj : ∀ a b : A.ValueGroup, a ^ (N₁ * N₂) = b ^ (N₁ * N₂) → a = b := fun a b h =>
    (pow_left_inj₀ zero_le zero_le hM0).mp h
  obtain ⟨e₁, he₁⟩ := Int.gcd_dvd_left (a := c₁) (b := c₂)
  obtain ⟨e₂, he₂⟩ := Int.gcd_dvd_right (a := c₁) (b := c₂)
  have hz₁δ : w z₁ = w δ ^ e₁ := hinj _ _ (by rw [hM₁, hpow, hδM, ← zpow_mul, ← he₁])
  have hzδ : w z = w δ ^ e₂ := hinj _ _ (by rw [hM₂, hpow, hδM, ← zpow_mul, ← he₂])
  have he₁ℓ : (e₁ : ZMod ℓ) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    obtain ⟨m, hm⟩ := h0
    refine hnot (δ ^ m) (zpow_ne_zero _ hδ0) (fun t ht => by rw [map_zpow₀, hδU t ht]) ?_
    rw [map_zpow₀, ← zpow_natCast, ← zpow_mul, mul_comm, ← hm, hz₁δ]
  set a : ℕ := ((e₂ : ZMod ℓ) * (e₁ : ZMod ℓ)⁻¹).val with hadef
  obtain ⟨q, hq⟩ : (ℓ : ℤ) ∣ e₂ - a * e₁ := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hadef, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ he₁ℓ, mul_one, sub_self]
  refine ⟨a, δ ^ q, zpow_ne_zero _ hδ0, fun t ht => by rw [map_zpow₀, hδU t ht], ?_⟩
  have hexp : e₂ = e₁ * a + q * ℓ := by linarith [hq]
  have hwδ0 : w δ ≠ 0 := (Valuation.ne_zero_iff _).mpr hδ0
  rw [hzδ, hexp, zpow_add₀ hwδ0, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hz₁δ,
    map_zpow₀]

-- For a prime `ℓ` that is a unit of a nontrivial valuation subring `A` and a subgroup `U` of the
-- decomposition group of `A` fixing a primitive `ℓ`-th root of unity, there exist two nonzero
-- elements fixed by `U`, the second a root of unity, whose powers, together with the `ℓ`-th powers
-- in the fixed field of `U`, generate its multiplicative group.
private theorem exists_two_generators (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤) (U : Subgroup Gal(K'/K))
    (hUD : U ≤ A.decompositionSubgroup K) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓA : (ℓ : K') ∉ A.nonunits)
    {ζ : K'} (hζ : IsPrimitiveRoot ζ ℓ) (hUζ : ∀ t ∈ U, t ζ = ζ) :
    ∃ z₁ z₂ : K', z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ (∀ t ∈ U, t z₁ = z₁) ∧ (∀ t ∈ U, t z₂ = z₂) ∧
      (∃ n₀ : ℕ, n₀ ≠ 0 ∧ (n₀ : K') ∉ A.nonunits ∧ z₂ ^ n₀ = 1) ∧
      ∀ z : K', z ≠ 0 → (∀ t ∈ U, t z = z) → ∃ a b : ℕ, ∃ y : K', (∀ t ∈ U, t y = y) ∧
        z = z₁ ^ a * z₂ ^ b * y ^ ℓ := by
  classical
  set w := A.valuation
  have hfix1 : ∀ t ∈ U, t (1 : K') = 1 := fun t _ => map_one t
  -- the value part
  obtain ⟨z₁, hz₁0, hz₁U, hval⟩ : ∃ z₁ : K', z₁ ≠ 0 ∧ (∀ t ∈ U, t z₁ = z₁) ∧
      ∀ z : K', z ≠ 0 → (∀ t ∈ U, t z = z) → ∃ a : ℕ, ∃ y : K', y ≠ 0 ∧ (∀ t ∈ U, t y = y) ∧
        w z = w z₁ ^ a * w y ^ ℓ := by
    by_cases hv : ∃ z₁ : K', z₁ ≠ 0 ∧ (∀ t ∈ U, t z₁ = z₁) ∧
        ∀ y : K', y ≠ 0 → (∀ t ∈ U, t y = y) → w y ^ ℓ ≠ w z₁
    · obtain ⟨z₁, hz₁0, hz₁U, hnot⟩ := hv
      exact ⟨z₁, hz₁0, hz₁U, fun z hz0 hzU =>
        exists_valuation_eq_mul_pow F A hA U hℓ hz₁0 hz0 hz₁U hzU hnot⟩
    · push Not at hv
      refine ⟨1, one_ne_zero, hfix1, fun z hz0 hzU => ?_⟩
      obtain ⟨y, hy0, hyU, hy⟩ := hv z hz0 hzU
      exact ⟨0, y, hy0, hyU, by rw [pow_zero, one_mul, hy]⟩
  -- the root of unity part
  obtain ⟨z₂, hz₂0, hz₂U, hz₂1, hroot⟩ : ∃ z₂ : K', z₂ ≠ 0 ∧ (∀ t ∈ U, t z₂ = z₂) ∧
      (∃ n₀ : ℕ, n₀ ≠ 0 ∧ (n₀ : K') ∉ A.nonunits ∧ z₂ ^ n₀ = 1) ∧
      ∀ (ω : K') (n : ℕ), n ≠ 0 → (n : K') ∉ A.nonunits → ω ^ n = 1 → (∀ t ∈ U, t ω = ω) →
        ∃ b : ℕ, ∃ y : K', (∀ t ∈ U, t y = y) ∧ ω = z₂ ^ b * y ^ ℓ := by
    by_cases hr : ∃ (ω₀ : K') (n₀ : ℕ), n₀ ≠ 0 ∧ (n₀ : K') ∉ A.nonunits ∧ ω₀ ^ n₀ = 1 ∧
        (∀ t ∈ U, t ω₀ = ω₀) ∧ ∀ y : K', (∀ t ∈ U, t y = y) → y ^ ℓ ≠ ω₀
    · obtain ⟨ω₀, n₀, hn₀, hn₀A, hω₀, hω₀U, hnot⟩ := hr
      have hω₀0 : ω₀ ≠ 0 := by rintro rfl; rw [zero_pow hn₀] at hω₀; exact zero_ne_one hω₀
      refine ⟨ω₀, hω₀0, hω₀U, ⟨n₀, hn₀, hn₀A, hω₀⟩, fun ω n hn hnA hωn hωU => ?_⟩
      have hnK : ∀ m : ℕ, (m : K') ∉ A.nonunits → (m : K') ≠ 0 := fun m hm h0 => hm (by
        rw [h0, ValuationSubring.mem_nonunits_iff, map_zero]
        exact zero_lt_one)
      exact exists_eq_pow_mul_pow_of_pow_eq_one U hℓ hn hn₀
        (by push_cast; exact mul_ne_zero (hnK n hnA) (hnK n₀ hn₀A)) hωn hω₀ hωU hω₀U hnot
    · push Not at hr
      refine ⟨1, one_ne_zero, hfix1, ⟨1, one_ne_zero, by
        rw [Nat.cast_one, ValuationSubring.mem_nonunits_iff, map_one]
        exact lt_irrefl 1, one_pow 1⟩, fun ω n hn hnA hωn hωU => ?_⟩
      obtain ⟨y, hyU, hy⟩ := hr ω n hn hnA hωn hωU
      exact ⟨0, y, hyU, by rw [pow_zero, one_mul, hy]⟩
  refine ⟨z₁, z₂, hz₁0, hz₂0, hz₁U, hz₂U, hz₂1, fun z hz0 hzU => ?_⟩
  obtain ⟨a, y₁, hy₁0, hy₁U, hwz⟩ := hval z hz0 hzU
  set u := z / (z₁ ^ a * y₁ ^ ℓ) with hudef
  have hden0 : z₁ ^ a * y₁ ^ ℓ ≠ 0 := mul_ne_zero (pow_ne_zero _ hz₁0) (pow_ne_zero _ hy₁0)
  have huU : ∀ t ∈ U, t u = u := fun t ht => by
    rw [hudef, map_div₀, map_mul, map_pow, map_pow, hzU t ht, hz₁U t ht, hy₁U t ht]
  have hu1 : w u = 1 := by
    rw [hudef, map_div₀, map_mul, map_pow, map_pow, hwz]
    exact div_self (mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr hz₁0))
      (pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr hy₁0)))
  obtain ⟨ω, n, hn, hnA, hωn, hωU, hsub⟩ := exists_rootOfUnity_fixed F A hA U hUD huU hu1
  have hω0 : ω ≠ 0 := by rintro rfl; rw [zero_pow hn] at hωn; exact zero_ne_one hωn
  have hwω : w ω = 1 := by
    have h1 : w ω ^ n = 1 ^ n := by rw [← map_pow, hωn, map_one, one_pow]
    exact (pow_left_inj₀ zero_le zero_le hn).mp h1
  set x := u / ω with hxdef
  have hxU : ∀ t ∈ U, t x = x := fun t ht => by rw [hxdef, map_div₀, huU t ht, hωU t ht]
  have hx1 : w (x - 1) < 1 := by
    have : x - 1 = (u - ω) / ω := by rw [hxdef, sub_div, div_self hω0]
    rw [this, map_div₀, hwω, div_one]
    exact hsub
  obtain ⟨y₂, hy₂, hy₂U⟩ := exists_pow_eq_fixed A U hUD hℓ.ne_zero hℓA hζ hUζ hxU hx1
  obtain ⟨b, y₃, hy₃U, hωb⟩ := hroot ω n hn hnA hωn hωU
  refine ⟨a, b, y₁ * y₂ * y₃, fun t ht => by rw [map_mul, map_mul, hy₁U t ht, hy₂U t ht,
    hy₃U t ht], ?_⟩
  have hz : z = z₁ ^ a * y₁ ^ ℓ * ω * x := by
    rw [hxdef, hudef]
    field_simp
  rw [hz, ← hy₂, hωb]
  ring

-- For a prime `ℓ` that is a unit of a nontrivial `A`, every homomorphism to `ZMod ℓ` with open
-- kernel from a closed subgroup of the decomposition group of `A` that fixes a primitive `ℓ`-th
-- root of unity is a combination of two Kummer characters.
theorem exists_kummer_basis (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤) (U : Subgroup Gal(K'/K))
    (hUc : IsClosed (U : Set Gal(K'/K))) (hUD : U ≤ A.decompositionSubgroup K) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓA : (ℓ : K') ∉ A.nonunits) {ζ : K'} (hζ : IsPrimitiveRoot ζ ℓ)
    (hUζ : ∀ t ∈ U, t ζ = ζ) :
    have : NeZero ℓ := ⟨hℓ.ne_zero⟩
    ∃ (β₁ β₂ : K') (hβ₁ : β₁ ≠ 0) (hβ₂ : β₂ ≠ 0)
      (hU₁ : ∀ u : U, U.subtype u (β₁ ^ ℓ) = β₁ ^ ℓ)
      (hU₂ : ∀ u : U, U.subtype u (β₂ ^ ℓ) = β₂ ^ ℓ),
      (∃ n : ℕ, n ≠ 0 ∧ (n : K') ∉ A.nonunits ∧ β₂ ^ (ℓ * n) = 1) ∧
      ∀ ψ : U →* Multiplicative (ZMod ℓ), IsOpen (ψ.ker : Set U) → ∃ a b : ZMod ℓ, ∀ u,
        Multiplicative.toAdd (ψ u) =
          a * Multiplicative.toAdd (kummerChar U.subtype hζ (fun u => hUζ _ u.2) hβ₁ hU₁ u) +
          b * Multiplicative.toAdd (kummerChar U.subtype hζ (fun u => hUζ _ u.2) hβ₂ hU₂ u) := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have hℓK : (ℓ : K') ≠ 0 := fun h => hℓA (by
    rw [h, ValuationSubring.mem_nonunits_iff, map_zero]
    exact zero_lt_one)
  have : NeZero (ℓ : K') := ⟨hℓK⟩
  have hSζ : ∀ u : U, U.subtype u ζ = ζ := fun u => hUζ _ u.2
  obtain ⟨z₁, z₂, hz₁0, hz₂0, hz₁U, hz₂U, hz₂1, hgen⟩ := exists_two_generators F A hA U hUD hℓ
    hℓA hζ hUζ
  obtain ⟨β₁, hβ₁⟩ := IsSepClosed.exists_pow_nat_eq z₁ ℓ
  obtain ⟨β₂, hβ₂⟩ := IsSepClosed.exists_pow_nat_eq z₂ ℓ
  have hβ₁0 : β₁ ≠ 0 := by rintro rfl; rw [zero_pow hℓ.ne_zero] at hβ₁; exact hz₁0 hβ₁.symm
  have hβ₂0 : β₂ ≠ 0 := by rintro rfl; rw [zero_pow hℓ.ne_zero] at hβ₂; exact hz₂0 hβ₂.symm
  have hSβ₁ : ∀ u : U, U.subtype u (β₁ ^ ℓ) = β₁ ^ ℓ := fun u => by rw [hβ₁]; exact hz₁U _ u.2
  have hSβ₂ : ∀ u : U, U.subtype u (β₂ ^ ℓ) = β₂ ^ ℓ := fun u => by rw [hβ₂]; exact hz₂U _ u.2
  refine ⟨β₁, β₂, hβ₁0, hβ₂0, hSβ₁, hSβ₂, ?_, fun ψ hψ => ?_⟩
  · obtain ⟨n, hn, hnA, hn1⟩ := hz₂1
    exact ⟨n, hn, hnA, by rw [pow_mul, hβ₂, hn1]⟩
  set ψ₁ := kummerChar U.subtype hζ hSζ hβ₁0 hSβ₁
  set ψ₂ := kummerChar U.subtype hζ hSζ hβ₂0 hSβ₂
  by_cases htriv : ∀ u, ψ u = 1
  · exact ⟨0, 0, fun u => by simp [htriv u]⟩
  push Not at htriv
  obtain ⟨g', hg'⟩ := htriv
  obtain ⟨α, hα0, hαU, hαk, η, hηℓ, hη1, hgα⟩ :=
    exists_kummer_generator hℓ hℓK U hUc hζ hUζ ψ hψ hg'
  have hSα : ∀ u : U, U.subtype u (α ^ ℓ) = α ^ ℓ := fun u => hαU _ u.2
  set κ := kummerChar U.subtype hζ hSζ hα0 hSα
  have hle : ψ.ker ≤ κ.ker := fun u hu => by
    rw [MonoidHom.mem_ker] at hu ⊢
    rw [kummerChar_eq_one_iff]
    exact hαk _ hu
  have hκg : κ g' ≠ 1 := by
    rw [Ne, kummerChar_eq_one_iff]
    change ((g' : U) : Gal(K'/K)) α ≠ α
    rw [hgα]
    intro h
    exact hη1 (mul_right_cancel₀ hα0 (h.trans (one_mul α).symm))
  obtain ⟨c, hc⟩ := toAdd_eq_mul_of_ker_le ψ κ hg' hκg hle
  -- `α ^ ℓ = z₁ ^ a * z₂ ^ b * y ^ ℓ`
  obtain ⟨a, b, y, hyU, hαy⟩ := hgen (α ^ ℓ) (pow_ne_zero _ hα0) hαU
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hℓ.ne_zero, mul_zero] at hαy
    exact pow_ne_zero _ hα0 hαy
  have hden0 : β₁ ^ a * β₂ ^ b * y ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hβ₁0) (pow_ne_zero _ hβ₂0)) hy0
  obtain ⟨m, -, hm⟩ := hζ.eq_pow_of_pow_eq_one (show (α / (β₁ ^ a * β₂ ^ b * y)) ^ ℓ = 1 by
    rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm a, mul_comm b, pow_mul,
      pow_mul, hβ₁, hβ₂, ← hαy, div_self (pow_ne_zero _ hα0)])
  have hαe : α = ζ ^ m * (β₁ ^ a * β₂ ^ b * y) := by rw [hm, div_mul_cancel₀ _ hden0]
  have hκ : ∀ u, κ u = ψ₁ u ^ a * ψ₂ u ^ b := fun u => by
    apply zmodChar_injective hζ
    apply mul_right_cancel₀ hα0
    rw [← apply_eq_zmodChar_kummerChar_mul]
    conv_lhs => rw [hαe]
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hSζ,
      apply_eq_zmodChar_kummerChar_mul U.subtype hζ hSζ hβ₁0 hSβ₁,
      apply_eq_zmodChar_kummerChar_mul U.subtype hζ hSζ hβ₂0 hSβ₂,
      (hyU _ u.2 : U.subtype u y = y), map_mul, map_pow,
      map_pow]
    conv_rhs => rw [hαe]
    ring
  refine ⟨c * a, c * b, fun u => ?_⟩
  rw [hc u, hκ u, toAdd_mul, toAdd_pow, toAdd_pow, nsmul_eq_mul, nsmul_eq_mul]
  ring

-- For an odd prime `ℓ` that is a unit of a nontrivial `A`, a closed subgroup of the decomposition
-- group of `A` fixing a primitive `ℓ`-th root of unity is transfer rigid at `ℓ`.
private theorem isTransferRigid_of_le_decompositionSubgroup (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤)
    (T : Subgroup Gal(K'/K)) (hTc : IsClosed (T : Set Gal(K'/K)))
    (hTD : T ≤ A.decompositionSubgroup K) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hℓA : (ℓ : K') ∉ A.nonunits) {ζ : K'} (hζ : IsPrimitiveRoot ζ ℓ)
    (hTζ : ∀ t ∈ T, t ζ = ζ) : IsTransferRigid ℓ T := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have hℓK : (ℓ : K') ≠ 0 := fun h => hℓA (by
    rw [h, ValuationSubring.mem_nonunits_iff, map_zero]
    exact zero_lt_one)
  have : NeZero (ℓ : K') := ⟨hℓK⟩
  refine isTransferRigid_of_span hℓ hℓ2 fun χ hχ g hg => ?_
  set U' : Subgroup Gal(K'/K) := χ.ker.map T.subtype with hU'def
  let e : χ.ker ≃* U' := Subgroup.equivMapOfInjective χ.ker T.subtype Subtype.val_injective
  have he : ∀ u, ((e u : U') : Gal(K'/K)) = ((u : T) : Gal(K'/K)) := fun u => rfl
  have : CompactSpace T := isCompact_iff_compactSpace.mp hTc.isCompact
  have hkc : IsClosed (χ.ker : Set T) := Subgroup.isClosed_of_isOpen _ hχ
  have : CompactSpace χ.ker := isCompact_iff_compactSpace.mp hkc.isCompact
  have hec : Continuous e :=
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ : Continuous fun u => _)
  let eh : χ.ker ≃ₜ U' := hec.homeoOfEquivCompactToT2 (f := e.toEquiv)
  have hU'c : IsClosed (U' : Set Gal(K'/K)) := by
    rw [hU'def, Subgroup.coe_map]
    exact hTc.isClosedEmbedding_subtypeVal.isClosedMap _ hkc
  have hU'T : U' ≤ T := fun x hx => by
    obtain ⟨u, -, rfl⟩ := Subgroup.mem_map.mp hx
    exact u.2
  have hU'ζ : ∀ t ∈ U', t ζ = ζ := fun t ht => hTζ t (hU'T ht)
  obtain ⟨β₁, β₂, hβ₁0, hβ₂0, hSβ₁, hSβ₂, -, hspan⟩ := exists_kummer_basis F A hA U' hU'c
    (hU'T.trans hTD) hℓ hℓA hζ hU'ζ
  refine ⟨(kummerChar U'.subtype hζ (fun u => hU'ζ _ u.2) hβ₁0 hSβ₁).comp e.toMonoidHom,
    (kummerChar U'.subtype hζ (fun u => hU'ζ _ u.2) hβ₂0 hSβ₂).comp e.toMonoidHom,
    fun ψ hψ => ?_⟩
  let ψ' : U' →* Multiplicative (ZMod ℓ) := ψ.comp e.symm.toMonoidHom
  have hψ'o : IsOpen (ψ'.ker : Set U') := hψ.preimage eh.symm.continuous
  obtain ⟨a, b, hab⟩ := hspan ψ' hψ'o
  refine ⟨a, b, fun u => ?_⟩
  have := hab (e u)
  simpa [ψ'] using this

private theorem natCast_mul_not_mem_nonunits (A : ValuationSubring K') {m n : ℕ}
    (hm : (m : K') ∉ A.nonunits) (hn : (n : K') ∉ A.nonunits) :
    ((m * n : ℕ) : K') ∉ A.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, not_lt] at hm hn ⊢
  rw [Nat.cast_mul, map_mul]
  exact one_le_mul hm hn

-- For a nontrivial `A`, `ℓ ≠ 0` a unit of `A` and `r ^ ℓ` a uniformizer of `A ∩ K`, every `ζ` with
-- `ζ ^ ℓ = 1` has an element of the decomposition group of `A` that fixes the roots of unity of
-- order a unit of `A` and maps `r` to `ζ * r`.
theorem exists_mem_inertia_apply_eq_mul (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤)
    {ℓ : ℕ} (hℓ0 : ℓ ≠ 0) (hℓA : (ℓ : K') ∉ A.nonunits) (π₀ : A.comap (algebraMap K K'))
    (hπ₀ : Irreducible π₀) {r : K'} (hr : r ^ ℓ = algebraMap K K' π₀) {ζ : K'}
    (hζ : ζ ^ ℓ = 1) :
    ∃ s ∈ A.decompositionSubgroup K, (∀ (ω : K') (n : ℕ), n ≠ 0 → (n : K') ∉ A.nonunits →
      ω ^ n = 1 → s ω = ω) ∧ s r = ζ * r := by
  classical
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  let J := {N : ℕ // N ≠ 0 ∧ (N : K') ∉ A.nonunits}
  let Y : J → Set Gal(K'/K) := fun N =>
    {g | g ∈ A.decompositionSubgroup K ∧ (∀ ω : K', ω ^ N.1 = 1 → g ω = ω) ∧ g r = ζ * r}
  have hYc : ∀ N, IsClosed (Y N) := fun N => by
    have : Y N = (A.decompositionSubgroup K : Set Gal(K'/K)) ∩
        (⋂ ω ∈ {ω : K' | ω ^ N.1 = 1}, {g : Gal(K'/K) | g ω ∈ ({ω} : Set K')}) ∩
        {g | g r ∈ ({ζ * r} : Set K')} := by
      ext g
      simp [Y, and_assoc]
    rw [this]
    exact ((isClosed_decompositionSubgroup A).inter
      (isClosed_biInter fun ω _ => isClosed_setOf_apply_mem _ _)).inter
      (isClosed_setOf_apply_mem _ _)
  have hYne : ∀ N, (Y N).Nonempty := fun N => by
    have hNK : (N.1 : K') ≠ 0 := fun h => N.2.2 (by
      rw [h, ValuationSubring.mem_nonunits_iff, map_zero]
      exact zero_lt_one)
    have : NeZero (N.1 : K') := ⟨hNK⟩
    obtain ⟨ϖ, hϖ⟩ := IsSepClosed.exists_pow_nat_eq r N.1
    obtain ⟨ζ', hζ'⟩ := IsSepClosed.exists_pow_nat_eq ζ N.1
    have hM : N.1 * ℓ ≠ 0 := mul_ne_zero N.2.1 hℓ0
    have hMA : ((N.1 * ℓ : ℕ) : K') ∉ A.nonunits := natCast_mul_not_mem_nonunits A N.2.2 hℓA
    have hϖM : ϖ ^ (N.1 * ℓ) = algebraMap K K' π₀ := by rw [pow_mul, hϖ, hr]
    have hζ'M : ζ' ^ (N.1 * ℓ) = 1 := by rw [pow_mul, hζ', hζ]
    obtain ⟨τ, hτD, hτμ, hτϖ⟩ := exists_mem_decompositionSubgroup_apply_eq_mul_of_irreducible
      (F := F) A hA hM hMA π₀ hπ₀ hϖM ζ' hζ'M
    refine ⟨τ, hτD, fun ω hω => hτμ ω (by rw [pow_mul, hω, one_pow]), ?_⟩
    rw [← hϖ, map_pow, hτϖ, mul_pow, hζ']
  have hdir : Directed (· ⊇ ·) Y := fun N₁ N₂ =>
    ⟨⟨N₁.1 * N₂.1, mul_ne_zero N₁.2.1 N₂.2.1, natCast_mul_not_mem_nonunits A N₁.2.2 N₂.2.2⟩,
      fun g hg => ⟨hg.1, fun ω hω => hg.2.1 ω (show ω ^ (N₁.1 * N₂.1) = 1 by
        rw [pow_mul, hω, one_pow]), hg.2.2⟩,
      fun g hg => ⟨hg.1, fun ω hω => hg.2.1 ω (show ω ^ (N₁.1 * N₂.1) = 1 by
        rw [mul_comm, pow_mul, hω, one_pow]), hg.2.2⟩⟩
  have : Nonempty J := ⟨⟨ℓ, hℓ0, hℓA⟩⟩
  obtain ⟨s, hs⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed Y hdir
    hYne (fun N => (hYc N).isCompact) hYc
  rw [Set.mem_iInter] at hs
  exact ⟨s, (hs ⟨ℓ, hℓ0, hℓA⟩).1, fun ω n hn hnA hω => (hs ⟨n, hn, hnA⟩).2.1 ω hω,
    (hs ⟨ℓ, hℓ0, hℓA⟩).2.2⟩

-- For a nontrivial `A`, an automorphism over `K` of a finite subextension `N` of `K'` that
-- preserves `A ∩ N` is the restriction of an element of the decomposition group of `A`.
theorem exists_lift_mem_decompositionSubgroup (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤)
    (N : IntermediateField K K') [FiniteDimensional K N] (σ : N ≃ₐ[K] N)
    (hσ : ∀ x : N, ((σ x : N) : K') ∈ A ↔ (x : K') ∈ A) :
    ∃ t ∈ A.decompositionSubgroup K, ∀ x : N, t (x : K') = σ x := by
  set τ₀ : K' ≃ₐ[K] K' := σ.liftNormal K' with hτ₀def
  have hτ₀ : ∀ x : N, τ₀ (x : K') = ((σ x : N) : K') := fun x =>
    AlgEquiv.liftNormal_commutes σ K' x
  have hcomap : (τ₀ • A).comap (algebraMap N K') = A.comap (algebraMap N K') := by
    ext x
    rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap,
      ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    have hinv : τ₀⁻¹ (x : K') = ((σ⁻¹ x : N) : K') := by
      apply τ₀.injective
      rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hτ₀, ← AlgEquiv.mul_apply,
        mul_inv_cancel, AlgEquiv.one_apply]
    change τ₀⁻¹ (x : K') ∈ A ↔ (x : K') ∈ A
    rw [hinv, ← hσ (σ⁻¹ x), ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  let : Algebra (RatFunc F) N := ((algebraMap K N).comp (algebraMap (RatFunc F) K)).toAlgebra
  have : IsScalarTower (RatFunc F) K N := IsScalarTower.of_algebraMap_eq' rfl
  have : FunctionField F N := Module.Finite.trans K N
  let : Algebra F N := ((algebraMap (RatFunc F) N).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) N := IsScalarTower.of_algebraMap_eq' rfl
  have hBW : A.comap (algebraMap N K') ≠ ⊤ := comap_ne_top_of_ne_top A hA
  have : IsDiscreteValuationRing ((τ₀ • A).comap (algebraMap N K')) := by
    rw [hcomap]
    exact (inferInstance : IsDiscreteValuationRing
      (placeOfValuationSubring (F := F) _ hBW).toValuationSubring)
  have : IsSepClosure N K' :=
    ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K N K'⟩
  obtain ⟨h', hh'⟩ := exists_smul_eq_of_comap_eq (E := N) (τ₀ • A) A hcomap
  have hh'N : ∀ x : N, h' (x : K') = x := fun x => h'.commutes x
  refine ⟨h'.restrictScalars K * τ₀, ?_, fun x => ?_⟩
  · change (h'.restrictScalars K * τ₀) • A = A
    have e : ∀ B : ValuationSubring K', (h'.restrictScalars K) • B = h' • B := fun B => by
      ext y
      rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem,
        ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
      rfl
    rw [mul_smul, e, hh']
  · change h' (τ₀ (x : K')) = σ x
    rw [hτ₀, hh'N]

-- A Frobenius-like element. For a prime `ℓ` that is a unit of a nontrivial valuation subring `A`
-- and a primitive `ℓ`-th root of unity `ζ`, some element of the decomposition group of `A` fixes
-- `ζ` and moves some root of unity of `ℓ`-power order.
private theorem exists_frobenius_like (F : Type*) [Field F] [Finite F] [Algebra (RatFunc F) K]
    [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓA : (ℓ : K') ∉ A.nonunits) {ζ : K'} (hζ : IsPrimitiveRoot ζ ℓ) :
    ∃ (k : ℕ) (ε : K'), ε ^ (ℓ ^ k) = 1 ∧
      ∃ t ∈ A.decompositionSubgroup K, t ζ = ζ ∧ t ε ≠ ε := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨_, -⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F) (M := K)
  have hBv : A.comap (algebraMap K K') ≠ ⊤ := comap_ne_top_of_ne_top A hA
  set v := placeOfValuationSubring (F := F) (A.comap (algebraMap K K')) hBv with hv
  have : Module.Finite F v.ResidueField := IsCurveOver.finiteResidueField v
  have : Finite v.ResidueField := Module.finite_of_finite F
  set Q := Nat.card v.ResidueField with hQ
  have hQ1 : 1 < Q := Finite.one_lt_card
  set k := ℓ * Q with hk
  set n := ℓ ^ k with hn
  have hk0 : k ≠ 0 := mul_ne_zero hℓ.ne_zero (by omega)
  have hn0 : n ≠ 0 := pow_ne_zero _ hℓ.ne_zero
  have hnA : (n : K') ∉ A.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff, not_lt] at hℓA ⊢
    rw [hn, Nat.cast_pow, map_pow]
    exact one_le_pow₀ hℓA
  have hnK : (n : K') ≠ 0 := fun h => hnA (by
    rw [h, ValuationSubring.mem_nonunits_iff, map_zero]
    exact zero_lt_one)
  have : NeZero (n : K') := ⟨hnK⟩
  have hnKK : (n : K) ≠ 0 := fun h => hnK (by rw [← map_natCast (algebraMap K K'), h, map_zero])
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K' n
  -- the cyclotomic field `N`
  set P : Polynomial K := Polynomial.X ^ n - Polynomial.C 1 with hP
  have hPsep : P.Separable := Polynomial.separable_X_pow_sub_C 1 hnKK one_ne_zero
  have hsplit : (P.map (algebraMap K K')).Splits := IsSepClosed.splits_codomain P hPsep
  set N : IntermediateField K K' := IntermediateField.adjoin K (P.rootSet K') with hN
  have : Polynomial.IsSplittingField K N P :=
    IntermediateField.adjoin_rootSet_isSplittingField hsplit
  have : FiniteDimensional K N := Polynomial.IsSplittingField.finiteDimensional N P
  have : Normal K N := Normal.of_isSplittingField P
  have : Algebra.IsSeparable K N := Algebra.isSeparable_tower_bot_of_isSeparable K N K'
  have : IsGalois K N := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  have hroots : ∀ y : K', y ∈ P.rootSet K' ↔ y ^ n = 1 := by
    intro y
    rw [Polynomial.mem_rootSet_of_ne hPsep.ne_zero, hP, map_sub, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, map_one, sub_eq_zero]
  have hμN : ∀ y : K', y ^ n = 1 → y ∈ N := fun y hy =>
    IntermediateField.subset_adjoin K _ ((hroots y).mpr hy)
  have hζn : ζ ^ n = 1 := by
    rw [hn, show k = (k - 1) + 1 by omega, pow_succ, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  set ξ' : N := ⟨ξ, hμN ξ hξ.pow_eq_one⟩ with hξ'
  set ζ' : N := ⟨ζ, hμN ζ hζn⟩ with hζ'
  -- `N` as a global function field and the place `W = A ∩ N`
  let : Algebra (RatFunc F) N := ((algebraMap K N).comp (algebraMap (RatFunc F) K)).toAlgebra
  have : IsScalarTower (RatFunc F) K N := IsScalarTower.of_algebraMap_eq' rfl
  have : FunctionField F N := Module.Finite.trans K N
  let : Algebra F N := ((algebraMap (RatFunc F) N).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) N := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower F K N := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap K N (algebraMap (RatFunc F) K (algebraMap F (RatFunc F) x)) =
      algebraMap (RatFunc F) N (algebraMap F (RatFunc F) x)
    rfl
  obtain ⟨_, -⟩ := isCurveOver_and_nonempty_place_of_functionField (F := F) (M := N)
  have hBW : A.comap (algebraMap N K') ≠ ⊤ := comap_ne_top_of_ne_top A hA
  set W := placeOfValuationSubring (F := F) (A.comap (algebraMap N K')) hBW with hW
  have hWv : W.restrict K = v := by
    apply Place.ext
    ext x
    rfl
  -- `f(W) > ℓ`
  have : Module.Finite F W.ResidueField := IsCurveOver.finiteResidueField W
  have : Finite W.ResidueField := Module.finite_of_finite F
  have : Fintype W.ResidueField := Fintype.ofFinite _
  have : Module.Finite F (W.restrict K).ResidueField := IsCurveOver.finiteResidueField _
  have : Finite (W.restrict K).ResidueField := Module.finite_of_finite F
  have : Fintype (W.restrict K).ResidueField := Fintype.ofFinite _
  have hcardW : Fintype.card W.ResidueField =
      Fintype.card (W.restrict K).ResidueField ^ W.inertiaDeg K := Module.card_eq_pow_finrank
  have hQ' : Fintype.card (W.restrict K).ResidueField = Q := by
    rw [Fintype.card_eq_nat_card, hQ]
    exact congrArg (fun u : Place F K => Nat.card u.ResidueField) hWv
  have hℓW : (ℓ : N) ∉ W.toValuationSubring.nonunits := by
    intro h
    apply hℓA
    have := (mem_nonunits_comap_iff (algebraMap N K') A (ℓ : N)).mp h
    simpa using this
  have hξW : (ξ' : N) ∈ W.toValuationSubring :=
    mem_valuationSubring_of_pow_eq_one _ hn0 (Subtype.ext (by simpa [hξ'] using hξ.pow_eq_one))
  set ρ := IsLocalRing.residue W.toValuationSubring ⟨ξ', hξW⟩ with hρ
  have hρn : ρ ^ n = 1 := by
    rw [hρ, ← map_pow, ← map_one (IsLocalRing.residue W.toValuationSubring)]
    congr 1
    exact Subtype.ext (Subtype.ext (by simpa [hξ'] using hξ.pow_eq_one))
  have hρ0 : ρ ≠ 0 := fun h => by
    rw [h, zero_pow hn0] at hρn
    exact zero_ne_one hρn
  have hρnot : ¬ ρ ^ ℓ ^ (k - 1) = 1 := by
    intro h
    set y : W.toValuationSubring := ⟨ξ', hξW⟩ ^ ℓ ^ (k - 1)
    have hyℓ : y ^ ℓ = 1 := Subtype.ext (Subtype.ext (by
      simp only [y, SubmonoidClass.coe_pow, OneMemClass.coe_one]
      rw [← pow_mul, ← pow_succ, show k - 1 + 1 = k by omega]
      simpa [hξ'] using hξ.pow_eq_one))
    have hres : IsLocalRing.residue _ y = IsLocalRing.residue _ 1 := by
      rw [map_one, map_pow, ← hρ, h]
    have := eq_of_pow_eq_one_of_residue_eq hℓ.ne_zero hℓW hyℓ (one_pow ℓ) hres
    have h2 : ξ ^ ℓ ^ (k - 1) = 1 := by
      have := congrArg (fun z : W.toValuationSubring => ((z : N) : K')) this
      simpa [y, hξ'] using this
    exact hξ.pow_ne_one_of_pos_of_lt (pow_ne_zero _ hℓ.ne_zero)
      (Nat.pow_lt_pow_right hℓ.one_lt (by omega)) h2
  have hρord : orderOf ρ = n := by
    rw [hn, show k = (k - 1) + 1 by omega]
    exact orderOf_eq_prime_pow hρnot (by rw [show k - 1 + 1 = k by omega]; exact hρn)
  have hdvd : n ∣ Fintype.card W.ResidueField - 1 := by
    rw [← hρord]
    exact orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one ρ hρ0)
  have hcard1 : 1 < Fintype.card W.ResidueField := Fintype.one_lt_card
  have hlt : n < Q ^ W.inertiaDeg K := by
    have := Nat.le_of_dvd (by omega) hdvd
    rw [hcardW, hQ'] at this
    omega
  have hQn : Q ^ ℓ ≤ n := by
    calc Q ^ ℓ ≤ (ℓ ^ Q) ^ ℓ := Nat.pow_le_pow_left (Nat.lt_pow_self hℓ.one_lt).le _
      _ = n := by rw [hn, hk, ← pow_mul, mul_comm]
  have hf : ℓ < W.inertiaDeg K := (Nat.pow_lt_pow_iff_right (by omega)).mp (hQn.trans_lt hlt)
  -- the decomposition group of `W` has more than `ℓ` elements
  set D := W.toValuationSubring.decompositionSubgroup K with hD
  have hcard := card_stabilizer_eq_ramificationIndex_mul_inertiaDeg (F₀ := F) (K := K) W
  have he := W.ramificationIndex_pos (F := K)
  have hDcard : ℓ < Fintype.card D := by
    rw [← Nat.card_eq_fintype_card]
    change ℓ < Nat.card (MulAction.stabilizer (N ≃ₐ[K] N) W.toValuationSubring)
    rw [hcard]
    nlinarith
  -- two elements of `D` with the same action on `ζ`
  have hmaps : ∀ σ : D, (σ : N ≃ₐ[K] N) ζ' ∈ Polynomial.nthRootsFinset ℓ (1 : N) := by
    intro σ
    rw [Polynomial.mem_nthRootsFinset hℓ.pos, ← map_pow]
    have : ζ' ^ ℓ = 1 := Subtype.ext (by simpa [hζ'] using hζ.pow_eq_one)
    rw [this, map_one]
  have hζ'prim : IsPrimitiveRoot ζ' ℓ :=
    IsPrimitiveRoot.of_map_of_injective (f := N.val) hζ N.val.injective
  have hcardR := hζ'prim.card_nthRootsFinset
  obtain ⟨σ₁, σ₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun σ : D => (⟨_, hmaps σ⟩ : Polynomial.nthRootsFinset ℓ (1 : N)))
    (by rw [Fintype.card_coe, hcardR]; exact hDcard)
  set σ : N ≃ₐ[K] N := (σ₁ : N ≃ₐ[K] N)⁻¹ * σ₂ with hσdef
  have hσD : σ ∈ D := D.mul_mem (D.inv_mem σ₁.2) σ₂.2
  have hσζ : σ ζ' = ζ' := by
    have h1 : (σ₁ : N ≃ₐ[K] N) ζ' = (σ₂ : N ≃ₐ[K] N) ζ' := congrArg Subtype.val heq
    rw [hσdef, AlgEquiv.mul_apply, ← h1, ← AlgEquiv.mul_apply, inv_mul_cancel,
      AlgEquiv.one_apply]
  have hσ1 : σ ≠ 1 := by
    intro h
    apply hne
    apply Subtype.ext
    have := congrArg ((σ₁ : N ≃ₐ[K] N) * ·) h
    simpa [hσdef] using this.symm
  -- so `σ` moves `ξ'`
  have hσξ : σ ξ' ≠ ξ' := by
    intro h
    apply hσ1
    have hcomp : N.val.comp σ.toAlgHom = N.val.comp (1 : N ≃ₐ[K] N).toAlgHom := by
      refine IntermediateField.adjoin_algHom_ext K fun y hy => ?_
      have hy' := (hroots y).mp hy
      have hyN : y ∈ N := IntermediateField.subset_adjoin K _ hy
      obtain ⟨j, -, hj⟩ := hξ.eq_pow_of_pow_eq_one hy'
      have hyeq : (⟨y, hyN⟩ : N) = ξ' ^ j := Subtype.ext (by simp [hξ', ← hj])
      change ((σ ⟨y, hyN⟩ : N) : K') = ((⟨y, hyN⟩ : N) : K')
      rw [hyeq, map_pow, h]
    ext x
    exact congrArg (fun φ : N →ₐ[K] K' => φ x) hcomp
  -- lift `σ` to the decomposition group of `A`
  obtain ⟨t, htD, ht⟩ := exists_lift_mem_decompositionSubgroup F A hA N σ fun x =>
    (W.toValuationSubring.subMulAction K).smul_mem_iff'
      (⟨σ, hσD⟩ : W.toValuationSubring.decompositionSubgroup K)
  refine ⟨k, ξ, hξ.pow_eq_one, t, htD, ?_, ?_⟩
  · change t (ζ' : K') = ζ
    rw [ht, hσζ]
  · change t (ξ' : K') ≠ ξ
    rw [ht]
    exact fun h' => hσξ (Subtype.ext h')

-- Local side. For a nontrivial `A` and an odd prime `ℓ` different from the characteristic, the
-- decomposition group of `A` contains a closed subgroup of local type at `ℓ` with a nontrivial
-- element of the inertia group of `A`.
theorem exists_isLocalType_le_decompositionSubgroup (F : Type*) [Field F] [Finite F]
    [Algebra (RatFunc F) K] [FunctionField F K] (A : ValuationSubring K') (hA : A ≠ ⊤) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hℓp : ℓ ≠ ringChar F) :
    ∃ T : Subgroup Gal(K'/K), T ≤ A.decompositionSubgroup K ∧
      IsClosed (T : Set Gal(K'/K)) ∧ IsLocalType ℓ T ∧
      ∃ s ∈ T, s ∈ A.inertiaSubgroupIn K ∧ s ≠ 1 := by
  classical
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have : IsSepClosed K' := IsSepClosure.sep_closed K
  have : Algebra.IsAlgebraic K K' := Algebra.IsSeparable.isAlgebraic K K'
  set p := ringChar F with hpdef
  have hp : p.Prime := CharP.char_is_prime F p
  have : CharP (RatFunc F) p :=
    charP_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap (RatFunc F) K).injective p
  have : CharP K' p := charP_of_injective_algebraMap (algebraMap K K').injective p
  have hpℓ : ¬ p ∣ ℓ := fun hd => hℓp ((Nat.prime_dvd_prime_iff_eq hp hℓ).mp hd).symm
  have hℓA : (ℓ : K') ∉ A.nonunits := natCast_not_mem_nonunits A hp hpℓ
  have hℓK : (ℓ : K') ≠ 0 := fun h => hℓA (by
    rw [h, ValuationSubring.mem_nonunits_iff, map_zero]
    exact zero_lt_one)
  have : NeZero (ℓ : K') := ⟨hℓK⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K' ℓ
  have hζ1 : ζ ≠ 1 := hζ.ne_one hℓ.one_lt
  -- a uniformizer `π₀` and an `ℓ`-th root `r` of it
  let : Algebra F K := ((algebraMap (RatFunc F) K).comp (algebraMap F (RatFunc F))).toAlgebra
  have : IsScalarTower F (RatFunc F) K := IsScalarTower.of_algebraMap_eq' rfl
  have hBv : A.comap (algebraMap K K') ≠ ⊤ := comap_ne_top_of_ne_top A hA
  obtain ⟨π₀, hπ₀⟩ := IsDiscreteValuationRing.exists_irreducible
    (placeOfValuationSubring (F := F) (A.comap (algebraMap K K')) hBv).toValuationSubring
  obtain ⟨r, hr⟩ := IsSepClosed.exists_pow_nat_eq (algebraMap K K' π₀) ℓ
  have hπ0 : (π₀ : K) ≠ 0 := by simpa [ne_eq, ZeroMemClass.coe_eq_zero] using hπ₀.ne_zero
  have hr0 : r ≠ 0 := by
    rintro rfl
    rw [zero_pow hℓ.ne_zero] at hr
    exact hπ0 ((map_eq_zero_iff _ (algebraMap K K').injective).mp hr.symm)
  -- the inertia element `s₁` and the Frobenius-like `t'`
  obtain ⟨s₁, hs₁D, hs₁μ, hs₁r⟩ :=
    exists_mem_inertia_apply_eq_mul F A hA hℓ.ne_zero hℓA π₀ hπ₀ hr hζ.pow_eq_one
  obtain ⟨k, ε₀, hε₀, t', ht'D, ht'ζ, ht'ε₀⟩ := exists_frobenius_like (K := K) F A hA hℓ hℓA hζ
  -- `H₀ = D_A ∩ Fix ζ`
  set H₀ : Subgroup Gal(K'/K) :=
    A.decompositionSubgroup K ⊓ MulAction.stabilizer Gal(K'/K) ζ with hH₀
  have hmemH₀ : ∀ g, g ∈ H₀ ↔ g ∈ A.decompositionSubgroup K ∧ g ζ = ζ := fun g => Iff.rfl
  have hH₀c : IsClosed (H₀ : Set Gal(K'/K)) := by
    have : (H₀ : Set Gal(K'/K)) = (A.decompositionSubgroup K : Set Gal(K'/K)) ∩
        {g | g ζ ∈ ({ζ} : Set K')} := by
      ext g
      simp [hmemH₀]
    rw [this]
    exact (isClosed_decompositionSubgroup A).inter (isClosed_setOf_apply_mem _ _)
  have hℓkA : ((ℓ ^ k : ℕ) : K') ∉ A.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff, not_lt] at hℓA ⊢
    rw [Nat.cast_pow, map_pow]
    exact one_le_pow₀ hℓA
  have hs₁H : s₁ ∈ H₀ := (hmemH₀ s₁).mpr ⟨hs₁D, hs₁μ ζ ℓ hℓ.ne_zero hℓA hζ.pow_eq_one⟩
  -- the root of unity `ε` with `ε ^ ℓ` fixed by `H₀` but `ε` not
  set e : ℕ → K' := fun i => ε₀ ^ (ℓ ^ (k - i)) with hedef
  have hex : ∃ i, ∃ h ∈ H₀, h (e i) ≠ e i :=
    ⟨k, t', (hmemH₀ t').mpr ⟨ht'D, ht'ζ⟩, by simpa [hedef] using ht'ε₀⟩
  obtain ⟨t'', ht''H, ht''ε⟩ := Nat.find_spec hex
  have hi₁k : Nat.find hex ≤ k :=
    Nat.find_min' hex ⟨t', (hmemH₀ t').mpr ⟨ht'D, ht'ζ⟩, by simpa [hedef] using ht'ε₀⟩
  have hi₁0 : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0] at ht''ε
    apply ht''ε
    simp [hedef, hε₀]
  have hω₀ : ∀ h ∈ H₀, h (e (Nat.find hex - 1)) = e (Nat.find hex - 1) := by
    intro h hh
    by_contra hne
    exact Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero hi₁0) one_pos) ⟨h, hh, hne⟩
  set ε := e (Nat.find hex) with hεdef
  have hεℓ : ε ^ ℓ = e (Nat.find hex - 1) := by
    change (ε₀ ^ (ℓ ^ (k - Nat.find hex))) ^ ℓ = ε₀ ^ (ℓ ^ (k - (Nat.find hex - 1)))
    rw [← pow_mul, ← pow_succ, show k - Nat.find hex + 1 = k - (Nat.find hex - 1) by omega]
  have hεk : ε ^ (ℓ ^ k) = 1 := by
    change (ε₀ ^ (ℓ ^ (k - Nat.find hex))) ^ (ℓ ^ k) = 1
    rw [← pow_mul, mul_comm, pow_mul, hε₀, one_pow]
  have hε0 : ε ≠ 0 := by
    rintro h0
    rw [h0, zero_pow (pow_ne_zero _ hℓ.ne_zero)] at hεk
    exact zero_ne_one hεk
  -- Kummer pairs on subgroups of `H₀`
  have hpair : ∀ S : Subgroup Gal(K'/K), S ≤ H₀ → ∃ f : S →* Multiplicative (ZMod ℓ × ZMod ℓ),
      IsOpen (f.ker : Set S) ∧ ∀ (x : S) (v : ZMod ℓ × ZMod ℓ), f x = Multiplicative.ofAdd v ↔
        ((x : Gal(K'/K)) r = ζ ^ v.1.val * r ∧ (x : Gal(K'/K)) ε = ζ ^ v.2.val * ε) := by
    intro S hS
    have hSζ : ∀ x : S, S.subtype x ζ = ζ := fun x => ((hmemH₀ _).mp (hS x.2)).2
    have hSr : ∀ x : S, S.subtype x (r ^ ℓ) = r ^ ℓ := fun x => by
      rw [hr]
      exact (x : Gal(K'/K)).commutes _
    have hSε : ∀ x : S, S.subtype x (ε ^ ℓ) = ε ^ ℓ := fun x => by
      rw [hεℓ]
      exact hω₀ _ (hS x.2)
    set κr := kummerChar S.subtype hζ hSζ hr0 hSr
    set κε := kummerChar S.subtype hζ hSζ hε0 hSε
    refine ⟨(MulEquiv.prodMultiplicative (ZMod ℓ) (ZMod ℓ)).symm.toMonoidHom.comp
      (κr.prod κε), ?_, fun x v => ?_⟩
    · have hsub : (κr.ker : Set S) ∩ κε.ker ⊆
          ((MulEquiv.prodMultiplicative (ZMod ℓ) (ZMod ℓ)).symm.toMonoidHom.comp
            (κr.prod κε)).ker := fun x ⟨h1, h2⟩ => by
        rw [SetLike.mem_coe, MonoidHom.mem_ker] at h1 h2 ⊢
        simp [h1, h2]
      have hcont : Continuous S.subtype := continuous_subtype_val
      refine Subgroup.isOpen_mono (H₁ := κr.ker ⊓ κε.ker) hsub ?_
      exact (isOpen_ker_kummerChar S.subtype hcont hζ hSζ hr0 hSr).inter
        (isOpen_ker_kummerChar S.subtype hcont hζ hSζ hε0 hSε)
    · have e1 : ∀ (α : K') (hα : α ≠ 0) (hSα : ∀ x : S, S.subtype x (α ^ ℓ) = α ^ ℓ)
          (a : ZMod ℓ), kummerChar S.subtype hζ hSζ hα hSα x = Multiplicative.ofAdd a ↔
            (x : Gal(K'/K)) α = ζ ^ a.val * α := by
        intro α hα hSα a
        rw [← (zmodChar_injective hζ).eq_iff, zmodChar_kummerChar, AddChar.toMonoidHom_apply,
          AddChar.zmodChar_apply, toAdd_ofAdd]
        change (x : Gal(K'/K)) α / α = ζ ^ a.val ↔ _
        rw [div_eq_iff hα]
      rw [← e1 r hr0 hSr, ← e1 ε hε0 hSε]
      simp only [MonoidHom.coe_comp, Function.comp_apply, MonoidHom.prod_apply,
        MulEquiv.coe_toMonoidHom]
      constructor
      · intro h
        have := congrArg (MulEquiv.prodMultiplicative (ZMod ℓ) (ZMod ℓ)) h
        simp only [MulEquiv.apply_symm_apply, Prod.ext_iff] at this
        exact ⟨this.1, this.2⟩
      · rintro ⟨h1, h2⟩
        apply (MulEquiv.prodMultiplicative (ZMod ℓ) (ZMod ℓ)).injective
        rw [MulEquiv.apply_symm_apply, h1, h2]
        rfl
  -- the closed conditions
  let X : Option (ZMod ℓ × ZMod ℓ) → Set Gal(K'/K) := fun i => match i with
    | none => {g | (∀ (ω : K') (n : ℕ), n ≠ 0 → (n : K') ∉ A.nonunits → ω ^ n = 1 →
        g ω = ω) ∧ g r = ζ * r}
    | some v => {g | g r = ζ ^ v.1.val * r ∧ g ε = ζ ^ v.2.val * ε}
  have hXc : ∀ i, IsClosed (X i) := by
    rintro (_ | v)
    · have : X none = (⋂ (ω : K') (n : ℕ) (_ : n ≠ 0 ∧ (n : K') ∉ A.nonunits ∧ ω ^ n = 1),
          {g : Gal(K'/K) | g ω ∈ ({ω} : Set K')}) ∩ {g | g r ∈ ({ζ * r} : Set K')} := by
        ext g
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h2⟩
          simp only [Set.mem_iInter]
          exact fun ω n hn => h1 ω n hn.1 hn.2.1 hn.2.2
        · rintro ⟨h1, h2⟩
          simp only [Set.mem_iInter] at h1
          exact ⟨fun ω n hn hnA hω => h1 ω n ⟨hn, hnA, hω⟩, h2⟩
      rw [this]
      exact (isClosed_iInter fun ω => isClosed_iInter fun n => isClosed_iInter fun _ =>
        isClosed_setOf_apply_mem _ _).inter (isClosed_setOf_apply_mem _ _)
    · have : X (some v) = {g : Gal(K'/K) | g r ∈ ({ζ ^ v.1.val * r} : Set K')} ∩
          {g | g ε ∈ ({ζ ^ v.2.val * ε} : Set K')} := by
        ext g
        simp [X]
      rw [this]
      exact (isClosed_setOf_apply_mem _ _).inter (isClosed_setOf_apply_mem _ _)
  -- `H₀` meets every condition
  have hεfix : ∀ g ∈ H₀, g ∈ A.inertiaSubgroupIn K → g ε = ε := fun g hg hgI =>
    (mem_inertiaSubgroupIn_iff_forall_pow_eq_one (F := F) A hA ((hmemH₀ g).mp hg).1).mp hgI ε
      (ℓ ^ k) (pow_ne_zero _ hℓ.ne_zero) hℓkA hεk
  have hH₀X : ∀ i, ((H₀ : Set Gal(K'/K)) ∩ X i).Nonempty := by
    obtain ⟨f₀, -, hf₀⟩ := hpair H₀ le_rfl
    have hf₀s : f₀ ⟨s₁, hs₁H⟩ = Multiplicative.ofAdd ((1 : ZMod ℓ), (0 : ZMod ℓ)) := by
      rw [hf₀]
      refine ⟨by rw [ZMod.val_one, pow_one]; exact hs₁r, by
        rw [ZMod.val_zero, pow_zero, one_mul]
        exact hs₁μ ε (ℓ ^ k) (pow_ne_zero _ hℓ.ne_zero) hℓkA hεk⟩
    set dc := Multiplicative.toAdd (f₀ ⟨t'', ht''H⟩) with hdc
    have hc : dc.2 ≠ 0 := by
      intro h0
      have := (hf₀ ⟨t'', ht''H⟩ dc).mp (by rw [hdc, ofAdd_toAdd])
      rw [h0, ZMod.val_zero, pow_zero, one_mul] at this
      exact ht''ε this.2
    rintro (_ | ⟨a, b⟩)
    · exact ⟨s₁, hs₁H, hs₁μ, hs₁r⟩
    · set m₂ : ZMod ℓ := b / dc.2
      set m₁ : ZMod ℓ := a - dc.1 * m₂
      set g : H₀ := ⟨s₁, hs₁H⟩ ^ m₁.val * ⟨t'', ht''H⟩ ^ m₂.val
      have hg : f₀ g = Multiplicative.ofAdd (a, b) := by
        apply Multiplicative.toAdd.injective
        simp only [g, map_mul, map_pow, toAdd_mul, toAdd_pow, hf₀s, ← hdc, toAdd_ofAdd]
        ext
        · simp [m₁, m₂]
          ring
        · simp [m₂, hc]
      exact ⟨g, g.2, (hf₀ g (a, b)).mp hg⟩
  -- a minimal closed subgroup
  obtain ⟨T, hTH, hTc, hTX, hTmin⟩ := exists_minimal_closed_subgroup X hXc H₀ hH₀c hH₀X
  obtain ⟨f, hfo, hf⟩ := hpair T hTH
  have hfsurj : Function.Surjective f := fun w => by
    obtain ⟨g, hgT, hgX⟩ := hTX (some (Multiplicative.toAdd w))
    exact ⟨⟨g, hgT⟩, by rw [← ofAdd_toAdd w, hf]; exact hgX⟩
  have hTD : T ≤ A.decompositionSubgroup K := fun g hg => ((hmemH₀ g).mp (hTH hg)).1
  have hTζ : ∀ t ∈ T, t ζ = ζ := fun g hg => ((hmemH₀ g).mp (hTH hg)).2
  have hYpow : ∀ y ∈ X none, ∀ e : ℕ, (e : ZMod ℓ) = 1 → y ^ e ∈ X none := by
    rintro y ⟨hyμ, hyr⟩ e he
    have hyζ : y ζ = ζ := hyμ ζ ℓ hℓ.ne_zero hℓA hζ.pow_eq_one
    have hpowr : ∀ m : ℕ, (y ^ m) r = ζ ^ m * r := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hyζ, hyr]; ring
    have hemod : e % ℓ = 1 := by
      have := (ZMod.natCast_eq_natCast_iff' e 1 ℓ).mp (by rw [he, Nat.cast_one])
      rw [this, Nat.one_mod_eq_one.mpr hℓ.ne_one]
    refine ⟨fun ω n hn hnA hω => (MulAction.stabilizer Gal(K'/K) ω).pow_mem
      (show y ∈ MulAction.stabilizer Gal(K'/K) ω from hyμ ω n hn hnA hω) e, ?_⟩
    rw [hpowr, ← Nat.mod_add_div e ℓ, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one, hemod,
      pow_one]
  have hproPow := isProPowElement_of_minimal T hTc f hfsurj (X none) hYpow (hTX none)
    fun V hVT hVc hVY hVf => hTmin V hVT hVc (by
      rintro (_ | v)
      · exact hVY
      · obtain ⟨x, hxV, hxv⟩ := hVf (Multiplicative.ofAdd v)
        exact ⟨x, hxV, (hf x v).mp hxv⟩)
  refine ⟨T, hTD, hTc, ⟨hproPow, isTransferRigid_of_le_decompositionSubgroup F A hA T hTc hTD
    hℓ hℓ2 hℓA hζ hTζ, ⟨f, hfo, hfsurj⟩⟩, ?_⟩
  obtain ⟨s, hsT, hsμ, hsr⟩ := hTX none
  refine ⟨s, hsT, (mem_inertiaSubgroupIn_iff_forall_pow_eq_one (F := F) A hA (hTD hsT)).mpr hsμ,
    fun h1 => ?_⟩
  rw [h1, AlgEquiv.one_apply] at hsr
  exact hζ1 (mul_right_cancel₀ hr0 ((one_mul r).trans hsr)).symm

end Field

end MathlibExt.AlgebraicGeometry.UchidaGlobalFunctionField.Internal
