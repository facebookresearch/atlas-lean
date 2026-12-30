/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ShafarevichRelationRank.Basic

/-!
# Topological generators of the maximal unramified pro-p Galois group
-/

/-! ## Continuous homomorphisms to `ℤ/pℤ` and topological generators -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

variable (p : ℕ) (G : Type*) [Group G] [TopologicalSpace G]

/-- **Continuous homomorphisms to $\mathbb{Z}/p\mathbb{Z}$.** For a group $G$ with a topology and a
natural number $p$, the $\mathbb{Z}/p\mathbb{Z}$-submodule of group homomorphisms
$G \to \mathbb{Z}/p\mathbb{Z}$ that are continuous for the discrete topology on
$\mathbb{Z}/p\mathbb{Z}$. -/
@[expose] public def contHom : Submodule (ZMod p) (Additive G →+ ZMod p) where
  carrier := {f | Continuous fun g : G => f (Additive.ofMul g)}
  add_mem' {f g} hf hg := by
    change Continuous fun x : G => f (Additive.ofMul x) + g (Additive.ofMul x)
    exact Continuous.add hf hg
  zero_mem' := by
    change Continuous fun _ : G => (0 : ZMod p)
    exact continuous_const
  smul_mem' c f hf := by
    change Continuous fun x : G => c * f (Additive.ofMul x)
    exact continuous_const.mul hf

variable {p G}

/-- Membership in the continuous dual modulo p is continuity of the underlying map. -/
public theorem mem_contHom {f : Additive G →+ ZMod p} :
    f ∈ contHom p G ↔ Continuous fun g : G => f (Additive.ofMul g) := Iff.rfl

variable (p G)

/-- **Lower bound on topological generators.** If a finite subset $S$ of a topological group $G$
generates a dense subgroup, then the space of continuous homomorphisms
$G \to \mathbb{Z}/p\mathbb{Z}$ has dimension at most $|S|$. -/
private theorem finrank_contHom_le_card [IsTopologicalGroup G] [Fact p.Prime] (S : Finset G)
    (hS : (Subgroup.closure (S : Set G)).topologicalClosure = ⊤) :
    Module.finrank (ZMod p) (contHom p G) ≤ S.card := by
  let φ : contHom p G →ₗ[ZMod p] (S → ZMod p) :=
    { toFun := fun f s => (f : Additive G →+ ZMod p) (Additive.ofMul (s : G))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective φ := by
    intro f g hfg
    let K : Subgroup G :=
      { carrier := {x | (f : Additive G →+ ZMod p) (Additive.ofMul x) =
          (g : Additive G →+ ZMod p) (Additive.ofMul x)}
        mul_mem' := fun {a b} ha hb => by
          have ha' : (f : Additive G →+ ZMod p) (Additive.ofMul a) =
            (g : Additive G →+ ZMod p) (Additive.ofMul a) := ha
          have hb' : (f : Additive G →+ ZMod p) (Additive.ofMul b) =
            (g : Additive G →+ ZMod p) (Additive.ofMul b) := hb
          change (f : Additive G →+ ZMod p) (Additive.ofMul (a * b)) =
            (g : Additive G →+ ZMod p) (Additive.ofMul (a * b))
          rw [ofMul_mul, map_add, map_add, ha', hb']
        one_mem' := by
          change (f : Additive G →+ ZMod p) (Additive.ofMul 1) =
            (g : Additive G →+ ZMod p) (Additive.ofMul 1)
          rw [ofMul_one, map_zero, map_zero]
        inv_mem' := fun {a} ha => by
          have ha' : (f : Additive G →+ ZMod p) (Additive.ofMul a) =
            (g : Additive G →+ ZMod p) (Additive.ofMul a) := ha
          change (f : Additive G →+ ZMod p) (Additive.ofMul a⁻¹) =
            (g : Additive G →+ ZMod p) (Additive.ofMul a⁻¹)
          rw [ofMul_inv, map_neg, map_neg, ha'] }
    have hK : IsClosed (K : Set G) := isClosed_eq (mem_contHom.mp f.2) (mem_contHom.mp g.2)
    have hSK : Subgroup.closure (S : Set G) ≤ K := by
      rw [Subgroup.closure_le]
      intro s hs
      exact congrFun hfg ⟨s, hs⟩
    have htop : (⊤ : Subgroup G) ≤ K := hS ▸ Subgroup.topologicalClosure_minimal _ hSK hK
    apply Subtype.ext
    ext x
    exact htop (Subgroup.mem_top (Additive.toMul x))
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h1

/-- **Maximal subgroups of finite $p$-groups.** Let $Q$ be a finite $p$-group and $H$ a proper
subgroup of $Q$. Then some nonzero homomorphism $Q \to \mathbb{Z}/p\mathbb{Z}$ vanishes on $H$. -/
private theorem exists_addMonoidHom_ne_zero_of_ne_top {Q : Type*} [Group Q] [Finite Q]
    [Fact p.Prime]
    (hQ : IsPGroup p Q) {H : Subgroup Q} (hH : H ≠ ⊤) :
    ∃ χ : Additive Q →+ ZMod p, χ ≠ 0 ∧ ∀ h ∈ H, χ (Additive.ofMul h) = 0 := by
  obtain ⟨M, hM, hHM⟩ := (eq_top_or_exists_le_coatom H).resolve_left hH
  have : Group.IsNilpotent Q := hQ.isNilpotent
  have : M.Normal :=
    Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  have hcard : Nat.card (Q ⧸ M) = p := (hQ.isCoatom_iff_index_eq_prime).mp hM
  have : IsCyclic (Q ⧸ M) := isCyclic_of_prime_card hcard
  let e : Multiplicative (ZMod (Nat.card (Q ⧸ M))) ≃* Q ⧸ M := zmodCyclicMulEquiv inferInstance
  have hdvd : p ∣ Nat.card (Q ⧸ M) := hcard ▸ dvd_refl p
  let χ : Additive Q →+ ZMod p :=
    { toFun := fun q => ZMod.castHom hdvd (ZMod p)
        (Multiplicative.toAdd (e.symm (QuotientGroup.mk (Additive.toMul q))))
      map_zero' := by simp
      map_add' := fun a b => by
        simp only [toMul_add, QuotientGroup.mk_mul, map_mul, toAdd_mul, map_add] }
  refine ⟨χ, fun h0 => ?_, fun h hh => ?_⟩
  · obtain ⟨q, hq⟩ := QuotientGroup.mk_surjective (e (Multiplicative.ofAdd 1))
    have h1 : χ (Additive.ofMul q) = 0 := by rw [h0, AddMonoidHom.zero_apply]
    have h2 : χ (Additive.ofMul q) = 1 := by
      change ZMod.castHom hdvd (ZMod p)
        (Multiplicative.toAdd (e.symm (QuotientGroup.mk q))) = 1
      rw [hq, MulEquiv.symm_apply_apply, toAdd_ofAdd, map_one]
    exact one_ne_zero (h2.symm.trans h1)
  · change ZMod.castHom hdvd (ZMod p)
      (Multiplicative.toAdd (e.symm (QuotientGroup.mk h))) = 0
    rw [(QuotientGroup.eq_one_iff h).mpr (hHM hh), map_one, toAdd_one, map_zero]

/-- **Separating points give topological generators.** Let $G$ be a compact totally disconnected
group whose quotients by open normal subgroups are all $p$-groups, and let $T \subseteq G$. If the
only continuous homomorphism $G \to \mathbb{Z}/p\mathbb{Z}$ vanishing on $T$ is zero, then $T$
generates a dense subgroup of $G$. -/
private theorem topologicalClosure_closure_eq_top_of_separating [IsTopologicalGroup G]
    [CompactSpace G]
    [TotallyDisconnectedSpace G] [Fact p.Prime]
    (hG : ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ (U : Subgroup G))) (T : Set G)
    (hT : ∀ χ ∈ contHom p G, (∀ g ∈ T, χ (Additive.ofMul g) = 0) → χ = 0) :
    (Subgroup.closure T).topologicalClosure = ⊤ := by
  set H := (Subgroup.closure T).topologicalClosure with hHdef
  by_contra hne
  obtain ⟨g, hg⟩ : ∃ g, g ∉ H := by
    by_contra h
    exact hne (eq_top_iff.mpr fun x _ => not_not.mp fun hx => h ⟨x, hx⟩)
  have hHc : IsClosed (H : Set G) := Subgroup.isClosed_topologicalClosure _
  let O : Set G := (Homeomorph.mulRight g '' (H : Set G))ᶜ
  have hO : IsOpen O := ((Homeomorph.mulRight g).isClosedMap _ hHc).isOpen_compl
  have h1O : (1 : G) ∈ O := by
    rintro ⟨l, hl, hgl⟩
    have hgl' : l * g = 1 := hgl
    rw [mul_eq_one_iff_eq_inv] at hgl'
    exact hg (inv_inv g ▸ inv_mem (hgl' ▸ hl))
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hO h1O
  have : Finite (G ⧸ (N : Subgroup G)) := Subgroup.quotient_finite_of_isOpen _ N.isOpen'
  let Hbar : Subgroup (G ⧸ (N : Subgroup G)) := H.map (QuotientGroup.mk' (N : Subgroup G))
  have hHbar : Hbar ≠ ⊤ := by
    intro htop
    have hmem : QuotientGroup.mk' (N : Subgroup G) g ∈ Hbar := htop ▸ Subgroup.mem_top _
    obtain ⟨h, hh, hgh⟩ := Subgroup.mem_map.mp hmem
    have hhg : h⁻¹ * g ∈ (N : Subgroup G) := QuotientGroup.eq.mp hgh
    exact hN hhg ⟨h⁻¹, inv_mem hh, rfl⟩
  obtain ⟨χbar, hχne, hχH⟩ := exists_addMonoidHom_ne_zero_of_ne_top p (hG N) hHbar
  let χ : Additive G →+ ZMod p :=
    { toFun := fun x => χbar (Additive.ofMul (QuotientGroup.mk (Additive.toMul x)))
      map_zero' := by simp
      map_add' := fun a b => by
        simp only [toMul_add, QuotientGroup.mk_mul, ofMul_mul, map_add] }
  have hχc : χ ∈ contHom p G := by
    have : DiscreteTopology (G ⧸ (N : Subgroup G)) := QuotientGroup.discreteTopology N.isOpen'
    change Continuous fun x : G => χbar (Additive.ofMul (QuotientGroup.mk x))
    exact continuous_of_discreteTopology.comp continuous_quotient_mk'
  have hχ0 : χ = 0 := hT χ hχc fun t ht =>
    hχH _ (Subgroup.mem_map_of_mem _
      (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ht)))
  apply hχne
  refine AddMonoidHom.ext fun x => ?_
  obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul x)
  have h1 : χ (Additive.ofMul y) = 0 := by rw [hχ0, AddMonoidHom.zero_apply]
  change χbar (Additive.ofMul (QuotientGroup.mk y)) = 0 at h1
  rw [hy, ofMul_toMul] at h1
  rw [h1, AddMonoidHom.zero_apply]

omit [TopologicalSpace G] in
/-- **Finite separating sets for finite-dimensional spaces of homomorphisms.** Every
finite-dimensional space $K$ of homomorphisms $G \to \mathbb{Z}/p\mathbb{Z}$ has a set $T$ of at
most $\dim K$ points of $G$ such that the only element of $K$ vanishing on $T$ is zero. -/
private theorem exists_finset_card_le_separating_of_le [Fact p.Prime] (n : ℕ) :
    ∀ K : Submodule (ZMod p) (Additive G →+ ZMod p), FiniteDimensional (ZMod p) K →
      Module.finrank (ZMod p) K ≤ n →
      ∃ T : Finset G, T.card ≤ Module.finrank (ZMod p) K ∧
        ∀ χ ∈ K, (∀ g ∈ T, χ (Additive.ofMul g) = 0) → χ = 0 := by
  classical
  induction n with
  | zero =>
    intro K _ hK
    refine ⟨∅, by simp, fun χ hχ _ => ?_⟩
    have hK0 : K = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hK)
    rw [hK0, Submodule.mem_bot] at hχ
    exact hχ
  | succ n ih =>
    intro K _ hK
    by_cases hbot : K = ⊥
    · refine ⟨∅, by simp, fun χ hχ _ => ?_⟩
      rw [hbot, Submodule.mem_bot] at hχ
      exact hχ
    · obtain ⟨χ0, hχ0K, hχ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      obtain ⟨x, hx⟩ : ∃ x, χ0 x ≠ 0 := by
        by_contra h
        exact hχ0 (AddMonoidHom.ext fun y => not_not.mp fun hy => h ⟨y, hy⟩)
      let ev : (Additive G →+ ZMod p) →ₗ[ZMod p] ZMod p :=
        { toFun := fun χ => χ x
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let K' : Submodule (ZMod p) (Additive G →+ ZMod p) := K ⊓ LinearMap.ker ev
      have hlt : K' < K := by
        refine lt_of_le_of_ne inf_le_left fun h => hx ?_
        have hmem : χ0 ∈ K' := h ▸ hχ0K
        exact LinearMap.mem_ker.mp hmem.2
      have : FiniteDimensional (ZMod p) K' := Submodule.finiteDimensional_of_le inf_le_left
      have hfin := Submodule.finrank_lt_finrank_of_lt hlt
      obtain ⟨T', hT'card, hT'⟩ := ih K' inferInstance (by omega)
      refine ⟨insert (Additive.toMul x) T', ?_, fun χ hχ hT => ?_⟩
      · calc (insert (Additive.toMul x) T').card ≤ T'.card + 1 := Finset.card_insert_le _ _
          _ ≤ Module.finrank (ZMod p) K := by omega
      · refine hT' χ ⟨hχ, ?_⟩ fun g hg => hT g (Finset.mem_insert_of_mem hg)
        exact LinearMap.mem_ker.mpr (hT _ (Finset.mem_insert_self _ _))

/-- **A finite separating set.** Let $p$ be prime. If the space of continuous homomorphisms
$G \to \mathbb{Z}/p\mathbb{Z}$ has finite dimension $d$, then some set $T$ of at most $d$ elements
of $G$ separates it: the only continuous homomorphism vanishing on $T$ is zero. -/
public theorem exists_finset_card_le_separating [Fact p.Prime]
    [FiniteDimensional (ZMod p) (contHom p G)] :
    ∃ T : Finset G, T.card ≤ Module.finrank (ZMod p) (contHom p G) ∧
      ∀ χ ∈ contHom p G, (∀ g ∈ T, χ (Additive.ofMul g) = 0) → χ = 0 :=
  exists_finset_card_le_separating_of_le p G _ (contHom p G) inferInstance le_rfl

/-- **Burnside basis theorem, pro-$p$ form.** Let $G$ be a compact totally disconnected group
whose quotients by open normal subgroups are all $p$-groups. If the space of continuous
homomorphisms $G \to \mathbb{Z}/p\mathbb{Z}$ is finite-dimensional, of dimension $d$, then some
$d$-element subset of $G$ generates a dense subgroup. -/
private theorem exists_card_eq_finrank_contHom [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] [Fact p.Prime]
    (hG : ∀ U : OpenNormalSubgroup G, IsPGroup p (G ⧸ (U : Subgroup G)))
    [FiniteDimensional (ZMod p) (contHom p G)] :
    ∃ S : Finset G, S.card = Module.finrank (ZMod p) (contHom p G) ∧
      (Subgroup.closure (S : Set G)).topologicalClosure = ⊤ := by
  obtain ⟨T, hTcard, hTsep⟩ := exists_finset_card_le_separating p G
  have hdense := topologicalClosure_closure_eq_top_of_separating p G hG T hTsep
  exact ⟨T, le_antisymm hTcard (finrank_contHom_le_card p G T hdense), hdense⟩

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Unramified Galois extensions of a number field -/

section

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

open NumberField

section
variable (F C : Type*) [Field F] [NumberField F] [Field C] [NumberField C] [Algebra F C]
  [IsGalois F C]

/-- A prime ideal with trivial inertia in a finite Galois extension of number fields is
unramified. -/
public theorem isUnramifiedAt_of_inertia_eq_bot (P : Ideal (𝓞 C)) [P.IsPrime]
    (h : P.inertia Gal(C/F) = ⊥) : Algebra.IsUnramifiedAt (𝓞 F) P := by
  have : IsGaloisGroup Gal(C/F) (𝓞 F) (𝓞 C) := IsGaloisGroup.of_isFractionRing _ _ _ F C
  have hcard : Nat.card (P.inertia Gal(C/F)) = Ideal.ramificationIdxIn (P.under (𝓞 F)) (𝓞 C) :=
    Ideal.card_inertia_eq_ramificationIdxIn (P.under (𝓞 F)) P
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx (P.under (𝓞 F)) P Gal(C/F), h,
    Subgroup.card_bot] at hcard
  exact (Ideal.ramificationIdx_eq_one_iff).mp hcard.symm

/-- In a finite Galois extension of number fields, the inertia group of an unramified prime is
trivial. -/
private theorem inertia_eq_bot_of_isUnramifiedAt (P : Ideal (𝓞 C)) [P.IsPrime]
    (h : Algebra.IsUnramifiedAt (𝓞 F) P) : P.inertia Gal(C/F) = ⊥ := by
  have : IsGaloisGroup Gal(C/F) (𝓞 F) (𝓞 C) := IsGaloisGroup.of_isFractionRing _ _ _ F C
  have hcard : Nat.card (P.inertia Gal(C/F)) = Ideal.ramificationIdxIn (P.under (𝓞 F)) (𝓞 C) :=
    Ideal.card_inertia_eq_ramificationIdxIn (P.under (𝓞 F)) P
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx (P.under (𝓞 F)) P Gal(C/F),
    (Ideal.ramificationIdx_eq_one_iff).mpr h] at hcard
  exact Subgroup.eq_bot_of_card_eq _ hcard

omit [NumberField C] [IsGalois F C] in
/-- An element of the inertia subgroup of an ideal `P` acts trivially on a Galois subextension
`M` of number fields when the contraction of `P` to `M` is prime and unramified. -/
public theorem apply_algebraMap_eq_of_mem_inertia {M : Type*} [Field M] [NumberField M]
    [Algebra F M] [Algebra M C] [IsScalarTower F M C] [IsGalois F M]
    (P : Ideal (𝓞 C)) {σ : Gal(C/F)} (hσ : σ ∈ P.inertia Gal(C/F))
    [(P.comap (algebraMap (𝓞 M) (𝓞 C))).IsPrime]
    (hM : Algebra.IsUnramifiedAt (𝓞 F) (P.comap (algebraMap (𝓞 M) (𝓞 C)))) (x : M) :
    σ (algebraMap M C x) = algebraMap M C x := by
  set Q := P.comap (algebraMap (𝓞 M) (𝓞 C)) with hQ
  set σM : Gal(M/F) := σ.restrictNormal M with hσM
  have hσQ : σM ∈ Q.inertia Gal(M/F) := by
    rw [Ideal.mem_inertia]
    intro y
    rw [hQ, Ideal.mem_comap, map_sub]
    have key : algebraMap (𝓞 M) (𝓞 C) (σM • y) = σ • algebraMap (𝓞 M) (𝓞 C) y := by
      apply RingOfIntegers.ext
      change algebraMap M C (σM (y : M)) = σ (algebraMap M C (y : M))
      exact AlgEquiv.restrictNormal_commutes σ M (y : M)
    rw [key]
    exact (Ideal.mem_inertia.mp hσ) _
  have hbot := inertia_eq_bot_of_isUnramifiedAt F M Q hM
  rw [hbot, Subgroup.mem_bot] at hσQ
  have := AlgEquiv.restrictNormal_commutes σ M x
  rw [← hσM, hσQ] at this
  exact this.symm

/-- **Composita of unramified Galois extensions.** If `C/F` is a finite Galois extension of
number fields generated by two Galois subextensions unramified at every nonzero prime, then
`C/F` is unramified at every nonzero prime. -/
private theorem isUnramifiedAt_of_forall_fixes {M₁ M₂ : Type*} [Field M₁] [NumberField M₁]
    [Algebra F M₁] [Algebra M₁ C] [IsScalarTower F M₁ C] [IsGalois F M₁]
    [Field M₂] [NumberField M₂] [Algebra F M₂] [Algebra M₂ C] [IsScalarTower F M₂ C]
    [IsGalois F M₂]
    (hgen : ∀ σ : Gal(C/F), (∀ x : M₁, σ (algebraMap M₁ C x) = algebraMap M₁ C x) →
      (∀ x : M₂, σ (algebraMap M₂ C x) = algebraMap M₂ C x) → σ = 1)
    (h₁ : ∀ (Q : Ideal (𝓞 M₁)) [Q.IsPrime], Q ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 F) Q)
    (h₂ : ∀ (Q : Ideal (𝓞 M₂)) [Q.IsPrime], Q ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 F) Q)
    (P : Ideal (𝓞 C)) [P.IsPrime] (hP : P ≠ ⊥) : Algebra.IsUnramifiedAt (𝓞 F) P := by
  apply isUnramifiedAt_of_inertia_eq_bot F C P
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  have hne₁ : P.comap (algebraMap (𝓞 M₁) (𝓞 C)) ≠ ⊥ := fun h => hP (Ideal.eq_bot_of_under_eq_bot h)
  have hne₂ : P.comap (algebraMap (𝓞 M₂) (𝓞 C)) ≠ ⊥ := fun h => hP (Ideal.eq_bot_of_under_eq_bot h)
  exact hgen σ (apply_algebraMap_eq_of_mem_inertia F C P hσ (h₁ _ hne₁))
    (apply_algebraMap_eq_of_mem_inertia F C P hσ (h₂ _ hne₂))
end

section B
variable (F L : Type*) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
private theorem natAbs_discr_eq_pow_of_forall_isUnramifiedAt
    (h : ∀ (P : Ideal (𝓞 L)) [P.IsPrime], P ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 F) P) :
    (discr L).natAbs = (discr F).natAbs ^ Module.finrank F L := by
  have hd : differentIdeal (𝓞 F) (𝓞 L) = ⊤ := by
    by_contra hne
    obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
    have hPne : P ≠ ⊥ := fun h0 => differentIdeal_ne_bot (le_bot_iff.mp (h0 ▸ hle))
    have hdvd : P ∣ differentIdeal (𝓞 F) (𝓞 L) := Ideal.dvd_iff_le.mpr hle
    have := hPmax.isPrime
    exact (dvd_differentIdeal_iff.mp hdvd) (h P hPne)
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L), hd,
    Ideal.absNorm_top, one_mul]
end B

section ACF
variable (F : Type*) [Field F] [NumberField F]

/-- The discriminant of a subfield of an unramified extension. -/
private theorem natAbs_discr_le_of_le {L M : IntermediateField F (AlgebraicClosure F)} (hLM : L ≤ M)
    [FiniteDimensional F M]
    (hM : ∀ (P : Ideal (𝓞 M)) [P.IsPrime], P ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 F) P) :
    haveI : FiniteDimensional F L :=
      Module.Finite.of_injective (IntermediateField.inclusion hLM).toLinearMap
        (IntermediateField.inclusion hLM).injective
    haveI : NumberField L := NumberField.of_module_finite F L
    (discr L).natAbs ≤ (discr F).natAbs ^ Module.finrank F L := by
  have : FiniteDimensional F L :=
      Module.Finite.of_injective (IntermediateField.inclusion hLM).toLinearMap
        (IntermediateField.inclusion hLM).injective
  have : NumberField L := NumberField.of_module_finite F L
  have : NumberField M := NumberField.of_module_finite F M
  let : Algebra L M := (IntermediateField.inclusion hLM).toRingHom.toAlgebra
  have : IsScalarTower F L M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hM' : (discr M).natAbs = (discr F).natAbs ^ Module.finrank F M :=
    natAbs_discr_eq_pow_of_forall_isUnramifiedAt F M hM
  have : Module.Free L M := Module.Free.of_divisionRing L M
  have : Module.Finite L M := Module.Finite.of_restrictScalars_finite F L M
  have hLMd := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow L (𝓞 L) M (𝓞 M)
  have hpos : 0 < Ideal.absNorm (differentIdeal (𝓞 L) (𝓞 M)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors
      ⟨_, mem_nonZeroDivisors_of_ne_zero differentIdeal_ne_bot⟩)
  have h1 : (discr L).natAbs ^ Module.finrank L M ≤
      ((discr F).natAbs ^ Module.finrank F L) ^ Module.finrank L M := by
    rw [← pow_mul, Module.finrank_mul_finrank F L M, ← hM', hLMd]
    exact Nat.le_mul_of_pos_left _ hpos
  exact (Nat.pow_le_pow_iff_left Module.finrank_pos.ne').mp h1

omit [NumberField F] in
/-- An automorphism of `Ω` fixing two subfields of `Ω` fixes their compositum. -/
public theorem apply_eq_of_mem_sup {Ω M₁ M₂ : IntermediateField F (AlgebraicClosure F)}
    (h₁Ω : M₁ ≤ Ω) (h₂Ω : M₂ ≤ Ω) (τ : Ω ≃ₐ[F] Ω)
    (h₁ : ∀ x : Ω, (x : AlgebraicClosure F) ∈ M₁ → τ x = x)
    (h₂ : ∀ x : Ω, (x : AlgebraicClosure F) ∈ M₂ → τ x = x) :
    ∀ x : Ω, (x : AlgebraicClosure F) ∈ M₁ ⊔ M₂ → τ x = x := by
  have hle : M₁ ⊔ M₂ ≤
      IntermediateField.lift (IntermediateField.fixedField (Subgroup.zpowers τ)) := by
    refine sup_le (fun x hx => ?_) (fun x hx => ?_)
    · rw [show x = ((⟨x, h₁Ω hx⟩ : Ω) : AlgebraicClosure F) from rfl,
        IntermediateField.mem_lift, IntermediateField.mem_fixedField_iff]
      intro f hf
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
      exact MulAction.mem_fixedBy_zpow (g := τ) (a := (⟨x, h₁Ω hx⟩ : Ω)) (h₁ _ hx) n
    · rw [show x = ((⟨x, h₂Ω hx⟩ : Ω) : AlgebraicClosure F) from rfl,
        IntermediateField.mem_lift, IntermediateField.mem_fixedField_iff]
      intro f hf
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
      exact MulAction.mem_fixedBy_zpow (g := τ) (a := (⟨x, h₂Ω hx⟩ : Ω)) (h₂ _ hx) n
  intro x hx
  have := hle hx
  rw [IntermediateField.mem_lift, IntermediateField.mem_fixedField_iff] at this
  exact this τ (Subgroup.mem_zpowers τ)

variable (p : ℕ)

omit [NumberField F] in
/-- For a finite Galois `p`-extension `M ⊆ Ω`, some `p`-power of `σ` fixes `M`. -/
private theorem exists_pow_fixes_of_le {Ω : IntermediateField F (AlgebraicClosure F)} (σ
    : Ω ≃ₐ[F] Ω)
    (M : IntermediateField F (AlgebraicClosure F)) (hMΩ : M ≤ Ω)
    [IsGalois F M] (hpM : IsPGroup p (M ≃ₐ[F] M)) :
    ∃ k : ℕ, ∀ x : Ω, (x : AlgebraicClosure F) ∈ M → (σ ^ (p ^ k)) x = x := by
  let M' : IntermediateField F Ω := IntermediateField.restrict hMΩ
  let e : M ≃ₐ[F] M' := IntermediateField.restrictAlgEquiv hMΩ
  have : Normal F M' := Normal.of_algEquiv e
  have hp' : IsPGroup p (M' ≃ₐ[F] M') := hpM.of_equiv (AlgEquiv.autCongr e)
  obtain ⟨k, hk⟩ := hp' (AlgEquiv.restrictNormalHom M' σ)
  refine ⟨k, fun x hx => ?_⟩
  have h1 : AlgEquiv.restrictNormal (σ ^ (p ^ k)) M' = 1 :=
    (map_pow (AlgEquiv.restrictNormalHom M') σ (p ^ k)).trans hk
  exact (AlgEquiv.restrictNormal_eq_one_iff M' _).mp h1 x
    ((IntermediateField.mem_restrict hMΩ x).mpr hx)

omit [NumberField F] in
/-- The compositum of two finite Galois `p`-extensions is a `p`-extension. -/
private theorem isPGroup_sup {M₁ M₂ : IntermediateField F (AlgebraicClosure F)}
    [IsGalois F M₁] [IsGalois F M₂]
    (hp₁ : IsPGroup p (M₁ ≃ₐ[F] M₁)) (hp₂ : IsPGroup p (M₂ ≃ₐ[F] M₂)) :
    IsPGroup p ((M₁ ⊔ M₂ : IntermediateField F (AlgebraicClosure F)) ≃ₐ[F]
      (M₁ ⊔ M₂ : IntermediateField F (AlgebraicClosure F))) := by
  intro σ
  obtain ⟨a, ha⟩ := exists_pow_fixes_of_le F p σ M₁ le_sup_left hp₁
  obtain ⟨b, hb⟩ := exists_pow_fixes_of_le F p σ M₂ le_sup_right hp₂
  refine ⟨a + b, AlgEquiv.ext fun x => ?_⟩
  have h₁ : ∀ y : (M₁ ⊔ M₂ : IntermediateField F (AlgebraicClosure F)),
      (y : AlgebraicClosure F) ∈ M₁ → (σ ^ (p ^ (a + b))) y = y := fun y hy => by
    rw [pow_add, pow_mul, ← zpow_natCast (σ ^ (p ^ a))]
    exact MulAction.mem_fixedBy_zpow (g := σ ^ (p ^ a)) (a := y) (ha y hy) _
  have h₂ : ∀ y : (M₁ ⊔ M₂ : IntermediateField F (AlgebraicClosure F)),
      (y : AlgebraicClosure F) ∈ M₂ → (σ ^ (p ^ (a + b))) y = y := fun y hy => by
    rw [pow_add, mul_comm, pow_mul, ← zpow_natCast (σ ^ (p ^ b))]
    exact MulAction.mem_fixedBy_zpow (g := σ ^ (p ^ b)) (a := y) (hb y hy) _
  exact apply_eq_of_mem_sup F le_sup_left le_sup_right _ h₁ h₂ x x.2

/-- The compositum of two finite Galois extensions unramified at every nonzero prime is
unramified at every nonzero prime. -/
private theorem isUnramifiedAt_sup {M₁ M₂ : IntermediateField F (AlgebraicClosure F)}
    [FiniteDimensional F M₁] [FiniteDimensional F M₂] [IsGalois F M₁] [IsGalois F M₂]
    (h₁ : ∀ (Q : Ideal (𝓞 M₁)) [Q.IsPrime], Q ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 F) Q)
    (h₂ : ∀ (Q : Ideal (𝓞 M₂)) [Q.IsPrime], Q ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 F) Q) :
    ∀ (P : Ideal (𝓞 (M₁ ⊔ M₂ : IntermediateField F (AlgebraicClosure F)))) [P.IsPrime],
      P ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 F) P := by
  intro P _ hP
  have : NumberField M₁ := NumberField.of_module_finite F M₁
  have : NumberField M₂ := NumberField.of_module_finite F M₂
  have : NumberField (M₁ ⊔ M₂ : IntermediateField F (AlgebraicClosure F)) :=
    NumberField.of_module_finite F _
  have : IsGalois F (M₁ ⊔ M₂ : IntermediateField F (AlgebraicClosure F)) :=
    { to_isSeparable := inferInstance, to_normal := inferInstance }
  let : Algebra M₁ (M₁ ⊔ M₂ : IntermediateField F (AlgebraicClosure F)) :=
    (IntermediateField.inclusion le_sup_left).toRingHom.toAlgebra
  have : IsScalarTower F M₁ (M₁ ⊔ M₂ : IntermediateField F (AlgebraicClosure F)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Algebra M₂ (M₁ ⊔ M₂ : IntermediateField F (AlgebraicClosure F)) :=
    (IntermediateField.inclusion le_sup_right).toRingHom.toAlgebra
  have : IsScalarTower F M₂ (M₁ ⊔ M₂ : IntermediateField F (AlgebraicClosure F)) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine isUnramifiedAt_of_forall_fixes F _ (M₁ := M₁) (M₂ := M₂) ?_ h₁ h₂ P hP
  intro σ hσ₁ hσ₂
  refine AlgEquiv.ext fun x => ?_
  refine apply_eq_of_mem_sup F le_sup_left le_sup_right σ (fun y hy => ?_) (fun y hy => ?_) x x.2
  · exact hσ₁ ⟨y, hy⟩
  · exact hσ₂ ⟨y, hy⟩
end ACF

section Hermite
open NumberField.InfinitePlace
variable (F : Type*) [Field F] [NumberField F]

/-- Hermite: finitely many finite extensions of `F` in `\bar F` with bounded discriminant. -/
private theorem finite_setOf_natAbs_discr_le (B : ℕ) :
    {L : IntermediateField F (AlgebraicClosure F) | ∃ _ : FiniteDimensional F L,
      (@discr L _ (NumberField.of_module_finite F L)).natAbs ≤ B}.Finite := by
  classical
  let T : Set {E : IntermediateField ℚ (AlgebraicClosure F) // FiniteDimensional ℚ E} :=
    {K | haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
      {w : InfinitePlace K | IsReal w}.Nonempty ∧ |discr K| ≤ (B : ℕ)} ∪
    {K | haveI : NumberField K := @NumberField.mk _ _ inferInstance K.prop
      {w : InfinitePlace K | IsComplex w}.Nonempty ∧ |discr K| ≤ (B : ℕ)}
  have hT : T.Finite :=
    (hermiteTheorem.finite_of_discr_bdd_of_isReal (AlgebraicClosure F) B).union
      (hermiteTheorem.finite_of_discr_bdd_of_isComplex (AlgebraicClosure F) B)
  set S := {L : IntermediateField F (AlgebraicClosure F) | ∃ _ : FiniteDimensional F L,
      (@discr L _ (NumberField.of_module_finite F L)).natAbs ≤ B} with hSdef
  have hfd : ∀ L ∈ S, FiniteDimensional ℚ (L.restrictScalars ℚ) := by
    rintro L ⟨hL, -⟩
    have : FiniteDimensional ℚ L := Module.Finite.trans F L
    exact this
  let g : S → T := fun L => ⟨⟨(L : IntermediateField F (AlgebraicClosure F)).restrictScalars ℚ,
      hfd L L.2⟩, by
    obtain ⟨hL, hle⟩ := L.2
    have : NumberField (L : IntermediateField F (AlgebraicClosure F)) :=
      NumberField.of_module_finite F L
    have hle' : |discr (L : IntermediateField F (AlgebraicClosure F))| ≤ (B : ℕ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hle
    obtain ⟨w⟩ : Nonempty (InfinitePlace (L : IntermediateField F (AlgebraicClosure F))) :=
      inferInstance
    rcases w.isReal_or_isComplex with hw | hw
    · exact Or.inl ⟨⟨w, hw⟩, hle'⟩
    · exact Or.inr ⟨⟨w, hw⟩, hle'⟩⟩
  have hg : Function.Injective g := by
    intro L₁ L₂ h
    apply Subtype.ext
    exact IntermediateField.restrictScalars_injective ℚ
      (congrArg (fun K : T => ((K : {E : IntermediateField ℚ (AlgebraicClosure F) //
        FiniteDimensional ℚ E}) : IntermediateField ℚ (AlgebraicClosure F))) h)
  have : Finite T := hT.to_subtype
  exact Set.finite_coe_iff.mp (Finite.of_injective g hg)
end Hermite

end MathlibExt.NumberTheory.ShafarevichRelationRank

end

/-! ## Finiteness and rank of the continuous dual -/

section

open NumberField MathlibExt.NumberTheory.ShafarevichRelationRankWanted.NumberTheory

namespace MathlibExt.NumberTheory.ShafarevichRelationRank

variable (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]

/-- A supremum of normal intermediate fields indexed by a proposition is normal. -/
private theorem normal_iSup_prop {K E : Type*} [Field K] [Field E] [Algebra K E] {P : Prop}
    (t : P → IntermediateField K E) (h : ∀ hp, Normal K (t hp)) :
    Normal K (⨆ hp, t hp : IntermediateField K E) := by
  by_cases hP : P
  · rw [iSup_pos hP]; exact h hP
  · rw [iSup_neg hP]; infer_instance

/-- `F^{un,p} / F` is a Galois extension. -/
public theorem isGalois_maximalUnramifiedProPF : IsGalois F (maximalUnramifiedProPF F p) := by
  have hn : Normal F (maximalUnramifiedProPF F p) := by
    unfold maximalUnramifiedProPF
    refine IntermediateField.normal_iSup _ (h := fun M => ?_)
    refine normal_iSup_prop _ fun _ => ?_
    refine normal_iSup_prop _ fun hgal => ?_
    refine normal_iSup_prop _ fun _ => ?_
    refine normal_iSup_prop _ fun _ => ?_
    refine normal_iSup_prop _ fun _ => ?_
    exact hgal.to_normal
  exact { to_isSeparable := inferInstance, to_normal := hn }

/-- The Krull topology on the maximal unramified pro-p Galois group is compact. -/
@[expose]
public instance instCompactMaxUnramified : CompactSpace (MaxUnramifiedProPGaloisGroup F p) :=
  haveI := isGalois_maximalUnramifiedProPF F p
  inferInstanceAs
    (CompactSpace ((maximalUnramifiedProPF F p) ≃ₐ[F] (maximalUnramifiedProPF F p)))

/-- The Krull topology on the maximal unramified pro-p Galois group is totally disconnected. -/
@[expose]
public instance instTotallyDisconnectedMaxUnramified : TotallyDisconnectedSpace
    (MaxUnramifiedProPGaloisGroup F p) :=
  inferInstanceAs
    (TotallyDisconnectedSpace ((maximalUnramifiedProPF F p) ≃ₐ[F] (maximalUnramifiedProPF F p)))

/-- The finite Galois everywhere-unramified `p`-extensions of `F` inside `\bar F`. -/
@[expose] public def goodFields : Set (IntermediateField F (AlgebraicClosure F)) :=
  {M | FiniteDimensional F M ∧ IsGalois F M ∧ IsPGroup p (M ≃ₐ[F] M) ∧
    ∃ _ : NumberField M, IsEverywhereUnramified F M}

private theorem maximalUnramifiedProPF_eq_iSup :
    maximalUnramifiedProPF F p =
      ⨆ M : goodFields F p, (M : IntermediateField F (AlgebraicClosure F)) := by
  apply le_antisymm
  · unfold maximalUnramifiedProPF
    refine iSup_le fun M => iSup_le fun h1 => iSup_le fun h2 => iSup_le fun h3 =>
      iSup_le fun h4 => iSup_le fun h5 => ?_
    exact le_iSup_of_le (⟨M, h1, h2, h3, h4, h5⟩ : goodFields F p) le_rfl
  · refine iSup_le fun ⟨M, h1, h2, h3, h4, h5⟩ => ?_
    unfold maximalUnramifiedProPF
    exact le_iSup_of_le M (le_iSup_of_le h1 (le_iSup_of_le h2 (le_iSup_of_le h3
      (le_iSup_of_le h4 (le_iSup_of_le h5 le_rfl)))))

/-- Every finite everywhere-unramified Galois p-extension inside the chosen algebraic closure lies
in the maximal one. -/
public theorem le_maximalUnramifiedProPF (M : goodFields F p) :
    (M : IntermediateField F (AlgebraicClosure F)) ≤ maximalUnramifiedProPF F p := by
  rw [maximalUnramifiedProPF_eq_iSup]
  exact le_iSup_of_le M le_rfl

/-- Every element of `F^{un,p}` is fixed by some `p`-power of any automorphism. -/
private theorem exists_pow_apply_eq (σ
    : maximalUnramifiedProPF F p ≃ₐ[F] maximalUnramifiedProPF F p)
    (x : maximalUnramifiedProPF F p) : ∃ k : ℕ, (σ ^ (p ^ k)) x = x := by
  classical
  have hx : (x : AlgebraicClosure F) ∈
      ⨆ M : goodFields F p, (M : IntermediateField F (AlgebraicClosure F)) := by
    rw [← maximalUnramifiedProPF_eq_iSup]
    exact x.2
  obtain ⟨s, hs⟩ := IntermediateField.exists_finset_of_mem_iSup hx
  have hk : ∀ M : goodFields F p, ∃ k : ℕ, ∀ y : maximalUnramifiedProPF F p,
      (y : AlgebraicClosure F) ∈ (M : IntermediateField F (AlgebraicClosure F)) →
        (σ ^ (p ^ k)) y = y := by
    rintro ⟨M, h1, h2, h3, h4, h5⟩
    exact exists_pow_fixes_of_le F p σ M
      (le_maximalUnramifiedProPF F p ⟨M, h1, h2, h3, h4, h5⟩) h3
  choose k hk using hk
  refine ⟨∑ M ∈ s, k M, ?_⟩
  set τ := σ ^ (p ^ ∑ M ∈ s, k M) with hτdef
  have hle : (⨆ M ∈ s, (M : IntermediateField F (AlgebraicClosure F))) ≤
      IntermediateField.lift (IntermediateField.fixedField (Subgroup.zpowers τ)) := by
    refine iSup₂_le fun M hM => ?_
    intro y hy
    have hyΩ : y ∈ maximalUnramifiedProPF F p := le_maximalUnramifiedProPF F p M hy
    rw [show y = ((⟨y, hyΩ⟩ : maximalUnramifiedProPF F p) : AlgebraicClosure F) from rfl,
      IntermediateField.mem_lift, IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
    have hkM : k M ≤ ∑ M ∈ s, k M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hM
    have hτ : τ = (σ ^ (p ^ k M)) ^ (p ^ (∑ M ∈ s, k M - k M)) := by
      rw [hτdef, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hkM]
    have hτy : τ ⟨y, hyΩ⟩ = ⟨y, hyΩ⟩ := by
      rw [hτ, ← zpow_natCast (σ ^ (p ^ k M))]
      exact MulAction.mem_fixedBy_zpow (g := σ ^ (p ^ k M))
        (a := (⟨y, hyΩ⟩ : maximalUnramifiedProPF F p)) (hk M _ hy) _
    exact MulAction.mem_fixedBy_zpow (g := τ) (a := (⟨y, hyΩ⟩ : maximalUnramifiedProPF F p)) hτy n
  have hmem := hle hs
  rw [IntermediateField.mem_lift, IntermediateField.mem_fixedField_iff] at hmem
  exact hmem τ (Subgroup.mem_zpowers τ)

/-- Every quotient of `Gal(F^{un,p}/F)` by an open normal subgroup is a `p`-group. -/
public theorem isPGroup_quotient_openNormalSubgroup
    (U : OpenNormalSubgroup (MaxUnramifiedProPGaloisGroup F p)) :
    IsPGroup p (MaxUnramifiedProPGaloisGroup F p ⧸ (U : Subgroup _)) := by
  classical
  intro g
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective g
  have hU : ((U : Subgroup (MaxUnramifiedProPGaloisGroup F p)) :
      Set (MaxUnramifiedProPGaloisGroup F p)) ∈ nhds (1 : MaxUnramifiedProPGaloisGroup F p) :=
    U.isOpen'.mem_nhds (U : Subgroup (MaxUnramifiedProPGaloisGroup F p)).one_mem
  obtain ⟨E, hEfin, hEU⟩ :=
    (krullTopology_mem_nhds_one_iff F (maximalUnramifiedProPF F p) _).mp hU
  have hEfg : E.FG := IntermediateField.essFiniteType_iff.mp inferInstance
  obtain ⟨t, hteq⟩ := hEfg
  let σ' : maximalUnramifiedProPF F p ≃ₐ[F] maximalUnramifiedProPF F p := σ
  choose k hk using fun y => exists_pow_apply_eq F p σ' y
  refine ⟨∑ y ∈ t, k y, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  apply hEU
  set τ := σ' ^ (p ^ ∑ y ∈ t, k y) with hτdef
  have hle : IntermediateField.adjoin F (t : Set (maximalUnramifiedProPF F p)) ≤
      IntermediateField.fixedField (Subgroup.zpowers τ) := by
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hf
    have hky : k y ≤ ∑ y ∈ t, k y := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hy
    have hτ : τ = (σ' ^ (p ^ k y)) ^ (p ^ (∑ y ∈ t, k y - k y)) := by
      rw [hτdef, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hky]
    have hτy : τ y = y := by
      rw [hτ, ← zpow_natCast (σ' ^ (p ^ k y))]
      exact MulAction.mem_fixedBy_zpow (g := σ' ^ (p ^ k y)) (a := y) (hk y) _
    exact MulAction.mem_fixedBy_zpow (g := τ) (a := y) hτy n
  rw [hteq] at hle
  change τ ∈ E.fixingSubgroup
  rw [IntermediateField.fixingSubgroup, mem_fixingSubgroup_iff]
  intro z hz
  exact (IntermediateField.mem_fixedField_iff _ _).mp (hle hz) τ (Subgroup.mem_zpowers τ)

/-- Finite Galois `p`-extensions of `F` in `\bar F` unramified at every nonzero prime. -/
@[expose] public def IsUnramGalP (M : IntermediateField F (AlgebraicClosure F)) : Prop :=
  ∃ (_ : FiniteDimensional F M) (_ : IsGalois F M), IsPGroup p (M ≃ₐ[F] M) ∧
    ∀ (P : Ideal (𝓞 M)) [P.IsPrime], P ≠ ⊥ → Algebra.IsUnramifiedAt (𝓞 F) P

omit [Fact p.Prime] in
private theorem isUnramGalP_sup {M₁ M₂ : IntermediateField F (AlgebraicClosure F)}
    (h₁ : IsUnramGalP F p M₁) (h₂ : IsUnramGalP F p M₂) : IsUnramGalP F p (M₁ ⊔ M₂) := by
  obtain ⟨_, _, hp₁, hu₁⟩ := h₁
  obtain ⟨_, _, hp₂, hu₂⟩ := h₂
  have : IsGalois F (M₁ ⊔ M₂ : IntermediateField F (AlgebraicClosure F)) :=
    { to_isSeparable := inferInstance, to_normal := inferInstance }
  exact ⟨inferInstance, this, isPGroup_sup F p hp₁ hp₂, isUnramifiedAt_sup F hu₁ hu₂⟩

omit [Fact p.Prime] in
private theorem isUnramGalP_of_mem_goodFields (M : goodFields F p) :
    IsUnramGalP F p (M : IntermediateField F (AlgebraicClosure F)) := by
  obtain ⟨M, h1, h2, h3, h4, h5⟩ := M
  refine ⟨h1, h2, h3, fun P _ hP => ?_⟩
  have h𝔭ne : P.under (𝓞 F) ≠ ⊥ := fun h => hP (Ideal.eq_bot_of_under_eq_bot h)
  have hmem : P ∈ (P.under (𝓞 F)).primesOver (𝓞 M) := ⟨inferInstance, ⟨rfl⟩⟩
  have he := h5.1 (P.under (𝓞 F)) P inferInstance h𝔭ne hmem
  exact (Ideal.ramificationIdx_eq_one_iff).mp he

/-- Every nontrivial finite subextension of `F^{un,p}` lies in a finite Galois `p`-extension
unramified at every nonzero prime. -/
public theorem exists_isUnramGalP_le (L : IntermediateField F (AlgebraicClosure F))
    [FiniteDimensional F L] (hLΩ : L ≤ maximalUnramifiedProPF F p) (hL : L ≠ ⊥) :
    ∃ M, IsUnramGalP F p M ∧ L ≤ M := by
  classical
  obtain ⟨t, ht⟩ := IntermediateField.essFiniteType_iff.mp (inferInstance :
    Algebra.EssFiniteType F L)
  have hy : ∀ y ∈ t, ∃ s : Finset (goodFields F p),
      y ∈ ⨆ M ∈ s, (M : IntermediateField F (AlgebraicClosure F)) := by
    intro y hy
    have hyL : y ∈ L := ht ▸ IntermediateField.subset_adjoin F _ hy
    have : y ∈ ⨆ M : goodFields F p, (M : IntermediateField F (AlgebraicClosure F)) := by
      rw [← maximalUnramifiedProPF_eq_iSup]
      exact hLΩ hyL
    exact IntermediateField.exists_finset_of_mem_iSup this
  choose! s hs using hy
  set u := t.biUnion s
  have hLu : L ≤ ⨆ M ∈ u, (M : IntermediateField F (AlgebraicClosure F)) := by
    rw [← ht, IntermediateField.adjoin_le_iff]
    intro y hyt
    have hle : (⨆ M ∈ s y, (M : IntermediateField F (AlgebraicClosure F))) ≤
        ⨆ M ∈ u, (M : IntermediateField F (AlgebraicClosure F)) :=
      iSup₂_le fun M hM => le_iSup₂_of_le M (Finset.mem_biUnion.mpr ⟨y, hyt, hM⟩) le_rfl
    exact hle (hs y hyt)
  have hu : u.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne] at hLu
    simp only [Finset.notMem_empty, iSup_of_empty, iSup_bot, le_bot_iff] at hLu
    exact hL hLu
  refine ⟨u.sup' hu (fun M => (M : IntermediateField F (AlgebraicClosure F))), ?_, ?_⟩
  · exact Finset.sup'_induction hu _ (fun a ha b hb => isUnramGalP_sup F p ha hb)
      (fun M _ => isUnramGalP_of_mem_goodFields F p M)
  · refine hLu.trans (iSup₂_le fun M hM => Finset.le_sup' (fun M : goodFields F p =>
      (M : IntermediateField F (AlgebraicClosure F))) hM)

/-- Every finite subextension `L` of `F^{un,p}` satisfies `|d_L| ≤ |d_F| ^ [L : F]`. -/
private theorem natAbs_discr_le_of_le_maximalUnramifiedProPF
    (L : IntermediateField F (AlgebraicClosure F)) [FiniteDimensional F L]
    (hLΩ : L ≤ maximalUnramifiedProPF F p) :
    (@discr L _ (NumberField.of_module_finite F L)).natAbs ≤
      (discr F).natAbs ^ Module.finrank F L := by
  have : NumberField L := NumberField.of_module_finite F L
  by_cases hL : L = ⊥
  · subst hL
    rw [IntermediateField.finrank_bot, pow_one,
      discr_eq_discr_of_algEquiv _
        ((IntermediateField.botEquiv F (AlgebraicClosure F)).restrictScalars ℚ)]
  · obtain ⟨M, ⟨hMfin, hMgal, -, hMun⟩, hLM⟩ := exists_isUnramGalP_le F p L hLΩ hL
    exact natAbs_discr_le_of_le F hLM hMun

/-- The kernel of a homomorphism `G → ℤ/pℤ`, as a subgroup of `G`. -/
private def kerSubgroup {G : Type*} [Group G] (χ : Additive G →+ ZMod p) : Subgroup G where
  carrier := {g | χ (Additive.ofMul g) = 0}
  mul_mem' {a b} ha hb := by
    have ha' : χ (Additive.ofMul a) = 0 := ha
    have hb' : χ (Additive.ofMul b) = 0 := hb
    change χ (Additive.ofMul (a * b)) = 0
    rw [ofMul_mul, map_add, ha', hb', add_zero]
  one_mem' := by
    change χ (Additive.ofMul 1) = 0
    rw [ofMul_one, map_zero]
  inv_mem' {a} ha := by
    have ha' : χ (Additive.ofMul a) = 0 := ha
    change χ (Additive.ofMul a⁻¹) = 0
    rw [ofMul_inv, map_neg, ha', neg_zero]

private theorem mem_kerSubgroup {G : Type*} [Group G] {χ : Additive G →+ ZMod p} {g : G} :
    g ∈ kerSubgroup p χ ↔ χ (Additive.ofMul g) = 0 := Iff.rfl

private instance kerSubgroup_normal {G : Type*} [Group G] (χ : Additive G →+ ZMod p) :
    (kerSubgroup p χ).Normal where
  conj_mem n hn g := by
    rw [mem_kerSubgroup] at hn ⊢
    rw [ofMul_mul, ofMul_mul, map_add, map_add, hn, ofMul_inv, map_neg]
    abel

private theorem isOpen_kerSubgroup {G : Type*} [Group G] [TopologicalSpace G]
    {χ : Additive G →+ ZMod p} (hχ : χ ∈ contHom p G) :
    IsOpen ((kerSubgroup p χ : Subgroup G) : Set G) :=
  (mem_contHom.mp hχ).isOpen_preimage _ (isOpen_discrete {0})

/-- A homomorphism vanishing on `K` factors through `G ⧸ K`; this is injective. -/
private theorem finite_setOf_vanish {G : Type*} [Group G] (K : Subgroup G) [Finite (G ⧸ K)] :
    {χ : Additive G →+ ZMod p | ∀ g ∈ K, χ (Additive.ofMul g) = 0}.Finite := by
  let f : {χ : Additive G →+ ZMod p | ∀ g ∈ K, χ (Additive.ofMul g) = 0} → (G ⧸ K → ZMod p) :=
    fun χ => Quotient.lift (fun g => (χ : Additive G →+ ZMod p) (Additive.ofMul g)) (by
      intro a b hab
      have hab' : a⁻¹ * b ∈ K := QuotientGroup.leftRel_apply.mp hab
      have h0 := χ.2 _ hab'
      change (χ : Additive G →+ ZMod p) (Additive.ofMul a)
        = (χ : Additive G →+ ZMod p) (Additive.ofMul b)
      have : Additive.ofMul b = Additive.ofMul a + Additive.ofMul (a⁻¹ * b) := by
        rw [← ofMul_mul, mul_inv_cancel_left]
      rw [this, map_add, h0, add_zero])
  have hf : Function.Injective f := by
    intro χ₁ χ₂ h
    apply Subtype.ext
    refine AddMonoidHom.ext fun x => ?_
    have := congrFun h (QuotientGroup.mk (Additive.toMul x))
    exact this
  exact Set.finite_coe_iff.mp (Finite.of_injective f hf)

/-- There are only finitely many continuous homomorphisms `Gal(F^{un,p}/F) → ℤ/pℤ`. -/
private theorem finite_contHom_gal :
    (Set.univ : Set (contHom p (Gal((maximalUnramifiedProPF F p)/F)))).Finite := by
  classical
  have := isGalois_maximalUnramifiedProPF F p
  set Ω := maximalUnramifiedProPF F p with hΩ
  set B := (discr F).natAbs ^ p
  -- the fixed field of a kernel, lifted to `\bar F`
  let K : contHom p (Ω ≃ₐ[F] Ω) → Subgroup (Ω ≃ₐ[F] Ω) := fun χ => kerSubgroup p χ.1
  have hKopen : ∀ χ, IsOpen ((K χ : Subgroup (Ω ≃ₐ[F] Ω)) : Set (Ω ≃ₐ[F] Ω)) :=
    fun χ => isOpen_kerSubgroup p χ.2
  let Kc : contHom p (Ω ≃ₐ[F] Ω) → ClosedSubgroup (Ω ≃ₐ[F] Ω) := fun χ =>
    ⟨K χ, Subgroup.isClosed_of_isOpen _ (hKopen χ)⟩
  let L : contHom p (Ω ≃ₐ[F] Ω) → IntermediateField F Ω := fun χ =>
    IntermediateField.fixedField (K χ)
  have hfix : ∀ χ, (L χ).fixingSubgroup = K χ := fun χ =>
    InfiniteGalois.fixingSubgroup_fixedField (Kc χ)
  have hLfin : ∀ χ, FiniteDimensional F (L χ) := fun χ =>
    (InfiniteGalois.isOpen_iff_finite (L χ)).mp (by rw [hfix]; exact hKopen χ)
  have hLdeg : ∀ χ, Module.finrank F (L χ) ≤ p := by
    intro χ
    have := hLfin χ
    have hgal : IsGalois F (L χ) :=
      (InfiniteGalois.normal_iff_isGalois (L χ)).mp (by rw [hfix]; infer_instance)
    have : (Kc χ).toSubgroup.Normal := kerSubgroup_normal p χ.1
    have e := InfiniteGalois.normalAutEquivQuotient (Kc χ)
    rw [← IsGalois.card_aut_eq_finrank, ← Nat.card_congr e.toEquiv]
    -- the quotient injects into `ℤ/pℤ`
    let q : (Ω ≃ₐ[F] Ω) ⧸ (Kc χ).1 → ZMod p :=
      Quotient.lift (fun g => (χ.1 : Additive (Ω ≃ₐ[F] Ω) →+ ZMod p) (Additive.ofMul g)) (by
        intro a b hab
        have hab' : a⁻¹ * b ∈ K χ := QuotientGroup.leftRel_apply.mp hab
        have h0 : (χ.1 : Additive (Ω ≃ₐ[F] Ω) →+ ZMod p) (Additive.ofMul (a⁻¹ * b)) = 0 := hab'
        have : Additive.ofMul b = Additive.ofMul a + Additive.ofMul (a⁻¹ * b) := by
          rw [← ofMul_mul, mul_inv_cancel_left]
        change _ = (χ.1 : Additive (Ω ≃ₐ[F] Ω) →+ ZMod p) (Additive.ofMul b)
        rw [this, map_add, h0, add_zero])
    have hq : Function.Injective q := by
      intro a b hab
      induction a using QuotientGroup.induction_on with | H a => ?_
      induction b using QuotientGroup.induction_on with | H b => ?_
      apply QuotientGroup.eq.mpr
      change (χ.1 : Additive (Ω ≃ₐ[F] Ω) →+ ZMod p) (Additive.ofMul (a⁻¹ * b)) = 0
      have hab' : (χ.1 : Additive (Ω ≃ₐ[F] Ω) →+ ZMod p) (Additive.ofMul a) =
          (χ.1 : Additive (Ω ≃ₐ[F] Ω) →+ ZMod p) (Additive.ofMul b) := hab
      rw [ofMul_mul, map_add, ofMul_inv, map_neg, hab', neg_add_cancel]
    have : Finite ((Ω ≃ₐ[F] Ω) ⧸ (Kc χ).1) := Finite.of_injective q hq
    calc Nat.card ((Ω ≃ₐ[F] Ω) ⧸ (Kc χ).1) ≤ Nat.card (ZMod p) :=
          Nat.card_le_card_of_injective q hq
      _ = p := Nat.card_zmod p
  -- lift to `\bar F`
  let L' : contHom p (Ω ≃ₐ[F] Ω) → IntermediateField F (AlgebraicClosure F) := fun χ =>
    IntermediateField.lift (L χ)
  have hL'fin : ∀ χ, FiniteDimensional F (L' χ) := fun χ => by
    have := hLfin χ
    exact LinearEquiv.finiteDimensional (IntermediateField.liftAlgEquiv (L χ)).toLinearEquiv
  have hL'deg : ∀ χ, Module.finrank F (L' χ) ≤ p := fun χ => by
    rw [← (IntermediateField.liftAlgEquiv (L χ)).toLinearEquiv.finrank_eq]
    exact hLdeg χ
  have hL'H : ∀ χ, L' χ ∈ {L : IntermediateField F (AlgebraicClosure F) |
      ∃ _ : FiniteDimensional F L, (@discr L _ (NumberField.of_module_finite F L)).natAbs ≤ B} := by
    intro χ
    have := hL'fin χ
    refine ⟨this, ?_⟩
    have h1 := natAbs_discr_le_of_le_maximalUnramifiedProPF F p (L' χ)
      (IntermediateField.lift_le (L χ))
    have h2 : (discr F).natAbs ^ Module.finrank F (L' χ) ≤ B :=
      Nat.pow_le_pow_right (Int.natAbs_pos.mpr (discr_ne_zero F)) (hL'deg χ)
    exact h1.trans h2
  -- the kernel is recovered from the lifted field
  let Φ : IntermediateField F (AlgebraicClosure F) → Set (Ω ≃ₐ[F] Ω) := fun L₀ =>
    {σ | ∀ x : Ω, (x : AlgebraicClosure F) ∈ L₀ → σ x = x}
  have hΦ : ∀ χ, ((K χ : Subgroup (Ω ≃ₐ[F] Ω)) : Set (Ω ≃ₐ[F] Ω)) = Φ (L' χ) := by
    intro χ
    ext σ
    rw [SetLike.mem_coe, ← hfix χ]
    constructor
    · intro hσ x hx
      rw [IntermediateField.mem_lift] at hx
      exact (mem_fixingSubgroup_iff _).mp hσ x hx
    · intro hσ
      refine (mem_fixingSubgroup_iff _).mpr fun x hx => ?_
      exact hσ x ((IntermediateField.mem_lift x).mpr hx)
  have hKfin : (Set.range fun χ => ((K χ : Subgroup (Ω ≃ₐ[F] Ω)) : Set (Ω ≃ₐ[F] Ω))).Finite := by
    refine ((finite_setOf_natAbs_discr_le F B).image Φ).subset ?_
    rintro _ ⟨χ, rfl⟩
    exact ⟨L' χ, hL'H χ, (hΦ χ).symm⟩
  -- each fibre is finite
  have hV : ∀ χ₀ : contHom p (Ω ≃ₐ[F] Ω), {χ : contHom p (Ω ≃ₐ[F] Ω) |
      ∀ g ∈ K χ₀, (χ.1 : Additive (Ω ≃ₐ[F] Ω) →+ ZMod p) (Additive.ofMul g) = 0}.Finite := by
    intro χ₀
    have : Finite ((Ω ≃ₐ[F] Ω) ⧸ K χ₀) := Subgroup.quotient_finite_of_isOpen _ (hKopen χ₀)
    have h := finite_setOf_vanish p (K χ₀)
    exact (h.preimage Subtype.val_injective.injOn)
  have hcover : (Set.univ : Set (contHom p (Ω ≃ₐ[F] Ω))) ⊆
      ⋃ S ∈ Set.range (fun χ => ((K χ : Subgroup (Ω ≃ₐ[F] Ω)) : Set (Ω ≃ₐ[F] Ω))),
        {χ : contHom p (Ω ≃ₐ[F] Ω) |
          ∀ g ∈ S, (χ.1 : Additive (Ω ≃ₐ[F] Ω) →+ ZMod p) (Additive.ofMul g) = 0} := by
    intro χ _
    exact Set.mem_biUnion ⟨χ, rfl⟩ (fun g hg => hg)
  refine (hKfin.biUnion fun S hS => ?_).subset hcover
  obtain ⟨χ₀, rfl⟩ := hS
  exact hV χ₀

/-- The continuous dual modulo p of the maximal everywhere-unramified pro-p Galois group of a
number field is finite-dimensional. -/
public theorem finiteDimensional_contHom :
    FiniteDimensional (ZMod p) (contHom p (MaxUnramifiedProPGaloisGroup F p)) := by
  have : Finite (contHom p ((maximalUnramifiedProPF F p) ≃ₐ[F] (maximalUnramifiedProPF F p))) :=
    Set.finite_univ_iff.mp (finite_contHom_gal F p)
  have : Finite (contHom p (MaxUnramifiedProPGaloisGroup F p)) := this
  exact Module.Finite.of_finite

/-- The generator rank of `Gal(F^{un,p}/F)` is the dimension of its continuous dual mod `p`. -/
public theorem generatorRank_eq_finrank_contHom :
    generatorRank (MaxUnramifiedProPGaloisGroup F p) =
      Module.finrank (ZMod p) (contHom p (MaxUnramifiedProPGaloisGroup F p)) := by
  have := finiteDimensional_contHom F p
  obtain ⟨S, hcard, hS⟩ := exists_card_eq_finrank_contHom p (MaxUnramifiedProPGaloisGroup F p)
    (isPGroup_quotient_openNormalSubgroup F p)
  have hgen : generatorRank (MaxUnramifiedProPGaloisGroup F p) =
      sInf {k : ℕ | ∃ S : Finset (MaxUnramifiedProPGaloisGroup F p), S.card = k ∧
        (Subgroup.closure
          (S : Set (MaxUnramifiedProPGaloisGroup F p))).topologicalClosure = ⊤} := rfl
  rw [hgen]
  apply le_antisymm
  · exact Nat.sInf_le ⟨S, hcard, hS⟩
  · obtain ⟨T, hT, hTd⟩ := Nat.sInf_mem (⟨_, S, rfl, hS⟩ : {k : ℕ | ∃ S :
      Finset (MaxUnramifiedProPGaloisGroup F p), S.card = k ∧
        (Subgroup.closure
          (S : Set (MaxUnramifiedProPGaloisGroup F p))).topologicalClosure = ⊤}.Nonempty)
    rw [← hT]
    exact finrank_contHom_le_card p _ T hTd

end MathlibExt.NumberTheory.ShafarevichRelationRank

end
