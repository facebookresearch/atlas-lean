/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Chemistry.EnumerationTopology.LigandAssignments
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Fujita's unit-subduced-cycle-index theorem -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology

/-- **Conjugate to a subgroup.** For a group $G$, a predicate $P$ on $G$ and a subgroup $K$, the
set $\{x \in G : P(x)\}$ is conjugate to $K$ if there is $g \in G$ such that, for every
$x \in G$, $P(x)$ holds exactly when $g x g^{-1} \in K$.

Source: derived here. -/
def IsConjugateTo {G : Type} [Group G] (P : G → Prop) (K : Subgroup G) : Prop :=
  ∃ g : G, ∀ x : G, P x ↔ g * x * g⁻¹ ∈ K

private theorem isConjugateTo_refl {G : Type} [Group G] (K : Subgroup G) :
    IsConjugateTo (· ∈ K) K :=
  ⟨1, fun x => by simp⟩

private theorem mark_diag_pos {G : Type} [Group G] [Finite G] (K : Subgroup G) :
    (0 : ℚ) < (Nat.card {y : G ⧸ K // ∀ k ∈ K, k • y = y} : ℚ) := by
  have : Nonempty {y : G ⧸ K // ∀ k ∈ K, k • y = y} :=
    ⟨⟨(1 : G), fun k hk => by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
      simpa using K.inv_mem hk⟩⟩
  exact Nat.cast_pos.mpr Nat.card_pos

private theorem mark_below_diag_zero {G : Type} [Group G] [Finite G] {s : ℕ}
    (K : Fin (s + 1) → Subgroup G)
    (hK_uniq : ∀ H : Subgroup G, ∃! j, IsConjugateTo (· ∈ H) (K j))
    (hK_mono : Monotone (fun j => Nat.card (K j)))
    {a b : Fin (s + 1)} (hba : b < a) :
    (Nat.card {y : G ⧸ K b // ∀ k ∈ K a, k • y = y} : ℚ) = 0 := by
  by_contra hne
  have hpos : 0 < Nat.card {y : G ⧸ K b // ∀ k ∈ K a, k • y = y} := by
    by_contra hz
    have h0 :
        Nat.card {y : G ⧸ K b // ∀ k ∈ K a, k • y = y} = 0 :=
      Nat.eq_zero_of_not_pos hz
    exact hne (by simp [h0])
  obtain ⟨⟨y, hy⟩⟩ := Nat.card_pos_iff.mp hpos |>.1
  obtain ⟨g, rfl⟩ := Quotient.exists_rep y
  have hconj_sub : ∀ k ∈ K a, g⁻¹ * k * g ∈ K b := fun k hk => by
    have hky := hy k hk
    change (k • (g : G ⧸ K b)) = (g : G ⧸ K b) at hky
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq] at hky
    have hinv := (K b).inv_mem hky
    simpa [mul_inv_rev, mul_assoc] using hinv
  let φ : K a → K b := fun k => ⟨g⁻¹ * k.1 * g, hconj_sub k.1 k.2⟩
  have hφ_inj : Function.Injective φ := fun k₁ k₂ h => by
    have h1 : g⁻¹ * k₁.1 * g = g⁻¹ * k₂.1 * g := congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel (mul_right_cancel h1))
  let instKa : Fintype (K a) := Fintype.ofFinite (K a)
  let instKb : Fintype (K b) := Fintype.ofFinite (K b)
  have hle1 : Nat.card (K a) ≤ Nat.card (K b) := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact @Fintype.card_le_of_injective _ _ instKa instKb φ hφ_inj
  have hle2 : Nat.card (K b) ≤ Nat.card (K a) := hK_mono hba.le
  have hcard_eq : Nat.card (K a) = Nat.card (K b) := le_antisymm hle1 hle2
  have hbij : Function.Bijective φ := by
    rw [@Fintype.bijective_iff_injective_and_card _ _ instKa instKb]
    exact ⟨hφ_inj, by simpa only [Nat.card_eq_fintype_card] using hcard_eq⟩
  have hconj : IsConjugateTo (· ∈ K b) (K a) := by
    refine ⟨g, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨⟨k, hk⟩, hk_eq⟩ := hbij.2 ⟨x, hx⟩
      have heq : g⁻¹ * k * g = x := congrArg Subtype.val hk_eq
      have hkx : g * x * g⁻¹ = k := by
        calc g * x * g⁻¹ = g * (g⁻¹ * k * g) * g⁻¹ := by rw [heq]
          _ = k := by group
      rwa [hkx]
    · have hsub := hconj_sub (g * x * g⁻¹) hx
      simpa [mul_assoc] using hsub
  have hab : a = b := (hK_uniq (K b)).unique hconj (isConjugateTo_refl (K b))
  exact absurd hab hba.ne'

private noncomputable def orbitCosetEquiv {G : Type} [Group G] (X : Type) [MulAction G X]
    {s : ℕ} (K : Fin (s + 1) → Subgroup G)
    (typ : MulAction.orbitRel.Quotient G X → Fin (s + 1))
    (htyp : ∀ α, ∃ x ∈ α.orbit, ∀ g : G, g • x = x ↔ g ∈ K (typ α)) :
    X ≃ Σ α : MulAction.orbitRel.Quotient G X, G ⧸ K (typ α) :=
  let x₀ (α : MulAction.orbitRel.Quotient G X) : X := Classical.choose (htyp α)
  let hx₀_orb (α : MulAction.orbitRel.Quotient G X) : x₀ α ∈ α.orbit :=
    (Classical.choose_spec (htyp α)).1
  let hx₀_stab (α : MulAction.orbitRel.Quotient G X) :
      ∀ g : G, g • x₀ α = x₀ α ↔ g ∈ K (typ α) :=
    (Classical.choose_spec (htyp α)).2
  let ψ (α : MulAction.orbitRel.Quotient G X) : G ⧸ K (typ α) → α.orbit :=
    fun q => Quotient.liftOn' q
      (fun g => ⟨g • x₀ α, by
        rw [MulAction.orbitRel.Quotient.mem_orbit]
        have hmem : (Quotient.mk'' (x₀ α) : MulAction.orbitRel.Quotient G X) = α :=
          MulAction.orbitRel.Quotient.mem_orbit.mp (hx₀_orb α)
        have heq : (Quotient.mk'' (g • x₀ α) : MulAction.orbitRel.Quotient G X) =
            Quotient.mk'' (x₀ α) := Quotient.eq.mpr ⟨g, rfl⟩
        exact heq.trans hmem⟩)
      (fun g₁ g₂ h => Subtype.ext <| by
        rw [QuotientGroup.leftRel_apply] at h
        have hs := (hx₀_stab α (g₁⁻¹ * g₂)).mpr h
        rw [mul_smul] at hs
        have := congrArg (g₁ • ·) hs
        simpa [smul_smul] using this.symm)
  let hψ_bij (α : MulAction.orbitRel.Quotient G X) : Function.Bijective (ψ α) := by
    constructor
    · intro q₁ q₂ h
      induction q₁ using Quotient.inductionOn'
      induction q₂ using Quotient.inductionOn'
      rw [Quotient.eq'', QuotientGroup.leftRel_apply, ← hx₀_stab α]
      have hval : _ = _ := congrArg Subtype.val h
      change _ • x₀ α = _ • x₀ α at hval
      rw [mul_smul, ← hval, inv_smul_smul]
    · rintro ⟨y, hy⟩
      rw [MulAction.orbitRel.Quotient.mem_orbit] at hy
      have hmem : (Quotient.mk'' (x₀ α) : MulAction.orbitRel.Quotient G X) = α :=
        MulAction.orbitRel.Quotient.mem_orbit.mp (hx₀_orb α)
      have heq : (Quotient.mk'' y : MulAction.orbitRel.Quotient G X) = Quotient.mk'' (x₀ α) :=
        hy.trans hmem.symm
      obtain ⟨g, hg⟩ := Quotient.exact heq
      refine ⟨QuotientGroup.mk g, Subtype.ext hg⟩
  (MulAction.selfEquivSigmaOrbits' G X).trans
    (Equiv.sigmaCongrRight fun α => (Equiv.ofBijective (ψ α) (hψ_bij α)).symm)

private theorem orbitCosetEquiv_symm_smul {G : Type} [Group G] {X : Type} [MulAction G X]
    {s : ℕ} {K : Fin (s + 1) → Subgroup G}
    {typ : MulAction.orbitRel.Quotient G X → Fin (s + 1)}
    (htyp : ∀ α, ∃ x ∈ α.orbit, ∀ g : G, g • x = x ↔ g ∈ K (typ α))
    (g : G) (α : MulAction.orbitRel.Quotient G X) (y : G ⧸ K (typ α)) :
    (orbitCosetEquiv X K typ htyp).symm ⟨α, g • y⟩ =
      g • (orbitCosetEquiv X K typ htyp).symm ⟨α, y⟩ := by
  induction y using Quotient.inductionOn' with | h h =>
  let e := orbitCosetEquiv X K typ htyp
  change (e.symm ⟨α, g • (h : G ⧸ K (typ α))⟩) =
    g • e.symm ⟨α, (h : G ⧸ K (typ α))⟩
  dsimp only [e, orbitCosetEquiv]
  simp only [Equiv.symm_trans_apply, Equiv.sigmaCongrRight_symm, Equiv.sigmaCongrRight_apply]
  change ((g * h) • Classical.choose (htyp α)) = g • (h • Classical.choose (htyp α))
  exact mul_smul g h _

private theorem orbitCosetEquiv_smul {G : Type} [Group G] {X : Type} [MulAction G X]
    {s : ℕ} {K : Fin (s + 1) → Subgroup G}
    {typ : MulAction.orbitRel.Quotient G X → Fin (s + 1)}
    (htyp : ∀ α, ∃ x ∈ α.orbit, ∀ g : G, g • x = x ↔ g ∈ K (typ α))
    (g : G) (x : X) :
    orbitCosetEquiv X K typ htyp (g • x) =
      ⟨(orbitCosetEquiv X K typ htyp x).1, g • (orbitCosetEquiv X K typ htyp x).2⟩ := by
  let e := orbitCosetEquiv X K typ htyp
  apply e.symm.injective
  rw [e.symm_apply_apply, orbitCosetEquiv_symm_smul htyp g _ _]
  congr 1
  exact (e.symm_apply_apply x).symm

private noncomputable def usciOrbMap {G : Type} [Group G] {X : Type} [MulAction G X]
    {s : ℕ} {K : Fin (s + 1) → Subgroup G}
    {typ : MulAction.orbitRel.Quotient G X → Fin (s + 1)}
    (htyp : ∀ α, ∃ x ∈ α.orbit, ∀ g : G, g • x = x ↔ g ∈ K (typ α))
    (i : Fin (s + 1)) (x : X) :
    Σ α : MulAction.orbitRel.Quotient G X,
      MulAction.orbitRel.Quotient (K i) (G ⧸ K (typ α)) :=
  let p := orbitCosetEquiv X K typ htyp x
  ⟨p.1, Quotient.mk'' p.2⟩

private theorem usciOrbMap_surjective {G : Type} [Group G] {X : Type} [MulAction G X]
    {s : ℕ} {K : Fin (s + 1) → Subgroup G}
    {typ : MulAction.orbitRel.Quotient G X → Fin (s + 1)}
    (htyp : ∀ α, ∃ x ∈ α.orbit, ∀ g : G, g • x = x ↔ g ∈ K (typ α))
    (i : Fin (s + 1)) : Function.Surjective (usciOrbMap htyp i) := by
  rintro ⟨α, o⟩
  let e := orbitCosetEquiv X K typ htyp
  refine ⟨e.symm ⟨α, o.out⟩, ?_⟩
  unfold usciOrbMap
  have h1 : e (e.symm ⟨α, o.out⟩) = ⟨α, o.out⟩ := e.apply_symm_apply ⟨α, o.out⟩
  change (⟨(e (e.symm ⟨α, o.out⟩)).1, Quotient.mk'' (e (e.symm ⟨α, o.out⟩)).2⟩ :
    Σ a, MulAction.orbitRel.Quotient (K i) (G ⧸ K (typ a))) = ⟨α, o⟩
  rw [h1]
  exact congrArg (Sigma.mk α) o.out_eq'

private theorem usciOrbMap_smul {G : Type} [Group G] {X : Type} [MulAction G X]
    {s : ℕ} {K : Fin (s + 1) → Subgroup G}
    {typ : MulAction.orbitRel.Quotient G X → Fin (s + 1)}
    (htyp : ∀ α, ∃ x ∈ α.orbit, ∀ g : G, g • x = x ↔ g ∈ K (typ α))
    (i : Fin (s + 1)) (k : K i) (x : X) :
    usciOrbMap htyp i (k.1 • x) = usciOrbMap htyp i x := by
  let e := orbitCosetEquiv X K typ htyp
  have hsm := orbitCosetEquiv_smul htyp k.1 x
  rcases hx : e x with ⟨α, q⟩
  have hk : e (k.1 • x) = ⟨α, k.1 • q⟩ := by rw [hsm, hx]
  change (⟨(e (k.1 • x)).1, Quotient.mk'' (e (k.1 • x)).2⟩ :
    Σ a, MulAction.orbitRel.Quotient (K i) (G ⧸ K (typ a))) =
    ⟨(e x).1, Quotient.mk'' (e x).2⟩
  rw [hx, hk]
  exact congrArg (Sigma.mk α) (Quotient.sound ⟨k, rfl⟩)

private theorem usciOrbMap_eq_iff {G : Type} [Group G] {X : Type} [MulAction G X]
    {s : ℕ} {K : Fin (s + 1) → Subgroup G}
    {typ : MulAction.orbitRel.Quotient G X → Fin (s + 1)}
    (htyp : ∀ α, ∃ x ∈ α.orbit, ∀ g : G, g • x = x ↔ g ∈ K (typ α))
    (i : Fin (s + 1)) {x y : X} :
    usciOrbMap htyp i x = usciOrbMap htyp i y ↔ ∃ k : K i, k.1 • x = y := by
  constructor
  · intro h
    let e := orbitCosetEquiv X K typ htyp
    rcases hcx : e x with ⟨α, q₁⟩
    rcases hcy : e y with ⟨β, q₂⟩
    have hmk : ∀ (z : X) {γ q}, e z = ⟨γ, q⟩ →
        usciOrbMap htyp i z = ⟨γ, Quotient.mk'' q⟩ := by
      intro z γ q hz
      unfold usciOrbMap
      change (fun p : Σ a : MulAction.orbitRel.Quotient G X, G ⧸ K (typ a) =>
        (⟨p.1, Quotient.mk'' p.2⟩ :
          Σ a, MulAction.orbitRel.Quotient (K i) (G ⧸ K (typ a)))) (e z) =
        ⟨γ, Quotient.mk'' q⟩
      rw [hz]
    have heq : (⟨α, Quotient.mk'' q₁⟩ :
        Σ a, MulAction.orbitRel.Quotient (K i) (G ⧸ K (typ a))) =
        ⟨β, Quotient.mk'' q₂⟩ :=
      (hmk x hcx).symm.trans (h.trans (hmk y hcy))
    obtain ⟨rfl, h2⟩ := Sigma.ext_iff.mp heq
    have h2' : (Quotient.mk'' q₁ : MulAction.orbitRel.Quotient (K i) (G ⧸ K (typ α))) =
        Quotient.mk'' q₂ := eq_of_heq h2
    obtain ⟨k, hk⟩ := Quotient.exact h2'
    refine ⟨k⁻¹, ?_⟩
    apply e.injective
    rw [orbitCosetEquiv_smul htyp (k⁻¹ : K i).1 x, hcx, hcy]
    refine congrArg (Sigma.mk α) ?_
    have hk' : k.1 • q₂ = q₁ := hk
    change (k.1)⁻¹ • q₁ = q₂
    rw [← hk', inv_smul_smul]
  · rintro ⟨k, rfl⟩
    exact (usciOrbMap_smul htyp i k x).symm

private theorem sigma_cast_eq {α : Type} {β : α → Type} {x y : Σ a, β a} (h : x = y) :
    cast (congrArg β (Sigma.ext_iff.mp h).1) x.2 = y.2 := by
  cases h; rfl

private theorem sigma_mk_cast {α : Type} {β : α → Type} (a : α) (p : Σ b, β b)
    (h : p.1 = a) : (⟨a, cast (congrArg β h) p.2⟩ : Σ b, β b) = p := by
  rcases p with ⟨b, q⟩
  dsimp only at h
  subst h
  rfl

private theorem card_fiber_usciOrbMap {G : Type} [Group G] {X : Type} [MulAction G X]
    {s : ℕ} {K : Fin (s + 1) → Subgroup G}
    {typ : MulAction.orbitRel.Quotient G X → Fin (s + 1)}
    (htyp : ∀ α, ∃ x ∈ α.orbit, ∀ g : G, g • x = x ↔ g ∈ K (typ α))
    (i : Fin (s + 1)) (α : MulAction.orbitRel.Quotient G X)
    (o : MulAction.orbitRel.Quotient (K i) (G ⧸ K (typ α))) :
    Nat.card {x : X // usciOrbMap htyp i x = ⟨α, o⟩} = Nat.card o.orbit := by
  let e := orbitCosetEquiv X K typ htyp
  let e1 : {x : X // usciOrbMap htyp i x = ⟨α, o⟩} ≃
      {q : G ⧸ K (typ α) // Quotient.mk'' q = o} :=
    { toFun := fun ⟨x, hx⟩ =>
        let p := e x
        have h1 : p.1 = α := (Sigma.ext_iff.mp hx).1
        have h2 : HEq (Quotient.mk'' p.2 : MulAction.orbitRel.Quotient (K i) (G ⧸ K (typ p.1)))
            o := (Sigma.ext_iff.mp hx).2
        ⟨cast (congrArg (fun a => G ⧸ K (typ a)) h1) p.2, by
          cases h1
          exact eq_of_heq h2⟩
      invFun := fun ⟨q, hq⟩ => ⟨e.symm ⟨α, q⟩, by
        unfold usciOrbMap
        have hsymm : e (e.symm ⟨α, q⟩) = ⟨α, q⟩ := e.apply_symm_apply ⟨α, q⟩
        change (⟨(e (e.symm ⟨α, q⟩)).1, Quotient.mk'' (e (e.symm ⟨α, q⟩)).2⟩ :
          Σ a, MulAction.orbitRel.Quotient (K i) (G ⧸ K (typ a))) = ⟨α, o⟩
        rw [hsymm, hq]⟩
      left_inv := fun ⟨x, hx⟩ => Subtype.ext <| by
        have h1 : (e x).1 = α := (Sigma.ext_iff.mp hx).1
        dsimp only
        rw [sigma_mk_cast α (e x) h1, e.symm_apply_apply]
      right_inv := fun ⟨q, hq⟩ => Subtype.ext <|
        sigma_cast_eq (e.apply_symm_apply ⟨α, q⟩) }
  let e2 : {q : G ⧸ K (typ α) // Quotient.mk'' q = o} ≃ o.orbit :=
    Equiv.subtypeEquivRight fun _ => MulAction.orbitRel.Quotient.mem_orbit.symm
  exact Nat.card_congr (e1.trans e2)

private theorem polya_prod_coeff {L Idx : Type} [Fintype L] [Fintype Idx]
    (w : Idx → ℕ) (θ : L → ℕ) :
    (∏ p : Idx, MvPolynomial.psum L ℚ (w p)).coeff
        (Finsupp.equivFunOnFinite.symm θ) =
      (Nat.card {h : Idx → L //
        ∑ p : Idx, Finsupp.single (h p) (w p) = Finsupp.equivFunOnFinite.symm θ} : ℚ) := by
  classical
  change (∏ p : Idx, ∑ l : L, (MvPolynomial.X l : MvPolynomial L ℚ) ^ w p).coeff
      (Finsupp.equivFunOnFinite.symm θ) = _
  rw [Fintype.prod_sum]
  have hprod : ∀ h : Idx → L,
      (∏ p : Idx, (MvPolynomial.X (h p) : MvPolynomial L ℚ) ^ w p) =
        MvPolynomial.monomial (∑ p : Idx, Finsupp.single (h p) (w p)) (1 : ℚ) := by
    intro h
    have aux : ∀ fs : Finset Idx,
        (∏ p ∈ fs, (MvPolynomial.X (h p) : MvPolynomial L ℚ) ^ w p) =
          MvPolynomial.monomial (∑ p ∈ fs, Finsupp.single (h p) (w p)) 1 := by
      intro fs
      induction fs using Finset.induction_on with
      | empty =>
          rw [Finset.prod_empty, Finset.sum_empty, MvPolynomial.monomial_zero', map_one]
      | insert a fs ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
            MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    exact aux Finset.univ
  have hsum_poly :
      (∑ h : Idx → L, ∏ p : Idx, (MvPolynomial.X (h p) : MvPolynomial L ℚ) ^ w p) =
        ∑ h : Idx → L,
          MvPolynomial.monomial (∑ p : Idx, Finsupp.single (h p) (w p)) (1 : ℚ) :=
    Finset.sum_congr rfl fun h _ => hprod h
  rw [hsum_poly, MvPolynomial.coeff_sum]
  have hcoeff :
      (∑ h : Idx → L,
        (MvPolynomial.monomial (∑ p : Idx, Finsupp.single (h p) (w p)) (1 : ℚ)).coeff
          (Finsupp.equivFunOnFinite.symm θ)) =
        ∑ h : Idx → L,
          if ∑ p : Idx, Finsupp.single (h p) (w p) = Finsupp.equivFunOnFinite.symm θ
          then (1 : ℚ) else 0 :=
    Finset.sum_congr rfl fun h _ => MvPolynomial.coeff_monomial _ _ _
  rw [hcoeff, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem usci_fiber_content_iff {G : Type} [Group G]
    {X : Type} [MulAction G X] [Finite X] {L : Type} [Finite L]
    {s : ℕ} {K : Fin (s + 1) → Subgroup G}
    {typ : MulAction.orbitRel.Quotient G X → Fin (s + 1)}
    (htyp : ∀ α, ∃ x ∈ α.orbit, ∀ g : G, g • x = x ↔ g ∈ K (typ α))
    (i : Fin (s + 1)) (θ : L → ℕ)
    [Fintype (MulAction.orbitRel.Quotient G X)]
    [∀ α : MulAction.orbitRel.Quotient G X,
      Fintype (MulAction.orbitRel.Quotient (K i) (G ⧸ K (typ α)))]
    (h : (Σ α : MulAction.orbitRel.Quotient G X,
      MulAction.orbitRel.Quotient (K i) (G ⧸ K (typ α))) → L) :
    h ∘ usciOrbMap htyp i ∈ contentMaps X L θ ↔
      (∑ p : Σ α : MulAction.orbitRel.Quotient G X,
        MulAction.orbitRel.Quotient (K i) (G ⧸ K (typ α)),
          Finsupp.single (h p) (Nat.card p.2.orbit)) =
        Finsupp.equivFunOnFinite.symm θ := by
  classical
  let Ω := MulAction.orbitRel.Quotient G X
  let Q (α : Ω) := MulAction.orbitRel.Quotient (K i) (G ⧸ K (typ α))
  have hfib : ∀ l : L,
      Nat.card {x : X // (h ∘ usciOrbMap htyp i) x = l} =
        (∑ p : Σ α : Ω, Q α, Finsupp.single (h p) (Nat.card p.2.orbit)) l := by
    intro l
    dsimp only [Function.comp_apply]
    let eSub : {x : X // h (usciOrbMap htyp i x) = l} ≃
        Σ p : {p : Σ α : Ω, Q α // h p = l}, {x : X // usciOrbMap htyp i x = p.1} :=
      { toFun := fun x => ⟨⟨usciOrbMap htyp i x.1, x.2⟩, ⟨x.1, rfl⟩⟩
        invFun := fun ⟨p, x⟩ => ⟨x.1, by simp [x.2, p.2]⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, hx⟩⟩ => by cases hx; rfl }
    rw [Nat.card_congr eSub, Nat.card_sigma]
    have hcard_sum :
        (∑ p : {p : Σ α : Ω, Q α // h p = l},
          Nat.card {x : X // usciOrbMap htyp i x = p.1}) =
          ∑ p : {p : Σ α : Ω, Q α // h p = l}, Nat.card p.1.2.orbit :=
      Finset.sum_congr rfl fun p _ => by
        rw [← Sigma.eta p.1, card_fiber_usciOrbMap htyp i p.1.1 p.1.2]
    rw [hcard_sum, Finset.sum_apply']
    simp_rw [Finsupp.single_apply]
    let fs := (Finset.univ : Finset (Σ α : Ω, Q α)).filter (fun p => h p = l)
    have hfil :
        (∑ p : {p : Σ α : Ω, Q α // h p = l}, Nat.card p.1.2.orbit) =
          Finset.sum fs (fun p => Nat.card p.2.orbit) := by
      let esub : {p : Σ α : Ω, Q α // h p = l} ≃ fs :=
        { toFun := fun p => ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩⟩
          invFun := fun p => ⟨p.1, (Finset.mem_filter.mp p.2).2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [← Finset.sum_coe_sort fs]
      exact Fintype.sum_equiv esub _ _ fun _ => rfl
    rw [hfil, Finset.sum_filter]
  constructor
  · intro hm
    ext l
    rw [← hfib l, hm l]
    rfl
  · intro heq l
    rw [hfib l, heq]
    rfl

private theorem prod_sigma_eq_finprod {Ω : Type} {Q : Ω → Type} {M : Type*} [CommMonoid M]
    [Fintype Ω] [∀ α, Fintype (Q α)] (f : (α : Ω) → Q α → M) :
    (∏ᶠ α : Ω, ∏ᶠ o : Q α, f α o) = ∏ p : Σ α : Ω, Q α, f p.1 p.2 := by
  simp_rw [finprod_eq_prod_of_fintype]
  exact (Fintype.prod_sigma' f).symm

private theorem polya_usci_coeff {G : Type} [Group G] [Finite G]
    (X : Type) [MulAction G X] [Finite X] (L : Type) [Fintype L]
    {s : ℕ} (K : Fin (s + 1) → Subgroup G)
    (typ : MulAction.orbitRel.Quotient G X → Fin (s + 1))
    (htyp : ∀ α, ∃ x ∈ α.orbit, ∀ g : G, g • x = x ↔ g ∈ K (typ α))
    (θ : L → ℕ) (i : Fin (s + 1)) :
    (Nat.card {f : X → L //
        f ∈ contentMaps X L θ ∧ ∀ k ∈ K i, ∀ x, f (k⁻¹ • x) = f x} : ℚ) =
      (∏ᶠ α, ∏ᶠ o : MulAction.orbitRel.Quotient (K i) (G ⧸ K (typ α)),
        MvPolynomial.psum L ℚ (Nat.card o.orbit)).coeff
          (Finsupp.equivFunOnFinite.symm θ) := by
  let Ω := MulAction.orbitRel.Quotient G X
  let Q (α : Ω) := MulAction.orbitRel.Quotient (K i) (G ⧸ K (typ α))
  let instΩ : Fintype Ω := Fintype.ofFinite Ω
  let instQ (α : Ω) : Fintype (Q α) := Fintype.ofFinite (Q α)
  let instIdx : Fintype (Σ α : Ω, Q α) := @Sigma.instFintype Ω Q instQ instΩ
  have hfin := @prod_sigma_eq_finprod Ω Q (MvPolynomial L ℚ) _ instΩ instQ
    (fun _ o => MvPolynomial.psum L ℚ (Nat.card o.orbit))
  change _ = (∏ᶠ α : Ω, ∏ᶠ o : Q α, MvPolynomial.psum L ℚ (Nat.card o.orbit)).coeff _
  rw [hfin]
  have hpol := @polya_prod_coeff L (Σ α : Ω, Q α) _ instIdx (fun p => Nat.card p.2.orbit) θ
  rw [hpol]
  let eC : {h : (Σ α : Ω, Q α) → L // h ∘ usciOrbMap htyp i ∈ contentMaps X L θ} ≃
      {h : (Σ α : Ω, Q α) → L //
        @Finset.sum (Σ α : Ω, Q α) (L →₀ ℕ) _ (@Finset.univ _ instIdx)
          (fun p => Finsupp.single (h p) (Nat.card p.2.orbit)) =
            Finsupp.equivFunOnFinite.symm θ} :=
    Equiv.subtypeEquivRight fun h =>
      @usci_fiber_content_iff G _ X _ _ L _ s K typ htyp i θ instΩ instQ h
  let eF : {f : X → L //
        f ∈ contentMaps X L θ ∧ ∀ k ∈ K i, ∀ x, f (k⁻¹ • x) = f x} ≃
      {h : (Σ α : Ω, Q α) → L // h ∘ usciOrbMap htyp i ∈ contentMaps X L θ} :=
    { toFun := fun f =>
        ⟨fun p => f.1 (Classical.choose (usciOrbMap_surjective htyp i p)), by
          have heq : (fun p => f.1 (Classical.choose (usciOrbMap_surjective htyp i p))) ∘
              usciOrbMap htyp i = f.1 := by
            funext x
            obtain ⟨k, hk⟩ := (usciOrbMap_eq_iff htyp i).mp
              (Classical.choose_spec (usciOrbMap_surjective htyp i (usciOrbMap htyp i x)))
            change f.1 (Classical.choose _) = f.1 x
            rw [eq_inv_smul_iff.mpr hk]
            exact f.2.2 k.1 k.2 x
          rw [heq]
          exact f.2.1⟩
      invFun := fun h => ⟨h.1 ∘ usciOrbMap htyp i, h.2, fun k hk x =>
        congrArg h.1 (usciOrbMap_smul htyp i ⟨k⁻¹, (K i).inv_mem hk⟩ x)⟩
      left_inv := fun f => Subtype.ext <| funext fun x => by
        obtain ⟨k, hk⟩ := (usciOrbMap_eq_iff htyp i).mp
          (Classical.choose_spec (usciOrbMap_surjective htyp i (usciOrbMap htyp i x)))
        change f.1 (Classical.choose _) = f.1 x
        rw [eq_inv_smul_iff.mpr hk]
        exact f.2.2 k.1 k.2 x
      right_inv := fun h => Subtype.ext <| funext fun p =>
        congrArg h.1 (Classical.choose_spec (usciOrbMap_surjective htyp i p)) }
  exact congrArg (Nat.cast : ℕ → ℚ) (Nat.card_congr (eF.trans eC))

private theorem comp_smul_mem_contentMaps {G : Type} [Group G]
    {X : Type} [MulAction G X] {L : Type} (θ : L → ℕ)
    {f : X → L} (hf : f ∈ contentMaps X L θ) (g : G) :
    (fun x => f (g⁻¹ • x)) ∈ contentMaps X L θ := by
  intro l
  let e : {x : X // f x = l} ≃ {x : X // f (g⁻¹ • x) = l} :=
    { toFun := fun x => ⟨g • x.1, by simp [x.2]⟩
      invFun := fun y => ⟨g⁻¹ • y.1, y.2⟩
      left_inv := fun ⟨x, _⟩ => by simp
      right_inv := fun ⟨y, _⟩ => by simp }
  exact (Nat.card_congr e.symm).trans (hf l)

private theorem sum_by_fiber {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (p : α → β) (g : α → ℕ) :
    (∑ a : α, g a) = ∑ b : β, ∑ a : {a : α // p a = b}, g a.1 := by
  rw [← Fintype.sum_sigma']
  exact (Fintype.sum_equiv (Equiv.sigmaFiberEquiv p) _ _ fun _ => rfl).symm

private theorem mark_and_burnside_usci {G : Type} [Group G]
    (X : Type) [MulAction G X] [Finite X] (L : Type) [Finite L]
    {s : ℕ} (K : Fin (s + 1) → Subgroup G)
    (hK_uniq : ∀ H : Subgroup G, ∃! j, IsConjugateTo (· ∈ H) (K j))
    (θ : L → ℕ)
    [MulAction G (contentMaps X L θ)]
    (hsmul : ∀ (g : G) (f : contentMaps X L θ) (x : X),
      (g • f : contentMaps X L θ).1 x = f.1 (g⁻¹ • x)) :
    let M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ :=
      Matrix.of fun i j => (Nat.card {y : G ⧸ K j // ∀ k ∈ K i, k • y = y} : ℚ)
    let F : Fin (s + 1) → ℚ := fun i =>
      (Nat.card {f : X → L //
        f ∈ contentMaps X L θ ∧ ∀ k ∈ K i, ∀ x, f (k⁻¹ • x) = f x} : ℚ)
    let A : Fin (s + 1) → ℚ := fun j =>
      (Nat.card {o : Isomers G X L θ // ∃ f, Quot.mk _ f = o ∧
        IsConjugateTo (fun g => ∀ x, (f : X → L) (g⁻¹ • x) = (f : X → L) x) (K j)} : ℚ)
    F = Matrix.vecMul A M.transpose ∧ ∑ j, A j = (Nat.card (Isomers G X L θ) : ℚ) := by
  classical
  have : Finite (Isomers G X L θ) :=
    Finite.of_surjective
      (Quot.mk (fun a b : contentMaps X L θ => IsSameIsomer G a.1 b.1)) Quot.mk_surjective
  have hsame : ∀ a b : contentMaps X L θ,
      IsSameIsomer G (a : X → L) b ↔ ∃ g : G, g • a = b := fun a b => by
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g, Subtype.ext <| funext fun x => (hsmul g a x).trans (hg x).symm⟩
    · rintro ⟨g, rfl⟩
      exact ⟨g, fun x => hsmul g a x⟩
  have hquot_eq : ∀ f₁ f₂ : contentMaps X L θ,
      (Quot.mk (fun a b : contentMaps X L θ => IsSameIsomer G (a : X → L) b) f₁ =
        Quot.mk (fun a b : contentMaps X L θ => IsSameIsomer G (a : X → L) b) f₂) ↔
        ∃ g : G, g • f₁ = f₂ := by
    let eQ : Isomers G X L θ ≃ MulAction.orbitRel.Quotient G (contentMaps X L θ) :=
      { toFun := Quot.lift (Quotient.mk (MulAction.orbitRel G (contentMaps X L θ))) fun a b h =>
          @Quotient.sound _ (MulAction.orbitRel G (contentMaps X L θ)) _ _ <|
            MulAction.orbitRel_apply.mpr <| MulAction.mem_orbit_iff.mpr <| by
              obtain ⟨g, rfl⟩ := (hsame a b).mp h
              exact ⟨g⁻¹, inv_smul_smul g a⟩
        invFun := fun q => Quotient.liftOn q (Quot.mk _) fun a b h => by
          obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
          exact Quot.sound ((hsame a b).mpr ⟨g⁻¹, inv_smul_eq_iff.mpr hg.symm⟩)
        left_inv := fun q => Quot.inductionOn q fun _ => rfl
        right_inv := fun q => Quotient.inductionOn q fun _ => rfl }
    intro f₁ f₂
    constructor
    · intro heq
      have h' := congrArg eQ heq
      change Quotient.mk (MulAction.orbitRel G _) f₁ = Quotient.mk _ f₂ at h'
      have hmem := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp (Quotient.exact h'))
      obtain ⟨g, hg⟩ := hmem
      exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩
    · rintro ⟨g, rfl⟩
      exact Quot.sound ((hsame f₁ (g • f₁)).mpr ⟨g, rfl⟩)
  let stabPred (f : contentMaps X L θ) : G → Prop := fun g => ∀ x, f.1 (g⁻¹ • x) = f.1 x
  have hstab_iff : ∀ (f : contentMaps X L θ) (g : G),
      stabPred f g ↔ g ∈ MulAction.stabilizer G f := fun f g => by
    constructor
    · intro hg
      exact Subtype.ext <| funext fun x => (hsmul g f x).trans (hg x)
    · intro hg x
      exact (hsmul g f x).symm.trans (congrFun (congrArg Subtype.val hg) x)
  have hconj_orbit : ∀ {f₁ f₂ : contentMaps X L θ} {j : Fin (s + 1)},
      Quot.mk (fun a b : contentMaps X L θ => IsSameIsomer G a.1 b.1) f₁ =
        Quot.mk _ f₂ →
        (IsConjugateTo (stabPred f₁) (K j) ↔ IsConjugateTo (stabPred f₂) (K j)) := by
    intro f₁ f₂ j hq
    obtain ⟨h, rfl⟩ := (hquot_eq f₁ f₂).mp hq
    have hs : ∀ g : G, stabPred (h • f₁) g ↔ stabPred f₁ (h⁻¹ * g * h) := fun g => by
      rw [hstab_iff, hstab_iff, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
      constructor
      · intro hg
        have h' := congrArg (h⁻¹ • ·) hg
        simpa [mul_smul] using h'
      · intro hg
        have h' := congrArg (h • ·) hg
        simpa [mul_smul] using h'
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g * h⁻¹, fun x => (hs x).trans ((hg (h⁻¹ * x * h)).trans ?_)⟩
      simp [mul_assoc]
    · rintro ⟨g, hg⟩
      refine ⟨g * h, fun y => ?_⟩
      have h1 : stabPred f₁ y ↔ stabPred (h • f₁) (h * y * h⁻¹) := by
        simpa [mul_assoc] using (hs (h * y * h⁻¹)).symm
      refine h1.trans ((hg (h * y * h⁻¹)).trans ?_)
      simp [mul_assoc]
  let cls (o : Isomers G X L θ) : Fin (s + 1) :=
    Classical.choose
      (hK_uniq (MulAction.stabilizer G (Classical.choose (Quot.exists_rep o)))).exists
  have hcls_spec (o : Isomers G X L θ) : ∀ j,
      (∃ f, Quot.mk _ f = o ∧ IsConjugateTo (stabPred f) (K j)) ↔ cls o = j := by
    intro j
    let f₀ := Classical.choose (Quot.exists_rep o)
    have hf₀ : Quot.mk _ f₀ = o := Classical.choose_spec (Quot.exists_rep o)
    have huniq := Classical.choose_spec
      (hK_uniq (MulAction.stabilizer G f₀)).exists
    have hcls : IsConjugateTo (stabPred f₀) (K (cls o)) := by
      rcases huniq with ⟨g, hg⟩
      exact ⟨g, fun x => (hstab_iff f₀ x).trans (hg x)⟩
    constructor
    · rintro ⟨f, hf, hc⟩
      have hc0 : IsConjugateTo (stabPred f₀) (K j) :=
        (hconj_orbit (hf₀.trans hf.symm)).mpr hc
      have h0j : IsConjugateTo (· ∈ MulAction.stabilizer G f₀) (K j) := by
        rcases hc0 with ⟨g, hg⟩
        exact ⟨g, fun x => (hstab_iff f₀ x).symm.trans (hg x)⟩
      exact ((hK_uniq (MulAction.stabilizer G f₀)).unique huniq h0j)
    · rintro rfl
      exact ⟨f₀, hf₀, hcls⟩
  have hA_card : ∀ j,
      Nat.card {o : Isomers G X L θ //
        ∃ f, Quot.mk _ f = o ∧ IsConjugateTo (stabPred f) (K j)} =
        Nat.card {o : Isomers G X L θ // cls o = j} := fun j =>
    Nat.card_congr (Equiv.subtypeEquivRight fun o => hcls_spec o j)
  have hsumA : ∑ j, (Nat.card {o : Isomers G X L θ //
      ∃ f, Quot.mk _ f = o ∧ IsConjugateTo (stabPred f) (K j)} : ℚ) =
      (Nat.card (Isomers G X L θ) : ℚ) := by
    have hnat : (∑ j : Fin (s + 1), Nat.card {o : Isomers G X L θ // cls o = j}) =
        Nat.card (Isomers G X L θ) := by
      rw [← Nat.card_sigma]
      exact Nat.card_congr (Equiv.sigmaFiberEquiv cls)
    simp_rw [hA_card]
    exact_mod_cast hnat
  refine ⟨funext fun i => ?_, hsumA⟩
  rw [Matrix.vecMul_apply_eq_sum]
  dsimp only [Matrix.of_apply, Matrix.transpose_apply]
  let f₀ (o : Isomers G X L θ) : contentMaps X L θ := Classical.choose (Quot.exists_rep o)
  let g₀ (o : Isomers G X L θ) : G :=
    Classical.choose (Classical.choose_spec (hK_uniq (MulAction.stabilizer G (f₀ o))).exists)
  let fStar (o : Isomers G X L θ) : contentMaps X L θ := g₀ o • f₀ o
  have hfStar_quot (o : Isomers G X L θ) : Quot.mk _ (fStar o) = o := by
    have hf₀ : Quot.mk _ (f₀ o) = o := Classical.choose_spec (Quot.exists_rep o)
    exact ((hquot_eq (f₀ o) (fStar o)).mpr ⟨g₀ o, rfl⟩).symm.trans hf₀
  have hfStar_stab (o : Isomers G X L θ) :
      MulAction.stabilizer G (fStar o) = K (cls o) := by
    have hg₀ : ∀ x, x ∈ MulAction.stabilizer G (f₀ o) ↔
        g₀ o * x * (g₀ o)⁻¹ ∈ K (cls o) :=
      Classical.choose_spec (Classical.choose_spec
        (hK_uniq (MulAction.stabilizer G (f₀ o))).exists)
    ext x
    rw [MulAction.mem_stabilizer_iff]
    change x • (g₀ o • f₀ o) = g₀ o • f₀ o ↔ x ∈ K (cls o)
    constructor
    · intro hx
      have hx' : ((g₀ o)⁻¹ * x * g₀ o) • f₀ o = f₀ o := by
        have h' := congrArg ((g₀ o)⁻¹ • ·) hx
        simpa [mul_smul] using h'
      have hx'' := (hg₀ _).mp (MulAction.mem_stabilizer_iff.mpr hx')
      simpa [mul_assoc] using hx''
    · intro hx
      have hx'' : ((g₀ o)⁻¹ * x * g₀ o) ∈ MulAction.stabilizer G (f₀ o) :=
        (hg₀ _).mpr (by simpa [mul_assoc] using hx)
      have h' := congrArg (g₀ o • ·) (MulAction.mem_stabilizer_iff.mp hx'')
      simpa [mul_smul] using h'
  have hfix_orbit : ∀ o : Isomers G X L θ,
      Nat.card {f : contentMaps X L θ // Quot.mk _ f = o ∧ ∀ k ∈ K i, k • f = f} =
        Nat.card {y : G ⧸ K (cls o) // ∀ k ∈ K i, k • y = y} := fun o => by
    let ψ : G ⧸ K (cls o) → {f : contentMaps X L θ // Quot.mk _ f = o} :=
      fun y => Quotient.liftOn' y
        (fun g => ⟨g • fStar o,
          ((hquot_eq (fStar o) (g • fStar o)).mpr ⟨g, rfl⟩).symm.trans (hfStar_quot o)⟩)
        (fun g₁ g₂ h => Subtype.ext <| by
          rw [QuotientGroup.leftRel_apply, ← hfStar_stab o, MulAction.mem_stabilizer_iff] at h
          have := congrArg (g₁ • ·) h
          simpa [mul_smul] using this.symm)
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · intro y₁ y₂ h
        induction y₁ using Quotient.inductionOn'
        induction y₂ using Quotient.inductionOn'
        rw [Quotient.eq'', QuotientGroup.leftRel_apply, ← hfStar_stab o,
          MulAction.mem_stabilizer_iff]
        have hval := congrArg Subtype.val h
        change _ • fStar o = _ • fStar o at hval
        rw [mul_smul, ← hval, inv_smul_smul]
      · rintro ⟨f, hf⟩
        obtain ⟨g, rfl⟩ := (hquot_eq (fStar o) f).mp ((hfStar_quot o).trans hf.symm)
        exact ⟨QuotientGroup.mk g, rfl⟩
    have hψ_smul : ∀ (k : G) (y : G ⧸ K (cls o)),
        (ψ (k • y)).1 = k • (ψ y).1 := fun k y => by
      induction y using Quotient.inductionOn'
      exact mul_smul _ _ _
    let eQ := Equiv.ofBijective ψ hψ_bij
    let eFix : {f : contentMaps X L θ // Quot.mk _ f = o ∧ ∀ k ∈ K i, k • f = f} ≃
        {y : G ⧸ K (cls o) // ∀ k ∈ K i, k • y = y} :=
      { toFun := fun ⟨f, hf⟩ =>
          ⟨eQ.symm ⟨f, hf.1⟩, fun k hk => by
            apply eQ.injective
            apply Subtype.ext
            change (ψ (k • eQ.symm ⟨f, hf.1⟩)).1 = (ψ (eQ.symm ⟨f, hf.1⟩)).1
            rw [hψ_smul k]
            have ha := congrArg Subtype.val (eQ.apply_symm_apply ⟨f, hf.1⟩)
            change (ψ (eQ.symm ⟨f, hf.1⟩)).1 = f at ha
            rw [ha]
            exact hf.2 k hk⟩
        invFun := fun y =>
          ⟨(ψ y.1).1, (ψ y.1).2, fun k hk => by
            rw [← hψ_smul k y.1, y.2 k hk]⟩
        left_inv := fun f => Subtype.ext <| by
          change (eQ (eQ.symm ⟨f.1, f.2.1⟩)).1 = f.1
          exact congrArg Subtype.val (eQ.apply_symm_apply ⟨f.1, f.2.1⟩)
        right_inv := fun ⟨y, hy⟩ => Subtype.ext <| eQ.symm_apply_apply y }
    exact Nat.card_congr eFix
  have hFix_eq :
      Nat.card {f : X → L //
          f ∈ contentMaps X L θ ∧ ∀ k ∈ K i, ∀ x, f (k⁻¹ • x) = f x} =
        Nat.card {f : contentMaps X L θ // ∀ k ∈ K i, k • f = f} := by
    let eF : {f : X → L //
          f ∈ contentMaps X L θ ∧ ∀ k ∈ K i, ∀ x, f (k⁻¹ • x) = f x} ≃
        {f : contentMaps X L θ // ∀ k ∈ K i, k • f = f} :=
      { toFun := fun f => ⟨⟨f.1, f.2.1⟩, fun k hk =>
          (hstab_iff ⟨f.1, f.2.1⟩ k).mp (f.2.2 k hk)⟩
        invFun := fun f => ⟨f.1.1, f.1.2, fun k hk =>
          (hstab_iff f.1 k).mpr (f.2 k hk)⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    exact Nat.card_congr eF
  have hsum_nat :
      Nat.card {f : contentMaps X L θ // ∀ k ∈ K i, k • f = f} =
        ∑ j : Fin (s + 1),
          Nat.card {o : Isomers G X L θ //
            ∃ f, Quot.mk _ f = o ∧ IsConjugateTo (stabPred f) (K j)} *
            Nat.card {y : G ⧸ K j // ∀ k ∈ K i, k • y = y} := by
    let instIso : Fintype (Isomers G X L θ) := Fintype.ofFinite (Isomers G X L θ)
    let ePart : {f : contentMaps X L θ // ∀ k ∈ K i, k • f = f} ≃
        Σ o : Isomers G X L θ,
          {f : contentMaps X L θ // Quot.mk _ f = o ∧ ∀ k ∈ K i, k • f = f} :=
      { toFun := fun ⟨f, hf⟩ => ⟨Quot.mk _ f, ⟨f, rfl, hf⟩⟩
        invFun := fun ⟨_, ⟨f, _, hf⟩⟩ => ⟨f, hf⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨o, ⟨f, hq, hf⟩⟩ => by subst hq; rfl }
    rw [Nat.card_congr ePart, @Nat.card_sigma _ _ instIso _]
    have hgroup := @sum_by_fiber (Isomers G X L θ) (Fin (s + 1)) instIso _ _ cls
      (fun o => Nat.card {f : contentMaps X L θ //
        Quot.mk _ f = o ∧ ∀ k ∈ K i, k • f = f})
    rw [hgroup]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA_card j]
    have hcon :
        (@Finset.sum {o : Isomers G X L θ // cls o = j} ℕ _
          (@Finset.univ _ (@Subtype.fintype _ _ _ instIso))
          (fun o => Nat.card {f : contentMaps X L θ //
            Quot.mk _ f = o.1 ∧ ∀ k ∈ K i, k • f = f})) =
          @Finset.sum {o : Isomers G X L θ // cls o = j} ℕ _
            (@Finset.univ _ (@Subtype.fintype _ _ _ instIso))
            (fun _ => Nat.card {y : G ⧸ K j // ∀ k ∈ K i, k • y = y}) :=
      Finset.sum_congr rfl fun o _ => by
        rw [hfix_orbit o.1, o.2]
    rw [hcon, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← @Nat.card_eq_fintype_card _ (@Subtype.fintype _ _ _ instIso)]
  rw [hFix_eq]
  exact_mod_cast hsum_nat

private theorem mark_and_burnside {G : Type} [Group G]
    (X : Type) [MulAction G X] [Finite X] (L : Type) [Finite L]
    {s : ℕ} (K : Fin (s + 1) → Subgroup G)
    (hK_uniq : ∀ H : Subgroup G, ∃! j, IsConjugateTo (· ∈ H) (K j))
    (θ : L → ℕ) :
    let M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ :=
      Matrix.of fun i j => (Nat.card {y : G ⧸ K j // ∀ k ∈ K i, k • y = y} : ℚ)
    let F : Fin (s + 1) → ℚ := fun i =>
      (Nat.card {f : X → L //
        f ∈ contentMaps X L θ ∧ ∀ k ∈ K i, ∀ x, f (k⁻¹ • x) = f x} : ℚ)
    let A : Fin (s + 1) → ℚ := fun j =>
      (Nat.card {o : Isomers G X L θ // ∃ f, Quot.mk _ f = o ∧
        IsConjugateTo (fun g => ∀ x, (f : X → L) (g⁻¹ • x) = (f : X → L) x) (K j)} : ℚ)
    F = Matrix.vecMul A M.transpose ∧ ∑ j, A j = (Nat.card (Isomers G X L θ) : ℚ) := by
  let instMA : MulAction G (contentMaps X L θ) :=
    { smul := fun g f => ⟨fun x => f.1 (g⁻¹ • x), comp_smul_mem_contentMaps θ f.2 g⟩
      one_smul := fun f => Subtype.ext <| funext fun x => by
        change f.1 ((1 : G)⁻¹ • x) = f.1 x
        rw [inv_one, one_smul]
      mul_smul := fun g₁ g₂ f => Subtype.ext <| funext fun x => by
        change f.1 ((g₁ * g₂)⁻¹ • x) = f.1 (g₂⁻¹ • (g₁⁻¹ • x))
        rw [mul_inv_rev, mul_smul] }
  exact @mark_and_burnside_usci G _ X _ _ L _ s K hK_uniq θ instMA fun _ _ _ => rfl

/-- **Fujita's unit-subduced-cycle-index theorem.** As stated by S. Fujita and by W. Hässelbarth and
A. Kerber (below), the target statement to prove here: let a finite group $G$ act on a finite set
$X$ of sites, let $L$ be a finite set of ligand types, and let $K_0, \dots, K_s$ be subgroups of $G$
such that every subgroup of $G$ is conjugate to exactly one $K_j$, with $|K_0| \le \dots \le |K_s|$,
$K_0 = \{e\}$ and $K_s = G$. Let every orbit $\alpha$ of $G$ on $X$ contain a point whose stabilizer
is $K_{j(\alpha)}$. Let $M$ be the $(s+1) \times (s+1)$ matrix over $\mathbb{Q}$ whose entry
$M_{ij}$ is the number of cosets in $G/K_j$ fixed by every element of $K_i$. Then

1. $M_{ij} = 0$ for $i > j$, $M_{ii} > 0$ for every $i$, and $\det M$ is invertible;
2. for every content $\theta : L \to \mathbb{N}$, let $F_i(\theta)$ be the number of maps
   $f : X \to L$ of content $\theta$ (with $\theta(\ell)$ sites of type $\ell$ for every $\ell$)
   such that $f(k^{-1} x) = f(x)$ for all $k \in K_i$ and $x \in X$, and let $A_j(\theta)$ be
   the number of isomers of content $\theta$ (orbits of $G$ on these maps for
   $f \mapsto f \circ g^{-1}$) containing a map whose stabilizer
   $\{g \in G : f(g^{-1} x) = f(x) \text{ for all } x\}$ is conjugate to $K_j$. Then
   $F_i(\theta)$ is the coefficient of $\prod_\ell x_\ell^{\theta(\ell)}$ in the polynomial
   $\prod_\alpha \prod_O p_{|O|}$, where $\alpha$ runs over the orbits of $G$ on $X$, $O$ over
   the orbits of $K_i$ on $G/K_{j(\alpha)}$, and $p_d = \sum_{\ell \in L} x_\ell^d$;
   $F(\theta) = A(\theta)\,M^{\mathsf T}$ and $A(\theta) = F(\theta)\,(M^{\mathsf T})^{-1}$
   as row vectors; and $\sum_j A_j(\theta)$ is the number of isomers of content $\theta$.

Here an infinite set counts as having $0$ elements, and products are over finite index sets.

Source: W. Hässelbarth and A. Kerber, *Chirality and permutational isomers*, MATCH Commun. Math.
Comput. Chem. 61 (2009), 149–216 (§9, pp. 201–204: the numbers of invariant elements through the
table of marks and the numbers of orbits of each stabilizer class, p. 202; the table of marks
triangular with nonzero diagonal entries for the classes ordered by decreasing subgroup size, p.
203; Burnside's lemma 9.2 and Corollary 9.3, p. 204). S. Fujita, *Standard mark table and standard
USCI-CF table of the point group $D_{6h}$. Unification of candidates derived from different
$D_{6h}$-skeletons*, MATCH Commun. Math. Comput. Chem. 87 (2022), 481–525 (§5, pp. 498–499: the
subduced cycle index of a skeleton as the product, over its orbits, of the unit subduced cycle
indices of their coset representations; §6, p. 500: the fixed-point-matrix method, which obtains
the numbers of derivatives of each symmetry from subduced cycle indices and the mark table), and
*Restricted enumerations by the unit-subduced-cycle-index (USCI) approach. III. The
restricted-partial-cycle-index (RPCI) method for treating interactions between two or more orbits*,
MATCH Commun. Math. Comput. Chem. 69 (2013), 311–332 (§2.1, pp. 312–313: the numbers of fixed
points, read off subduced cycle indices, multiplied by the inverse mark table to give the numbers
of derivatives of each subgroup; §2.2, p. 314: the form without chirality fittingness), both
crediting S. Fujita, *Subduction of coset representations. An application to enumeration of
chemical structures with achiral and chiral ligands*, J. Math. Chem. 5 (1990), 121–156. The cited
sources do not state the coefficient form of $F_i(\theta)$ with the power sums $p_d$ or the count
$\sum_j A_j(\theta)$ of all isomers; they are part of the target statement to prove here. -/
public theorem fujita_usci :
    ∀ (G : Type) [Group G] [Finite G] (X : Type) [MulAction G X] [Finite X]
      (L : Type) [Fintype L] (s : ℕ) (K : Fin (s + 1) → Subgroup G),
      (∀ H : Subgroup G, ∃! j, IsConjugateTo (· ∈ H) (K j)) →
      Monotone (fun j => Nat.card (K j)) → K 0 = ⊥ → K (Fin.last s) = ⊤ →
      ∀ typ : MulAction.orbitRel.Quotient G X → Fin (s + 1),
        (∀ α, ∃ x ∈ α.orbit, ∀ g : G, g • x = x ↔ g ∈ K (typ α)) →
        let M : Matrix (Fin (s + 1)) (Fin (s + 1)) ℚ :=
          Matrix.of fun i j => (Nat.card {y : G ⧸ K j // ∀ k ∈ K i, k • y = y} : ℚ)
        (∀ a b, b < a → M a b = 0) ∧ (∀ a, 0 < M a a) ∧ IsUnit M.det ∧
        ∀ θ : L → ℕ,
          let F : Fin (s + 1) → ℚ := fun i =>
            (Nat.card {f : X → L // f ∈ contentMaps X L θ ∧
              ∀ k ∈ K i, ∀ x, f (k⁻¹ • x) = f x} : ℚ)
          let A : Fin (s + 1) → ℚ := fun j =>
            (Nat.card {o : Isomers G X L θ // ∃ f, Quot.mk _ f = o ∧
              IsConjugateTo (fun g => ∀ x, (f : X → L) (g⁻¹ • x) = (f : X → L) x) (K j)} : ℚ)
          (∀ i, F i = (∏ᶠ α, ∏ᶠ o : MulAction.orbitRel.Quotient (K i) (G ⧸ K (typ α)),
            MvPolynomial.psum L ℚ (Nat.card o.orbit)).coeff
              (Finsupp.equivFunOnFinite.symm θ)) ∧
          F = Matrix.vecMul A M.transpose ∧
          A = Matrix.vecMul F M.transpose⁻¹ ∧
          ∑ j, A j = (Nat.card (Isomers G X L θ) : ℚ) := by
  intro G _ _ X _ _ L _ s K hK_uniq hK_mono _ _ typ htyp M
  have hbelow : ∀ a b, b < a → M a b = 0 := fun a b hba =>
    mark_below_diag_zero K hK_uniq hK_mono hba
  have hdiag : ∀ a, 0 < M a a := fun a => mark_diag_pos (K a)
  have hdet : IsUnit M.det := by
    have hupper : Matrix.IsUpperTriangular M := hbelow
    have hdet_eq := Matrix.det_of_isUpperTriangular hupper
    rw [isUnit_iff_ne_zero, hdet_eq, Finset.prod_ne_zero_iff]
    intro a _
    exact (hdiag a).ne'
  refine ⟨hbelow, hdiag, hdet, fun θ => ?_⟩
  intro F A
  obtain ⟨hvec, hsum⟩ := mark_and_burnside X L K hK_uniq θ
  have hinv : A = Matrix.vecMul F M.transpose⁻¹ := by
    have hdetT : IsUnit M.transpose.det := by rwa [Matrix.det_transpose]
    rw [show F = Matrix.vecMul A M.transpose from hvec,
      Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdetT, Matrix.vecMul_one]
  exact ⟨fun i => polya_usci_coeff X L K typ htyp θ i, hvec, hinv, hsum⟩

end WantedExt.Chemistry.EnumerationTopology
