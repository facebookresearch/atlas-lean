/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.CoprimeAction
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Coprime actions of a 2-group with an automorphism of order four

Let `Q` be a finite 2-group with an automorphism `σ` such that `σ⁴ = 1`, acting faithfully on a
finite abelian group `V` of order coprime to `|Q|`, compatibly with an endomorphism `φ` with
`φ⁴ = 1`. If `σ` and `φ` have at most `m` fixed points each, then the fixed points of `σ²` have
index in `Q` bounded in terms of `m` (`index_fixedSq_le`). More generally, let a finite group `Q`
act through a `q`-group, for a prime `q`, on a finite abelian group `V` of order prime to `q`. Under
the same compatibility, fourth-power and fixed-point hypotheses, `exists_index_le` bounds the index
of the subgroup of the `x ∈ Q` for which `x⁻¹ σ²(x)` acts trivially on `V`, without assuming
faithfulness.

In the 2-group case, a maximal `σ`-stable abelian normal subgroup `A` contains its centralizer,
because `Q` extended by `σ` is still a 2-group. The bound for abelian groups shows that `σ²` is
trivial on a subgroup of bounded index in `A`, so `σ` inverts a subgroup of bounded index, which
contains the `i`-th powers for some bounded `i`. Hence `x⁻¹ σ(x)` centralizes these powers for every
`x`, and the centralizer of the powers acts on `A` through a bounded group.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.CoprimeAction

open Subgroup InvertedAbelian Automorphisms
open scoped IsMulCommutative commutatorElement Automorphisms

section Two

variable {Q : Type*} [Group Q]

/-- An automorphism `σ` with `σ⁴ = 1` of a nontrivial finite 2-group fixes a nontrivial element. -/
private theorem exists_fixed_ne_one {Z : Type*} [Group Z] [Finite Z] [Nontrivial Z]
    (hZ : IsPGroup 2 Z)
    (σ : MulAut Z) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) : ∃ z : Z, z ≠ 1 ∧ σ z = z := by
  have h4 : σ ^ 4 = 1 := MulEquiv.ext fun x => hσ4 x
  have hp : IsPGroup 2 (zpowers σ) := by
    rintro ⟨_, n, rfl⟩
    refine ⟨2, Subtype.ext ?_⟩
    change (σ ^ n) ^ (2 ^ 2) = 1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      show ((2 ^ 2 : ℕ) : ℤ) = (4 : ℕ) by norm_num, zpow_natCast, h4, one_zpow]
  obtain ⟨z, hz, hne⟩ := hp.exists_fixed_point_of_prime_dvd_card_of_fixed_point Z
    (hZ.card_eq_or_dvd.resolve_left Finite.one_lt_card.ne') (a := 1)
    (fun g => map_one (g : MulAut Z))
  exact ⟨z, hne.symm, hz ⟨σ, mem_zpowers σ⟩⟩

variable [Finite Q]

/-- **A self-centralizing abelian subgroup.** In a finite 2-group with an automorphism `σ` with
`σ⁴ = 1`, some `σ`-stable abelian normal subgroup contains its centralizer. -/
theorem exists_selfCentralizing (hQ : IsPGroup 2 Q) (σ : MulAut Q)
    (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) : ∃ A : Subgroup Q, A.Normal ∧ (∀ x ∈ A, σ x ∈ A) ∧
      (∀ x ∈ A, ∀ y ∈ A, x * y = y * x) ∧ centralizer (A : Set Q) ≤ A := by
  let S : Set (Subgroup Q) :=
    {A | A.Normal ∧ (∀ x ∈ A, σ x ∈ A) ∧ ∀ x ∈ A, ∀ y ∈ A, x * y = y * x}
  have hbot : (⊥ : Subgroup Q) ∈ S := ⟨inferInstance, fun x hx => by
    rw [mem_bot] at hx ⊢
    rw [hx, map_one], fun x hx y hy => by rw [mem_bot.mp hx, mem_bot.mp hy]⟩
  obtain ⟨A, hA⟩ := (Set.toFinite S).exists_maximal ⟨⊥, hbot⟩
  obtain ⟨hAn, hAσ, hAc⟩ := hA.prop
  refine ⟨A, hAn, hAσ, hAc, ?_⟩
  by_contra hC
  -- the automorphism of the quotient
  have hAmap : A.map (σ : Q ≃* Q).toMonoidHom = A := by
    refine Subgroup.eq_of_le_of_card_ge ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact hAσ x hx
    · exact (Nat.card_congr (A.equivMapOfInjective _ (σ : Q ≃* Q).injective).toEquiv).le
  let τ : MulAut (Q ⧸ A) := QuotientGroup.congr A A σ hAmap
  have hτ : ∀ x : Q, τ (x : Q ⧸ A) = ((σ x : Q) : Q ⧸ A) := fun x => rfl
  have hτ4 : ∀ c, τ (τ (τ (τ c))) = c := fun c => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    rw [hτ, hτ, hτ, hτ, hσ4]
  let π := QuotientGroup.mk' A
  -- a nontrivial central element of the quotient, coming from the centralizer
  have hCn : (centralizer (A : Set Q)).Normal := inferInstance
  have hN : ((centralizer (A : Set Q)).map π).Normal :=
    hCn.map π (QuotientGroup.mk'_surjective _)
  have hN' : (centralizer (A : Set Q)).map π ≠ ⊥ := fun h => hC (by
    have h' := (Subgroup.map_eq_bot_iff _).mp h
    rwa [QuotientGroup.ker_mk'] at h')
  have hq : IsPGroup 2 (Q ⧸ A) := hQ.to_quotient A
  have : Group.IsNilpotent (Q ⧸ A) := hq.isNilpotent
  have hne := Group.IsNilpotent.inf_center_ne_bot_of_normal hN'
  let Z := (centralizer (A : Set Q)).map π ⊓ center (Q ⧸ A)
  have hnt : Nontrivial Z := (Subgroup.nontrivial_iff_ne_bot _).mpr hne
  have hZτ : ∀ z ∈ Z, τ z ∈ Z := by
    rintro z ⟨⟨x, hx, rfl⟩, hz⟩
    refine ⟨⟨σ x, fun a ha => ?_, rfl⟩,
      map_center_le_center τ.surjective ⟨_, hz, rfl⟩⟩
    -- `σ x` centralizes `A = σ(A)`
    obtain ⟨a', ha', rfl⟩ := (hAmap.symm ▸ ha : a ∈ A.map (σ : Q ≃* Q).toMonoidHom)
    change σ a' * σ x = σ x * σ a'
    rw [← map_mul, ← map_mul, hx a' ha']
  let ρ : MulAut Z :=
    { toFun := fun z => ⟨τ z, hZτ z z.2⟩
      invFun := fun z => ⟨τ (τ (τ z)), hZτ _ (hZτ _ (hZτ _ z.2))⟩
      left_inv := fun z => Subtype.ext (hτ4 z)
      right_inv := fun z => Subtype.ext (hτ4 z)
      map_mul' := fun a b => Subtype.ext (map_mul τ (a : Q ⧸ A) b) }
  obtain ⟨z, hz1, hz⟩ := exists_fixed_ne_one (hq.to_subgroup Z) ρ fun z => Subtype.ext (hτ4 z)
  obtain ⟨⟨x, hx, hxz⟩, hzc⟩ := z.2
  have hτz : τ (z : Q ⧸ A) = z := congrArg Subtype.val hz
  -- the preimage of the cyclic group it generates is larger than `A`
  let B : Subgroup Q := (zpowers (z : Q ⧸ A)).comap π
  have hB : ∀ b ∈ B, ∃ (n : ℤ), ∃ a ∈ A, b = x ^ n * a := fun b hb => by
    obtain ⟨n, hn⟩ := hb
    refine ⟨n, (x ^ n)⁻¹ * b, QuotientGroup.eq.mp ?_, by group⟩
    have h1 : π (x ^ n) = π b := by rw [map_zpow, hxz]; exact hn
    exact h1
  have hxA : ∀ (n : ℤ), ∀ a ∈ A, Commute (x ^ n) a := fun n a ha =>
    (Commute.zpow_left (show Commute x a from (hx a ha).symm) n)
  have hBS : B ∈ S := by
    refine ⟨?_, fun b hb => ?_, fun b hb b' hb' => ?_⟩
    · have hzn : (zpowers (z : Q ⧸ A)).Normal := ⟨fun c hc g => by
        have hcc : c ∈ center (Q ⧸ A) := (zpowers_le.mpr hzc) hc
        rwa [mem_center_iff.mp hcc g, mul_inv_cancel_right]⟩
      exact hzn.comap π
    · obtain ⟨n, hn⟩ := hb
      refine ⟨n, ?_⟩
      change (z : Q ⧸ A) ^ n = π (σ b)
      have h1 : (z : Q ⧸ A) ^ n = π b := hn
      calc (z : Q ⧸ A) ^ n = τ (z : Q ⧸ A) ^ n := by rw [hτz]
        _ = τ ((z : Q ⧸ A) ^ n) := (map_zpow τ _ _).symm
        _ = τ (π b) := by rw [h1]
        _ = π (σ b) := rfl
    · obtain ⟨n, a, ha, rfl⟩ := hB b hb
      obtain ⟨n', a', ha', rfl⟩ := hB b' hb'
      have c1 : Commute (x ^ n) (x ^ n') := Commute.zpow_zpow_self x n n'
      have c2 : Commute a a' := hAc a ha a' ha'
      exact ((c1.mul_right (hxA n a' ha')).mul_left
        ((hxA n' a ha).symm.mul_right c2)).eq
  have hAB : A ≤ B := fun a ha => by
    refine ⟨0, ?_⟩
    change (z : Q ⧸ A) ^ (0 : ℤ) = π a
    rw [zpow_zero]
    exact ((QuotientGroup.eq_one_iff a).mpr ha).symm
  have hxB : x ∈ B := ⟨1, by
    change (z : Q ⧸ A) ^ (1 : ℤ) = π x
    rw [zpow_one, hxz]⟩
  have hxA' : x ∈ A := hA.le_of_ge hBS hAB hxB
  exact hz1 (Subtype.ext (hxz.symm.trans ((QuotientGroup.eq_one_iff x).mpr hxA')))

/-- Let `σ` be an automorphism of a finite group with `σ⁴ = 1` and at most `m` fixed points. In a
`σ`-stable abelian subgroup, at most `m ^ (4 * e)` elements have trivial `2 ^ e`-th power. -/
theorem card_torsion_le (σ : MulAut Q) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {m : ℕ}
    (hm : Nat.card {x : Q // σ x = x} ≤ m) (A : Subgroup Q) (hAσ : ∀ x ∈ A, σ x ∈ A)
    [IsMulCommutative A] (e : ℕ) :
    Nat.card (powMonoidHom (2 ^ e) : A →* A).ker ≤ m ^ (4 * e) := by
  -- the elements of order two
  let P₀ : Set Q := {x | x ∈ A ∧ x * x = 1}
  let N : Set Q → Set Q := fun S => {y | ∃ x ∈ S, y = x⁻¹ * σ x}
  have hN : ∀ S : Set Q, Nat.card S ≤ Nat.card (N S) * m := fun S =>
    (card_le_card_mul_fixed σ S (N S) fun x hx => ⟨x, hx, rfl⟩).trans (Nat.mul_le_mul_left _ hm)
  have hP3 : ∀ y ∈ N (N (N P₀)), σ y = y := by
    rintro _ ⟨_, ⟨_, ⟨x, ⟨hx, hx2⟩, rfl⟩, rfl⟩, rfl⟩
    have a1 := hAσ x hx
    have a2 := hAσ _ a1
    have a3 := hAσ _ a2
    -- all the elements lie in the commutative group `A`, where the claim is a computation
    let x0 : A := ⟨x, hx⟩
    let x1 : A := ⟨σ x, a1⟩
    let x2 : A := ⟨σ (σ x), a2⟩
    let x3 : A := ⟨σ (σ (σ x)), a3⟩
    have q : ∀ z : Q, z * z = 1 → σ z * σ z = 1 := fun z hz => by rw [← map_mul, hz, map_one]
    have q0 : x0⁻¹ = x0 := inv_eq_of_mul_eq_one_left (Subtype.ext hx2)
    have q1 : x1⁻¹ = x1 := inv_eq_of_mul_eq_one_left (Subtype.ext (q _ hx2))
    have q2 : x2⁻¹ = x2 := inv_eq_of_mul_eq_one_left (Subtype.ext (q _ (q _ hx2)))
    have s1 : x1 * x1 = 1 := Subtype.ext (q _ hx2)
    have s2 : x2 * x2 = 1 := Subtype.ext (q _ (q _ hx2))
    have key : ((x0⁻¹ * x1)⁻¹ * (x1⁻¹ * x2))⁻¹ * ((x1⁻¹ * x2)⁻¹ * (x2⁻¹ * x3)) =
        x0 * x1 * x2 * x3 := by
      simp only [mul_inv, q0, q1, q2]
      calc x0 * x1 * (x1 * x2) * (x1 * x2 * (x2 * x3)) =
          x0 * x1 * x2 * x3 * ((x1 * x1) * (x2 * x2)) := by
            simp only [mul_assoc, mul_comm, mul_left_comm]
        _ = x0 * x1 * x2 * x3 := by rw [s1, s2, mul_one, mul_one]
    have key' : ((x⁻¹ * σ x)⁻¹ * σ (x⁻¹ * σ x))⁻¹ * σ ((x⁻¹ * σ x)⁻¹ * σ (x⁻¹ * σ x)) =
        x * σ x * σ (σ x) * σ (σ (σ x)) := by
      simp only [map_mul, map_inv]
      exact congrArg Subtype.val key
    rw [key', map_mul, map_mul, map_mul, hσ4]
    have h5 := congrArg Subtype.val (show x1 * x2 * x3 * x0 = x0 * x1 * x2 * x3 by
      simp only [mul_assoc, mul_comm])
    exact h5
  have hP0 : Nat.card P₀ ≤ m ^ 4 := by
    have h3 : Nat.card (N (N (N P₀))) ≤ m :=
      (Nat.card_le_card_of_injective (fun y : N (N (N P₀)) =>
        (⟨y.1, hP3 y.1 y.2⟩ : {x : Q // σ x = x})) fun a b h => Subtype.ext
          (congrArg (fun u : {x : Q // σ x = x} => u.1) h)).trans hm
    calc Nat.card P₀ ≤ Nat.card (N P₀) * m := hN _
      _ ≤ Nat.card (N (N P₀)) * m * m := Nat.mul_le_mul_right _ (hN _)
      _ ≤ Nat.card (N (N (N P₀))) * m * m * m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hN _))
      _ ≤ m * m * m * m :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h3))
      _ = m ^ 4 := by ring
  have hK1 : Nat.card (powMonoidHom 2 : A →* A).ker ≤ m ^ 4 := by
    refine (Nat.card_le_card_of_injective (fun x : (powMonoidHom 2 : A →* A).ker =>
      (⟨((x : A) : Q), (x : A).2, ?_⟩ : P₀)) fun a b h => ?_).trans hP0
    · have h1 : (x : A) ^ 2 = 1 := x.2
      rw [sq] at h1
      exact congrArg Subtype.val h1
    · exact Subtype.ext (Subtype.ext (congrArg (fun u : P₀ => u.1) h))
  induction e with
  | zero =>
    have h1 : (powMonoidHom (2 ^ 0) : A →* A).ker = ⊥ := by
      ext a
      rw [MonoidHom.mem_ker, mem_bot, powMonoidHom_apply, pow_zero, pow_one]
    rw [h1, card_bot]
    exact le_rfl
  | succ e ih =>
    let K := (powMonoidHom (2 ^ (e + 1)) : A →* A).ker
    let f : K →* A := (powMonoidHom 2 : A →* A).comp K.subtype
    have hr : Nat.card f.range ≤ m ^ (4 * e) := by
      refine (Nat.card_le_card_of_injective (Subgroup.inclusion (?_ : f.range ≤
        (powMonoidHom (2 ^ e) : A →* A).ker)) (Subgroup.inclusion_injective _)).trans ih
      rintro _ ⟨x, rfl⟩
      have h1 : (x : A) ^ 2 ^ (e + 1) = 1 := x.2
      rw [MonoidHom.mem_ker]
      change ((x : A) ^ 2) ^ 2 ^ e = 1
      rw [← pow_mul, ← pow_succ', h1]
    have hk : Nat.card f.ker ≤ m ^ 4 :=
      (Nat.card_le_card_of_injective (fun x : f.ker =>
        (⟨((x : K) : A), x.2⟩ : (powMonoidHom 2 : A →* A).ker)) fun a b h =>
          Subtype.ext (Subtype.ext
            (congrArg (fun u : (powMonoidHom 2 : A →* A).ker => u.1) h))).trans hK1
    calc Nat.card K = Nat.card f.ker * Nat.card f.range := (Subgroup.card_ker_mul_card_range f).symm
      _ ≤ m ^ 4 * m ^ (4 * e) := Nat.mul_le_mul hk hr
      _ = m ^ (4 * (e + 1)) := by ring

/-- The index bound for 2-groups in `exists_index_le`, for at most `m` fixed points. -/
def costTwo (m : ℕ) : ℕ :=
  (m ^ 4).factorial * m *
    (m ^ (4 * ((m ^ 4).factorial * m))) ^ (m ^ (4 * ((m ^ 4).factorial * m)))

/-- **Bounded index for the prime two.** Let `Q` be a finite 2-group with an automorphism `σ` with
`σ⁴ = 1`, acting faithfully on a finite abelian group `V` of order coprime to `|Q|`, compatibly with
an endomorphism `φ` with `φ⁴ = 1`. If `σ` and `φ` have at most `m` fixed points each, the subgroup
fixed by `σ²` has index at most `costTwo m` in `Q`. -/
private theorem index_fixedSq_le (hQ : IsPGroup 2 Q) (σ : MulAut Q)
    (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {V : Type*} [AddCommGroup V] [Finite V]
    [DistribMulAction Q V] [FaithfulSMul Q V] (hcop : (Nat.card Q).Coprime (Nat.card V))
    (φ : V →+ V) (hφ : ∀ v, φ (φ (φ (φ v))) = v) (hc : ∀ (x : Q) (v : V), φ (x • v) = σ x • φ v)
    {m : ℕ} (hmQ : Nat.card {x : Q // σ x = x} ≤ m) (hmV : Nat.card {v : V // φ v = v} ≤ m) :
    (fixedSq σ).index ≤ costTwo m := by
  classical
  obtain ⟨A, hAn, hAσ, hAc, hAC⟩ := exists_selfCentralizing hQ σ hσ4
  have : IsMulCommutative A := ⟨⟨fun a b => Subtype.ext (hAc a a.2 b b.2)⟩⟩
  have hm0 : 0 < m :=
    lt_of_lt_of_le (Nat.card_pos_iff.mpr ⟨⟨⟨1, map_one σ⟩⟩, inferInstance⟩) hmQ
  set c := (m ^ 4).factorial with hcdef
  let ρ : A ≃* A :=
    { toFun := fun a => ⟨σ a, hAσ a a.2⟩
      invFun := fun a => ⟨σ (σ (σ a)), hAσ _ (hAσ _ (hAσ _ a.2))⟩
      left_inv := fun a => Subtype.ext (hσ4 a)
      right_inv := fun a => Subtype.ext (hσ4 a)
      map_mul' := fun a b => Subtype.ext (map_mul σ (a : Q) b) }
  -- the square is trivial on a subgroup of bounded index of `A`
  let ε : A →* A :=
    { toFun := fun a => a / ρ (ρ a)
      map_one' := by simp
      map_mul' := fun a b => by rw [map_mul, map_mul, mul_div_mul_comm] }
  let E : Subgroup Q := ε.range.map A.subtype
  have hE : Nat.card V ≤ m ^ 4 * Nat.card {v : V // ∀ x ∈ E, x • v = v} := by
    have h1 := card_le_card_mul_card_fixedPoints_pow_four (A := A) (V := V)
      (Nat.Coprime.coprime_dvd_left (card_subgroup_dvd_card _) hcop) ρ
      (fun a => Subtype.ext (hσ4 a)) φ hφ fun a v => hc a v
    have h2 : Nat.card {v : V // ∀ a : A, (a / ρ (ρ a)) • v = v} ≤
        Nat.card {v : V // ∀ x ∈ E, x • v = v} :=
      Nat.card_le_card_of_injective (fun v => ⟨v.1, by
        rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        exact v.2 a⟩) fun v w h => Subtype.ext
          (congrArg (fun u : {v : V // ∀ x ∈ E, x • v = v} => u.1) h)
    rw [mul_comm]
    exact h1.trans (Nat.mul_le_mul h2 (Nat.pow_le_pow_left hmV 4))
  have hεr : Nat.card ε.range ≤ c := by
    have h1 := index_ker_subgroupOf_le hcop E hE
    rw [show actKer Q V = ⊥ from MonoidHom.ker_eq_bot _ MulAction.toPerm_injective,
      bot_subgroupOf, index_bot] at h1
    exact (Nat.card_congr
      (ε.range.equivMapOfInjective A.subtype A.subtype_injective).toEquiv).le.trans h1
  have hA0 : Nat.card A ≤ Nat.card ε.ker * c := by
    rw [← Subgroup.card_ker_mul_card_range ε]
    exact Nat.mul_le_mul_left _ hεr
  -- `σ` inverts a subgroup of bounded index of `A`
  let δ : A →* A :=
    { toFun := fun a => a⁻¹ * ρ a
      map_one' := by simp
      map_mul' := fun a b => by rw [map_mul, mul_inv, mul_mul_mul_comm] }
  let f : ε.ker →* A := δ.comp ε.ker.subtype
  have hf : Nat.card f.ker ≤ m := by
    refine (Nat.card_le_card_of_injective (fun a : f.ker =>
      (⟨((a : ε.ker) : A), ?_⟩ : {x : Q // σ x = x})) fun a b h => ?_).trans hmQ
    · have h1 : ((a : ε.ker) : A)⁻¹ * ρ ((a : ε.ker) : A) = 1 := a.2
      exact (congrArg Subtype.val (inv_mul_eq_one.mp h1)).symm
    · exact Subtype.ext (Subtype.ext (Subtype.ext
        (congrArg (fun u : {x : Q // σ x = x} => u.1) h)))
  let A₁ : Subgroup A := f.range
  have hidx : A₁.index ≤ c * m := by
    have h1 := Subgroup.card_ker_mul_card_range f
    have h2 := Subgroup.card_mul_index A₁
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := A₁))
    calc Nat.card A₁ * A₁.index = Nat.card A := h2
      _ ≤ Nat.card ε.ker * c := hA0
      _ = Nat.card f.ker * Nat.card f.range * c := by rw [h1]
      _ ≤ m * Nat.card A₁ * c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hf)
      _ = Nat.card A₁ * (c * m) := by ring
  set i := A₁.index
  obtain ⟨e, he⟩ : ∃ e, i = 2 ^ e := (hQ.to_subgroup A).index A₁
  have hinv : ∀ a : A, ρ (a ^ i) = (a ^ i)⁻¹ := fun a => by
    obtain ⟨b, hb⟩ : a ^ i ∈ A₁ := Subgroup.pow_index_mem A₁ a
    have h1 : ρ (ρ (b : A)) = b := by
      have h2 : (b : A) / ρ (ρ (b : A)) = 1 := b.2
      exact (div_eq_one.mp h2).symm
    have h3 : a ^ i = (b : A)⁻¹ * ρ (b : A) := hb.symm
    rw [h3, map_mul, map_inv, h1, mul_inv_rev, inv_inv, mul_comm]
  -- the centralizer of the `i`-th powers has bounded index in `Q`
  let Q₂ : Subgroup Q := centralizer {y | ∃ a : A, y = ((a ^ i : A) : Q)}
  have hmem : ∀ x : Q, x ∈ Q₂ ↔ ∀ a : A, x * ((a ^ i : A) : Q) * x⁻¹ = ((a ^ i : A) : Q) := by
    intro x
    constructor
    · intro hx a
      rw [← hx _ ⟨a, rfl⟩, mul_inv_cancel_right]
    · rintro hx _ ⟨a, rfl⟩
      have h1 := congrArg (· * x) (hx a)
      simpa using h1.symm
  have hconj : ∀ (x : Q) (a : A), x * ((a ^ i : A) : Q) * x⁻¹ =
      (((⟨x * a * x⁻¹, hAn.conj_mem a a.2 x⟩ : A) ^ i : A) : Q) := fun x a => by
    rw [SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, conj_pow]
  have hσinv : ∀ a : A, σ ((a ^ i : A) : Q) = ((a ^ i : A) : Q)⁻¹ := fun a =>
    congrArg Subtype.val (hinv a)
  have hQ2 : Nat.card Q ≤ Nat.card Q₂ * m := by
    have h1 := card_le_card_mul_fixed σ (Set.univ : Set Q) (Q₂ : Set Q) fun x _ => by
      change x⁻¹ * σ x ∈ Q₂
      rw [hmem]
      intro a
      -- `x` and `σ x` conjugate the `i`-th powers in the same way
      have h2 : σ x * ((a ^ i : A) : Q) * (σ x)⁻¹ = x * ((a ^ i : A) : Q) * x⁻¹ := by
        have h3 := congrArg (fun y : Q => (σ y)⁻¹) (hconj x a)
        simp only [map_mul, map_inv, hσinv, mul_inv_rev, inv_inv] at h3
        rw [← hconj] at h3
        rw [← h3]
        group
      calc x⁻¹ * σ x * ((a ^ i : A) : Q) * (x⁻¹ * σ x)⁻¹ =
          x⁻¹ * (σ x * ((a ^ i : A) : Q) * (σ x)⁻¹) * x := by group
        _ = ((a ^ i : A) : Q) := by rw [h2]; group
    rw [Nat.card_univ] at h1
    exact h1.trans (Nat.mul_le_mul_left _ hmQ)
  -- the centralizer acts on `A` through a bounded group
  let P : A →* A := powMonoidHom i
  have hP : ∀ a, P a = a ^ i := fun a => powMonoidHom_apply i a
  have hT : Nat.card P.ker ≤ m ^ (4 * (c * m)) := by
    have h1 := card_torsion_le σ hσ4 hmQ A hAσ e
    rw [← he] at h1
    refine h1.trans (Nat.pow_le_pow_right hm0 (Nat.mul_le_mul_left _ ?_))
    exact (Nat.lt_two_pow_self.le.trans he.ge).trans hidx
  have hquot : Nat.card (A ⧸ P.range) = Nat.card P.ker := by
    have h1 := Subgroup.card_ker_mul_card_range P
    have h2 := Subgroup.card_mul_index P.range
    rw [← index_eq_card]
    refine Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := P.range)) ?_
    rw [h2, ← h1, mul_comm]
  have hAQ : A ≤ Q₂ := fun x hx => (hmem x).2 fun a => by
    rw [hAc x hx _ (a ^ i : A).2, mul_inv_cancel_right]
  let θ : Q₂ ⧸ A.subgroupOf Q₂ → A ⧸ P.range → P.ker := fun d t =>
    ⟨⟨(d.out : Q) * (t.out : A) * (d.out : Q)⁻¹, hAn.conj_mem _ t.out.2 _⟩ * (t.out)⁻¹, by
      rw [MonoidHom.mem_ker, hP, mul_pow, inv_pow]
      refine mul_inv_eq_one.mpr (Subtype.ext ?_)
      rw [← hconj]
      exact (hmem _).1 d.out.2 _⟩
  have hθ : Function.Injective θ := fun d d' h => by
    have h1 : ∀ a : A, (d.out : Q) * a * (d.out : Q)⁻¹ = (d'.out : Q) * a * (d'.out : Q)⁻¹ := by
      intro a
      obtain ⟨s, hs⟩ : (Quotient.out (a : A ⧸ P.range))⁻¹ * a ∈ P.range :=
        QuotientGroup.eq.mp (QuotientGroup.out_eq' (a : A ⧸ P.range))
      set r := Quotient.out (a : A ⧸ P.range)
      have h2 : a = r * s ^ i := by
        have h3 : s ^ i = r⁻¹ * a := (hP s).symm.trans hs
        rw [h3, mul_inv_cancel_left]
      have h4 : (d.out : Q) * (r : A) * (d.out : Q)⁻¹ =
          (d'.out : Q) * (r : A) * (d'.out : Q)⁻¹ := by
        have h5 := congrArg (fun u : P.ker => ((u : A) : Q)) (congrFun h (a : A ⧸ P.range))
        exact mul_right_cancel h5
      have h6 : ∀ x : Q₂, (x : Q) * (a : Q) * (x : Q)⁻¹ =
          (x : Q) * (r : Q) * (x : Q)⁻¹ * ((s ^ i : A) : Q) := fun x => by
        have h7 := (hmem x).1 x.2 s
        calc (x : Q) * (a : Q) * (x : Q)⁻¹ =
            (x : Q) * (r : Q) * (x : Q)⁻¹ * ((x : Q) * ((s ^ i : A) : Q) * (x : Q)⁻¹) := by
              conv_lhs => rw [h2, Subgroup.coe_mul]
              group
          _ = _ := by rw [h7]
      rw [h6, h6, h4]
    have h2 : (d'.out : Q)⁻¹ * d.out ∈ A := hAC fun a ha => by
      have h3 := h1 ⟨a, ha⟩
      change (d.out : Q) * a * (d.out : Q)⁻¹ = (d'.out : Q) * a * (d'.out : Q)⁻¹ at h3
      calc a * ((d'.out : Q)⁻¹ * d.out) =
          (d'.out : Q)⁻¹ * ((d'.out : Q) * a * (d'.out : Q)⁻¹) * d.out := by group
        _ = (d'.out : Q)⁻¹ * d.out * a := by rw [← h3]; group
    have h3 : (d'.out : Q₂)⁻¹ * d.out ∈ A.subgroupOf Q₂ := h2
    have h4 := QuotientGroup.eq.mpr h3
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq', eq_comm] at h4
  set M := m ^ (4 * (c * m)) with hM
  have hMpos : 0 < M := Nat.pow_pos hm0
  have h5 : (A.subgroupOf Q₂).index ≤ M ^ M := by
    calc (A.subgroupOf Q₂).index = Nat.card (Q₂ ⧸ A.subgroupOf Q₂) := index_eq_card _
      _ ≤ Nat.card (A ⧸ P.range → P.ker) := Nat.card_le_card_of_injective θ hθ
      _ = Nat.card P.ker ^ Nat.card P.ker := by rw [Nat.card_fun, hquot]
      _ ≤ M ^ Nat.card P.ker := Nat.pow_le_pow_left hT _
      _ ≤ M ^ M := Nat.pow_le_pow_right hMpos hT
  have h6 : Nat.card Q₂ ≤ Nat.card A * M ^ M := by
    have h7 := Subgroup.card_mul_index (A.subgroupOf Q₂)
    rw [Nat.card_congr (subgroupOfEquivOfLe hAQ).toEquiv] at h7
    rw [← h7]
    exact Nat.mul_le_mul_left _ h5
  have h7 : Nat.card ε.ker ≤ Nat.card (fixedSq σ) :=
    Nat.card_le_card_of_injective (fun a => ⟨((a : A) : Q), by
      have h2 : (a : A) / ρ (ρ (a : A)) = 1 := a.2
      exact (congrArg Subtype.val (div_eq_one.mp h2)).symm⟩) fun a b h =>
        Subtype.ext (Subtype.ext (congrArg (fun u : fixedSq σ => u.1) h))
  refine Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := fixedSq σ))
  calc Nat.card (fixedSq σ) * (fixedSq σ).index = Nat.card Q := Subgroup.card_mul_index _
    _ ≤ Nat.card A * M ^ M * m := hQ2.trans (Nat.mul_le_mul_right _ h6)
    _ ≤ Nat.card (fixedSq σ) * c * M ^ M * m :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hA0.trans (Nat.mul_le_mul_right _ h7)))
    _ = Nat.card (fixedSq σ) * costTwo m := by
        rw [costTwo, ← hcdef, ← hM]
        ring

end Two

section All

variable {Q : Type*} [Group Q] [Finite Q]

/-- **All primes, faithful actions.** Let `Q` be a finite `q`-group for a prime `q`, with an
automorphism `σ` with `σ⁴ = 1`, acting faithfully on a finite abelian group `V` of order coprime to
`q`, compatibly with an endomorphism `φ` with `φ⁴ = 1`. If `σ` and `φ` have at most `m` fixed points
each, the subgroup fixed by `σ²` has index at most `max (cost m) (costTwo m)` in `Q`. -/
private theorem index_fixedSq_le_of_faithful {q : ℕ} [Fact q.Prime] (hQ : IsPGroup q Q)
    (σ : MulAut Q) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {V : Type*} [AddCommGroup V] [Finite V]
    [DistribMulAction Q V] [FaithfulSMul Q V] (hV : (Nat.card V).Coprime q) (φ : V →+ V)
    (hφ : ∀ v, φ (φ (φ (φ v))) = v) (hc : ∀ (x : Q) (v : V), φ (x • v) = σ x • φ v) {m : ℕ}
    (hmQ : Nat.card {x : Q // σ x = x} ≤ m) (hmV : Nat.card {v : V // φ v = v} ≤ m) :
    (fixedSq σ).index ≤ max (cost m) (costTwo m) := by
  by_cases hq2 : q = 2
  · subst hq2
    exact (index_fixedSq_le hQ σ hσ4 (coprime_card_of_isPGroup hQ hV) φ hφ hc hmQ hmV).trans
      (le_max_right _ _)
  · -- the displacements generate a group acting boundedly
    refine le_trans ?_ (le_max_left _ _)
    have hD : ∀ x ∈ disp σ ⊤, σ x ∈ disp σ ⊤ := fun _ hx => map_mem_disp (fun _ _ => mem_top _) hx
    have hDi := index_ker_le (Q := disp σ ⊤) (V := V) hq2 (hQ.to_subgroup _)
      (restrictAut σ _ hD) (fun y => Subtype.ext (hσ4 y))
      (eq_top_of_disp (odd_card_of_isPGroup hq2 hQ) σ hσ4 hD)
      (coprime_card_of_isPGroup (hQ.to_subgroup _) hV) φ hφ (fun y v => hc y v)
      ((card_fixed_restrict_le σ _ hD).trans hmQ) hmV
    rw [show actKer (disp σ ⊤) V = ⊥ from MonoidHom.ker_eq_bot _ MulAction.toPerm_injective,
      index_bot] at hDi
    have h1 := card_le_card_mul_fixed (σ * σ) (Set.univ : Set Q) (disp σ ⊤ : Set Q)
      fun x _ => mem_disp (mem_top x)
    rw [Nat.card_univ] at h1
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.card_pos (α := fixedSq σ))
    rw [Subgroup.card_mul_index, mul_comm]
    exact h1.trans (Nat.mul_le_mul_right _ hDi)

/-- **All primes.** Let a finite group `Q` act on a finite abelian group `V` of order coprime to a
prime `q`, so that for every `x ∈ Q` some power `x ^ q ^ k` acts trivially. Let `σ` be an
automorphism of `Q` with `σ⁴ = 1`, and `φ` an endomorphism of `V` with `φ⁴ = 1` and
`φ (x • v) = σ x • φ v`. If `σ` and `φ` have at most `m` fixed points each, the elements `x` of `Q`
for which `x⁻¹ σ²(x)` acts trivially on `V` form a subgroup of index at most
`max (cost m) (costTwo m)`. -/
theorem exists_index_le {V : Type*} [AddCommGroup V] [Finite V] [DistribMulAction Q V] {q : ℕ}
    [Fact q.Prime] (hQ : ∀ x : Q, ∃ k : ℕ, ∀ v : V, (x ^ q ^ k) • v = v)
    (hV : (Nat.card V).Coprime q) (σ : MulAut Q) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) (φ : V →+ V)
    (hφ : ∀ v, φ (φ (φ (φ v))) = v) (hc : ∀ (x : Q) (v : V), φ (x • v) = σ x • φ v) {m : ℕ}
    (hmQ : Nat.card {x : Q // σ x = x} ≤ m) (hmV : Nat.card {v : V // φ v = v} ≤ m) :
    ∃ F : Subgroup Q, (∀ x, x ∈ F ↔ ∀ v : V, (x⁻¹ * σ (σ x)) • v = v) ∧
      F.index ≤ max (cost m) (costTwo m) := by
  have hKσ : ∀ x ∈ actKer Q V, σ x ∈ actKer Q V := map_mem_actKer hφ hc
  let τ := quotientAut σ (actKer Q V) hKσ
  have hτ : ∀ x : Q, τ (x : Q ⧸ actKer Q V) = ((σ x : Q) : Q ⧸ actKer Q V) := fun x => rfl
  refine ⟨(fixedSq τ).comap (QuotientGroup.mk' (actKer Q V)), fun x => ?_, ?_⟩
  · rw [← mem_actKer, mem_comap, mem_fixedSq]
    change τ (τ (x : Q ⧸ actKer Q V)) = (x : Q ⧸ actKer Q V) ↔ _
    rw [hτ, hτ, eq_comm, QuotientGroup.eq]
  · rw [index_comap_of_surjective _ (QuotientGroup.mk'_surjective (actKer Q V))]
    exact index_fixedSq_le_of_faithful (isPGroup_quotient_actKer hQ) τ
      (fun x => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
        rw [hτ, hτ, hτ, hτ, hσ4]) hV φ hφ
      (fun x v => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
        rw [hτ, mk_actKer_smul, mk_actKer_smul, hc])
      ((card_fixed_quotient_le σ (actKer Q V) hKσ).trans hmQ) hmV

end All

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.CoprimeAction
