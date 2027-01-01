/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Central.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Central.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.RepresentationTheory.Character

/-!
# Hyperelementary subgroups whose commutant has dimension prime to `p`

Let `A` be a nontrivial finite-dimensional algebra with centre `K`, a field of characteristic zero,
let `ρ : G → Aˣ` be a homomorphism from a finite group whose image spans `A` over `K`, and let `p`
be a prime. Then `G` has a subgroup `H` with the following properties
(`exists_p_hyper_centralizer`).

* `H` has a normal cyclic subgroup `C` of order prime to `p` such that every element of `H` has a
  power with exponent a power of `p` in `C`.
* The elements of `A` that commute with `ρ(H)` form an algebra of dimension prime to `p` over `K`.

The elements that commute with `ρ(G)` form the field `K`, of dimension one. So it suffices to show
that if `p` does not divide the dimension of the invariants of a finite-dimensional representation
of `G` over `K`, it does not divide that of the invariants of some such `H`. For every `x ∈ G` some
such `H` has a number of fixed points of `x` on `G ⧸ H` that is prime to `p`. A product over all `x`
of differences of fixed-point numbers then vanishes on `G`, and pairing it with the character of the
representation gives the claim. This is the dimension criterion needed here from the fixed-point
argument for Solomon induction at `p`. The subgroups in
`ClassFunction.exists_one_eq_sum_zsmul_induced_one_of_hyperelementary`, Solomon induction for all
primes at once, need not be hyperelementary for the given `p`.
-/

noncomputable section

namespace MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal

section Detection

open Module Representation MulAction Finset

universe u

variable {G : Type u} [Group G] {K V : Type*} [Field K] [CharZero K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] {p : ℕ}

private def LocalSubgroup (p : ℕ) (H : Subgroup G) : Prop :=
  ∃ C : Subgroup G, C ≤ H ∧ IsCyclic C ∧ (Nat.card C).Coprime p ∧
    (∀ h ∈ H, ∀ c ∈ C, h * c * h⁻¹ ∈ C) ∧ (∀ h ∈ H, ∃ n : ℕ, h ^ p ^ n ∈ C)

private def marks (X : Type u) [MulAction G X] (g : G) := Nat.card (fixedBy X g)

private lemma marks_congr (X : Type u) [Finite X] [MulAction G X] (g : G) (k : ℕ)
    [Fact p.Prime] : marks X (g ^ p ^ k) ≡ marks X g [MOD p] := by
  classical
  let Y := fixedBy X (g ^ p ^ k)
  let τ : Y → Y := fun z => ⟨g • z.val, by
    change g ^ p ^ k • (g • z.val) = g • z.val
    rw [← mul_smul, (Commute.self_pow g _).eq.symm, mul_smul, mem_fixedBy.mp z.property]⟩
  have hi (m : ℕ) (z : Y) : (τ^[m] z).val = g ^ m • z.val := by
    induction m generalizing z with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply, ih, pow_succ, mul_smul]
  have hid : τ^[p ^ k] = id := by
    funext z
    exact Subtype.ext ((hi _ z).trans (mem_fixedBy.mp z.property))
  let e : Function.fixedPoints τ ≃ fixedBy X g :=
    { toFun := fun z => ⟨z.val.val, congrArg Subtype.val (show τ z.val = z.val from z.property)⟩
      invFun := fun z => ⟨⟨z.val, by
        have h := mem_fixedBy_zpow z.property (p ^ k : ℕ)
        simpa only [zpow_natCast] using h⟩, Subtype.ext (mem_fixedBy.mp z.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let : Fintype Y := Fintype.ofFinite Y
  have h := Equiv.Perm.card_fixedPoints_modEq hid
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, Nat.card_congr e] at h
  exact h

private lemma local_marks [Finite G] (hp : p.Prime) (g : G) :
    ∃ H : Subgroup G, LocalSubgroup p H ∧ ¬p ∣ marks (G ⧸ H) g := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let k := (orderOf g).factorization p
  let x := g ^ p ^ k
  let C := Subgroup.zpowers x
  have hcop : (orderOf x).Coprime p := by
    rw [show x = g ^ p ^ k from rfl, orderOf_pow_of_dvd (pow_ne_zero _ hp.ne_zero)
      (Nat.ordProj_dvd _ _)]
    exact (Nat.coprime_ordCompl hp (orderOf_pos g).ne').symm
  let N := Subgroup.normalizer (C : Set G)
  let D := C.subgroupOf N
  have : D.Normal := Subgroup.normal_in_normalizer
  let π := QuotientGroup.mk' D
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := N ⧸ D)
  let U := (P : Subgroup (N ⧸ D)).comap π
  let H := U.map N.subtype
  have hCN : C ≤ N := Subgroup.le_normalizer
  have hCH : C ≤ H := by
    intro c hc
    refine ⟨⟨c, hCN hc⟩, ?_, rfl⟩
    change π ⟨c, hCN hc⟩ ∈ (P : Subgroup (N ⧸ D))
    rw [show π ⟨c, hCN hc⟩ = 1 from (QuotientGroup.eq_one_iff _).mpr hc]
    exact P.one_mem
  have hHN : H ≤ N := by rintro _ ⟨z, _, rfl⟩; exact z.property
  have hpow (h : G) (hh : h ∈ H) : ∃ j : ℕ, h ^ p ^ j ∈ C := by
    obtain ⟨u, hu, rfl⟩ := hh
    obtain ⟨j, hj⟩ := P.isPGroup ⟨π u, hu⟩
    have h1 : π u ^ p ^ j = 1 := congrArg Subtype.val hj
    rw [← map_pow] at h1
    have h2 : u ^ p ^ j ∈ D := (QuotientGroup.eq_one_iff (u ^ p ^ j)).mp h1
    exact ⟨j, h2⟩
  refine ⟨H, ⟨C, hCH, inferInstance, by rw [Nat.card_zpowers]; exact hcop,
    fun h hh c hc => (Subgroup.mem_normalizer_iff.mp (hHN hh) c).mp hc, hpow⟩, ?_⟩
  have hc (y : G) : y⁻¹ * x * y ∈ H ↔ y ∈ N := by
    have he (y : G) : y ∈ N ↔ y * x * y⁻¹ ∈ C := by
      constructor
      · exact fun h => (Subgroup.mem_normalizer_iff.mp h x).mp (Subgroup.mem_zpowers x)
      · intro h
        apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
        apply Subgroup.eq_of_le_of_card_ge
        · rw [show C = Subgroup.zpowers x from rfl, MonoidHom.map_zpowers, Subgroup.zpowers_le]
          exact h
        · rw [Subgroup.card_map_of_injective (MulAut.conj y).injective]
    rw [← N.inv_mem_iff, he, inv_inv]
    refine ⟨fun h => ?_, fun h => hCH h⟩
    obtain ⟨j, hj⟩ := hpow _ h
    have ho : (orderOf (y⁻¹ * x * y)).Coprime p := by
      have horder := orderOf_injective (MulAut.conj y⁻¹).toMonoidHom (MulAut.conj y⁻¹).injective x
      rw [show orderOf (y⁻¹ * x * y) = orderOf x by simpa using horder]
      exact hcop
    obtain ⟨t, ht⟩ := exists_pow_eq_self_of_coprime (ho.pow_right j).symm
    exact ht ▸ C.pow_mem hj t
  have hc' : QuotientGroup.mk ⁻¹' (fixedBy (G ⧸ H) x) = (N : Set G) := by
    ext y
    rw [Set.mem_preimage, mem_fixedBy, MulAction.Quotient.smul_mk, smul_eq_mul, eq_comm,
      QuotientGroup.eq, ← mul_assoc]
    exact hc y
  have hsize := QuotientGroup.card_preimage_mk H (fixedBy (G ⧸ H) x)
  rw [hc', show Nat.card H = Nat.card U from Subgroup.card_map_of_injective N.subtype_injective]
    at hsize
  have heq : marks (G ⧸ H) x = U.index := by
    apply Nat.mul_left_cancel (Nat.card_pos (α := U))
    rw [marks, ← hsize, mul_comm, U.index_mul_card]
    rfl
  have hindex : ¬p ∣ U.index := by
    rw [show U = (P : Subgroup (N ⧸ D)).comap π from rfl,
      Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective D)]
    exact Sylow.not_dvd_index P
  intro h
  exact hindex (heq ▸ ((marks_congr (G ⧸ H) g k).dvd_iff (dvd_refl p)).mpr h)

private lemma local_stabilizer {H : Subgroup G} (hH : LocalSubgroup p H)
    (X : Type u) [MulAction G X] (x : X × G ⧸ H) : LocalSubgroup p (stabilizer G x) := by
  classical
  obtain ⟨C, hCH, hcy, hcop, hn, hpw⟩ := hH
  obtain ⟨x, y⟩ := x
  induction y using QuotientGroup.induction_on with
  | H g =>
    let f := (MulAut.conj g).toMonoidHom
    let U := C.map f
    let W := stabilizer G (x, (g : G ⧸ H))
    have hcy' : IsCyclic U := isCyclic_of_surjective
      (C.equivMapOfInjective f (MulAut.conj g).injective).toMonoidHom
      (C.equivMapOfInjective f (MulAut.conj g).injective).surjective
    have hW : W ≤ H.map f := by
      intro u hu
      have h : u • (g : G ⧸ H) = (g : G ⧸ H) := congrArg Prod.snd (mem_stabilizer_iff.mp hu)
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, eq_comm, QuotientGroup.eq, ← mul_assoc] at h
      refine ⟨_, h, ?_⟩
      change g * (g⁻¹ * u * g) * g⁻¹ = u
      simp [mul_assoc]
    refine ⟨W ⊓ U, inf_le_left, Subgroup.isCyclic_of_le inf_le_right,
      Nat.Coprime.coprime_dvd_left (Subgroup.card_dvd_of_le (show W ⊓ U ≤ U from inf_le_right))
        ?_, ?_, ?_⟩
    · rw [show U = C.map f from rfl, Subgroup.card_map_of_injective (MulAut.conj g).injective]
      exact hcop
    · rintro h hh z ⟨hz, hc⟩
      refine ⟨W.mul_mem (W.mul_mem hh hz) (W.inv_mem hh), ?_⟩
      obtain ⟨a, ha, rfl⟩ := hW hh
      obtain ⟨b, hb, rfl⟩ := hc
      exact ⟨_, hn a ha b hb, by rw [map_mul, map_mul, map_inv]⟩
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := hW hz
      obtain ⟨n, he⟩ := hpw a ha
      exact ⟨n, W.pow_mem hz _, _, he, map_pow _ _ _⟩

private def pairing [Fintype G] (ρ : Representation K G V) (X : Type u) [MulAction G X]
    (f : G → K) := (Nat.card G : K)⁻¹ * ∑ g, ρ.character g * (marks X g : K) * f g

private lemma pairing_orbits [Fintype G] (ρ : Representation K G V) (X : Type u) [Finite X]
    [MulAction G X] (h : ∀ x : X, p ∣ finrank K (invariants (ρ.comp (stabilizer G x).subtype))) :
    ∃ z : ℤ, pairing ρ X 1 = (p : K) * z := by
  classical
  let : Fintype X := Fintype.ofFinite X
  let S (x : X) := ∑ g : G, if g • x = x then ρ.character g else 0
  have hS (x : X) (g : G) : S (g • x) = S x := by
    symm
    refine Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ fun y => ?_
    have he : ((MulAut.conj g).toEquiv y) • (g • x) = g • (y • x) := by
      change (g * y * g⁻¹) • (g • x) = _
      rw [← mul_smul, inv_mul_cancel_right, mul_smul]
    have hgg : g • (y • x) = g • x ↔ y • x = x := by
      refine ⟨fun h => ?_, fun h => congrArg (g • ·) h⟩
      simpa using congrArg (g⁻¹ • ·) h
    simp only [he, hgg, show ρ.character ((MulAut.conj g).toEquiv y) = ρ.character y
      from ρ.char_conj y g]
  have hd (x : X) : ∃ z : ℤ, S x = (Nat.card (stabilizer G x) : K) * ((p : K) * z) := by
    let H := stabilizer G x
    let : Fintype H := Fintype.ofFinite _
    let : Invertible (Nat.card H : K) := invertibleOfNonzero (NeZero.ne _)
    obtain ⟨a, ha⟩ := h x
    refine ⟨a, ?_⟩
    have hsum : S x = ∑ u : H, ρ.character u := by
      unfold S
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype _ (p := fun u => u ∈ H) (fun u => by simp [H]) _
    rw [hsum, Int.cast_natCast, ← Nat.cast_mul, ← ha,
      ← card_inv_mul_sum_char_eq_finrank (ρ.comp H.subtype), mul_inv_cancel_left₀ (NeZero.ne _)]
    rfl
  choose z hz using hd
  let Ω := orbitRel.Quotient G X
  let : Fintype Ω := Fintype.ofFinite _
  let : ∀ ω : Ω, Fintype (orbit G ω.out) := fun _ => Fintype.ofFinite _
  have hsum : (∑ x, S x) = (Nat.card G : K) *
      ((p : K) * (↑(∑ ω : Ω, z ω.out) : K)) := by
    rw [← (selfEquivSigmaOrbits G X).symm.sum_comp S, Fintype.sum_sigma,
      Int.cast_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    have he (y : orbit G ω.out) : S ((selfEquivSigmaOrbits G X).symm ⟨ω, y⟩) = S ω.out := by
      change S y.val = S ω.out
      obtain ⟨g, hg⟩ := y.property
      rw [← hg, hS]
    simp_rw [he]
    have hc := Nat.card_congr (orbitProdStabilizerEquivGroup G ω.out)
    rw [Nat.card_prod] at hc
    rw [Finset.sum_const, card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul, hz,
      ← mul_assoc, ← Nat.cast_mul, hc]
  refine ⟨∑ ω : Ω, z ω.out, ?_⟩
  unfold pairing
  have hcardG : (Nat.card G : K) ≠ 0 := NeZero.ne _
  apply mul_left_cancel₀ hcardG
  rw [mul_inv_cancel_left₀ hcardG, ← hsum]
  unfold S
  rw [Finset.sum_comm (s := (univ : Finset X))]
  refine sum_congr rfl fun g _ => ?_
  have hcard : (univ.filter (fun x : X => g • x = x)).card = marks X g := by
    rw [marks, Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype _).symm
  rw [Pi.one_apply, mul_one, ← sum_filter, sum_const, hcard, nsmul_eq_mul, mul_comm]

private lemma pairing_difference [Fintype G] (ρ : Representation K G V)
    (H : G → Subgroup G) (hh : ∀ x, LocalSubgroup p (H x))
    (hd : ∀ U : Subgroup G, LocalSubgroup p U → p ∣ finrank K (invariants (ρ.comp U.subtype)))
    (s : Finset G) (X : Type u) [Finite X] [MulAction G X] :
    ∃ z : ℤ, ((∏ x ∈ s, marks (G ⧸ H x) x : ℕ) : K) * pairing ρ X 1 -
      pairing ρ X (fun g => ∏ x ∈ s, ((marks (G ⧸ H x) x : K) - marks (G ⧸ H x) g)) =
        (p : K) * z := by
  classical
  induction s using Finset.induction_on generalizing X with
  | empty => exact ⟨0, by simp [pairing]⟩
  | @insert x s hx ih =>
    let Y := G ⧸ H x
    let a := marks Y x
    let c := ∏ y ∈ s, marks (G ⧸ H y) y
    let w (g : G) := ∏ y ∈ s, ((marks (G ⧸ H y) y : K) - marks (G ⧸ H y) g)
    have hm (g : G) : marks (X × Y) g = marks X g * marks Y g := by
      unfold marks
      rw [← Nat.card_prod]
      exact Nat.card_congr
        { toFun := fun z => (⟨z.val.1, congrArg Prod.fst (mem_fixedBy.mp z.property)⟩,
            ⟨z.val.2, congrArg Prod.snd (mem_fixedBy.mp z.property)⟩)
          invFun := fun z => ⟨(z.1.val, z.2.val), Prod.ext (mem_fixedBy.mp z.1.property)
            (mem_fixedBy.mp z.2.property)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hstep : pairing ρ X (fun g => ((a : K) - marks Y g) * w g) =
        (a : K) * pairing ρ X w - pairing ρ (X × Y) w := by
      unfold pairing
      rw [mul_left_comm (a : K), ← mul_sub]
      congr 1
      rw [Finset.mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun g _ => ?_
      rw [hm, Nat.cast_mul]
      ring
    obtain ⟨z₀, h₀⟩ := pairing_orbits (p := p) ρ (X × Y) fun y => hd _
      (local_stabilizer (hh x) X y)
    obtain ⟨z₁, h₁⟩ := ih X
    obtain ⟨z₂, h₂⟩ := ih (X × Y)
    refine ⟨a * z₁ + c * z₀ - z₂, ?_⟩
    simp only [prod_insert hx, Nat.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_mul,
      Int.cast_natCast]
    change ((a : K) * (c : K)) * pairing ρ X 1 -
      pairing ρ X (fun g => ((a : K) - marks Y g) * w g) = _
    rw [hstep]
    change (c : K) * pairing ρ X 1 - pairing ρ X w = _ at h₁
    change (c : K) * pairing ρ (X × Y) 1 - pairing ρ (X × Y) w = _ at h₂
    rw [← sub_sub_cancel ((c : K) * pairing ρ X 1) (pairing ρ X w), h₁,
      ← sub_sub_cancel ((c : K) * pairing ρ (X × Y) 1) (pairing ρ (X × Y) w), h₂, h₀]
    ring

-- If `p` does not divide the dimension of the invariants of `G`, it does not divide that of the
-- invariants of some `p`-hyperelementary subgroup.
private theorem exists_local_invariants [Finite G] (ρ : Representation K G V) (hp : p.Prime)
    (hd : ¬p ∣ finrank K ρ.invariants) :
    ∃ H : Subgroup G, (∃ C : Subgroup G, C ≤ H ∧ IsCyclic C ∧ (Nat.card C).Coprime p ∧
      (∀ h ∈ H, ∀ c ∈ C, h * c * h⁻¹ ∈ C) ∧ (∀ h ∈ H, ∃ n : ℕ, h ^ p ^ n ∈ C)) ∧
      ¬p ∣ finrank K (invariants (ρ.comp H.subtype)) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  choose H hh hn using local_marks (G := G) hp
  by_contra! h
  obtain ⟨z, hz⟩ := pairing_difference ρ H hh h univ (G ⧸ (⊤ : Subgroup G))
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  have h₁ (g : G) : marks (G ⧸ (⊤ : Subgroup G)) g = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨(1 : G), Subsingleton.elim _ _⟩⟩⟩
  have h₀ (g : G) : (∏ x, ((marks (G ⧸ H x) x : K) - marks (G ⧸ H x) g)) = 0 :=
    Finset.prod_eq_zero (mem_univ g) (sub_self _)
  let : Invertible (Nat.card G : K) := invertibleOfNonzero (NeZero.ne _)
  simp only [pairing, h₁, Nat.cast_one, Pi.one_apply, mul_one, h₀, mul_zero, sum_const_zero,
    sub_zero, card_inv_mul_sum_char_eq_finrank] at hz
  have he : ((∏ x, marks (G ⧸ H x) x : ℕ) : ℤ) * (finrank K ρ.invariants : ℤ) = (p : ℤ) * z := by
    apply Int.cast_injective (α := K)
    simp only [Int.cast_mul, Int.cast_natCast]
    exact hz
  have hprod : p ∣ (∏ x, marks (G ⧸ H x) x) * finrank K ρ.invariants := by
    rw [← Int.natCast_dvd_natCast, Nat.cast_mul, he]
    exact dvd_mul_right _ _
  have hc : p.Coprime (∏ x, marks (G ⧸ H x) x) :=
    Nat.coprime_prod_right_iff.mpr (fun i _ => hp.coprime_iff_not_dvd.mpr (hn i))
  exact hd (hc.dvd_of_dvd_mul_left hprod)

end Detection

open Module Representation

variable {K G A : Type*} [Field K] [CharZero K] [Group G] [Ring A] [Algebra K A]

private def conjugationRep (K : Type*) [Field K] [Algebra K A] (ρ : G →* Aˣ) :
    Representation K G A where
  toFun g :=
    { toFun := fun a => (ρ g).val * a * ((ρ g)⁻¹).val
      map_add' := fun x y => by simp only [mul_add, add_mul]
      map_smul' := fun c x => by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc] }
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_assoc]

omit [CharZero K] in
private theorem invariants_eq_centralizer (ρ : G →* Aˣ) (H : Subgroup G) :
    invariants ((conjugationRep K ρ).comp H.subtype) =
      (Subalgebra.centralizer K (Set.range fun h : H => (ρ h).val)).toSubmodule := by
  ext a
  rw [mem_invariants, Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff]
  simp only [Set.forall_mem_range]
  exact forall_congr' fun h => Units.mul_inv_eq_iff_eq_mul (ρ (h : G))

-- A finite group that spans an algebra with centre `K` has a `p`-hyperelementary subgroup whose
-- commutant has dimension prime to `p`.
public theorem exists_p_hyper_centralizer [Finite G] [Nontrivial A] [Module.Finite K A]
    [Algebra.IsCentral K A] (ρ : G →* Aˣ)
    (hspan : ∀ W : Submodule K A, (∀ g, (ρ g).val ∈ W) → ∀ x, x ∈ W)
    {p : ℕ} (hp : p.Prime) :
    ∃ H : Subgroup G, (∃ C : Subgroup G, C ≤ H ∧ IsCyclic C ∧ (Nat.card C).Coprime p ∧
      (∀ h ∈ H, ∀ c ∈ C, h * c * h⁻¹ ∈ C) ∧ (∀ h ∈ H, ∃ n : ℕ, h ^ p ^ n ∈ C)) ∧
      ¬p ∣ finrank K (Subalgebra.centralizer K (Set.range fun h : H => (ρ h).val)) := by
  have e : (conjugationRep K ρ).invariants = (Subalgebra.center K A).toSubmodule := by
    ext a
    rw [mem_invariants, Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff]
    constructor
    · intro ha x
      have hx := hspan (Subalgebra.centralizer K ({a} : Set A)).toSubmodule (fun g => by
        rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff]
        rintro _ rfl
        exact ((Units.mul_inv_eq_iff_eq_mul (ρ g)).mp (ha g)).symm) x
      exact (Subalgebra.mem_centralizer_iff K |>.mp hx a rfl).symm
    · intro ha g
      exact (Units.mul_inv_eq_iff_eq_mul (ρ g)).mpr (ha _)
  have hdim : finrank K (conjugationRep K ρ).invariants = 1 := by
    rw [e, Subalgebra.finrank_toSubmodule, Algebra.IsCentral.center_eq_bot, Subalgebra.finrank_bot]
  obtain ⟨H, hH, hd⟩ := exists_local_invariants (conjugationRep K ρ) hp
    (by rw [hdim]; exact hp.not_dvd_one)
  rw [invariants_eq_centralizer, Subalgebra.finrank_toSubmodule] at hd
  exact ⟨H, hH, hd⟩

end MathlibExt.GroupTheory.SkewLinearSolubleBoundedIndex.Internal
