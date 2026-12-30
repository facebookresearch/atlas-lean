/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.StabilityFour
public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.StabilityTwo
public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.StableSubgroups
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic.Group

/-!
# Lowering the number of fixed points in the displacements

Let `σ` be an automorphism of a finite group `G` with `σ⁴ = 1` and at most `m` fixed points, and `H`
a `σ`-stable subgroup such that `D = disp σ H` has odd order. Let `V₁`, `V₃` be the elements of
degree one and weights `1`, `-1` in the Lie ring of `D / γ_{K+1}(D)`, extended by `i`.

* Let `K ≥ 2`. If the brackets of `V₁` and `V₃` are not stable for the index `g`, then a `σ`-stable
  subgroup `H'` of `H` has fewer fixed points of `σ` in the second term of the lower central series
  of `disp σ H'` (`exists_drop_two`).
* Let `K ≥ 4`, and let the brackets of `V₁` and `V₃` be killed by `r` letters of degree one. If the
  fourfold brackets inside `V₁` and inside `V₃`, modulo the elements killed by `r` letters, are not
  stable for the index `g`, the same holds with the fourth term (`exists_drop_four`).

In both cases the index of `H'` in `H` is bounded in terms of `m`, `K` and `g`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.Descent

open Subgroup AssociatedLieRing LieBridge Automorphisms StableSubgroups StabilityTwo LieActions
open StabilityFour GaussianExtension GradedLieRing
open scoped commutatorElement

/-- **Fixed points lift.** Let `σ` be an automorphism of a finite group with `σ⁴ = 1`, and `N` a
`σ`-stable subgroup of odd order. If `w⁻¹ σ(w) ∈ N`, the coset `w N` contains a fixed point of `σ`.
-/
private theorem exists_fixed_lift {P : Type*} [Group P] [Finite P] (σ : MulAut P)
    (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) (N : Subgroup P) (hN : ∀ x ∈ N, σ x ∈ N)
    (hodd : Odd (Nat.card N)) {w : P} (hw : w⁻¹ * σ w ∈ N) : ∃ v, σ v = v ∧ w⁻¹ * v ∈ N := by
  classical
  let α := {v : P // w⁻¹ * v ∈ N}
  have hstab : ∀ v : α, w⁻¹ * σ v ∈ N := fun v => by
    have h1 := mul_mem hw (hN _ v.2)
    rwa [map_mul, map_inv, mul_assoc, mul_inv_cancel_left] at h1
  let e : Equiv.Perm α := Equiv.ofBijective (fun v => (⟨σ v, hstab v⟩ : α))
    (Finite.injective_iff_bijective.mp fun a b h =>
      Subtype.ext (σ.injective (congrArg (fun u : α => (u : P)) h)))
  have he : ∀ v : α, ((e v : α) : P) = σ v := fun _ => rfl
  have he4 : e ^ 2 ^ 2 = 1 := Equiv.ext fun v => Subtype.ext (by
    rw [show 2 ^ 2 = 4 by norm_num]
    simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, he]
    exact hσ4 v)
  have := Fintype.ofFinite α
  have hcard : ¬ 2 ∣ Fintype.card α := by
    have h1 : Nat.card α = Nat.card N := Nat.card_congr
      { toFun := fun v => ⟨w⁻¹ * v, v.2⟩
        invFun := fun n => ⟨w * n, by rw [inv_mul_cancel_left]; exact n.2⟩
        left_inv := fun v => Subtype.ext (mul_inv_cancel_left _ _)
        right_inv := fun n => Subtype.ext (inv_mul_cancel_left _ _) }
    rw [← Nat.card_eq_fintype_card, h1]
    exact hodd.not_two_dvd_nat
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨v, hv⟩ := Equiv.Perm.exists_fixed_point_of_prime hcard he4
  exact ⟨v, congrArg (fun u : α => (u : P)) hv, v.2⟩

/-- Two elements `x`, `y` of `wt D i` have the same symbol of degree `i` exactly when
`x⁻¹ y ∈ wt D (i + 1)`. -/
private theorem sym_eq_sym_iff {D : Type*} [Group D] {i : ℕ} {x y : D} (hx : x ∈ wt D i)
    (hy : y ∈ wt D i) : sym i x hx = sym i y hy ↔ x⁻¹ * y ∈ wt D (i + 1) := by
  have h1 : sym i (x⁻¹ * y) (mul_mem (inv_mem hx) hy) = -sym i x hx + sym i y hy := by
    have h2 : sym i x⁻¹ (inv_mem hx) = -sym i x hx := by
      refine eq_neg_of_add_eq_zero_left ?_
      rw [← sym_mul]
      exact sym_eq_zero _ (by rw [inv_mul_cancel]; exact one_mem _)
    rw [← h2, ← sym_mul]
  rw [← sym_eq_zero_iff (mul_mem (inv_mem hx) hy), h1, neg_add_eq_zero]

variable {G : Type*} [Group G] [Finite G]

/-- Let `σ` be an automorphism of a finite group with `σ⁴ = 1`, and `H` a `σ`-stable subgroup. Then
`σ²` inverts `disp σ H` modulo its commutator subgroup, written `wt _ 2`. -/
theorem dispAut_sq_mul_mem_wt (σ : MulAut G) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {H : Subgroup G}
    (hH : ∀ x ∈ H, σ x ∈ H) (y : disp σ H) :
    dispAut σ H hH (dispAut σ H hH y) * y ∈ wt (disp σ H) 2 := by
  have h : wt (disp σ H) 2 = commutator (disp σ H) := by
    unfold wt
    rw [show 2 - 1 = 0 + 1 by rfl, lowerCentralSeries_succ, lowerCentralSeries_zero]
    rfl
  rw [h]
  exact dispAut_sq_mul_mem σ hσ4 hH y

/-- The subgroup of the elements of `H` fixed by `σ²`. -/
private def fixedIn (σ : MulAut G) (H : Subgroup G) : Subgroup G := H ⊓ fixedSq σ

omit [Finite G] in
private theorem fixedIn_stable {σ : MulAut G} {H : Subgroup G} (hH : ∀ x ∈ H, σ x ∈ H) :
    ∀ x ∈ fixedIn σ H, σ x ∈ fixedIn σ H := fun x hx =>
  ⟨hH x hx.1, mem_fixedSq.mpr (congrArg σ (mem_fixedSq.mp hx.2))⟩

/-- For a `σ`-stable subgroup `H` of a finite group, the restriction of `σ` to the elements of `H`
fixed by `σ²`. -/
private noncomputable def invB (σ : MulAut G) (H : Subgroup G) (hH : ∀ x ∈ H, σ x ∈ H) :
    MulAut (fixedIn σ H) := restrictAut σ _ (fixedIn_stable hH)

/-- For a subgroup `H` of a finite group, the action by conjugation of the elements of `H` fixed by
`σ²` on `disp σ H`. -/
private noncomputable def conjB (σ : MulAut G) (H : Subgroup G) : fixedIn σ H →* MulAut
    (disp σ H) where
  toFun b := restrictAut (MulAut.conj (b : G)) (disp σ H) fun _ hx => conj_mem_disp σ b.2.1 hx
  map_one' := MulEquiv.ext fun x => Subtype.ext (by
    change (1 : G) * x * (1 : G)⁻¹ = x
    group)
  map_mul' a b := MulEquiv.ext fun x => Subtype.ext (by
    change ((a : G) * b) * x * ((a : G) * b)⁻¹ = a * (b * x * (b : G)⁻¹) * (a : G)⁻¹
    group)

/-- For a finite group `D`, the homomorphism that maps an automorphism of `D` to the automorphism it
induces on the quotient by the term `n` of the lower central series, numbered from zero. -/
private noncomputable def barHom (D : Type*) [Group D] [Finite D] (n : ℕ) :
    MulAut D →* MulAut (D ⧸ (⊤ : Subgroup D).lowerCentralSeries n) where
  toFun α := barAut α n
  map_one' := MulEquiv.ext fun c => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    rfl
  map_mul' α β := MulEquiv.ext fun c => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    rfl

/-- **Fewer fixed points.** Let `σ` be an automorphism of a finite group with `σ⁴ = 1`, and `H` a
`σ`-stable subgroup such that `D = disp σ H` has odd order. Let `i + 1 ≤ K`. If `Missed` holds in
degree `i + 1` on `D / γ_{K+1}(D)` for the induced actions below with bounds `n₁`, `n₂`, there is a
`σ`-stable `H' ≤ H` of relative index at most `n₁ * n₂` with `fixLcs σ i H' < fixLcs σ i H`. -/
private theorem exists_drop (σ : MulAut G) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {H : Subgroup G}
    (hH : ∀ x ∈ H, σ x ∈ H) (hodd : Odd (Nat.card (disp σ H))) {K i : ℕ} (hi : i + 1 ≤ K)
    {n₁ n₂ : ℕ} (h : Missed (barAut (dispAut σ H hH) K) ((barHom _ K).comp (conjB σ H))
      (invB σ H hH) i n₁ n₂) :
    ∃ H' ≤ H, (∀ x ∈ H', σ x ∈ H') ∧ H'.relIndex H ≤ n₁ * n₂ ∧
      fixLcs σ i H' < fixLcs σ i H := by
  obtain ⟨B', hB'i, hB'τ, Q, hQi, hQσ, hQB, w, hw, hfix, hne⟩ := h
  classical
  let P : Subgroup G := disp σ H
  let s : MulAut P := dispAut σ H hH
  let π : P →* P ⧸ (⊤ : Subgroup P).lowerCentralSeries K := QuotientGroup.mk' _
  have hs4 : ∀ x : P, s (s (s (s x))) = x := fun x => Subtype.ext (hσ4 x)
  -- a lift of `w`
  have hw' : w ∈ ((⊤ : Subgroup P).lowerCentralSeries i).map π := by
    rw [← lcs_quotient]
    exact hw
  obtain ⟨w₀, hw₀, rfl⟩ := hw'
  have hKi : (⊤ : Subgroup P).lowerCentralSeries K ≤ (⊤ : Subgroup P).lowerCentralSeries (i + 1) :=
    lowerCentralSeries_antitone ⊤ hi
  -- the class of `x` lies in `γ_{i+2}` only if `x` does
  have hback : ∀ x : P, π x ∈ wt (P ⧸ (⊤ : Subgroup P).lowerCentralSeries K) (i + 1 + 1) →
      x ∈ (⊤ : Subgroup P).lowerCentralSeries (i + 1) := by
    intro x hx
    have h1 : π x ∈ ((⊤ : Subgroup P).lowerCentralSeries (i + 1)).map π := by
      rw [← lcs_quotient]
      exact hx
    obtain ⟨y, hy, hyx⟩ := h1
    have h2 : y⁻¹ * x ∈ (⊤ : Subgroup P).lowerCentralSeries K := QuotientGroup.eq.mp hyx
    have h3 := mul_mem hy (hKi h2)
    rwa [mul_inv_cancel_left] at h3
  -- a fixed point with the same symbol
  have hfix' : w₀⁻¹ * s w₀ ∈ (⊤ : Subgroup P).lowerCentralSeries (i + 1) := by
    rw [grAut_sym] at hfix
    have h1 := (sym_eq_sym_iff _ _).mp hfix.symm
    exact hback _ h1
  obtain ⟨v, hv, hwv⟩ := exists_fixed_lift s hs4 ((⊤ : Subgroup P).lowerCentralSeries (i + 1))
    (lcs_stable s (i + 1)) (Odd.of_dvd_nat hodd (card_subgroup_dvd_card _)) hfix'
  have hvi : v ∈ (⊤ : Subgroup P).lowerCentralSeries i := by
    have h1 := mul_mem hw₀ (lowerCentralSeries_antitone ⊤ (Nat.le_succ i) hwv)
    rwa [mul_inv_cancel_left] at h1
  -- the subgroups of `G`
  let B₁ : Subgroup G := B'.map (fixedIn σ H).subtype
  let Q₁ : Subgroup G := (Q.comap π).map P.subtype
  have hn : ∀ b ∈ B₁, ∀ q ∈ Q₁, b * q * b⁻¹ ∈ Q₁ := by
    rintro _ ⟨b, hb, rfl⟩ _ ⟨q, hq, rfl⟩
    exact ⟨conjB σ H b q, hQB b hb _ hq, rfl⟩
  have hB₁σ : ∀ x ∈ B₁, σ x ∈ B₁ := by
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨invB σ H hH b, hB'τ b hb, rfl⟩
  have hQ₁σ : ∀ x ∈ Q₁, σ x ∈ Q₁ := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨s q, hQσ _ hq, rfl⟩
  have hB₁H : B₁ ≤ fixedIn σ H := by
    rintro _ ⟨b, -, rfl⟩
    exact b.2
  have hQ₁P : Q₁ ≤ P := by
    rintro _ ⟨q, -, rfl⟩
    exact q.2
  have hPH : P ≤ H := by
    refine (closure_le _).mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mul_mem (inv_mem hx) (hH _ (hH _ hx))
  have hBQ : B₁ ⊔ Q₁ ≤ H := sup_le (hB₁H.trans inf_le_left) (hQ₁P.trans hPH)
  refine ⟨B₁ ⊔ Q₁, hBQ, (sup_le_sup hB₁σ hQ₁σ).trans
    (comap_sup_comap_le B₁ Q₁ (σ : G ≃* G).toMonoidHom), ?_, ?_⟩
  · refine (relIndex_sup_le (fun b hb t ht => conj_mem_disp σ (hB₁H hb).1 ht)
      (inf_le_left : fixedIn σ H ≤ H) hPH hB₁H hQ₁P fun h hh => ?_).trans (Nat.mul_le_mul ?_ ?_)
    · obtain ⟨b, hb, hb2, t, ht, he⟩ := exists_fixedSq_mul σ hσ4 hH hodd hh
      exact ⟨b, ⟨hb, mem_fixedSq.mpr hb2⟩, t, ht, he⟩
    · change ((B'.map (fixedIn σ H).subtype).comap (fixedIn σ H).subtype).index ≤ n₁
      rw [comap_map_eq_self_of_injective (subtype_injective _)]
      exact hB'i
    · change (((Q.comap π).map P.subtype).comap P.subtype).index ≤ n₂
      rw [comap_map_eq_self_of_injective (subtype_injective _),
        index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)]
      exact hQi
  · -- the fixed point `v` is lost
    have hle : (disp σ (B₁ ⊔ Q₁)).lowerCentralSeries i ≤
        ((Q.comap π).lowerCentralSeries i).map P.subtype := by
      rw [map_lowerCentralSeries]
      exact lowerCentralSeries_mono i (disp_sup_le σ hn (fun b hb =>
        mem_fixedSq.mp (hB₁H hb).2) hQ₁σ)
    have hvG : (v : G) ∈ P.lowerCentralSeries i := by
      have h1 : (v : G) ∈ ((⊤ : Subgroup P).lowerCentralSeries i).map P.subtype := ⟨v, hvi, rfl⟩
      rwa [map_lowerCentralSeries, ← MonoidHom.range_eq_map, range_subtype] at h1
    have hvnot : (v : G) ∉ (disp σ (B₁ ⊔ Q₁)).lowerCentralSeries i := by
      intro hv'
      obtain ⟨v', hv', he⟩ := hle hv'
      have he' : v' = v := Subtype.ext he
      rw [he'] at hv'
      have h1 : π v ∈ Q.lowerCentralSeries i := by
        have h2 : π v ∈ ((Q.comap π).lowerCentralSeries i).map π := ⟨v, hv', rfl⟩
        rw [map_lowerCentralSeries] at h2
        exact lowerCentralSeries_mono i (map_comap_le _ _) h2
      have h3 : π v ∈ wt (P ⧸ (⊤ : Subgroup P).lowerCentralSeries K) (i + 1) := by
        change π v ∈ (⊤ : Subgroup (P ⧸ (⊤ : Subgroup P).lowerCentralSeries K)).lowerCentralSeries i
        rw [lcs_quotient]
        exact ⟨v, hvi, rfl⟩
      refine hne _ h1 h3 ((sym_eq_sym_iff _ _).mpr ?_).symm
      change π w₀⁻¹ * π v ∈
        (⊤ : Subgroup (P ⧸ (⊤ : Subgroup P).lowerCentralSeries K)).lowerCentralSeries (i + 1)
      rw [lcs_quotient, ← map_mul]
      exact ⟨_, hwv, rfl⟩
    unfold fixLcs
    have h1 := Set.ncard_lt_ncard
      (s := {x : G | x ∈ (disp σ (B₁ ⊔ Q₁)).lowerCentralSeries i ∧ σ x = x})
      (t := {x : G | x ∈ (disp σ H).lowerCentralSeries i ∧ σ x = x})
      ⟨fun x hx => ⟨?_, hx.2⟩, fun h => hvnot (h ⟨hvG, congrArg Subtype.val hv⟩).1⟩
      (Set.toFinite _)
    · rwa [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at h1
    · exact lowerCentralSeries_mono i (disp_mono σ hBQ) hx.1

/-- Let `σ` be an automorphism of a finite group with `σ⁴ = 1`, let `H` be a `σ`-stable subgroup,
and let `P` be the quotient of `disp σ H` by the term `K` of its lower central series. The square of
the automorphism of `P` induced by `σ` inverts `P` modulo its commutator subgroup. -/
theorem barAut_sq_mul_mem (σ : MulAut G) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {H : Subgroup G}
    (hH : ∀ x ∈ H, σ x ∈ H) (K : ℕ)
    (y : disp σ H ⧸ (⊤ : Subgroup (disp σ H)).lowerCentralSeries K) :
    barAut (dispAut σ H hH) K (barAut (dispAut σ H hH) K y) * y ∈ wt _ 2 := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
  change _ ∈ (⊤ : Subgroup (disp σ H ⧸ _)).lowerCentralSeries (2 - 1)
  rw [lcs_quotient]
  exact ⟨_, dispAut_sq_mul_mem_wt σ hσ4 hH y, by
    rw [QuotientGroup.mk'_apply, QuotientGroup.mk_mul]
    rfl⟩

omit [Finite G] in
/-- In the quotient of a group by the term `K` of its lower central series, the term `K` of the
lower central series is trivial. -/
theorem lcs_quotient_eq_bot {D : Type*} [Group D] (K : ℕ) :
    (⊤ : Subgroup (D ⧸ (⊤ : Subgroup D).lowerCentralSeries K)).lowerCentralSeries K = ⊥ := by
  rw [lcs_quotient, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

/-- Let `σ` be an automorphism of a finite group with at most `m` fixed points, and `H` a `σ`-stable
subgroup. The automorphism induced by `σ` on the quotient of `disp σ H` by the term `K` of its lower
central series has at most `m` fixed points. -/
theorem card_fixed_barAut_le (σ : MulAut G) {m : ℕ} (hm : Nat.card {x : G // σ x = x} ≤ m)
    {H : Subgroup G} (hH : ∀ x ∈ H, σ x ∈ H) (K : ℕ) :
    Nat.card {x : disp σ H ⧸ (⊤ : Subgroup (disp σ H)).lowerCentralSeries K //
      barAut (dispAut σ H hH) K x = x} ≤ m :=
  (card_fixed_quotient_le _ _ _).trans ((card_fixed_restrict_le σ _ _).trans hm)

/-- Let `σ` be an automorphism of a finite group with `σ⁴ = 1`, and `H` a `σ`-stable subgroup such
that `disp σ H` has odd order. Then `Compatible` holds for the automorphism induced by `σ` on the
quotient of `disp σ H` by the term `K` of its lower central series, the action by conjugation of the
elements of `H` fixed by `σ²`, and the restriction of `σ` to these elements. -/
private theorem compatible (σ : MulAut G) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {H : Subgroup G}
    (hH : ∀ x ∈ H, σ x ∈ H) (hodd : Odd (Nat.card (disp σ H))) (K : ℕ) :
    Compatible (barAut (dispAut σ H hH) K) ((barHom _ K).comp (conjB σ H)) (invB σ H hH) where
  odd := Odd.of_dvd_nat hodd (card_quotient_dvd_card _)
  four x := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    exact congrArg (QuotientGroup.mk (s := (⊤ : Subgroup (disp σ H)).lowerCentralSeries K))
      (Subtype.ext (hσ4 x))
  sq := barAut_sq_mul_mem σ hσ4 hH K
  inv b := Subtype.ext (mem_fixedSq.mp b.2.2)
  comm b x := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    refine congrArg (QuotientGroup.mk (s := (⊤ : Subgroup (disp σ H)).lowerCentralSeries K))
      (Subtype.ext ?_)
    change σ ((b : G) * x * (b : G)⁻¹) = σ b * σ x * (σ b)⁻¹
    rw [map_mul, map_mul, map_inv]

/-- The index bound in `exists_drop_two`. -/
noncomputable def dropTwo (m K g : ℕ) : ℕ :=
  m ^ (2 * (K + 2)) * OrbitClassTwo.tripleBound (m ^ (2 * (K + 2))) *
    lieBound (m ^ (2 * (K + 2))) g

/-- **Degree two.** Let `σ` be an automorphism of a finite group `G` with `σ⁴ = 1` and at most `m`
fixed points, and `H` a `σ`-stable subgroup such that `D = disp σ H` has odd order. Let `K ≥ 2`. If
`Stable` fails at index `g` for the degree-one weight spaces `V₁` and `V₃` of the Gaussian extension
for `D / γ_{K+1}(D)`, there is a `σ`-stable `H' ≤ H` of relative index at most `dropTwo m K g` with
`fixLcs σ 1 H' < fixLcs σ 1 H`. -/
theorem exists_drop_two (σ : MulAut G) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {m : ℕ}
    (hm : Nat.card {x : G // σ x = x} ≤ m) {H : Subgroup G} (hH : ∀ x ∈ H, σ x ∈ H)
    (hodd : Odd (Nat.card (disp σ H))) {K : ℕ} (hK : 2 ≤ K) {g : ℕ}
    (hns : ¬ Stable (V₁ (barAut (dispAut σ H hH) K)) (V₃ (barAut (dispAut σ H hH) K)) g) :
    ∃ H' ≤ H, (∀ x ∈ H', σ x ∈ H') ∧ H'.relIndex H ≤ dropTwo m K g ∧
      fixLcs σ 1 H' < fixLcs σ 1 H :=
  exists_drop σ hσ4 hH hodd hK (exists_of_not_stable (compatible σ hσ4 hH hodd K)
    (lcs_quotient_eq_bot K) (card_fixed_barAut_le σ hm hH K)
    ((card_fixed_restrict_le σ _ (fixedIn_stable hH)).trans hm) hns)

/-- Let `D` be a finite group of odd order and class at most `c`, with `σ²` inverting its
abelianization. If the degree-one weight spaces `V₁ σ` and `V₃ σ` of the Gaussian extension
satisfy `Stable` at the specified index depending on `c` and the number of fixed points of `σ`,
their mixed brackets are killed by any forty-nine letters of degree one. -/
theorem lie_mem_deepSub_of_stable {D : Type*} [Group D] [Finite D] (hodd : Odd (Nat.card D))
    (σ : MulAut D) (hσ2 : ∀ y, σ (σ y) * y ∈ wt D 2) {c : ℕ}
    (hc : (⊤ : Subgroup D).lowerCentralSeries c = ⊥)
    (hg : Stable (V₁ σ) (V₃ σ) (genIndex (Nat.card {x : D // σ x = x} ^ (2 * (c + 2))) (c + 1)
      (98 + 6 * Nat.card {x : D // σ x = x} ^ (2 * (c + 2))))) :
    ∀ a ∈ V₁ σ, ∀ b ∈ V₃ σ, ⁅a, b⁆ ∈ deepSub D 49 := by
  have : Finite (GrLie D) := finite_grLie hc
  have : Finite (Cx (GrLie D)) := inferInstanceAs (Finite (GrLie D × GrLie D))
  intro a ha b hb
  have h1 : Killed ((V₁ σ : Set (Cx (GrLie D))) ∪ (V₃ σ : Set (Cx (GrLie D)))) 49 ⁅a, b⁆ :=
    fun l hl h49 => bracket_bracket_eq_zero (setting σ hc) hg ha hb l hl h49
  have h2 := killed_closure h1
  have h3 : AddSubgroup.closure ((V₁ σ : Set (Cx (GrLie D))) ∪ (V₃ σ : Set (Cx (GrLie D)))) =
      cxDeg1 := by
    rw [AddSubgroup.closure_union, AddSubgroup.closure_eq, AddSubgroup.closure_eq]
    exact le_antisymm (sup_le inf_le_right inf_le_right) fun u hu => mem_V₁_sup_V₃ hodd σ hσ2 hu
  rw [h3] at h2
  exact h2

/-- The index bound in `exists_drop_four`. -/
noncomputable def dropFour (m K g : ℕ) : ℕ :=
  (m ^ (2 * (K + 2))) ^ (m ^ (2 * (K + 2))) * fourBound g

/-- **Degree four.** Let `σ` be an automorphism of a finite group `G` with `σ⁴ = 1` and at most `m`
fixed points, and `H` a `σ`-stable subgroup such that `D = disp σ H` has odd order. Let `K ≥ 4`. In
the Gaussian extension for `D / γ_{K+1}(D)`, assume that the mixed brackets of the degree-one weight
spaces `V₁` and `V₃` lie in `deepSub _ r`. If `StableFour` modulo `deepSub _ r` fails at index `g`,
there is a `σ`-stable `H' ≤ H` of relative index at most `dropFour m K g` with
`fixLcs σ 3 H' < fixLcs σ 3 H`. -/
theorem exists_drop_four (σ : MulAut G) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {m : ℕ}
    (hm : Nat.card {x : G // σ x = x} ≤ m) {H : Subgroup G} (hH : ∀ x ∈ H, σ x ∈ H)
    (hodd : Odd (Nat.card (disp σ H))) {K : ℕ} (hK : 4 ≤ K) {r g : ℕ}
    (h13 : ∀ a ∈ V₁ (barAut (dispAut σ H hH) K), ∀ b ∈ V₃ (barAut (dispAut σ H hH) K),
      ⁅a, b⁆ ∈ deepSub _ r)
    (hns : ¬ StableFour (V₁ (barAut (dispAut σ H hH) K)) (V₃ (barAut (dispAut σ H hH) K))
      (deepSub _ r) g) :
    ∃ H' ≤ H, (∀ x ∈ H', σ x ∈ H') ∧ H'.relIndex H ≤ dropFour m K g ∧
      fixLcs σ 3 H' < fixLcs σ 3 H :=
  exists_drop σ hσ4 hH hodd hK (exists_of_not_stableFour (compatible σ hσ4 hH hodd K)
    (lcs_quotient_eq_bot K) (card_fixed_barAut_le σ hm hH K) h13 hns)

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.Descent
