/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.ClassFour
public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.CoprimeActionTwo
public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.StableSubgroups
public import MathlibExt.GroupTheory.StronglyPowerfulSubgroup

/-!
# Displacements that form a 2-group

Let `φ` be an automorphism of a finite group `G` with `φ⁴ = 1` and at most `m` fixed points, whose
displacements `x⁻¹ φ²(x)` generate a 2-group. Then the displacements of a `φ`-stable subgroup of
index bounded in terms of `m` generate a subgroup of class at most four (`exists_class_le_of_two`).

The proof descends along the iterated subgroups of squares `Subgroup.powSeries 2 H n`. For a
`φ`-stable normal subgroup `H`, each term has index at most `m ^ 4` in the previous one, so the term
`n` has index at most `(m ^ 4) ^ n` in `H`. At the bounded depths used here, sufficiently deep terms
for the displacement group act trivially on the relevant quotients.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.TwoPart

open Subgroup Automorphisms CoprimeAction StableSubgroups ClassFour
open scoped IsMulCommutative commutatorElement

universe u

variable {G : Type u} [Group G]

/-- The iterated subgroups of squares of `H` lie in `H`. -/
private theorem powSeries_two_le (H : Subgroup G) (n : ℕ) : powSeries 2 H n ≤ H :=
  powSeries_antitone 2 H (Nat.zero_le n)

/-- If a subgroup `H` is stable under `φ`, so are its iterated subgroups of squares. -/
private theorem powSeries_stable (H : Subgroup G) (n : ℕ) (φ : MulAut G) (hs : ∀ x ∈ H, φ x ∈ H) :
    ∀ x ∈ powSeries 2 H n, φ x ∈ powSeries 2 H n :=
  map_le_iff_le_comap.mp ((map_powSeries φ.toMonoidHom 2 H n).le.trans
    (powSeries_mono 2 (map_le_iff_le_comap.mpr hs) n))

/-- The `2 ^ n`-th powers of the elements of `H` lie in the `n`-th iterated subgroup of squares. -/
private theorem pow_mem_powSeries_two {H : Subgroup G} (n : ℕ) {x : G} (hx : x ∈ H) :
    x ^ 2 ^ n ∈ powSeries 2 H n := by
  simpa only [Nat.zero_add] using pow_mem_powSeries (p := 2) (a := 0) hx n

private theorem powSeries_le_of_commutator_le (H K : Subgroup G) [K.Normal] (n : ℕ)
    (hc : ⁅H, H⁆ ≤ K) (hp : ∀ a ∈ H, a ^ (2 ^ n : ℕ) ∈ K) : powSeries 2 H n ≤ K := by
  let π := QuotientGroup.mk' K
  have hcom {a b : G} (ha : a ∈ H) (hb : b ∈ H) : Commute (π a) (π b) := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hc (commutator_mem_commutator ha hb))
  induction n generalizing H with
  | zero =>
    intro a ha
    simpa using hp _ ha
  | succ n ih =>
    have hpow : ∀ a ∈ powSubgroup 2 H, a ^ (2 ^ n : ℕ) ∈ K := by
      intro a ha
      induction ha using Subgroup.closure_induction with
      | mem y hy =>
        obtain ⟨x, hx, rfl⟩ := hy
        change (x ^ 2) ^ (2 ^ n : ℕ) ∈ K
        rw [← pow_mul, ← pow_succ']
        exact hp x hx
      | one => rw [one_pow]; exact one_mem _
      | mul a b ha hb h1 h2 =>
        have h1' : π a ^ (2 ^ n : ℕ) = 1 :=
          by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr h1
        have h2' : π b ^ (2 ^ n : ℕ) = 1 :=
          by rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr h2
        apply (QuotientGroup.eq_one_iff _).mp
        change π _ = 1
        rw [map_pow, map_mul, (hcom (powSubgroup_le 2 _ ha) (powSubgroup_le 2 _ hb)).mul_pow, h1',
          h2', one_mul]
      | inv a _ hi => rw [inv_pow]; exact K.inv_mem hi
    rw [← Nat.add_comm 1 n, ← powSeries_powSeries]
    exact ih _ ((commutator_mono (powSubgroup_le 2 _) (powSubgroup_le 2 _)).trans hc) hpow
      (fun h1 h2 => hcom (powSubgroup_le 2 _ h1) (powSubgroup_le 2 _ h2))

/-- For a normal subgroup `N`, the order of a subgroup `H` is the product of the order of `N ∩ H`
and the order of the image of `H` modulo `N`, as natural numbers that are zero for infinite order.
-/
private theorem card_subgroupOf_mul_card_map (H N : Subgroup G) [N.Normal] :
    Nat.card (N.subgroupOf H) * Nat.card (H.map (QuotientGroup.mk' N)) = Nat.card H := by
  rw [← relIndex_ker, QuotientGroup.ker_mk']
  exact card_mul_index (N.subgroupOf H)

/-- **One step of squaring.** Let `φ` be an automorphism of a finite group with `φ⁴ = 1` and at most
`m` fixed points. The squares of the elements of a `φ`-stable normal subgroup `H` generate a
subgroup of index at most `m ^ 4` in `H`. -/
private theorem powSubgroup_two_card [Finite G] (φ : MulAut G) (h4 : ∀ x, φ (φ (φ (φ x))) = x)
    {m : ℕ} (hm : Nat.card {x : G // φ x = x} ≤ m)
    (H : Subgroup G) [H.Normal] (hs : ∀ x ∈ H, φ x ∈ H) :
    Nat.card H ≤ m ^ 4 * Nat.card (powSubgroup 2 H) := by
  let N := powSubgroup 2 H
  have hN : ∀ x ∈ N, φ x ∈ N := powSeries_stable H 1 φ hs
  obtain ⟨ψ, he, hψ, hb⟩ := quotient_action φ h4 N hN
  let B := H.map (QuotientGroup.mk' N)
  have hsq : ∀ x ∈ B, x ^ 2 = 1 := by
    rintro _ ⟨y, hy, rfl⟩
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (pow_mem_powSubgroup 2 hy)
  have hinv : ∀ x ∈ B, x⁻¹ = x := fun x hx =>
    inv_eq_of_mul_eq_one_left ((sq x).symm.trans (hsq x hx))
  have hB : ∀ x ∈ B, ψ x ∈ B := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨φ x, hs _ hx, (he x).symm⟩
  have hcomm : IsMulCommutative B := isMulCommutative_iff.mpr fun x y => Subtype.ext (by
    have h1 := hinv _ (mul_mem x.2 y.2)
    rw [mul_inv_rev, hinv _ x.2, hinv _ y.2] at h1
    exact h1.symm)
  have hk : Nat.card B ≤ m ^ 4 := by
    have hker : ∀ x : B, x ∈ (powMonoidHom (2 ^ 1) : B →* B).ker := fun x => by
      refine Subtype.ext ?_
      change (x : G ⧸ N) ^ (2 ^ 1) = 1
      rw [pow_one]
      exact hsq _ x.2
    refine le_trans ?_ (card_torsion_le ψ hψ (hb.trans hm) B hB 1)
    exact Nat.card_le_card_of_injective (fun x : B => (⟨x, hker x⟩ :
      (powMonoidHom (2 ^ 1) : B →* B).ker)) fun x y h => congrArg
        (fun u : (powMonoidHom (2 ^ 1) : B →* B).ker => (u : B)) h
  rw [← card_subgroupOf_mul_card_map H N, mul_comm]
  refine Nat.mul_le_mul hk (Nat.card_le_card_of_injective (fun x : N.subgroupOf H =>
    (⟨x.1, x.2⟩ : N)) fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun u : N => (u : G)) h)))

private theorem powSeries_two_card [Finite G] (φ : MulAut G) (h4 : ∀ x, φ (φ (φ (φ x))) = x)
    {m : ℕ} (hm : Nat.card {x : G // φ x = x} ≤ m)
    (H : Subgroup G) [H.Normal] (hs : ∀ x ∈ H, φ x ∈ H) (n : ℕ) :
    Nat.card H ≤ (m ^ 4) ^ n * Nat.card (powSeries 2 H n) := by
  induction n with
  | zero => simp [powSeries]
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _
      (powSubgroup_two_card φ h4 hm _ (powSeries_stable H n φ hs)))

/-- Let `E` be a normal subgroup that contains the squares of the elements of `B` and the
commutators of `B` with `D`. If `U ≤ D` and the commutators of `H` with `U` lie in `B`, then the
commutators of `H` with the squares of the elements of `U` lie in `E`. -/
private theorem commutator_powSubgroup_two_le (D H U B E : Subgroup G) [E.Normal]
    (hu : U ≤ D) (hhu : ⁅H, U⁆ ≤ B) (hb : powSubgroup 2 B ⊔ ⁅B, D⁆ ≤ E) :
    ⁅H, powSubgroup 2 U⁆ ≤ E := by
  let π := QuotientGroup.mk' E
  have hem {X Y : Subgroup G} (hh : ⁅X, Y⁆ ≤ E) {x y : G} (hx : x ∈ X) (hy : y ∈ Y) :
      Commute (π x) (π y) := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hh (commutator_mem_commutator hx hy))
  have hc : (powSubgroup 2 U).map π ≤ centralizer (H.map π : Set (G ⧸ E)) := by
    refine map_le_iff_le_comap.mpr (powSubgroup_le_iff.mpr fun x hx => ?_)
    apply mem_centralizer_iff.mpr
    rintro _ ⟨y, hy, rfl⟩
    have hmem : ⁅y, x⁆ ∈ B := hhu (commutator_mem_commutator hy hx)
    have hcomm := hem (le_sup_right.trans hb : ⁅B, D⁆ ≤ E) hmem (hu hx)
    have h2 : π ⁅y, x⁆ ^ 2 = 1 := by
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr
        ((le_sup_left.trans hb : powSubgroup 2 B ≤ E) (pow_mem_powSubgroup 2 hmem))
    rw [map_commutatorElement] at hcomm h2
    change π y * π (x ^ 2) = π (x ^ 2) * π y
    rw [map_pow, ← commutatorElement_eq_one_iff_mul_comm,
      ← hcomm.symm.commutatorElement_pow_right]
    exact h2
  have he := commutator_eq_bot_iff_le_centralizer.mpr hc
  rw [← map_commutator, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk', commutator_comm] at he
  exact he

/-- The sequence that starts at `H` and in which each term is generated by the squares of the
elements of the previous term and its commutators with `D`. -/
private def layer (D H : Subgroup G) : ℕ → Subgroup G
  | 0 => H
  | n + 1 => powSubgroup 2 (layer D H n) ⊔ ⁅layer D H n, D⁆

/-- If `D` and `H` are normal, every term `layer D H n` is normal. -/
private instance layer_normal (D H : Subgroup G) [D.Normal] [H.Normal] (n : ℕ) :
    (layer D H n).Normal := by
  induction n with
  | zero => exact ‹H.Normal›
  | succ n ih => rw [layer]; infer_instance

private theorem layer_down (D H : Subgroup G) [D.Normal] [H.Normal] (n : ℕ) :
    layer D H (n + 1) ≤ layer D H n :=
  sup_le (powSubgroup_le 2 _) (commutator_le_left _ _)

private theorem layer_le (D H : Subgroup G) [D.Normal] [H.Normal] (n : ℕ) :
    layer D H n ≤ H := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (layer_down D H n).trans ih

private theorem layer_control (D H : Subgroup G) [D.Normal] [H.Normal] (n : ℕ) :
    ⁅H, powSeries 2 D n⁆ ≤ layer D H n := by
  induction n with
  | zero => exact commutator_le_left _ _
  | succ n ih => exact commutator_powSubgroup_two_le D H _ _ _ (powSeries_two_le D n) ih le_rfl

private theorem drop_if_stable (D L R : Subgroup G) [D.Normal] [L.Normal] [R.Normal]
    (hD : ∃ i, D.lowerCentralSeries i = ⊥) (hl : L ≤ D)
    (n : ℕ) (hp : ∀ x ∈ L, x ^ (2 ^ n : ℕ) ∈ R) (he : L ≤ powSubgroup 2 L ⊔ ⁅L, D⁆ ⊔ R) :
    L ≤ R := by
  have hs : L ≤ ⁅L, D⁆ ⊔ R := by
    let Q := ⁅L, D⁆ ⊔ R
    have hq : powSeries 2 L n ≤ Q := powSeries_le_of_commutator_le L Q n
      ((commutator_mono le_rfl hl).trans le_sup_left) (fun x hx => (le_sup_right : R ≤ Q) (hp x hx))
    have hmain (j : ℕ) : L ≤ powSeries 2 L j ⊔ Q := by
      induction j with
      | zero => exact le_sup_left
      | succ j ih =>
        have hsq' : powSubgroup 2 L ≤ powSubgroup 2 (powSeries 2 L j) ⊔ Q := by
          let π := QuotientGroup.mk' Q
          have hπ : L.map π ≤ (powSeries 2 L j).map π := by
            rw [map_le_iff_le_comap, comap_map_eq, QuotientGroup.ker_mk']
            exact ih
          have hh := powSubgroup_mono 2 hπ
          rw [← map_powSubgroup, ← map_powSubgroup] at hh
          have hc := map_le_iff_le_comap.mp hh
          rw [comap_map_eq, QuotientGroup.ker_mk'] at hc
          exact hc
        rw [sup_assoc] at he
        exact he.trans (sup_le hsq' le_sup_right)
    exact (hmain n).trans (sup_le hq le_rfl)
  have htail (j : ℕ) : L ≤ D.lowerCentralSeries j ⊔ R := by
    induction j with
    | zero => exact hl.trans le_sup_left
    | succ j ih =>
      have h := commutator_mono ih (le_refl D)
      rw [commutator_sup_right] at h
      exact hs.trans (sup_le (h.trans (sup_le le_sup_left
        ((commutator_le_left _ _).trans le_sup_right))) le_sup_right)
  obtain ⟨j, hj⟩ := hD
  simpa only [hj, bot_sup_eq] using htail j

/-- Let `R` be a normal subgroup and `H` a subgroup that contains `R`. The order of the image of `H`
modulo `R`, times the order of `R`, is at most the order of `H`, as natural numbers that are zero
for infinite order. -/
private theorem map_size (H R : Subgroup G) [R.Normal] (hr : R ≤ H) :
    Nat.card (H.map (QuotientGroup.mk' R)) * Nat.card R ≤ Nat.card H := by
  rw [← card_subgroupOf_mul_card_map H R, mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.card_congr (subgroupOfEquivOfLe hr).toEquiv).ge

private theorem bounded_action [Finite G] (D H : Subgroup G) [D.Normal] [H.Normal]
    (hd : ∃ i, D.lowerCentralSeries i = ⊥) (hl : H ≤ D) (n M : ℕ)
    (hb : Nat.card H ≤ M * Nat.card (powSeries 2 H n)) :
    ⁅H, powSeries 2 D M⁆ ≤ powSeries 2 H n := by
  let R := powSeries 2 H n
  let π := QuotientGroup.mk' R
  let F (i : ℕ) := (layer D H i).map π
  have hF : Nat.card (F 0) ≤ M := le_of_mul_le_mul_right
    ((map_size H R (powSeries_two_le H n)).trans hb) (Nat.card_pos (α := R))
  have hstep (i : ℕ) : F (i + 1) ≤ F i := map_mono (layer_down D H i)
  have he : ∃ i < M, F i ≤ F (i + 1) := by
    by_contra! h
    have hh (i : ℕ) (hi : i ≤ M) : Nat.card (F i) + i ≤ M := by
      induction i with
      | zero => exact hF
      | succ i ih =>
        have ht : F (i + 1) < F i := lt_of_le_not_ge (hstep i) (h i hi)
        have hk := Set.ncard_lt_ncard (show (F (i + 1) : Set (G ⧸ R)) ⊂ F i from ht)
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at hk
        change Nat.card (F (i + 1)) < Nat.card (F i) at hk
        have := ih (by omega)
        omega
    have ht := hh M le_rfl
    have hp := Nat.card_pos (α := F M)
    omega
  obtain ⟨i, hi, he⟩ := he
  change (layer D H i).map π ≤ (layer D H (i + 1)).map π at he
  rw [map_le_iff_le_comap, comap_map_eq, QuotientGroup.ker_mk'] at he
  have hh := drop_if_stable D (layer D H i) R hd ((layer_le D H i).trans hl) n
    (fun _ hx => pow_mem_powSeries_two n (layer_le D H i hx)) he
  have ha : Antitone (layer D H) := antitone_nat_of_succ_le (layer_down D H)
  exact (layer_control D H M).trans ((ha hi.le).trans hh)

/-- Let `H ≤ D` be normal subgroups with `D` nilpotent. If every `2 ^ n`-th power in `H` lies in
`[H,D]` and `[H,D] ≤ powSeries 2 H (n + 1)`, then `powSeries 2 H n = ⊥`. -/
private theorem bounded_normal (D H : Subgroup G) [D.Normal] [H.Normal]
    (hd : ∃ i, D.lowerCentralSeries i = ⊥) (hl : H ≤ D) (n : ℕ)
    (hp : ∀ x ∈ H, x ^ (2 ^ n : ℕ) ∈ ⁅H, D⁆) (hc : ⁅H, D⁆ ≤ powSeries 2 H (n + 1)) :
    powSeries 2 H n = ⊥ := by
  let P := powSeries 2 H n
  have hp' : P ≤ ⁅H, D⁆ := powSeries_le_of_commutator_le H _ n (commutator_mono le_rfl hl) hp
  have he : powSeries 2 H (n + 1) = powSeries 2 H n :=
    le_antisymm (powSubgroup_le 2 _) (hp'.trans hc)
  have hpD : ⁅H, D⁆ ≤ P := hc.trans he.le
  have hPD := (powSeries_two_le H n).trans hl
  let R := ⁅P, D⁆
  let π := QuotientGroup.mk' R
  have hcen {x y : G} (hx : x ∈ P) (hy : y ∈ D) : Commute (π x) (π y) := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (commutator_mem_commutator hx hy)
  have hh (x : G) (hx : x ∈ ⁅H, D⁆) : (π x) ^ (2 ^ n : ℕ) = 1 := by
    induction hx using Subgroup.closure_induction with
    | mem z hz =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hz
      have ht := (hcen (hpD (commutator_mem_commutator hu hv)) (hl hu)).symm
      rw [map_commutatorElement] at ht
      rw [map_commutatorElement, ht.commutatorElement_pow_left, ← map_pow,
        commutatorElement_eq_one_iff_commute]
      exact hcen (pow_mem_powSeries_two n hu) hv
    | one => simp
    | mul x y hx hy ih jh =>
      rw [map_mul, (hcen (hpD hx) (hPD (hpD hy))).mul_pow, ih, jh, one_mul]
    | inv x _ ih => rw [map_inv, inv_pow, ih, inv_one]
  have hle : powSeries 2 P n ≤ R := by
    apply powSeries_le_of_commutator_le P R n (commutator_mono le_rfl hPD)
    intro a ha
    apply (QuotientGroup.eq_one_iff _).mp
    change π _ = 1
    rw [map_pow]
    exact hh a (hp' ha)
  have hstable (j : ℕ) : powSeries 2 P j = P := by
    induction j with
    | zero => rfl
    | succ j ih => rw [powSeries, ih]; exact he
  rw [hstable] at hle
  have htail (j : ℕ) : P ≤ D.lowerCentralSeries j := by
    induction j with
    | zero => exact hPD
    | succ j ih => exact hle.trans (commutator_mono ih le_rfl)
  obtain ⟨j, hj⟩ := hd
  exact le_bot_iff.mp ((htail j).trans hj.le)

/-- **A stable subgroup with deep displacements.** Let `φ` be an automorphism of a finite group with
`φ⁴ = 1` and at most `m` fixed points. For every `s`, some `φ`-stable subgroup `H` of index at most
`(m ^ 4) ^ s` satisfies `disp φ H ≤ powSeries 2 (disp φ ⊤) s`. -/
private theorem subgroup_from_level [Finite G] (φ : MulAut G) (h4 : ∀ x, φ (φ (φ (φ x))) = x)
    {m : ℕ} (hm : Nat.card {x : G // φ x = x} ≤ m) (s : ℕ) :
    ∃ H : Subgroup G, H.index ≤ (m ^ 4) ^ s ∧ (∀ x ∈ H, φ x ∈ H) ∧
      disp φ H ≤ powSeries 2 (disp φ ⊤) s := by
  classical
  let D := disp φ ⊤
  let U := powSeries 2 D s
  let π := QuotientGroup.mk' U
  let H := (π.comp (φ.toMonoidHom.comp φ.toMonoidHom)).eqLocus π
  have hs : ∀ x ∈ D, φ x ∈ D := fun x hx => map_mem_disp (fun _ _ => mem_top _) hx
  have hU : ∀ x ∈ U, φ x ∈ U := powSeries_stable D s φ hs
  have hh (x : G) : x ∈ H ↔ x⁻¹ * φ (φ x) ∈ U := by
    change π (φ (φ x)) = π x ↔ _
    rw [eq_comm]
    exact QuotientGroup.eq
  refine ⟨H, ?_, ?_, (closure_le _).mpr ?_⟩
  · have hc : Nat.card (D.map π) ≤ (m ^ 4) ^ s := by
      exact le_of_mul_le_mul_right ((map_size D U (powSeries_two_le D s)).trans
        (powSeries_two_card φ h4 hm D hs s)) (Nat.card_pos (α := U))
    rw [index_eq_card]
    let v (x : G) := φ (φ x) / x
    have hv : ∀ x, v x ∈ D := fun x => by
      have h1 := inv_mem (mem_disp (σ := φ) (H := ⊤) (mem_top x⁻¹))
      simp only [map_inv, inv_inv, mul_inv_rev] at h1
      rwa [← div_eq_mul_inv] at h1
    let f : G ⧸ H → D.map π := fun z => ⟨_, v (Quotient.out z), hv _, rfl⟩
    refine (Nat.card_le_card_of_injective f ?_).trans hc
    intro a b hab
    have he : π (v (Quotient.out a)) = π (v (Quotient.out b)) :=
      congrArg (fun z : D.map π => z.val) hab
    simp only [v, map_div] at he
    have hmem : (Quotient.out a)⁻¹ * Quotient.out b ∈ H := by
      change π (φ (φ ((Quotient.out a)⁻¹ * Quotient.out b))) =
        π ((Quotient.out a)⁻¹ * Quotient.out b)
      simp only [map_mul, map_inv]
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← div_eq_mul_inv, he, div_mul_cancel]
    have h1 := QuotientGroup.eq.mpr hmem
    rwa [QuotientGroup.out_eq', QuotientGroup.out_eq'] at h1
  · intro x hx
    rw [hh] at hx ⊢
    rw [← map_inv, ← map_mul]
    exact hU _ hx
  · rintro _ ⟨x, hx, rfl⟩
    exact (hh x).mp hx

private theorem normal_closure_power (Y U : Subgroup G) [U.Normal] (n : ℕ) (h : Y ≤ U)
    (hp : ∀ x ∈ Y.lowerCentralSeries 3, x ^ (2 ^ n : ℕ) ∈ Y.lowerCentralSeries 4) :
    let L := normalClosure (Y.lowerCentralSeries 3 : Set G)
    ∀ x ∈ L, x ^ (2 ^ n : ℕ) ∈ ⁅L, U⁆ := by
  intro L
  have hl : L ≤ U := normalClosure_le_normal ((Y.lowerCentralSeries_le_self 3).trans h)
  let R := ⁅L, U⁆
  let π := QuotientGroup.mk' R
  intro x hx
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, he⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨g, rfl⟩ := isConj_iff.mp he
    rw [conj_pow]
    have hle : Y.lowerCentralSeries 4 ≤ R := commutator_mono le_normalClosure h
    exact Subgroup.Normal.conj_mem _ (hle (hp a ha)) g
  | one => rw [one_pow]; exact one_mem _
  | mul x y hx hy h1 h2 =>
    have hc : Commute (π x) (π y) := by
      rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff _).mpr (commutator_mem_commutator hx (hl hy))
    apply (QuotientGroup.eq_one_iff _).mp
    change π _ = 1
    rw [map_pow, map_mul, hc.mul_pow, ← map_pow, ← map_pow,
      show π (x ^ (2 ^ n : ℕ)) = 1 from (QuotientGroup.eq_one_iff _).mpr h1,
      show π (y ^ (2 ^ n : ℕ)) = 1 from (QuotientGroup.eq_one_iff _).mpr h2, one_mul]
  | inv x _ ih => rw [inv_pow]; exact R.inv_mem ih

/-- **The tail.** Let `G` be finite with `φ⁴ = 1` and at most `m` fixed points, and suppose `disp
φ ⊤` is nilpotent. If for every `φ`-stable `H` the `2 ^ n`-th powers of `γ₄(disp φ H)` lie in
`γ₅(disp φ H)`, some stable `H` of index at most `(m ^ 4) ^ ((m ^ 4) ^ (n + 1))` satisfies
`|γ₄(disp φ H)| ≤ (m ^ 4) ^ n`. -/
private theorem tail_bound [Finite G] (φ : MulAut G) (h4 : ∀ x, φ (φ (φ (φ x))) = x)
    {m : ℕ} (hm : Nat.card {x : G // φ x = x} ≤ m)
    (hd : ∃ i, (disp φ ⊤).lowerCentralSeries i = ⊥) (n : ℕ)
    (hp : ∀ H : Subgroup G, (∀ x ∈ H, φ x ∈ H) →
      ∀ x ∈ (disp φ H).lowerCentralSeries 3, x ^ (2 ^ n : ℕ) ∈ (disp φ H).lowerCentralSeries 4) :
    ∃ H : Subgroup G, H.index ≤ (m ^ 4) ^ ((m ^ 4) ^ (n + 1)) ∧ (∀ x ∈ H, φ x ∈ H) ∧
      Nat.card ((disp φ H).lowerCentralSeries 3) ≤ (m ^ 4) ^ n := by
  let D := disp φ ⊤
  let s := (m ^ 4) ^ (n + 1)
  let U := powSeries 2 D s
  obtain ⟨H, hH, hs, hy⟩ := subgroup_from_level φ h4 hm s
  let Y := disp φ H
  let C := Y.lowerCentralSeries 3
  let L := normalClosure (C : Set G)
  have hlu : L ≤ U := normalClosure_le_normal ((Y.lowerCentralSeries_le_self 3).trans hy)
  have hls : ∀ x ∈ L, φ x ∈ L := by
    have hC : C.map φ.toMonoidHom ≤ C := map_le_iff_le_comap.mpr (lcs_disp_stable φ hs 3)
    apply map_le_iff_le_comap.mp (show L.map φ.toMonoidHom ≤ L from ?_)
    exact (map_normalClosure_le _ _).trans (normalClosure_mono
      (show φ.toMonoidHom '' (C : Set G) ⊆ C from hC))
  have hc : ⁅L, U⁆ ≤ powSeries 2 L (n + 1) :=
    bounded_action D L hd (hlu.trans (powSeries_two_le D s)) (n + 1) s
      (powSeries_two_card φ h4 hm L hls (n + 1))
  have hu : ∃ i, U.lowerCentralSeries i = ⊥ := by
    obtain ⟨i, hi⟩ := hd
    exact ⟨i, le_bot_iff.mp ((lowerCentralSeries_mono i (powSeries_two_le D s)).trans hi.le)⟩
  have hz : powSeries 2 L n = ⊥ := bounded_normal U L hu hlu n
    (normal_closure_power Y U n hy (hp H hs)) hc
  have hsiz := powSeries_two_card φ h4 hm L hls n
  rw [hz, card_bot, mul_one] at hsiz
  exact ⟨H, hH, hs, (card_le_of_le (le_normalClosure : C ≤ L)).trans hsiz⟩

/-- For finite `G`, if `φ⁴ = 1`, `φ²` inverts `G / [G,G]` and `Killed φ (2 ^ u)` holds, then every
`x ∈ γ₄(G)` satisfies `x ^ (2 ^ (2 + 4 * u)) ∈ γ₅(G)`. -/
private theorem power_mod [Finite G] (φ : MulAut G) (h4 : ∀ x, φ (φ (φ (φ x))) = x)
    (ht : ∀ x, x * φ (φ x) ∈ _root_.commutator G) (u : ℕ) (hk : Killed φ (2 ^ u))
    (x : G) (hx : x ∈ (⊤ : Subgroup G).lowerCentralSeries 3) :
    x ^ (2 ^ (2 + 4 * u) : ℕ) ∈ (⊤ : Subgroup G).lowerCentralSeries 4 := by
  let N := (⊤ : Subgroup G).lowerCentralSeries 4
  let π := QuotientGroup.mk' N
  have hs : ∀ x ∈ N, φ x ∈ N := characteristic_iff_le_comap.mp (inferInstance : N.Characteristic) φ
  obtain ⟨ψ, he, hψ, _⟩ := quotient_action φ h4 N hs
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have heq (j : ℕ) : ((⊤ : Subgroup G).lowerCentralSeries j).map π =
      (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries j := by
    rw [map_lowerCentralSeries, map_top_of_surjective _ hπ]
  have ht' (y : G ⧸ N) : y * ψ (ψ y) ∈ _root_.commutator (G ⧸ N) := by
    obtain ⟨a, rfl⟩ := hπ y
    rw [he, he, ← map_mul, ← top_lowerCentralSeries_one, ← heq]
    exact ⟨_, ht a, rfl⟩
  have hz : (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries 3 ≤ center (G ⧸ N) := by
    rw [← commutator_top_right_eq_bot_iff_le_center, ← lowerCentralSeries_succ, ← heq,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have hm : π x ∈ (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries 3 := by
    rw [← heq]
    exact ⟨x, hx, rfl⟩
  apply (QuotientGroup.eq_one_iff _).mp
  change π _ = 1
  rw [map_pow, show (2 ^ (2 + 4 * u) : ℕ) = (4 * 2 ^ u) * (2 ^ u * 2 ^ u * 2 ^ u) by
    rw [show 2 + 4 * u = (2 + u) + (u + u + u) by omega, pow_add, pow_add, pow_add, pow_add]; rfl]
  exact class_four_power ψ (killed_image hk ψ π hπ he) hψ ht' hz hm

/-- Let `φ` be an automorphism with at most `m` fixed points of a finite 2-group. Then
`Killed φ (2 ^ m)` holds: in every finite equivariant surjective image, the fixed points `y` of the
induced automorphism satisfy `y ^ 2 ^ m = 1`. -/
private theorem killed_of_two [Finite G] (φ : MulAut G) (hG : IsPGroup 2 G) {m : ℕ}
    (hm : Nat.card {x : G // φ x = x} ≤ m) : Killed φ (2 ^ m) := by
  intro P _ _ β f hf he y hy
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E := β.toMonoidHom.eqLocus (MonoidHom.id P)
  have hcard : Nat.card E ≤ m := (fixed_image_le φ β f hf he).trans hm
  have hle : orderOf y ≤ m :=
    (Nat.le_of_dvd Nat.card_pos (E.orderOf_dvd_natCard (x := y) hy)).trans hcard
  obtain ⟨n, hn⟩ := IsPGroup.iff_orderOf.mp (hG.of_surjective f hf) y
  rw [← orderOf_dvd_iff_pow_eq_one, hn]
  rw [hn] at hle
  exact pow_dvd_pow _ (Nat.lt_two_pow_self.le.trans hle)

/-- The bound used in `exists_class_le_of_two` for the order of `γ₄` of a displacement subgroup. -/
private def tailBound (m : ℕ) : ℕ := (m ^ 4) ^ (2 + 4 * m)

/-- The index bound in `exists_class_le_of_two`, for an automorphism with at most `m` fixed points.
-/
@[no_expose] def twoBound (m : ℕ) : ℕ :=
  (tailBound m).factorial * (m ^ 4) ^ ((m ^ 4) ^ (2 + 4 * m + 1))

/-- **Displacements that form a 2-group.** Let `φ` be an automorphism of a finite group with
`φ⁴ = 1` and at most `m` fixed points, such that `disp φ ⊤` is a 2-group. Then for some `φ`-stable
subgroup `H` of index at most `twoBound m`, the subgroup `disp φ H` has class at most four. -/
theorem exists_class_le_of_two [Finite G] (φ : MulAut G) (h4 : ∀ x, φ (φ (φ (φ x))) = x) {m : ℕ}
    (hm : Nat.card {x : G // φ x = x} ≤ m) (h2 : IsPGroup 2 (disp φ (⊤ : Subgroup G))) :
    ∃ H : Subgroup G, H.index ≤ twoBound m ∧ (∀ x ∈ H, φ x ∈ H) ∧
      (disp φ H).lowerCentralSeries 4 = ⊥ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H₁, hi, hs, hc⟩ := tail_bound φ h4 hm
    ((isNilpotent_iff_lowerCentralSeries _).mp h2.isNilpotent) (2 + 4 * m) fun H hH x hx => by
      have hP : IsPGroup 2 (disp φ H) := h2.to_le (disp_mono φ le_top)
      have hfix : Nat.card {x : disp φ H // dispAut φ H hH x = x} ≤ m :=
        (card_fixed_restrict_le φ _ _).trans hm
      have hx' : x ∈ ((⊤ : Subgroup (disp φ H)).lowerCentralSeries 3).map (disp φ H).subtype := by
        rw [map_lowerCentralSeries, ← MonoidHom.range_eq_map, range_subtype]
        exact hx
      obtain ⟨y, hy, rfl⟩ := hx'
      have h1 := power_mod (dispAut φ H hH) (fun z => Subtype.ext (h4 z)) (fun z => by
        have h5 := (inferInstance : (_root_.commutator (disp φ H)).Normal).conj_mem _
          (dispAut_sq_mul_mem φ h4 hH z) z
        rwa [← mul_assoc, mul_inv_cancel_right] at h5) m (killed_of_two _ hP hfix) y hy
      have h3 : ((⊤ : Subgroup (disp φ H)).lowerCentralSeries 4).map (disp φ H).subtype =
          (disp φ H).lowerCentralSeries 4 := by
        rw [map_lowerCentralSeries, ← MonoidHom.range_eq_map, range_subtype]
      rw [← h3]
      exact ⟨_, h1, map_pow _ _ _⟩
  obtain ⟨H₂, h21, hs2, hi2, hcl⟩ := exists_class_of_card_lcs_le φ hs 3 hc
  refine ⟨H₂, ?_, hs2, hcl⟩
  rw [← relIndex_mul_index h21]
  exact Nat.mul_le_mul hi2 hi

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.TwoPart
