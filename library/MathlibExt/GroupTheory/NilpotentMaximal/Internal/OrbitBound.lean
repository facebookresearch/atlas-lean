/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.Normalizers
import Mathlib.Tactic

/-!
# Quadratic actions with a unique fixed point
-/

namespace NilpotentMaximal.Internal

/-! ## Quadratic action on commuting involutions -/

open Subgroup

namespace FF

variable {G : Type*} [Group G]

/- The data of the FF lemma: `M` permutes a set `Ξ` of commuting involutions with stabilizers
`2`-groups, and `A` is a quadratic offender that fixes exactly one point `z` of `Ξ`. -/
/-- The group `M` acts by conjugation on a commuting set `Ξ` of elements squaring to one with
2-group stabilizers, and an abelian 2-subgroup `A ≤ M` fixes just one point `z` moved by `M`, acts
quadratically on `⟨Ξ⟩`, and satisfies the index bound `off` for every subset of `Ξ`. -/
public structure Setup (M : Subgroup G) (Ξ : Set G) (z : G) (A : Subgroup G) : Prop where
  /-- Conjugation by elements of `M` preserves `Ξ`. -/
  conj : ∀ w ∈ Ξ, ∀ m ∈ M, m * w * m⁻¹ ∈ Ξ
  /-- Any two elements of `Ξ` commute. -/
  comm : ∀ v ∈ Ξ, ∀ w ∈ Ξ, v * w = w * v
  /-- Each element of `M` fixing a point of `Ξ` has 2-power order. -/
  stab : ∀ w ∈ Ξ, ∀ m ∈ M, m * w = w * m → ∃ n : ℕ, m ^ 2 ^ n = 1
  /-- The distinguished point `z` belongs to `Ξ`. -/
  zmem : z ∈ Ξ
  /-- The subgroup `A` lies in `M`. -/
  AM : A ≤ M
  /-- Every element of `A` commutes with `z`. -/
  Az : ∀ a ∈ A, a * z = z * a
  /-- Any two elements of `A` commute. -/
  Acomm : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a
  /-- Each element of `A` has 2-power order. -/
  A2 : ∀ a ∈ A, ∃ n : ℕ, a ^ 2 ^ n = 1
  /-- Every element of `Ξ` squares to one. -/
  inv : ∀ w ∈ Ξ, w * w = 1
  /-- Any point of `Ξ` fixed by all of `A` equals `z`. -/
  fix : ∀ w ∈ Ξ, (∀ a ∈ A, a * w = w * a) → w = z
  /-- For `v ∈ ⟨Ξ⟩` and `a ∈ A`, the commutator `v * a * v⁻¹ * a⁻¹` centralizes `A`. -/
  quad : ∀ v ∈ closure Ξ, ∀ a ∈ A, ∀ b ∈ A,
    v * a * v⁻¹ * a⁻¹ * b = b * (v * a * v⁻¹ * a⁻¹)
  /-- For every `F ⊆ Ξ`, the relative index of `C(A)` in `⟨F⟩` is at most that of `C(F)` in `A`. -/
  off : ∀ F ⊆ Ξ, (centralizer (A : Set G)).relIndex (closure F) ≤
    (centralizer F).relIndex A
  /-- Some element of `M` moves `z` by conjugation. -/
  move : ∃ m ∈ M, m * z * m⁻¹ ≠ z

variable {M : Subgroup G} {Ξ : Set G} {z : G} {A : Subgroup G}

lemma Setup.comm_A (H : Setup M Ξ z A) {a b : G} (ha : a ∈ A) (hb : b ∈ A) : a * b = b * a :=
  H.Acomm a ha b hb

/- Squares of elements of `A` fix every point. -/
lemma Setup.sq_comm (H : Setup M Ξ z A) {a w : G} (ha : a ∈ A) (hw : w ∈ Ξ) :
    a * a * w = w * (a * a) := by
  have haw : a * w * a⁻¹ ∈ Ξ := H.conj w hw a (H.AM ha)
  set c := w * a * w⁻¹ * a⁻¹ with hc
  have hca := H.quad w (subset_closure hw) a ha a ha
  have hw2 := H.inv w hw
  have hww := H.comm w hw _ haw
  have h2 := H.inv _ haw
  have hwi : w⁻¹ = w := inv_eq_of_mul_eq_one_left hw2
  have hc2 : c * c = 1 := by
    have e1 : c = w * (a * w * a⁻¹) := by rw [hc, hwi]; group
    rw [e1]
    calc w * (a * w * a⁻¹) * (w * (a * w * a⁻¹)) = w * ((a * w * a⁻¹) * w) * (a * w * a⁻¹) := by
          group
      _ = w * (w * (a * w * a⁻¹)) * (a * w * a⁻¹) := by rw [hww]
      _ = (w * w) * ((a * w * a⁻¹) * (a * w * a⁻¹)) := by group
      _ = 1 := by rw [hw2, h2, one_mul]
  have h3 : a * w * a⁻¹ = c⁻¹ * w := by rw [hc]; group
  have h4 : a * c⁻¹ * a⁻¹ = c⁻¹ := by
    have : a * c = c * a := hca.symm
    calc a * c⁻¹ * a⁻¹ = (a * c * a⁻¹)⁻¹ := by group
      _ = c⁻¹ := by rw [this]; group
  have h5 : a * a * w * (a * a)⁻¹ = w := by
    calc a * a * w * (a * a)⁻¹ = a * (a * w * a⁻¹) * a⁻¹ := by group
      _ = a * (c⁻¹ * w) * a⁻¹ := by rw [h3]
      _ = (a * c⁻¹ * a⁻¹) * (a * w * a⁻¹) := by group
      _ = c⁻¹ * (c⁻¹ * w) := by rw [h4, h3]
      _ = (c * c)⁻¹ * w := by group
      _ = w := by rw [hc2]; group
  exact mul_inv_eq_iff_eq_mul.mp h5

/- A minimal subgroup over `A` that moves `z`. -/
lemma Setup.exists_min [Finite G] (H : Setup M Ξ z A) : ∃ Y : Subgroup G, A ≤ Y ∧ Y ≤ M ∧
    (∃ y ∈ Y, y * z * y⁻¹ ≠ z) ∧ ∀ L : Subgroup G, A ≤ L → L ≤ Y →
      (∃ l ∈ L, l * z * l⁻¹ ≠ z) → L = Y := by
  let S : Set (Subgroup G) := {Y | A ≤ Y ∧ Y ≤ M ∧ ∃ y ∈ Y, y * z * y⁻¹ ≠ z}
  have hS : S.Nonempty := ⟨M, H.AM, le_rfl, H.move⟩
  obtain ⟨Y, ⟨hAY, hYM, hmv⟩, hmin⟩ := (Set.toFinite S).exists_minimalFor
    (fun Y : Subgroup G ↦ Nat.card Y) S hS
  refine ⟨Y, hAY, hYM, hmv, fun L hAL hLY hL ↦ ?_⟩
  have h1 := hmin (show L ∈ S from ⟨hAL, hLY.trans hYM, hL⟩)
    (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hLY))
  exact Subgroup.eq_of_le_of_card_ge hLY h1

/- The minimality, at a conjugate base point. -/
lemma min_conj {Y : Subgroup G} (hmin : ∀ L : Subgroup G, A ≤ L → L ≤ Y →
    (∃ l ∈ L, l * z * l⁻¹ ≠ z) → L = Y) {y₀ : G} (hy₀ : y₀ ∈ Y) {L : Subgroup G}
    (hAL : ∀ a ∈ A, y₀ * a * y₀⁻¹ ∈ L) (hLY : L ≤ Y)
    (hmv : ∃ l ∈ L, l * (y₀ * z * y₀⁻¹) * l⁻¹ ≠ y₀ * z * y₀⁻¹) : L = Y := by
  let L' : Subgroup G := L.comap (MulAut.conj y₀).toMonoidHom
  have hmem : ∀ g, g ∈ L' ↔ y₀ * g * y₀⁻¹ ∈ L := fun g ↦ Iff.rfl
  have h1 : L' = Y := by
    refine hmin L' (fun a ha ↦ (hmem a).mpr (hAL a ha)) (fun g hg ↦ ?_) ?_
    · have h2 := hLY ((hmem g).mp hg)
      have : g = y₀⁻¹ * (y₀ * g * y₀⁻¹) * y₀ := by group
      rw [this]
      exact Y.mul_mem (Y.mul_mem (Y.inv_mem hy₀) h2) hy₀
    · obtain ⟨l, hl, hl'⟩ := hmv
      refine ⟨y₀⁻¹ * l * y₀, (hmem _).mpr (by group; exact hl), fun h ↦ hl' ?_⟩
      calc l * (y₀ * z * y₀⁻¹) * l⁻¹ = y₀ * ((y₀⁻¹ * l * y₀) * z * (y₀⁻¹ * l * y₀)⁻¹) * y₀⁻¹ := by
            group
        _ = _ := by rw [h]
  refine le_antisymm hLY fun g hg ↦ ?_
  have h2 : y₀⁻¹ * g * y₀ ∈ L' := by rw [h1]; exact Y.mul_mem (Y.mul_mem (Y.inv_mem hy₀) hg) hy₀
  rw [hmem] at h2
  have : y₀ * (y₀⁻¹ * g * y₀) * y₀⁻¹ = g := by group
  rwa [this] at h2

/-- The set `orb Y z` consists of the conjugates of `z` by elements of `Y`. -/
@[expose] public def orb (Y : Subgroup G) (z : G) : Set G := {w | ∃ y ∈ Y, w = y * z * y⁻¹}

/-- The subgroup preserves its conjugation orbit. -/
public lemma orb_conj {Y : Subgroup G} {z w y : G} (hw : w ∈ orb Y z) (hy : y ∈ Y) :
    y * w * y⁻¹ ∈ orb Y z := by
  obtain ⟨y', hy', rfl⟩ := hw
  exact ⟨y * y', Y.mul_mem hy hy', by group⟩

/-- The representation `perm Y z` makes `Y` act by conjugation on `orb Y z`. -/
@[expose] public def perm (Y : Subgroup G) (z : G) : Y →* Equiv.Perm (orb Y z) where
  toFun y :=
    { toFun := fun w ↦ ⟨y * w * (y : G)⁻¹, orb_conj w.2 y.2⟩
      invFun := fun w ↦ ⟨(y : G)⁻¹ * w * y, by
        have := orb_conj w.2 (Y.inv_mem y.2)
        rwa [inv_inv] at this⟩
      left_inv := fun w ↦ Subtype.ext (by simp only; group)
      right_inv := fun w ↦ Subtype.ext (by simp only; group) }
  map_one' := by ext w; simp
  map_mul' x y := by ext w; simp only [Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply,
    Subgroup.coe_mul]; group

private lemma perm_apply {Y : Subgroup G} {z : G} (y : Y) (w : orb Y z) :
    ((perm Y z y w : orb Y z) : G) = y * w * (y : G)⁻¹ := rfl

/-- The kernel of the orbit action is its pointwise centralizer. -/
public lemma perm_eq_one {Y : Subgroup G} {z : G} {y : Y} :
    perm Y z y = 1 ↔ ∀ w ∈ orb Y z, (y : G) * w = w * y := by
  constructor
  · intro h w hw
    have := congrArg (fun f : Equiv.Perm (orb Y z) ↦ ((f ⟨w, hw⟩ : orb Y z) : G)) h
    simp only [perm_apply, Equiv.Perm.coe_one, id_eq] at this
    exact mul_inv_eq_iff_eq_mul.mp this
  · intro h
    ext ⟨w, hw⟩
    simp only [perm_apply, Equiv.Perm.coe_one, id_eq]
    exact mul_inv_eq_iff_eq_mul.mpr (h w hw)

end FF

/-! ## A regular orbit modulo the kernel -/

open Subgroup

namespace FF

variable {G : Type*} [Group G] [Finite G]
variable {M : Subgroup G} {Ξ : Set G} {z : G} {A : Subgroup G}

omit [Finite G] in
lemma Setup.orb_sub (H : Setup M Ξ z A) {Y : Subgroup G} (hYM : Y ≤ M) : orb Y z ⊆ Ξ := by
  rintro w ⟨y, hy, rfl⟩
  exact H.conj z H.zmem y (hYM hy)

omit [Finite G] in
lemma orb_eq {Y : Subgroup G} {z y₀ : G} (hy₀ : y₀ ∈ Y) : orb Y (y₀ * z * y₀⁻¹) = orb Y z := by
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y * y₀, Y.mul_mem hy hy₀, by group⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y * y₀⁻¹, Y.mul_mem hy (Y.inv_mem hy₀), by group⟩

/- Some point of the orbit is fixed only by elements of `A` that fix the whole orbit. -/
lemma Setup.exists_regular (H : Setup M Ξ z A) {Y : Subgroup G} (hAY : A ≤ Y) (hYM : Y ≤ M)
    (hmv : ∃ y ∈ Y, y * z * y⁻¹ ≠ z) (hmin : ∀ L : Subgroup G, A ≤ L → L ≤ Y →
      (∃ l ∈ L, l * z * l⁻¹ ≠ z) → L = Y) :
    ∃ v ∈ orb Y z, v ≠ z ∧ ∀ a ∈ A, a * v = v * a → ∀ w ∈ orb Y z, a * w = w * a := by
  by_contra hneg
  push Not at hneg
  -- the claim at a base point `y₀ z y₀⁻¹`
  have claim : ∀ y₀ ∈ Y, ∀ v ∈ orb Y z, v ≠ y₀ * z * y₀⁻¹ → ∀ c : Y, (c : G) * v = v * c →
      (∀ y : Y, (y : G) * v = v * y → perm Y z (c * y * c⁻¹ * y⁻¹) = 1) →
      (c : G) * (y₀ * z * y₀⁻¹) = (y₀ * z * y₀⁻¹) * c := by
    intro y₀ hy₀ v hv hvz c hcv hc
    have hu : y₀⁻¹ * v * y₀ ∈ orb Y z := by
      have := orb_conj hv (Y.inv_mem hy₀); rwa [inv_inv] at this
    have hune : y₀⁻¹ * v * y₀ ≠ z := by
      intro h; apply hvz; rw [← h]; group
    obtain ⟨a, haA, hau, w, hw, haw⟩ := hneg _ hu hune
    set a' : Y := ⟨y₀ * a * y₀⁻¹, Y.mul_mem (Y.mul_mem hy₀ (hAY haA)) (Y.inv_mem hy₀)⟩ with ha'
    have ha'v : (a' : G) * v = v * a' := by
      have : (a' : G) * v = y₀ * (a * (y₀⁻¹ * v * y₀)) * y₀⁻¹ := by rw [ha']; group
      rw [this, hau]; rw [ha']; group
    let L : Subgroup G := ((centralizer {perm Y z a'}).comap (perm Y z)).map Y.subtype
    have hmemL : ∀ y : Y, (y : G) ∈ L ↔ perm Y z y * perm Y z a' = perm Y z a' * perm Y z y := by
      intro y
      constructor
      · rintro ⟨y', hy', hyy⟩
        have : y' = y := Subtype.ext hyy
        subst this
        have := Subgroup.mem_centralizer_iff.mp hy' (perm Y z a') rfl
        exact this.symm
      · intro h
        exact ⟨y, Subgroup.mem_centralizer_iff.mpr fun g hg ↦ by
          rw [Set.mem_singleton_iff] at hg; rw [hg]; exact h.symm, rfl⟩
    have hLY : L ≤ Y := by rintro g ⟨y, -, rfl⟩; exact y.2
    by_cases hLm : ∃ l ∈ L, l * (y₀ * z * y₀⁻¹) * l⁻¹ ≠ y₀ * z * y₀⁻¹
    · exfalso
      have hL : L = Y := by
        refine min_conj hmin hy₀ (fun b hb ↦ ?_) hLY hLm
        let b' : Y := ⟨y₀ * b * y₀⁻¹, Y.mul_mem (Y.mul_mem hy₀ (hAY hb)) (Y.inv_mem hy₀)⟩
        refine (hmemL b').mpr ?_
        rw [← map_mul, ← map_mul]
        congr 1
        apply Subtype.ext
        change y₀ * b * y₀⁻¹ * (y₀ * a * y₀⁻¹) = y₀ * a * y₀⁻¹ * (y₀ * b * y₀⁻¹)
        have := H.comm_A hb haA
        calc y₀ * b * y₀⁻¹ * (y₀ * a * y₀⁻¹) = y₀ * (b * a) * y₀⁻¹ := by group
          _ = y₀ * (a * b) * y₀⁻¹ := by rw [this]
          _ = _ := by group
      -- then `a'` fixes the whole orbit
      apply haw
      have hall : ∀ y : Y, perm Y z y * perm Y z a' = perm Y z a' * perm Y z y := fun y ↦
        (hmemL y).mp (by rw [hL]; exact y.2)
      have hfix : ∀ w' ∈ orb Y z, (a' : G) * w' = w' * a' := by
        intro w' hw'
        rw [← orb_eq hy₀] at hw'
        obtain ⟨y, hy, rfl⟩ := hw'
        have h1 := congrArg (fun f : Equiv.Perm (orb Y z) ↦
          ((f ⟨y₀ * z * y₀⁻¹, by rw [← orb_eq hy₀]; exact ⟨1, Y.one_mem, by group⟩⟩ : orb Y z) : G))
          (hall ⟨y, hy⟩)
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, perm_apply] at h1
        have h2 : (a' : G) * (y₀ * z * y₀⁻¹) * (a' : G)⁻¹ = y₀ * z * y₀⁻¹ := by
          rw [ha']
          have := H.Az a haA
          calc y₀ * a * y₀⁻¹ * (y₀ * z * y₀⁻¹) * (y₀ * a * y₀⁻¹)⁻¹ =
                y₀ * (a * z) * a⁻¹ * y₀⁻¹ := by group
            _ = _ := by rw [this]; group
        rw [h2] at h1
        exact mul_inv_eq_iff_eq_mul.mp h1.symm
      have := hfix (y₀ * w * y₀⁻¹) (orb_conj hw hy₀)
      rw [ha'] at this
      calc a * w = y₀⁻¹ * (y₀ * a * y₀⁻¹ * (y₀ * w * y₀⁻¹)) * y₀ := by group
        _ = y₀⁻¹ * (y₀ * w * y₀⁻¹ * (y₀ * a * y₀⁻¹)) * y₀ := by rw [this]
        _ = w * a := by group
    · push Not at hLm
      have hcL : (c : G) ∈ L := by
        refine (hmemL c).mpr ?_
        have := hc a' ha'v
        rw [map_mul, map_mul, map_mul, map_inv, map_inv] at this
        calc perm Y z c * perm Y z a' = perm Y z c * perm Y z a' * (perm Y z c)⁻¹ *
              (perm Y z a')⁻¹ * (perm Y z a' * perm Y z c) := by group
          _ = perm Y z a' * perm Y z c := by rw [this, one_mul]
      exact mul_inv_eq_iff_eq_mul.mp (hLm c hcL)
  -- the final contradiction
  obtain ⟨y₁, hy₁, hy₁z⟩ := hmv
  set v := y₁ * z * y₁⁻¹ with hv
  have hvo : v ∈ orb Y z := ⟨y₁, hy₁, rfl⟩
  obtain ⟨a, haA, hav, w, hw, haw⟩ := hneg v hvo hy₁z
  let R : Subgroup (Equiv.Perm (orb Y z)) :=
    ((centralizer {v}).comap Y.subtype).map (perm Y z)
  have hRp : IsPGroup 2 R := by
    rintro ⟨r, y, hy, rfl⟩
    have hyv : (y : G) * v = v * y := by
      have := Subgroup.mem_centralizer_iff.mp hy v rfl
      exact this.symm
    obtain ⟨n, hn⟩ := H.stab v (H.orb_sub hYM hvo) y (hYM y.2) hyv
    refine ⟨n, Subtype.ext ?_⟩
    simp only [SubgroupClass.coe_pow, OneMemClass.coe_one]
    rw [← map_pow]
    have : y ^ 2 ^ n = 1 := Subtype.ext (by simpa using hn)
    rw [this, map_one]
  let a' : Y := ⟨a, hAY haA⟩
  have ha'R : perm Y z a' ∈ R := ⟨a', Subgroup.mem_centralizer_iff.mpr fun g hg ↦ by
    rw [Set.mem_singleton_iff] at hg; rw [hg]; exact hav.symm, rfl⟩
  have ha'1 : perm Y z a' ≠ 1 := fun h ↦ haw (perm_eq_one.mp h w hw)
  have : Nontrivial R := ⟨⟨⟨_, ha'R⟩, 1, fun h ↦ ha'1 (congrArg Subtype.val h)⟩⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := hRp.center_nontrivial
  obtain ⟨⟨⟨x, hxR⟩, hxc⟩, hx1⟩ := exists_ne (1 : Subgroup.center R)
  obtain ⟨c, hc, rfl⟩ := hxR
  have hcv : (c : G) * v = v * c := by
    have := Subgroup.mem_centralizer_iff.mp hc v rfl
    exact this.symm
  apply hx1
  apply Subtype.ext; apply Subtype.ext
  change perm Y z c = 1
  refine perm_eq_one.mpr fun w' hw' ↦ ?_
  by_cases hwv : w' = v
  · rw [hwv]; exact hcv
  obtain ⟨y₀, hy₀, rfl⟩ := hw'
  refine claim y₀ hy₀ v hvo (Ne.symm hwv) c hcv fun y hyv ↦ ?_
  have hyR : perm Y z y ∈ R := ⟨y, Subgroup.mem_centralizer_iff.mpr fun g hg ↦ by
    rw [Set.mem_singleton_iff] at hg; rw [hg]; exact hyv.symm, rfl⟩
  have h1 := Subgroup.mem_center_iff.mp hxc ⟨_, hyR⟩
  have h2 : perm Y z y * perm Y z c = perm Y z c * perm Y z y := congrArg Subtype.val h1
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, ← h2]
  group

end FF

/-! ## Subgroup counting -/

open Subgroup

namespace FF

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
/-- For elementwise commuting subgroups, the product of the cardinalities of their join and
intersection equals the product of their cardinalities, using `Nat.card`. -/
public lemma card_sup_mul_card_inf {U₀ U₁ : Subgroup G} (h : ∀ x ∈ U₀, ∀ y ∈ U₁, x * y = y * x) :
    Nat.card (U₀ ⊔ U₁ : Subgroup G) * Nat.card (U₀ ⊓ U₁ : Subgroup G) =
      Nat.card U₀ * Nat.card U₁ := by
  let f : U₀ × U₁ →* G :=
    { toFun := fun p ↦ (p.1 : G) * p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
        have := h q.1 q.1.2 p.2 p.2.2
        calc (p.1 : G) * q.1 * (p.2 * q.2) = p.1 * (q.1 * p.2) * q.2 := by group
          _ = p.1 * (p.2 * q.1) * q.2 := by rw [this]
          _ = _ := by group }
  have hrange : f.range = U₀ ⊔ U₁ := by
    apply le_antisymm
    · rintro g ⟨p, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left p.1.2) (Subgroup.mem_sup_right p.2.2)
    · refine sup_le (fun x hx ↦ ⟨(⟨x, hx⟩, 1), by simp [f]⟩)
        (fun y hy ↦ ⟨(1, ⟨y, hy⟩), by simp [f]⟩)
  have hker : Nat.card f.ker = Nat.card (U₀ ⊓ U₁ : Subgroup G) := by
    refine Nat.card_congr
      { toFun := fun p ↦ ⟨p.1.1, p.1.1.2, by
          have h1 : (p.1.1 : G) * p.1.2 = 1 := p.2
          have h2 : (p.1.1 : G) = (p.1.2 : G)⁻¹ := eq_inv_of_mul_eq_one_left h1
          rw [h2]; exact U₁.inv_mem p.1.2.2⟩
        invFun := fun x ↦ ⟨(⟨x, x.2.1⟩, ⟨(x : G)⁻¹, U₁.inv_mem x.2.2⟩), by
          change (x : G) * (x : G)⁻¹ = 1; exact mul_inv_cancel _⟩
        left_inv := fun p ↦ by
          have h1 : (p.1.1 : G) * p.1.2 = 1 := p.2
          have h2 : ((p.1.1 : G))⁻¹ = p.1.2 := inv_eq_of_mul_eq_one_right h1
          apply Subtype.ext; apply Prod.ext
          · rfl
          · exact Subtype.ext h2
        right_inv := fun x ↦ rfl }
  have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv, hker, hrange,
    Nat.card_prod] at h1
  exact h1.symm

/- Subgroups that pairwise meet in `C` cover at most the whole group. -/
lemma spread_count {W C : Subgroup G} (hCW : C ≤ W) (ι : Finset (Subgroup G)) {n : ℕ}
    (hle : ∀ U ∈ ι, C ≤ U ∧ U ≤ W) (hcard : ∀ U ∈ ι, Nat.card U = n)
    (hint : ∀ U ∈ ι, ∀ U' ∈ ι, U ≠ U' → U ⊓ U' ≤ C) :
    ι.card * (n - Nat.card C) + Nat.card C ≤ Nat.card W := by
  classical
  have _ : Fintype G := Fintype.ofFinite G
  have hc : ∀ K : Subgroup G, (Finset.univ.filter (· ∈ K)).card = Nat.card K := by
    intro K
    rw [Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  let D : Subgroup G → Finset G := fun U ↦ Finset.univ.filter (fun g ↦ g ∈ U ∧ g ∉ C)
  have hD : ∀ U ∈ ι, (D U).card = n - Nat.card C := by
    intro U hU
    have h1 : D U = Finset.univ.filter (· ∈ U) \ Finset.univ.filter (· ∈ C) := by
      ext g; simp [D]
    rw [h1, Finset.card_sdiff_of_subset, hc, hc, hcard U hU]
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact (hle U hU).1 hg
  have hdisj : (ι : Set (Subgroup G)).PairwiseDisjoint D := by
    intro U hU U' hU' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro g hg hg'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, D] at hg hg'
    exact hg.2 (hint U hU U' hU' hne ⟨hg.1, hg'.1⟩)
  have h1 : (ι.biUnion D).card = ι.card * (n - Nat.card C) := by
    rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hD, Finset.sum_const, smul_eq_mul]
  have h2 : Disjoint (ι.biUnion D) (Finset.univ.filter (· ∈ C)) := by
    rw [Finset.disjoint_left]
    intro g hg hg'
    obtain ⟨U, -, hgU⟩ := Finset.mem_biUnion.mp hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, D] at hgU hg'
    exact hgU.2 hg'
  have h3 : ι.biUnion D ∪ Finset.univ.filter (· ∈ C) ⊆ Finset.univ.filter (· ∈ W) := by
    intro g hg
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, D] at hg ⊢
    rcases hg with ⟨U, hU, hgU, -⟩ | hg
    · exact (hle U hU).2 hgU
    · exact hCW hg
  have h4 := Finset.card_le_card h3
  rw [Finset.card_union_of_disjoint h2, h1, hc, hc] at h4
  exact h4

end FF

/-! ## Fixed-point subgroups -/

open Subgroup

namespace FF

variable {G : Type*} [Group G] [Finite G]
variable {M : Subgroup G} {Ξ : Set G} {z : G} {A : Subgroup G}

/- The conjugate `y A y⁻¹`. -/
def cA (A : Subgroup G) (y : G) : Subgroup G := A.map (MulAut.conj y).toMonoidHom

omit [Finite G] in
lemma mem_cA {y g : G} : g ∈ cA A y ↔ ∃ a ∈ A, y * a * y⁻¹ = g := by
  simp [cA, Subgroup.mem_map]

omit [Finite G] in
lemma cA_one : cA A 1 = A := by
  ext g; rw [mem_cA]; constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨g, h, by group⟩

/- The span of the orbit. -/
def VF (Y : Subgroup G) (z : G) : Subgroup G := closure (orb Y z)

/- The fixed vectors of a conjugate of `A`. -/
def U (A Y : Subgroup G) (z y : G) : Subgroup G := VF Y z ⊓ centralizer (cA A y : Set G)

/- The fixed vectors of `Y`. -/
def C (Y : Subgroup G) (z : G) : Subgroup G := VF Y z ⊓ centralizer (Y : Set G)

section
variable (H : Setup M Ξ z A) {Y : Subgroup G} (hAY : A ≤ Y) (hYM : Y ≤ M)
include H hAY hYM

omit hAY [Finite G] in
lemma Setup.VF_comm {x y : G} (hx : x ∈ VF Y z) (hy : y ∈ VF Y z) : x * y = y * x := by
  have hO := H.orb_sub hYM
  have h1 : VF Y z ≤ centralizer (orb Y z) := (Subgroup.closure_le _).mpr fun x hx ↦
    Subgroup.mem_centralizer_iff.mpr fun y hy ↦ H.comm y (hO hy) x (hO hx)
  have h2 : VF Y z ≤ centralizer (VF Y z : Set G) := (Subgroup.closure_le _).mpr fun x hx ↦
    Subgroup.mem_centralizer_iff.mpr fun y hy ↦ (Subgroup.mem_centralizer_iff.mp (h1 hy) x hx).symm
  exact Subgroup.mem_centralizer_iff.mp (h2 hy) x hx

omit hAY [Finite G] in
lemma Setup.VF_le : VF Y z ≤ closure Ξ := closure_mono (H.orb_sub hYM)

omit H hAY hYM [Finite G] in
lemma VF_conj {y x : G} (hy : y ∈ Y) (hx : x ∈ VF Y z) : y * x * y⁻¹ ∈ VF Y z := by
  have h : VF Y z ≤ (VF Y z).comap (MulAut.conj y).toMonoidHom :=
    (Subgroup.closure_le _).mpr fun w hw ↦ subset_closure (orb_conj hw hy)
  exact h hx

omit H hAY hYM [Finite G] in
lemma mem_U_conj {y g : G} (hy : y ∈ Y) {y' : G} :
    g ∈ U A Y z (y * y') ↔ y⁻¹ * g * y ∈ U A Y z y' := by
  simp only [U, Subgroup.mem_inf, Subgroup.mem_centralizer_iff, SetLike.mem_coe, mem_cA]
  constructor
  · rintro ⟨hg, hc⟩
    refine ⟨by simpa using VF_conj (Y.inv_mem hy) hg, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have := hc _ ⟨a, ha, rfl⟩
    calc y' * a * y'⁻¹ * (y⁻¹ * g * y) = y⁻¹ * (y * y' * a * (y * y')⁻¹ * g) * y := by group
      _ = y⁻¹ * (g * (y * y' * a * (y * y')⁻¹)) * y := by rw [this]
      _ = _ := by group
  · rintro ⟨hg, hc⟩
    refine ⟨by have := VF_conj hy hg; rwa [show y * (y⁻¹ * g * y) * y⁻¹ = g by group] at this, ?_⟩
    rintro _ ⟨a, ha, rfl⟩
    have := hc _ ⟨a, ha, rfl⟩
    calc y * y' * a * (y * y')⁻¹ * g = y * (y' * a * y'⁻¹ * (y⁻¹ * g * y)) * y⁻¹ := by group
      _ = y * ((y⁻¹ * g * y) * (y' * a * y'⁻¹)) * y⁻¹ := by rw [this]
      _ = _ := by group

omit H hAY hYM [Finite G] in
lemma card_U {y : G} (hy : y ∈ Y) : Nat.card (U A Y z y) = Nat.card (U A Y z 1) := by
  refine Nat.card_congr
    { toFun := fun g ↦ ⟨y⁻¹ * g * y, (mem_U_conj (y' := 1) hy).mp (by rw [mul_one]; exact g.2)⟩
      invFun := fun g ↦ ⟨y * g * y⁻¹, by
        have := (mem_U_conj (y' := 1) hy (g := y * g * y⁻¹)).mpr (by
          rw [show y⁻¹ * (y * (g : G) * y⁻¹) * y = g by group]; exact g.2)
        rwa [mul_one] at this⟩
      left_inv := fun g ↦ Subtype.ext (by simp only; group)
      right_inv := fun g ↦ Subtype.ext (by simp only; group) }

omit H hYM [Finite G] in
lemma C_le_U {y : G} (hy : y ∈ Y) : C Y z ≤ U A Y z y := by
  rintro g ⟨hg, hc⟩
  refine ⟨hg, Subgroup.mem_centralizer_iff.mpr ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact Subgroup.mem_centralizer_iff.mp hc _ (Y.mul_mem (Y.mul_mem hy (hAY ha)) (Y.inv_mem hy))

omit [Finite G] in
/- Fixed vectors of two conjugates of `A` at different points are fixed by `Y`. -/
lemma Setup.U_inf_le (hmin : ∀ L : Subgroup G, A ≤ L → L ≤ Y →
      (∃ l ∈ L, l * z * l⁻¹ ≠ z) → L = Y) {y y' : G} (hy : y ∈ Y) (hy' : y' ∈ Y)
    (hne : y * z * y⁻¹ ≠ y' * z * y'⁻¹) : U A Y z y ⊓ U A Y z y' ≤ C Y z := by
  rintro x ⟨⟨hxV, hx⟩, ⟨-, hx'⟩⟩
  refine ⟨hxV, ?_⟩
  let L : Subgroup G := Y ⊓ centralizer {x}
  have hL : L = Y := by
    refine min_conj hmin hy (fun a ha ↦ ⟨Y.mul_mem (Y.mul_mem hy (hAY ha)) (Y.inv_mem hy), ?_⟩)
      inf_le_left ?_
    · exact Subgroup.mem_centralizer_iff.mpr fun g hg ↦ by
        rw [Set.mem_singleton_iff] at hg; rw [hg]
        exact (Subgroup.mem_centralizer_iff.mp hx _ (mem_cA.mpr ⟨a, ha, rfl⟩)).symm
    · have hw : y'⁻¹ * (y * z * y⁻¹) * y' ∈ Ξ := by
        have := H.conj _ (H.orb_sub hYM ⟨y, hy, rfl⟩) _ (hYM (Y.inv_mem hy'))
        rwa [inv_inv] at this
      have hwz : y'⁻¹ * (y * z * y⁻¹) * y' ≠ z := by
        intro h; apply hne
        calc y * z * y⁻¹ = y' * (y'⁻¹ * (y * z * y⁻¹) * y') * y'⁻¹ := by group
          _ = y' * z * y'⁻¹ := by rw [h]
      by_contra hcon
      push Not at hcon
      apply hwz
      refine H.fix _ hw fun a ha ↦ ?_
      have h1 := hcon (y' * a * y'⁻¹) ⟨Y.mul_mem (Y.mul_mem hy' (hAY ha)) (Y.inv_mem hy'),
        Subgroup.mem_centralizer_iff.mpr fun g hg ↦ by
          rw [Set.mem_singleton_iff] at hg; rw [hg]
          exact (Subgroup.mem_centralizer_iff.mp hx' _ (mem_cA.mpr ⟨a, ha, rfl⟩)).symm⟩
      have h2 : a * (y'⁻¹ * (y * z * y⁻¹) * y') * a⁻¹ = y'⁻¹ * (y * z * y⁻¹) * y' := by
        calc a * (y'⁻¹ * (y * z * y⁻¹) * y') * a⁻¹ = y'⁻¹ * ((y' * a * y'⁻¹) * (y * z * y⁻¹) *
              (y' * a * y'⁻¹)⁻¹) * y' := by group
          _ = _ := by rw [h1]
      exact mul_inv_eq_iff_eq_mul.mp h2
  refine Subgroup.mem_centralizer_iff.mpr fun g hg ↦ ?_
  have : g ∈ L := by rw [hL]; exact hg
  exact (Subgroup.mem_centralizer_iff.mp this.2 x rfl).symm

end

end FF

/-! ## Intersections of the fixed-point subgroups -/

open Subgroup

namespace FF

variable {G : Type*} [Group G] [Finite G]
variable {M : Subgroup G} {Ξ : Set G} {z : G} {A : Subgroup G}

section
variable (H : Setup M Ξ z A) {Y : Subgroup G} (hAY : A ≤ Y) (hYM : Y ≤ M)
  (hmv : ∃ y ∈ Y, y * z * y⁻¹ ≠ z) (hmin : ∀ L : Subgroup G, A ≤ L → L ≤ Y →
      (∃ l ∈ L, l * z * l⁻¹ ≠ z) → L = Y)
include H hAY hYM

omit hAY hYM [Finite G] in
lemma Setup.pt_mem_U {y : G} (hy : y ∈ Y) : y * z * y⁻¹ ∈ U A Y z y := by
  refine ⟨subset_closure ⟨y, hy, rfl⟩, Subgroup.mem_centralizer_iff.mpr ?_⟩
  rintro _ hg
  obtain ⟨a, ha, rfl⟩ := mem_cA.mp hg
  have := H.Az a ha
  calc y * a * y⁻¹ * (y * z * y⁻¹) = y * (a * z) * y⁻¹ := by group
    _ = y * (z * a) * y⁻¹ := by rw [this]
    _ = _ := by group

omit H hAY hYM in
include hmv in
omit [Finite G] in
lemma pt_notMem_C {y : G} (hy : y ∈ Y) : y * z * y⁻¹ ∉ C Y z := by
  rintro ⟨-, hc⟩
  obtain ⟨y₁, hy₁, hne⟩ := hmv
  apply hne
  have h1 := Subgroup.mem_centralizer_iff.mp hc (y * y₁ * y⁻¹)
    (Y.mul_mem (Y.mul_mem hy hy₁) (Y.inv_mem hy))
  have h2 : y * y₁ * y⁻¹ * (y * z * y⁻¹) * (y * y₁ * y⁻¹)⁻¹ = y * z * y⁻¹ :=
    mul_inv_eq_iff_eq_mul.mpr h1
  calc y₁ * z * y₁⁻¹ = y⁻¹ * (y * y₁ * y⁻¹ * (y * z * y⁻¹) * (y * y₁ * y⁻¹)⁻¹) * y := by group
    _ = z := by rw [h2]; group

omit [Finite G] in
/- The quadratic action moves fixed vectors only inside a sum of two of them. -/
lemma Setup.U_le_sup {a y : G} (ha : a ∈ A) :
    U A Y z (a * y) ≤ U A Y z 1 ⊔ U A Y z y := by
  intro g hg
  have hx := (mem_U_conj (hAY ha)).mp hg
  set x := a⁻¹ * g * a with hxdef
  have hw : x⁻¹ * (a * x * a⁻¹) ∈ U A Y z 1 := by
    refine ⟨(VF Y z).mul_mem ((VF Y z).inv_mem hx.1) (VF_conj (hAY ha) hx.1),
      Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro b hb
    rw [SetLike.mem_coe, cA_one] at hb
    have := H.quad x⁻¹ (H.VF_le hYM ((VF Y z).inv_mem hx.1)) a ha b hb
    rw [inv_inv] at this
    calc b * (x⁻¹ * (a * x * a⁻¹)) = b * (x⁻¹ * a * x * a⁻¹) := by group
      _ = x⁻¹ * a * x * a⁻¹ * b := this.symm
      _ = _ := by group
  have : g = x * (x⁻¹ * (a * x * a⁻¹)) := by rw [hxdef]; group
  rw [this]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_right hx) (Subgroup.mem_sup_left hw)

include hmv hmin in
/- Fixed-vector subgroups at distinct points are distinct and meet in `C`. -/
lemma Setup.spread_points (Φ : Finset G) (f : G → G)
    (hf : ∀ w ∈ Φ, f w ∈ Y ∧ w = f w * z * (f w)⁻¹) {W : Subgroup G}
    (hW : ∀ w ∈ Φ, U A Y z (f w) ≤ W) (hCW : C Y z ≤ W) :
    Φ.card * (Nat.card (U A Y z 1) - Nat.card (C Y z)) + Nat.card (C Y z) ≤ Nat.card W := by
  classical
  have hinj : Set.InjOn (fun w ↦ U A Y z (f w)) Φ := by
    intro w hw w' hw' heq
    by_contra hne
    simp only at heq
    have h1 : f w * z * (f w)⁻¹ ≠ f w' * z * (f w')⁻¹ := by
      rw [← (hf w hw).2, ← (hf w' hw').2]; exact hne
    have h2 := H.U_inf_le hAY hYM hmin (hf w hw).1 (hf w' hw').1 h1
    rw [← heq, inf_idem] at h2
    exact pt_notMem_C hmv (hf w hw).1 (h2 (H.pt_mem_U (hf w hw).1))
  have h1 := spread_count hCW (Φ.image fun w ↦ U A Y z (f w)) (n := Nat.card (U A Y z 1))
    (fun U' hU' ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hU'
      exact ⟨C_le_U hAY (hf w hw).1, hW w hw⟩)
    (fun U' hU' ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hU'
      exact card_U (hf w hw).1)
    (fun U' hU' U'' hU'' hne ↦ by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hU'
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hU''
      have h1 : f w * z * (f w)⁻¹ ≠ f w' * z * (f w')⁻¹ := by
        rw [← (hf w hw).2, ← (hf w' hw').2]
        rintro rfl; exact hne rfl
      exact H.U_inf_le hAY hYM hmin (hf w hw).1 (hf w' hw').1 h1)
  rwa [Finset.card_image_of_injOn hinj] at h1

end

end FF

/-! ## The orbit-size bound -/

open Subgroup

namespace FF

variable {G : Type*} [Group G] [Finite G]
variable {M : Subgroup G} {Ξ : Set G} {z : G} {A : Subgroup G}

omit [Finite G] in
/- The orbit of `v` under conjugation by `A` has the size of `A` modulo the kernel on `F`. -/
lemma orbit_ncard {F : Set G} {v : G} (hv : v ∈ F)
    (hreg : ∀ a ∈ A, a * v = v * a → ∀ w ∈ F, a * w = w * a) :
    {w | ∃ a ∈ A, w = a * v * a⁻¹}.ncard = (centralizer F).relIndex A := by
  let : MulAction A G := MulAction.compHom G (MulAut.conj.comp A.subtype)
  have hsmul : ∀ (a : A) (g : G), a • g = a * g * (a : G)⁻¹ := fun a g ↦ rfl
  have h1 := MulAction.index_stabilizer A v
  have h2 : MulAction.orbit A v = {w | ∃ a ∈ A, w = a * v * a⁻¹} := by
    ext w
    simp only [MulAction.mem_orbit_iff, hsmul, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, a.2, rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact ⟨⟨a, ha⟩, rfl⟩
  have h3 : MulAction.stabilizer A v = (centralizer F).subgroupOf A := by
    ext a
    rw [MulAction.mem_stabilizer_iff, hsmul, Subgroup.mem_subgroupOf,
      Subgroup.mem_centralizer_iff]
    constructor
    · intro h w hw
      exact (hreg a a.2 (mul_inv_eq_iff_eq_mul.mp h) w hw).symm
    · intro h
      exact mul_inv_eq_iff_eq_mul.mpr (h v hv).symm
  rw [← h2, ← h1, h3]
  rfl

section
variable (H : Setup M Ξ z A) {Y : Subgroup G} (hAY : A ≤ Y) (hYM : Y ≤ M)
  (hmv : ∃ y ∈ Y, y * z * y⁻¹ ≠ z) (hmin : ∀ L : Subgroup G, A ≤ L → L ≤ Y →
      (∃ l ∈ L, l * z * l⁻¹ ≠ z) → L = Y)
include H hAY hYM hmv hmin

/- **The spread count.** The orbit of `z` is `z` together with one regular `A`-orbit, whose
size is `|A : C_A(orbit)|`. -/
theorem Setup.orb_cover {v : G} (hv : v ∈ orb Y z) (hvz : v ≠ z)
    (hreg : ∀ a ∈ A, a * v = v * a → ∀ w ∈ orb Y z, a * w = w * a) :
    orb Y z = insert z {w | ∃ a ∈ A, w = a * v * a⁻¹} ∧
      (orb Y z).ncard = (centralizer (orb Y z)).relIndex A + 1 := by
  classical
  set F := orb Y z with hFdef
  set O : Set G := {w | ∃ a ∈ A, w = a * v * a⁻¹} with hOdef
  set q := (centralizer F).relIndex A with hq
  have hO : O.ncard = q := orbit_ncard hv hreg
  obtain ⟨y₁, hy₁, hvy⟩ := hv
  set n := Nat.card (U A Y z 1) with hn
  set c := Nat.card (C Y z) with hc
  have hzO : z ∉ O := by
    rintro ⟨a, ha, hza⟩
    apply hvz
    have := H.Az a ha
    calc v = a⁻¹ * (a * v * a⁻¹) * a := by group
      _ = a⁻¹ * z * a := by rw [← hza]
      _ = a⁻¹ * (z * a) := by group
      _ = a⁻¹ * (a * z) := by rw [this]
      _ = z := by group
  have hOF : O ⊆ F := by
    rintro w ⟨a, ha, rfl⟩
    exact orb_conj ⟨y₁, hy₁, hvy⟩ (hAY ha)
  have hzF : z ∈ F := ⟨1, Y.one_mem, by group⟩
  -- The spread, inside `U 1 ⊔ U y₁`
  have hOch : ∀ w ∈ O, ∃ a ∈ A, w = a * v * a⁻¹ := fun w hw ↦ hw
  let f₁ : G → G := fun w ↦ if h : w ∈ O then Classical.choose (hOch w h) * y₁ else 1
  have hf₁ : ∀ w ∈ insert z (Set.toFinite O).toFinset, f₁ w ∈ Y ∧ w = f₁ w * z * (f₁ w)⁻¹ := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [f₁, dite_eq_right hzO]; exact ⟨Y.one_mem, by group⟩
    · rw [Set.Finite.mem_toFinset] at hw
      simp only [f₁, dite_eq_left hw]
      have hspec := Classical.choose_spec (hOch w hw)
      generalize Classical.choose (hOch w hw) = a at hspec ⊢
      obtain ⟨ha, hwa⟩ := hspec
      refine ⟨Y.mul_mem (hAY ha) hy₁, ?_⟩
      rw [hwa, hvy]
      group
  set W₁ := U A Y z 1 ⊔ U A Y z y₁
  have hW₁ : ∀ w ∈ insert z (Set.toFinite O).toFinset, U A Y z (f₁ w) ≤ W₁ := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [f₁, dite_eq_right hzO]; exact le_sup_left
    · rw [Set.Finite.mem_toFinset] at hw
      simp only [f₁, dite_eq_left hw]
      exact H.U_le_sup hAY hYM (y := y₁) (Classical.choose_spec (hOch w hw)).1
  have hC1 : C Y z ≤ U A Y z 1 := C_le_U hAY Y.one_mem
  have s1 := H.spread_points hAY hYM hmv hmin _ f₁ hf₁ hW₁ (hC1.trans le_sup_left)
  rw [Finset.card_insert_of_notMem (by rwa [Set.Finite.mem_toFinset]),
    ← Set.ncard_eq_toFinset_card, hO] at s1
  -- the product formula
  have hinf : U A Y z 1 ⊓ U A Y z y₁ = C Y z := by
    refine le_antisymm (H.U_inf_le hAY hYM hmin Y.one_mem hy₁ ?_) (le_inf hC1 (C_le_U hAY hy₁))
    rw [← hvy]; intro h; apply hvz; rw [← h]; group
  have hprod := card_sup_mul_card_inf (U₀ := U A Y z 1) (U₁ := U A Y z y₁)
    (fun x hx y hy ↦ H.VF_comm hYM hx.1 hy.1)
  rw [hinf, card_U hy₁] at hprod
  -- the offender inequality
  have hoff := H.off F (H.orb_sub hYM)
  have hVF := Subgroup.relIndex_mul_card (centralizer (A : Set G)) (VF Y z)
  have hU1 : centralizer (A : Set G) ⊓ VF Y z = U A Y z 1 := by
    rw [U, cA_one, inf_comm]
  rw [hU1] at hVF
  have hW₁VF : Nat.card W₁ ≤ Nat.card (VF Y z) :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le (sup_le inf_le_left inf_le_left))
  -- divisibility and strictness
  have hdvd : Nat.card (C Y z) ∣ Nat.card (U A Y z 1) := Subgroup.card_dvd_of_le hC1
  have hc0 : 0 < Nat.card (C Y z) := Nat.card_pos
  have hnc : Nat.card (C Y z) < Nat.card (U A Y z 1) := by
    by_contra hcon
    push Not at hcon
    have h1 := Subgroup.eq_of_le_of_card_ge hC1 hcon
    have h2 := H.pt_mem_U (Subgroup.one_mem Y)
    rw [show (1 : G) * z * 1⁻¹ = z by group, ← h1] at h2
    exact pt_notMem_C hmv (Subgroup.one_mem Y) (by rwa [show (1 : G) * z * 1⁻¹ = z by group])
  have hoff' : (centralizer (A : Set G)).relIndex (VF Y z) ≤ q := hoff
  have hW1' : Nat.card W₁ * Nat.card (C Y z) = Nat.card (U A Y z 1) * Nat.card (U A Y z 1) :=
    hprod
  clear_value W₁
  generalize hn : Nat.card (U A Y z 1) = n' at s1 hW1' hVF hdvd hnc
  generalize hcc : Nat.card (C Y z) = c' at s1 hW1' hdvd hnc hc0
  generalize (centralizer (A : Set G)).relIndex (VF Y z) = r at hVF hoff'
  obtain ⟨u, rfl⟩ := hdvd
  obtain ⟨t, rfl⟩ : ∃ t, u = t + 1 := ⟨u - 1, by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at hnc; omega
    · omega⟩
  have ht : 1 ≤ t := by
    by_contra h
    have : t = 0 := by omega
    rw [this] at hnc; omega
  have hW1eq : Nat.card W₁ = c' * (t + 1) * (t + 1) := by
    have h2 : Nat.card W₁ * c' = (c' * (t + 1) * (t + 1)) * c' := by rw [hW1']; ring
    exact Nat.eq_of_mul_eq_mul_right hc0 h2
  have hnct : c' * (t + 1) - c' = c' * t := by rw [Nat.mul_succ]; omega
  rw [hnct, hW1eq] at s1
  have hqu : q ≤ t + 1 := by
    have h2 : ((q + 1) * t + 1) * c' ≤ (t * t + 2 * t + 1) * c' := by nlinarith
    have h3 := Nat.le_of_mul_le_mul_right h2 hc0
    have h4 : (q + 1) * t ≤ (t + 2) * t := by nlinarith
    have h5 := Nat.le_of_mul_le_mul_right h4 ht
    omega
  have huq : t + 1 ≤ q := by
    have h1 : c' * (t + 1) * (t + 1) ≤ r * (c' * (t + 1)) := by
      rw [← hW1eq, hVF]; exact hW₁VF
    have h3 : (t + 1) * (c' * (t + 1)) ≤ q * (c' * (t + 1)) := by
      calc (t + 1) * (c' * (t + 1)) = c' * (t + 1) * (t + 1) := by ring
        _ ≤ r * (c' * (t + 1)) := h1
        _ ≤ _ := Nat.mul_le_mul_right _ hoff'
    exact Nat.le_of_mul_le_mul_right h3 (by positivity)
  have hqt : q = t + 1 := le_antisymm hqu huq
  have hVFc : Nat.card (VF Y z) ≤ c' * (t + 1) * (t + 1) := by
    rw [← hVF]
    calc r * (c' * (t + 1)) ≤ q * (c' * (t + 1)) := Nat.mul_le_mul_right _ hoff'
      _ = c' * (t + 1) * (t + 1) := by rw [hqt]; ring
  -- the second spread, over all points
  have hFch : ∀ w ∈ F, ∃ y ∈ Y, w = y * z * y⁻¹ := fun w hw ↦ hw
  let f : G → G := fun w ↦ if h : w ∈ F then Classical.choose (hFch w h) else 1
  have hf : ∀ w ∈ (Set.toFinite F).toFinset, f w ∈ Y ∧ w = f w * z * (f w)⁻¹ := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw
    simp only [f, dite_eq_left hw]
    exact Classical.choose_spec (hFch w hw)
  have s2 := H.spread_points hAY hYM hmv hmin _ f hf (W := VF Y z) (fun w _ ↦ inf_le_left)
    inf_le_left
  rw [← Set.ncard_eq_toFinset_card, hn, hcc, hnct] at s2
  have hFle : F.ncard ≤ q + 1 := by
    have h1 : F.ncard * (c' * t) + c' ≤ c' * (t + 1) * (t + 1) := s2.trans hVFc
    have h2 : (F.ncard * t + 1) * c' ≤ (t * t + 2 * t + 1) * c' := by nlinarith
    have h2' := Nat.le_of_mul_le_mul_right h2 hc0
    have h3 : F.ncard * t ≤ (t + 2) * t := by nlinarith
    have h4 := Nat.le_of_mul_le_mul_right h3 ht
    omega
  have hsub : insert z O ⊆ F := Set.insert_subset hzF hOF
  have hcard : (insert z O).ncard = q + 1 := by
    rw [Set.ncard_insert_of_notMem hzO (Set.toFinite O), hO]
  have heq : insert z O = F :=
    Set.eq_of_subset_of_ncard_le hsub (by rw [hcard]; exact hFle) (Set.toFinite F)
  refine ⟨heq.symm, ?_⟩
  rw [← heq, hcard]

end

end FF

/-! ## Parity and pairs of points -/

open Subgroup

namespace FF

variable {G : Type*} [Group G] [Finite G]

/- A `2`-element permuting a finite set by conjugation fixes a number of its points of the same
parity as the set. -/
lemma fix_modEq {Φ : Set G} {g : G} (hg : ∀ p ∈ Φ, g * p * g⁻¹ ∈ Φ) {n : ℕ} (hgn : g ^ 2 ^ n = 1) :
    {p | p ∈ Φ ∧ g * p * g⁻¹ = p}.ncard ≡ Φ.ncard [MOD 2] := by
  classical
  have _ : Fintype Φ := Fintype.ofFinite Φ
  let f : Φ → Φ := fun p ↦ ⟨g * p * g⁻¹, hg p p.2⟩
  have hit : ∀ k : ℕ, ∀ p : Φ, ((f^[k] p : Φ) : G) = g ^ k * p * (g ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => intro p; simp
    | succ k ih =>
      intro p
      rw [Function.iterate_succ_apply, ih]
      simp only [f]
      group
  have hf : f^[2 ^ n] = id := by
    funext p
    apply Subtype.ext
    rw [hit, hgn]; simp
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 := Equiv.Perm.card_fixedPoints_modEq (p := 2) (n := n) hf
  have h2 : Fintype.card Φ = Φ.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have h3 : Fintype.card (Function.fixedPoints f) = {p | p ∈ Φ ∧ g * p * g⁻¹ = p}.ncard := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    refine Nat.card_congr
      { toFun := fun p ↦ ⟨p.1.1, p.1.2, congrArg Subtype.val p.2⟩
        invFun := fun p ↦ ⟨⟨p.1, p.2.1⟩, Subtype.ext p.2.2⟩
        left_inv := fun p ↦ rfl
        right_inv := fun p ↦ rfl }
  rw [h2, h3] at h1
  exact h1.symm

variable {M : Subgroup G} {Ξ : Set G} {z : G} {A : Subgroup G}

lemma Setup.two_group (H : Setup M Ξ z A) : ∃ k : ℕ, Nat.card A = 2 ^ k := by
  have h : IsPGroup 2 A := fun a ↦ by
    obtain ⟨n, hn⟩ := H.A2 a a.2
    exact ⟨n, Subtype.ext (by simpa using hn)⟩
  exact IsPGroup.iff_card.mp h

/- **The FF lemma.** A bound on the index of a pointwise stabilizer. -/
/-- In a finite group with `Setup M Ξ z A`, some subset of `Ξ` containing `z` and another point
has pointwise stabilizer of index at most two in `A`. -/
public theorem Setup.two (H : Setup M Ξ z A) : ∃ F ⊆ Ξ, z ∈ F ∧ (∃ v ∈ F, v ≠ z) ∧
    (centralizer F).relIndex A ≤ 2 := by
  obtain ⟨Y, hAY, hYM, hmv, hmin⟩ := H.exists_min
  obtain ⟨v, hv, hvz, hreg⟩ := H.exists_regular hAY hYM hmv hmin
  obtain ⟨hcov, hcard⟩ := H.orb_cover hAY hYM hmv hmin hv hvz hreg
  refine ⟨orb Y z, H.orb_sub hYM, ⟨1, Y.one_mem, by group⟩, ⟨v, hv, hvz⟩, ?_⟩
  set F := orb Y z with hF
  set q := (centralizer F).relIndex A with hq
  by_contra hcon
  push Not at hcon
  -- `q` is a power of two, at least four
  have hq4 : 4 ≤ q := by
    obtain ⟨k, hk⟩ := H.two_group
    have h1 : q ∣ 2 ^ k := by
      rw [← hk, hq]; exact Subgroup.relIndex_dvd_card _ _
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1
    rw [hj] at hcon ⊢
    have : 2 ≤ j := by
      by_contra h
      interval_cases j <;> simp at hcon
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right two_pos this
  have hqodd : Odd (q - 1) := by
    obtain ⟨k, hk⟩ := H.two_group
    have h1 : q ∣ 2 ^ k := by
      rw [← hk, hq]; exact Subgroup.relIndex_dvd_card _ _
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h1
    have hj1 : 1 ≤ j := by
      by_contra h; have : j = 0 := by omega
      rw [this] at hj; omega
    rw [hj]
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    exact ⟨2 ^ i - 1, by rw [pow_succ]; have := Nat.one_le_two_pow (n := i); omega⟩
  -- the structure at every base point
  have hP1 : ∀ w ∈ F, w ≠ z → ∃ a ∈ A, w = a * v * a⁻¹ := by
    intro w hw hwz
    have hw2 : w ∈ insert z {w | ∃ a ∈ A, w = a * v * a⁻¹} := by rw [← hcov]; exact hw
    rcases hw2 with rfl | hw
    · exact absurd rfl hwz
    · exact hw
  have hP2 : ∀ a ∈ A, ∀ w ∈ F, w ≠ z → a * w = w * a → ∀ w' ∈ F, a * w' = w' * a := by
    intro a ha w hw hwz haw
    obtain ⟨a', ha', rfl⟩ := hP1 w hw hwz
    refine hreg a ha ?_
    have h1 := H.comm_A ha ha'
    have e1 : a'⁻¹ * a = a * a'⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← h1, mul_inv_cancel_right]
    have h2 : a' * (a * v) * a'⁻¹ = a' * (v * a) * a'⁻¹ := by
      calc a' * (a * v) * a'⁻¹ = (a' * a) * v * a'⁻¹ := by group
        _ = (a * a') * v * a'⁻¹ := by rw [h1]
        _ = a * (a' * v * a'⁻¹) := by group
        _ = a' * v * a'⁻¹ * a := haw
        _ = a' * v * (a'⁻¹ * a) := by group
        _ = a' * v * (a * a'⁻¹) := by rw [e1]
        _ = _ := by group
    exact mul_left_cancel (mul_right_cancel h2)
  have hswap : ∀ y ∈ Y, ∀ v₁ ∈ F, ∀ w₁ ∈ F, v₁ ≠ y * z * y⁻¹ → w₁ ≠ y * z * y⁻¹ → v₁ ≠ w₁ →
      ∃ s ∈ Y, ((∀ p ∈ F, s * s * p = p * (s * s)) ∧ ∃ n : ℕ, s ^ 2 ^ n = 1) ∧
          s * v₁ * s⁻¹ = w₁ ∧ s * (y * z * y⁻¹) = (y * z * y⁻¹) * s ∧
        ∀ p ∈ F, s * p = p * s → p = y * z * y⁻¹ := by
    intro y hy v₁ hv₁ w₁ hw₁ hv₁u hw₁u hvw
    have hc : ∀ w ∈ F, w ≠ y * z * y⁻¹ → ∃ a ∈ A, w = y * (a * v * a⁻¹) * y⁻¹ := by
      intro w hw hwu
      have h1 : y⁻¹ * w * y ∈ F := by
        have := orb_conj hw (Y.inv_mem hy); rwa [inv_inv] at this
      have h2 : y⁻¹ * w * y ≠ z := by
        intro h; apply hwu; rw [← h]; group
      obtain ⟨a, ha, hwa⟩ := hP1 _ h1 h2
      refine ⟨a, ha, ?_⟩
      rw [← hwa]; group
    obtain ⟨a₁, ha₁, rfl⟩ := hc v₁ hv₁ hv₁u
    obtain ⟨a₂, ha₂, rfl⟩ := hc w₁ hw₁ hw₁u
    refine ⟨y * (a₂ * a₁⁻¹) * y⁻¹, Y.mul_mem (Y.mul_mem hy (hAY (A.mul_mem ha₂ (A.inv_mem ha₁))))
      (Y.inv_mem hy), ?_, ?_, ?_, ?_⟩
    · have hb := A.mul_mem ha₂ (A.inv_mem ha₁)
      refine ⟨fun p hp ↦ ?_, ?_⟩
      · have h1 : y⁻¹ * p * y ∈ F := by
          have := orb_conj hp (Y.inv_mem hy); rwa [inv_inv] at this
        have h2 := H.sq_comm hb (H.orb_sub hYM h1)
        calc y * (a₂ * a₁⁻¹) * y⁻¹ * (y * (a₂ * a₁⁻¹) * y⁻¹) * p =
              y * ((a₂ * a₁⁻¹) * (a₂ * a₁⁻¹) * (y⁻¹ * p * y)) * y⁻¹ := by group
          _ = y * ((y⁻¹ * p * y) * ((a₂ * a₁⁻¹) * (a₂ * a₁⁻¹))) * y⁻¹ := by rw [h2]
          _ = _ := by group
      · obtain ⟨n, hn⟩ := H.A2 _ hb
        refine ⟨n, ?_⟩
        rw [conj_pow, hn]; group
    · group
    · have := H.Az _ (A.mul_mem ha₂ (A.inv_mem ha₁))
      calc y * (a₂ * a₁⁻¹) * y⁻¹ * (y * z * y⁻¹) = y * (a₂ * a₁⁻¹ * z) * y⁻¹ := by group
        _ = y * (z * (a₂ * a₁⁻¹)) * y⁻¹ := by rw [this]
        _ = _ := by group
    · intro p hp hsp
      by_contra hpu
      have hp' : y⁻¹ * p * y ∈ F := by
        have := orb_conj hp (Y.inv_mem hy); rwa [inv_inv] at this
      have hpz : y⁻¹ * p * y ≠ z := by
        intro h; apply hpu; rw [← h]; group
      have hfix : a₂ * a₁⁻¹ * (y⁻¹ * p * y) = y⁻¹ * p * y * (a₂ * a₁⁻¹) := by
        calc a₂ * a₁⁻¹ * (y⁻¹ * p * y) = y⁻¹ * (y * (a₂ * a₁⁻¹) * y⁻¹ * p) * y := by group
          _ = y⁻¹ * (p * (y * (a₂ * a₁⁻¹) * y⁻¹)) * y := by rw [hsp]
          _ = _ := by group
      have hall := hP2 _ (A.mul_mem ha₂ (A.inv_mem ha₁)) _ hp' hpz hfix
      apply hvw
      have h1 := hall _ (orb_conj hv (hAY ha₁))
      have h2 : a₂ * v * a₂⁻¹ = a₁ * v * a₁⁻¹ := by
        calc a₂ * v * a₂⁻¹ = a₂ * a₁⁻¹ * (a₁ * v * a₁⁻¹) * (a₂ * a₁⁻¹)⁻¹ := by group
          _ = a₁ * v * a₁⁻¹ * (a₂ * a₁⁻¹) * (a₂ * a₁⁻¹)⁻¹ := by rw [h1]
          _ = _ := by group
      rw [h2]
  -- three more points
  have hzF : z ∈ F := ⟨1, Y.one_mem, by group⟩
  have hle2 : ({z, v} : Set G).ncard ≤ 2 :=
    (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
  obtain ⟨w₁, hw₁, hw₁n⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (s := ({z, v} : Set G))
    (t := F) (by omega)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw₁n
  have hle3 : ({z, v, w₁} : Set G).ncard ≤ 3 := (Set.ncard_insert_le _ _).trans (by
    have := Set.ncard_insert_le v {w₁}; rw [Set.ncard_singleton] at this; omega)
  obtain ⟨u', hu', hu'n⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
    (s := ({z, v, w₁} : Set G)) (t := F) (by omega)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hu'n
  obtain ⟨y, hy, rfl⟩ := hu'
  obtain ⟨s₁, hs₁Y, ⟨hs₁sq, hs₁n⟩, hs₁vw, hs₁z, hs₁fix⟩ := hswap 1 Y.one_mem v hv w₁ hw₁
    (by simpa using hvz) (by simpa using hw₁n.1) (Ne.symm hw₁n.2)
  simp only [one_mul, inv_one, mul_one] at hs₁z hs₁fix
  obtain ⟨s₂, hs₂Y, ⟨hs₂sq, -⟩, hs₂vw, -, hs₂fix⟩ := hswap y hy v hv w₁ hw₁ (Ne.symm hu'n.2.1)
    (Ne.symm hu'n.2.2) (Ne.symm hw₁n.2)
  have hs₁wv : s₁ * w₁ * s₁⁻¹ = v := by
    rw [← hs₁vw]
    calc s₁ * (s₁ * v * s₁⁻¹) * s₁⁻¹ = s₁ * s₁ * v * (s₁ * s₁)⁻¹ := by group
      _ = v := by rw [hs₁sq v hv]; group
  have hs₂wv : s₂ * w₁ * s₂⁻¹ = v := by
    rw [← hs₂vw]
    calc s₂ * (s₂ * v * s₂⁻¹) * s₂⁻¹ = s₂ * s₂ * v * (s₂ * s₂)⁻¹ := by group
      _ = v := by rw [hs₂sq v hv]; group
  set r := s₁ * s₂ with hr
  have hrY : r ∈ Y := Y.mul_mem hs₁Y hs₂Y
  have hrv : r * v * r⁻¹ = v := by
    calc r * v * r⁻¹ = s₁ * (s₂ * v * s₂⁻¹) * s₁⁻¹ := by rw [hr]; group
      _ = v := by rw [hs₂vw, hs₁wv]
  have hrw : r * w₁ * r⁻¹ = w₁ := by
    calc r * w₁ * r⁻¹ = s₁ * (s₂ * w₁ * s₂⁻¹) * s₁⁻¹ := by rw [hr]; group
      _ = w₁ := by rw [hs₂wv, hs₁vw]
  obtain ⟨n, hn⟩ := H.stab v (H.orb_sub hYM hv) r (hYM hrY) (mul_inv_eq_iff_eq_mul.mp hrv)
  set Φ := F \ {v, w₁} with hΦdef
  have hvw : v ≠ w₁ := Ne.symm hw₁n.2
  have hΦ : Φ.ncard = q - 1 := by
    have h1 := Set.ncard_sdiff_add_ncard_of_subset (s := ({v, w₁} : Set G)) (t := F)
      (Set.insert_subset hv (Set.singleton_subset_iff.mpr hw₁))
    have h2 : ({v, w₁} : Set G).ncard = 2 := Set.ncard_pair hvw
    rw [hΦdef]
    omega
  have hrΦ : ∀ p ∈ Φ, r * p * r⁻¹ ∈ Φ := by
    rintro p ⟨hpF, hpn⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hpn
    refine ⟨orb_conj hpF hrY, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · intro h; apply hpn.1
      calc p = r⁻¹ * (r * p * r⁻¹) * r := by group
        _ = r⁻¹ * (r * v * r⁻¹) * r := by rw [h, hrv]
        _ = v := by group
    · intro h; apply hpn.2
      calc p = r⁻¹ * (r * p * r⁻¹) * r := by group
        _ = r⁻¹ * (r * w₁ * r⁻¹) * r := by rw [h, hrw]
        _ = w₁ := by group
  have h1 := fix_modEq hrΦ hn
  set Ψ := {p | p ∈ Φ ∧ r * p * r⁻¹ = p} with hΨdef
  have hs₁Ψ : ∀ p ∈ Ψ, s₁ * p * s₁⁻¹ ∈ Ψ := by
    rintro p ⟨⟨hpF, hpn⟩, hrp⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hpn
    refine ⟨⟨orb_conj hpF hs₁Y, ?_⟩, ?_⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      constructor
      · intro h; apply hpn.2
        calc p = s₁⁻¹ * (s₁ * p * s₁⁻¹) * s₁ := by group
          _ = s₁⁻¹ * (s₁ * w₁ * s₁⁻¹) * s₁ := by rw [h, hs₁wv]
          _ = w₁ := by group
      · intro h; apply hpn.1
        calc p = s₁⁻¹ * (s₁ * p * s₁⁻¹) * s₁ := by group
          _ = s₁⁻¹ * (s₁ * v * s₁⁻¹) * s₁ := by rw [h, hs₁vw]
          _ = v := by group
    · have hrp' : r⁻¹ * p * r = p := by
        calc r⁻¹ * p * r = r⁻¹ * (r * p * r⁻¹) * r := by rw [hrp]
          _ = p := by group
      have e1 : s₁ * s₁ * p * (s₁ * s₁)⁻¹ = p := by rw [hs₁sq p hpF]; group
      have e2 : s₂ * s₂ * p * (s₂ * s₂)⁻¹ = p := by rw [hs₂sq p hpF]; group
      calc r * (s₁ * p * s₁⁻¹) * r⁻¹ = s₁ * (s₂ * s₂ * (r⁻¹ * (s₁ * s₁ * p * (s₁ * s₁)⁻¹) * r) *
            (s₂ * s₂)⁻¹) * s₁⁻¹ := by rw [hr]; group
        _ = s₁ * (s₂ * s₂ * (r⁻¹ * p * r) * (s₂ * s₂)⁻¹) * s₁⁻¹ := by rw [e1]
        _ = s₁ * (s₂ * s₂ * p * (s₂ * s₂)⁻¹) * s₁⁻¹ := by rw [hrp']
        _ = s₁ * p * s₁⁻¹ := by rw [e2]
  obtain ⟨n₁, hn₁⟩ := hs₁n
  have h2 := fix_modEq hs₁Ψ hn₁
  have h3 : {p | p ∈ Ψ ∧ s₁ * p * s₁⁻¹ = p}.ncard ≠ 0 := by
    intro h0
    have h4 := (h2.trans h1)
    rw [h0, hΦ] at h4
    have h5 := Nat.odd_iff.mp hqodd
    unfold Nat.ModEq at h4
    omega
  obtain ⟨p, ⟨⟨hpF, -⟩, hrp⟩, hs₁p⟩ := Set.nonempty_of_ncard_ne_zero h3
  have hpz : p = z := hs₁fix p hpF (mul_inv_eq_iff_eq_mul.mp hs₁p)
  subst hpz
  apply hu'n.1
  refine (hs₂fix _ hzF (mul_inv_eq_iff_eq_mul.mp ?_)).symm
  calc s₂ * p * s₂⁻¹ = s₁⁻¹ * (r * p * r⁻¹) * s₁ := by rw [hr]; group
    _ = s₁⁻¹ * p * s₁ := by rw [hrp]
    _ = p := by rw [mul_assoc, ← hs₁z, ← mul_assoc, inv_mul_cancel, one_mul]

end FF

end NilpotentMaximal.Internal
