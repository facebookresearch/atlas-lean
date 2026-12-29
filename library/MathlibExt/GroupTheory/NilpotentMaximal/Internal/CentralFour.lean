/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.MaximalSylow
public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.OrbitBound
import Mathlib.Tactic

/-!
# Excluding central four-groups under `Cen` in a finite group
-/

namespace NilpotentMaximal.Internal

open MathlibExt.GroupTheory.TwoAutomorphismSquare (IsMaxAbelian thompson_eq_of_forall_le)
open MathlibExt.GroupTheory.TwoAutomorphismSquare renaming
  thompson → JJ, thompson_le → JJ_le, normalizer_le_normalizer_thompson → nz_le_JJ

/-! ## Finding commuting conjugates -/

open Subgroup
open scoped commutatorElement

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G}

/-- The condition `Cen S z` pairs `Max S` with a nonidentity central element `z` of `S` squaring to
one. -/
public structure Cen (S : Sylow 2 G) (z : G) : Prop where
  /-- The group is nonabelian and simple, with `S` maximal among proper subgroups. -/
  max : TwoGrp.Max S
  /-- The element `z` belongs to `S`. -/
  mem : z ∈ S
  /-- The element `z` is not the identity. -/
  ne : z ≠ 1
  /-- The square of `z` is the identity. -/
  sq : z * z = 1
  /-- Every element of `S` commutes with `z`. -/
  cen : ∀ g ∈ S, g * z = z * g

variable {z : G}

/-- In a finite group with `Cen S z`, an element lies in `S` exactly when it commutes with `z`. -/
public lemma Cen.mem_iff (C : Cen S z) {g : G} : g ∈ S ↔ g * z = z * g :=
  ⟨fun hg ↦ C.cen g hg, fun hg ↦ C.max.mem_of_commute C.ne C.mem C.cen hg⟩

omit [Finite G] in
/-- Under `Cen S z`, every conjugate of `z` squares to one. -/
public lemma Cen.Zc_sq (C : Cen S z) {x : G} (hx : x ∈ conjugatesOf z) : x * x = 1 := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp <| hx
  calc g * z * g⁻¹ * (g * z * g⁻¹) = g * (z * z) * g⁻¹ := by group
    _ = 1 := by rw [C.sq]; group

/-- In a finite group with `Cen S z`, any element commuting with a conjugate of `z` has 2-power
order. -/
public lemma Cen.two_pow (C : Cen S z) {x c : G} (hx : x ∈ conjugatesOf z) (hc : c * x = x * c) :
    ∃ n : ℕ, c ^ 2 ^ n = 1 := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp <| hx
  have h1 : g⁻¹ * c * g ∈ S := C.mem_iff.mpr (by
    calc g⁻¹ * c * g * z = g⁻¹ * (c * (g * z * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * z * g⁻¹) * c) * g := by rw [hc]
      _ = _ := by group)
  obtain ⟨n, hn⟩ := S.isPGroup ⟨_, h1⟩
  refine ⟨n, ?_⟩
  have h2 : (g⁻¹ * c * g) ^ 2 ^ n = 1 := by simpa using congrArg Subtype.val hn
  have h3 : (g⁻¹ * c * g) ^ 2 ^ n = g⁻¹ * c ^ 2 ^ n * g := by
    have := conj_pow (a := g⁻¹) (b := c) (i := 2 ^ n)
    rwa [inv_inv] at this
  rw [h3] at h2
  calc c ^ 2 ^ n = g * (g⁻¹ * c ^ 2 ^ n * g) * g⁻¹ := by group
    _ = 1 := by rw [h2]; group

/- `z` commutes with another of its conjugates. -/
lemma Cen.exists_comm (C : Cen S z) : ∃ x ∈ conjugatesOf z, x ≠ z ∧ x * z = z * x := by
  by_contra hcon
  push Not at hcon
  -- every `2`-subgroup containing `z` lies in `S`
  have hiso : ∀ R : Subgroup G, IsPGroup 2 R → z ∈ R → R ≤ S := by
    intro R hR hzR
    obtain ⟨Q, hRQ⟩ := hR.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S Q
    have hzQ : z ∈ g • S := by rw [hg]; exact hRQ hzR
    rw [← SetLike.mem_coe, Sylow.coe_smul] at hzQ
    obtain ⟨s, hs, hsz⟩ := hzQ
    change g * s * g⁻¹ = z at hsz
    have hs' : g⁻¹ * z * g ∈ S := by rw [← hsz]; group; exact hs
    have h1 : g⁻¹ * z * g = z := by
      by_contra hne
      exact hcon _ (isConj_iff.mpr ⟨g⁻¹, by group⟩) hne (C.cen _ hs')
    have hgS : g ∈ S := C.mem_iff.mpr (by
      calc g * z = g * (g⁻¹ * z * g) := by rw [h1]
        _ = z * g := by group)
    have hgS' : g • S = S := Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer hgS)
    rw [← hg, hgS'] at hRQ
    exact hRQ
  -- `S` controls fusion
  have hfus : ∀ x ∈ S, ∀ u : G, u * x * u⁻¹ ∈ S → ∃ s ∈ S, u * x * u⁻¹ = s * x * s⁻¹ := by
    intro x hx u hy
    set y := u * x * u⁻¹ with hydef
    let Cy : Subgroup G := centralizer {y}
    have hmem : ∀ g, g ∈ Cy ↔ g * y = y * g := fun g ↦ by
      simp only [Cy, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
      exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
    have hz : z ∈ Cy := (hmem z).mpr (C.cen y hy).symm
    have hw : u * z * u⁻¹ ∈ Cy := (hmem _).mpr (by
      have := C.cen x hx
      calc u * z * u⁻¹ * y = u * (z * x) * u⁻¹ := by rw [hydef]; group
        _ = u * (x * z) * u⁻¹ := by rw [this]
        _ = y * (u * z * u⁻¹) := by rw [hydef]; group)
    let zC : Cy := ⟨z, hz⟩
    let wC : Cy := ⟨u * z * u⁻¹, hw⟩
    have hinv : ∀ c : Cy, (c : G) * c = 1 → IsPGroup 2 (zpowers c) := by
      intro c hc
      exact MathlibExt.GroupTheory.TwoAutomorphismSquare.isPGroup_zpowers (k := 1) (by
        rw [pow_one, pow_two]; exact Subtype.ext hc)
    have hw2 : (u * z * u⁻¹) * (u * z * u⁻¹) = 1 := C.Zc_sq (isConj_iff.mpr ⟨u, rfl⟩)
    obtain ⟨Q, hQ⟩ := (hinv zC C.sq).exists_le_sylow
    obtain ⟨Q', hQ'⟩ := (hinv wC hw2).exists_le_sylow
    obtain ⟨c, hc⟩ := MulAction.exists_smul_eq Cy Q' Q
    have h1 : c * wC * c⁻¹ ∈ Q := by
      rw [← hc, ← SetLike.mem_coe, Sylow.coe_smul]
      exact ⟨wC, hQ' (Subgroup.mem_zpowers wC), rfl⟩
    have h2 : (Q : Subgroup Cy).map Cy.subtype ≤ S :=
      hiso _ (Q.isPGroup.map _) ⟨zC, hQ (Subgroup.mem_zpowers zC), rfl⟩
    have h3 : (c : G) * (u * z * u⁻¹) * (c : G)⁻¹ ∈ S := h2 ⟨_, h1, rfl⟩
    have h4 : (c : G) * (u * z * u⁻¹) * (c : G)⁻¹ = z := by
      by_contra hne
      exact hcon _ (isConj_iff.mpr ⟨c * u, by group⟩) hne (C.cen _ h3)
    refine ⟨c * u, C.mem_iff.mpr ?_, ?_⟩
    · calc (c : G) * u * z = ((c : G) * (u * z * u⁻¹) * (c : G)⁻¹) * ((c : G) * u) := by group
        _ = z * ((c : G) * u) := by rw [h4]
    · have hcy : (c : G) * y = y * c := (hmem c).mp c.2
      calc y = c * y * (c : G)⁻¹ := by rw [hcy]; group
        _ = _ := by rw [hydef]; group
  apply C.max.ne_bot
  refine PNilp.eq_bot_of_le_commutator (p := 2) S.isPGroup le_rfl (C.max.focal fun x hx u hu ↦ ?_)
  obtain ⟨s, hs, hsx⟩ := hfus x hx u hu
  rw [hsx]
  have : x⁻¹ * (s * x * s⁻¹) = ⁅x⁻¹, s⁆ := by rw [commutatorElement_def]; group
  rw [this]
  exact Subgroup.commutator_mem_commutator (inv_mem hx) hs

end Clq

/-! ## Ordering cliques -/

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G}

/- A clique: two or more pairwise commuting conjugates of `z`. -/
structure IsClique (z : G) (X : Set G) : Prop where
  sub : X ⊆ conjugatesOf z
  comm : ∀ x ∈ X, ∀ y ∈ X, x * y = y * x
  two : ∃ x ∈ X, ∃ y ∈ X, x ≠ y

/-- For finite `G`, `mval P` is the largest order of an abelian subgroup of `P`. -/
@[expose] public noncomputable def mval (P : Subgroup G) : ℕ :=
  Nat.card ((Classical.choose (exists_isMaxAb P) : Subgroup G))

/-- In a finite group, `IsMaxAbelian P A` implies `mval P = Nat.card A`. -/
public lemma mval_eq {P A : Subgroup G} (h : IsMaxAbelian P A) : mval P = Nat.card A := by
  have h1 := Classical.choose_spec (exists_isMaxAb P)
  unfold mval
  exact le_antisymm (h.card_le _ h1.le h1.le_centralizer) (h1.card_le _ h.le h.le_centralizer)

lemma card_le_mval {P B : Subgroup G} (hB : B ≤ P) (hc : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a) :
    Nat.card B ≤ mval P := by
  unfold mval
  exact maxAb_card_le (Classical.choose_spec (exists_isMaxAb P)) B hB hc

/-- In a finite group, an abelian `A ≤ P` of order at least `mval P` has largest order among
abelian subgroups of `P`. -/
public lemma isMaxAb_of {P A : Subgroup G} (hA : A ≤ P) (hc : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hcard : mval P ≤ Nat.card A) : IsMaxAbelian P A :=
  ⟨hA, fun b hb ↦ Subgroup.mem_centralizer_iff.mpr fun a ha ↦ hc a ha b hb,
    fun _ hB hBc ↦ (card_le_mval hB fun a ha _ hb ↦
      Subgroup.mem_centralizer_iff.mp (hBc hb) a ha).trans hcard⟩

omit [Finite G] in
/-- Elementwise commuting abelian subgroups generate an abelian subgroup. -/
public lemma sup_comm {H K : Subgroup G} (hH : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a)
    (hK : ∀ a ∈ K, ∀ b ∈ K, a * b = b * a) (hHK : ∀ a ∈ H, ∀ b ∈ K, a * b = b * a) :
    ∀ a ∈ H ⊔ K, ∀ b ∈ H ⊔ K, a * b = b * a := by
  have h1 : H ⊔ K ≤ centralizer ((H : Set G) ∪ K) := sup_le
    (fun a ha ↦ Subgroup.mem_centralizer_iff.mpr fun b hb ↦ by
      rcases hb with hb | hb
      · exact hH b hb a ha
      · exact (hHK a ha b hb).symm)
    (fun a ha ↦ Subgroup.mem_centralizer_iff.mpr fun b hb ↦ by
      rcases hb with hb | hb
      · exact hHK b hb a ha
      · exact hK b hb a ha)
  have h2 : H ⊔ K ≤ centralizer ((H ⊔ K : Subgroup G) : Set G) := sup_le
    (fun a ha ↦ Subgroup.mem_centralizer_iff.mpr fun b hb ↦
      (Subgroup.mem_centralizer_iff.mp (h1 hb) a (Or.inl ha)).symm)
    (fun a ha ↦ Subgroup.mem_centralizer_iff.mpr fun b hb ↦
      (Subgroup.mem_centralizer_iff.mp (h1 hb) a (Or.inr ha)).symm)
  intro a ha b hb
  exact Subgroup.mem_centralizer_iff.mp (h2 hb) a ha

/- The base of the lexicographic encoding. -/
noncomputable def B (G : Type) : ℕ := Nat.card G + 1

/- The encoded triple: order of the largest abelian subgroups of the centralizer, order of its
Thompson subgroup, size of the clique. -/
noncomputable def val (X : Set G) : ℕ :=
  (mval (centralizer X) * B G + Nat.card (JJ (centralizer X))) * B G + X.ncard

lemma lex2 {x y x' y' K : ℕ} (hy : y < K) (h : x' * K + y' ≤ x * K + y) :
    x' ≤ x ∧ (x' = x → y' ≤ y) := by
  constructor
  · by_contra hc
    push Not at hc
    have : (x + 1) * K ≤ x' * K := Nat.mul_le_mul_right K hc
    nlinarith
  · rintro rfl; omega

lemma card_lt_B (H : Subgroup G) : Nat.card H < B G := by
  have := Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card H)
  unfold B; omega

omit [Group G] in
lemma ncard_lt_B (X : Set G) : X.ncard < B G := by
  have := Set.ncard_le_card (s := X)
  unfold B; omega

/- Comparing encoded triples. -/
lemma val_le {X X' : Set G} (h : val X' ≤ val X) :
    mval (centralizer X') ≤ mval (centralizer X) ∧
    (mval (centralizer X') = mval (centralizer X) →
      Nat.card (JJ (centralizer X')) ≤ Nat.card (JJ (centralizer X))) ∧
    (mval (centralizer X') = mval (centralizer X) →
      Nat.card (JJ (centralizer X')) = Nat.card (JJ (centralizer X)) → X'.ncard ≤ X.ncard) := by
  have hm : mval (centralizer X) < B G := by
    rw [mval]; exact card_lt_B _
  have hj := card_lt_B (JJ (centralizer X))
  have hn := ncard_lt_B X
  obtain ⟨h1, h2⟩ := lex2 hn h
  obtain ⟨h3, h4⟩ := lex2 hj h1
  refine ⟨h3, h4, fun hm' hj' ↦ h2 ?_⟩
  rw [hm', hj']

end Clq

/-! ## Optimal cliques and point stabilizers -/

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G}

/- A best clique. -/
structure Best (z : G) (X : Set G) : Prop where
  cl : IsClique z X
  best : ∀ X', IsClique z X' → val X' ≤ val X

lemma Cen.exists_best (C : Cen S z) : ∃ X, Best z X := by
  obtain ⟨x, hx, hxz, hxc⟩ := C.exists_comm
  let T : Set (Set G) := {X | IsClique z X}
  have hcl : IsClique z {z, x} := by
    refine ⟨?_, ?_, ⟨z, Or.inl rfl, x, Or.inr rfl, Ne.symm hxz⟩⟩
    · rintro y (rfl | rfl)
      · exact IsConj.refl _
      · exact hx
    · rintro a (rfl | rfl) b (rfl | rfl) <;> first | rfl | exact hxc | exact hxc.symm
  obtain ⟨X, hX, hmax⟩ := (Set.toFinite T).exists_maximalFor val T ⟨_, hcl⟩
  refine ⟨X, hX, fun X' hX' ↦ ?_⟩
  by_contra h
  push Not at h
  exact absurd (hmax hX' h.le) (not_le.mpr h)

/-- In a finite group with `Cen S z`, the centralizer of any conjugate of `z` is a 2-group. -/
public lemma Cen.isPGroup_cent (C : Cen S z) {w : G} (hw : w ∈ conjugatesOf z) :
    IsPGroup 2 (centralizer {w} : Subgroup G) := by
  rintro ⟨c, hc⟩
  have hcw : c * w = w * c := by
    have := Subgroup.mem_centralizer_iff.mp hc w rfl
    exact this.symm
  obtain ⟨n, hn⟩ := C.two_pow hw hcw
  exact ⟨n, Subtype.ext (by simpa using hn)⟩

/-- In a finite group with `Cen S z`, if `w` is conjugate to `z`, every element normalizing a
nontrivial normal subgroup of the centralizer of `w` commutes with `w`. -/
public lemma Cen.comm_of_normalize (C : Cen S z) {w : G} (hw : w ∈ conjugatesOf z) {T : Subgroup G}
    (hT1 : T ≠ ⊥) (hTw : ∀ t ∈ T, t * w = w * t)
    (hn : ∀ s, s * w = w * s → ∀ t ∈ T, s * t * s⁻¹ ∈ T) {k : G}
    (hk : ∀ t ∈ T, k * t * k⁻¹ ∈ T) : k * w = w * k := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp <| hw
  let T' : Subgroup G := T.comap (MulAut.conj g).toMonoidHom
  have hmem : ∀ x, x ∈ T' ↔ g * x * g⁻¹ ∈ T := fun x ↦ Iff.rfl
  have hcomm : ∀ s, s * z = z * s →
      (g * s * g⁻¹) * (g * z * g⁻¹) = (g * z * g⁻¹) * (g * s * g⁻¹) := by
    intro s hs
    calc g * s * g⁻¹ * (g * z * g⁻¹) = g * (s * z) * g⁻¹ := by group
      _ = g * (z * s) * g⁻¹ := by rw [hs]
      _ = _ := by group
  have hT'1 : T' ≠ ⊥ := by
    intro h
    apply hT1
    rw [eq_bot_iff]
    intro t ht
    have : g⁻¹ * t * g ∈ T' :=
        (hmem _).mpr (by rw [show g * (g⁻¹ * t * g) * g⁻¹ = t by group]; exact ht)
    rw [h, Subgroup.mem_bot] at this
    rw [Subgroup.mem_bot]
    calc t = g * (g⁻¹ * t * g) * g⁻¹ := by group
      _ = 1 := by rw [this]; group
  have hT'S : T' ≤ S := by
    intro x hx
    refine C.mem_iff.mpr ?_
    have h1 := hTw _ ((hmem x).mp hx)
    calc x * z = g⁻¹ * ((g * x * g⁻¹) * (g * z * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * z * g⁻¹) * (g * x * g⁻¹)) * g := by rw [h1]
      _ = z * x := by group
  have hk' : g⁻¹ * k * g ∈ S := by
    refine C.max.mem_of_normalize hT'1 hT'S (fun s hs x hx ↦ ?_) (fun x hx ↦ ?_)
    · refine (hmem _).mpr ?_
      have := hn _ (hcomm s (C.cen s hs)) _ ((hmem x).mp hx)
      rw [show g * (s * x * s⁻¹) * g⁻¹ = g * s * g⁻¹ * (g * x * g⁻¹) * (g * s * g⁻¹)⁻¹ by group]
      exact this
    · refine (hmem _).mpr ?_
      have := hk _ ((hmem x).mp hx)
      rw [show g * (g⁻¹ * k * g * x * (g⁻¹ * k * g)⁻¹) * g⁻¹ = k * (g * x * g⁻¹) * k⁻¹ by group]
      exact this
  have h2 := C.cen _ hk'
  calc k * (g * z * g⁻¹) = g * ((g⁻¹ * k * g) * z) * g⁻¹ := by group
    _ = g * (z * (g⁻¹ * k * g)) * g⁻¹ := by rw [h2]
    _ = _ := by group

/-- In a finite group with `Cen S z`, if the centralizer of one conjugate of `z` contains that of
another, the two conjugates are equal. -/
public lemma Cen.eq_of_cent (C : Cen S z) {w w' : G} (hw : w ∈ conjugatesOf z)
    (hw' : w' ∈ conjugatesOf z)
    (h : ∀ c, c * w = w * c → c * w' = w' * c) : w' = w := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp <| hw
  obtain ⟨g', rfl⟩ := isConj_iff.mp <| hw'
  -- `g⁻¹ g' z g'⁻¹ g` is central in `S`
  set u := g⁻¹ * g' with hu
  have hcen : ∀ s ∈ S, s * (u * z * u⁻¹) = (u * z * u⁻¹) * s := by
    intro s hs
    have h1 := h (g * s * g⁻¹) (by
      calc g * s * g⁻¹ * (g * z * g⁻¹) = g * (s * z) * g⁻¹ := by group
        _ = g * (z * s) * g⁻¹ := by rw [C.cen s hs]
        _ = _ := by group)
    calc s * (u * z * u⁻¹) = g⁻¹ * ((g * s * g⁻¹) * (g' * z * g'⁻¹)) * g := by rw [hu]; group
      _ = g⁻¹ * ((g' * z * g'⁻¹) * (g * s * g⁻¹)) * g := by rw [h1]
      _ = _ := by rw [hu]; group
  -- so `u` normalizes `S`, hence lies in `S`
  have huS : u⁻¹ ∈ S := by
    refine C.max.mem_of_normalizer fun s hs ↦ C.mem_iff.mpr ?_
    have h1 := hcen s hs
    calc u⁻¹ * s * u⁻¹⁻¹ * z = u⁻¹ * (s * (u * z * u⁻¹)) * u := by group
      _ = u⁻¹ * ((u * z * u⁻¹) * s) * u := by rw [h1]
      _ = _ := by group
  have h2 : u⁻¹ * z = z * u⁻¹ := C.cen _ huS
  have h3 : u * z * u⁻¹ = z := by
    calc u * z * u⁻¹ = u * (z * u⁻¹) := by group
      _ = u * (u⁻¹ * z) := by rw [h2]
      _ = z := by group
  calc g' * z * g'⁻¹ = g * (u * z * u⁻¹) * g⁻¹ := by rw [hu]; group
    _ = g * z * g⁻¹ := by rw [h3]

end Clq

/-! ## The Thompson subgroup of the common centralizer -/

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {X : Set G}

lemma Best.mem_P (hX : Best z X) {x : G} (hx : x ∈ X) : x ∈ centralizer X :=
  Subgroup.mem_centralizer_iff.mpr fun y hy ↦ hX.cl.comm y hy x hx

lemma Best.comm_P (_hX : Best z X) {x g : G} (hx : x ∈ X) (hg : g ∈ centralizer X) :
    g * x = x * g :=
  (Subgroup.mem_centralizer_iff.mp hg x hx).symm

lemma Best.mem_A (hX : Best z X) {A : Subgroup G} (hA : IsMaxAbelian (centralizer X) A) {x : G}
    (hx : x ∈ X) : x ∈ A := by
  have hK := sup_comm (H := A) (K := zpowers x) (maxAb_comm hA)
    (fun a ha b hb ↦ by
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
      exact ((Commute.refl x).zpow_zpow i j).eq)
    (fun a ha b hb ↦ by
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hb
      exact ((show Commute a x from hX.comm_P hx (hA.le ha)).zpow_right j).eq)
  have hle : A ⊔ zpowers x ≤ centralizer X :=
    sup_le hA.le (Subgroup.zpowers_le.mpr (hX.mem_P hx))
  have h1 := Subgroup.eq_of_le_of_card_ge le_sup_left (maxAb_card_le hA _ hle hK)
  rw [h1]
  exact Subgroup.mem_sup_right (Subgroup.mem_zpowers x)

lemma Best.sub_JJ (hX : Best z X) {x : G} (hx : x ∈ X) : x ∈ JJ (centralizer X) := by
  obtain ⟨A, hA⟩ := exists_isMaxAb (centralizer X)
  exact hA.le_thompson (hX.mem_A hA hx)

/- The Thompson subgroups of nested subgroups with the same abelian rank. -/
lemma JJ_mono {P P' : Subgroup G} (hP : P ≤ P') (hm : mval P' ≤ mval P) : JJ P ≤ JJ P' := by
  refine sSup_le fun A (hA : IsMaxAbelian P A) ↦ ?_
  have hA' : IsMaxAbelian P' A := isMaxAb_of (hA.le.trans hP) (maxAb_comm hA)
    (by rw [← mval_eq hA]; exact hm)
  exact hA'.le_thompson

lemma mval_mono {P P' : Subgroup G} (hP : P ≤ P') : mval P ≤ mval P' := by
  obtain ⟨A, hA⟩ := exists_isMaxAb P
  rw [mval_eq hA]
  exact card_le_mval (hA.le.trans hP) (maxAb_comm hA)

/- A conjugate of `z` that centralizes the Thompson subgroup lies in the clique. -/
lemma Best.mem_of_comm (hX : Best z X) {w : G} (hw : w ∈ conjugatesOf z)
    (hwJ : ∀ g ∈ JJ (centralizer X), g * w = w * g) : w ∈ X := by
  by_contra hwX
  have hcl : IsClique z (insert w X) := by
    refine ⟨Set.insert_subset hw hX.cl.sub, ?_, ?_⟩
    · rintro a (rfl | ha) b (rfl | hb)
      · rfl
      · exact (hwJ b (hX.sub_JJ hb)).symm
      · exact hwJ a (hX.sub_JJ ha)
      · exact hX.cl.comm a ha b hb
    · obtain ⟨x, hx, y, hy, hxy⟩ := hX.cl.two
      exact ⟨x, Or.inr hx, y, Or.inr hy, hxy⟩
  set P := centralizer X with hP
  set P' := centralizer (insert w X) with hP'
  have hJP' : JJ P ≤ P' := fun g hg ↦ Subgroup.mem_centralizer_iff.mpr fun h hh ↦ by
    rcases hh with rfl | hh
    · exact (hwJ g hg).symm
    · exact Subgroup.mem_centralizer_iff.mp (JJ_le P hg) h hh
  have hP'P : P' ≤ P := Subgroup.centralizer_le (Set.subset_insert w X)
  have hm1 := mval_mono hP'P
  have hm2 : mval P ≤ mval P' := by
    obtain ⟨A, hA⟩ := exists_isMaxAb P
    rw [mval_eq hA]
    exact card_le_mval ((hA.le_thompson).trans hJP') (maxAb_comm hA)
  have hJ : JJ P ≤ JJ P' := by
    rw [thompson_eq_of_forall_le hP'P (fun _ hA ↦ hA.le_thompson.trans hJP')]
  obtain ⟨-, h2, h3⟩ := val_le (hX.best _ hcl)
  have hmeq : mval P' = mval P := le_antisymm hm1 hm2
  have hjle := h2 hmeq
  have hjeq : Nat.card (JJ P') = Nat.card (JJ P) :=
    le_antisymm hjle (Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hJ))
  have h4 := h3 hmeq hjeq
  rw [Set.ncard_insert_of_notMem hwX (Set.toFinite X)] at h4
  omega

/- The normalizer of the Thompson subgroup permutes the clique. -/
lemma Best.conj_mem (hX : Best z X) {g x : G} (hg : g ∈ nz (JJ (centralizer X))) (hx : x ∈ X) :
    g * x * g⁻¹ ∈ X := by
  obtain ⟨h, rfl⟩ := isConj_iff.mp <| hX.cl.sub hx
  refine hX.mem_of_comm (isConj_iff.mpr ⟨g * h, by group⟩) fun j hj ↦ ?_
  have hj' : g⁻¹ * j * g ∈ JJ (centralizer X) := by
    have := nz_conj (Subgroup.inv_mem _ hg) hj
    rwa [inv_inv] at this
  have h1 := hX.comm_P hx (JJ_le _ hj')
  calc j * (g * (h * z * h⁻¹) * g⁻¹) = g * ((g⁻¹ * j * g) * (h * z * h⁻¹)) * g⁻¹ := by group
    _ = g * ((h * z * h⁻¹) * (g⁻¹ * j * g)) * g⁻¹ := by rw [h1]
    _ = _ := by group

lemma Best.P_le_M (_hX : Best z X) : centralizer X ≤ nz (JJ (centralizer X)) :=
  Subgroup.le_normalizer.trans (nz_le_JJ _)

end Clq

/-! ## Largest abelian subgroups of the stabilizers -/

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {X : Set G}

/- An abelian subgroup of largest order of a point stabilizer that fixes a second point lies in
the Thompson subgroup. -/
lemma Best.le_JJ_of_two (hX : Best z X) {w w' : G} (hw : w ∈ X) (hw' : w' ∈ X) (hne : w ≠ w')
    {A : Subgroup G} (hA : IsMaxAbelian (nz (JJ (centralizer X)) ⊓ centralizer {w}) A)
    (hAw' : ∀ a ∈ A, a * w' = w' * a) : A ≤ JJ (centralizer X) := by
  set P := centralizer X with hP
  have hcl : IsClique z {w, w'} := by
    refine ⟨Set.insert_subset (hX.cl.sub hw) (Set.singleton_subset_iff.mpr (hX.cl.sub hw')),
      ?_, ⟨w, Or.inl rfl, w', Or.inr rfl, hne⟩⟩
    rintro a (rfl | rfl) b (rfl | rfl)
    · rfl
    · exact hX.cl.comm _ hw _ hw'
    · exact hX.cl.comm _ hw' _ hw
    · rfl
  set P'' := centralizer ({w, w'} : Set G) with hP''
  have hAP'' : A ≤ P'' := fun a ha ↦ Subgroup.mem_centralizer_iff.mpr fun h hh ↦ by
    rcases hh with rfl | rfl
    · have := Subgroup.mem_centralizer_iff.mp (hA.le ha).2 h rfl
      exact this
    · exact (hAw' a ha).symm
  have hPP'' : P ≤ P'' :=
    Subgroup.centralizer_le (Set.insert_subset hw (Set.singleton_subset_iff.mpr hw'))
  have hPMw : P ≤ nz (JJ P) ⊓ centralizer {w} :=
    le_inf hX.P_le_M (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hw))
  have h1 : mval P ≤ Nat.card A := (mval_mono hPMw).trans (mval_eq hA).le
  have h2 : Nat.card A ≤ mval P'' := card_le_mval hAP'' (maxAb_comm hA)
  obtain ⟨h3, h4, -⟩ := val_le (hX.best _ hcl)
  have hm : mval P'' = mval P := le_antisymm h3 (h1.trans h2)
  have hA'' : IsMaxAbelian P'' A := isMaxAb_of hAP'' (maxAb_comm hA) (by omega)
  have hJ : JJ P ≤ JJ P'' := JJ_mono hPP'' h3
  have hJeq : JJ P = JJ P'' := Subgroup.eq_of_le_of_card_ge hJ (h4 hm)
  rw [hJeq]
  exact hA''.le_thompson

omit [Finite G] in
/-- Under `Cen S z`, no conjugate of `z` is the identity. -/
public lemma Cen.ne_one (C : Cen S z) {x : G} (hx : x ∈ conjugatesOf z) : x ≠ 1 := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp <| hx
  intro h
  apply C.ne
  calc z = g⁻¹ * (g * z * g⁻¹) * g := by group
    _ = 1 := by rw [h]; group

/- Without an offender at `w`, the normalizer of the Thompson subgroup is the centralizer of `w`. -/
lemma Best.M_eq_of_no (C : Cen S z) (hX : Best z X) {w : G} (hw : w ∈ X)
    (hno : ∀ A, IsMaxAbelian (nz (JJ (centralizer X)) ⊓ centralizer {w}) A → A ≤ centralizer X) :
    ∀ s, s * w = w * s ↔ s ∈ nz (JJ (centralizer X)) := by
  set P := centralizer X with hP
  set M := nz (JJ P) with hM
  set Mw := M ⊓ centralizer {w} with hMw
  have hPMw : P ≤ Mw :=
    le_inf hX.P_le_M (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hw))
  have hJeq : JJ P = JJ Mw := thompson_eq_of_forall_le hPMw hno
  have hSp := C.isPGroup_cent (hX.cl.sub hw)
  have hMS : Mw = centralizer {w} := by
    by_contra hne
    have hlt : Mw < centralizer {w} := lt_of_le_of_ne inf_le_right hne
    obtain ⟨g, hg, hgM, hgn⟩ := exists_nz hSp hlt
    apply hgM
    refine ⟨?_, hg⟩
    have := nz_le_JJ Mw hgn
    rw [← hJeq] at this
    exact this
  have hmemS : ∀ s, s * w = w * s ↔ s ∈ centralizer ({w} : Set G) := fun s ↦ by
    rw [Subgroup.mem_centralizer_iff]
    simp only [Set.mem_singleton_iff, forall_eq]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  intro s
  constructor
  · intro hs
    have : s ∈ Mw := by rw [hMS]; exact (hmemS s).mp hs
    exact this.1
  · intro hs
    obtain ⟨x, hx⟩ := hX.cl.two.imp fun x h ↦ h.1
    refine C.comm_of_normalize (hX.cl.sub hw) (T := JJ P) ?_ (fun t ht ↦ hX.comm_P hw (JJ_le P ht))
      (fun s' hs' t ht ↦ ?_) (fun t ht ↦ nz_conj hs ht)
    · intro h
      have := hX.sub_JJ hx
      rw [h, Subgroup.mem_bot] at this
      exact C.ne_one (hX.cl.sub hx) this
    · have : s' ∈ Mw := by rw [hMS]; exact (hmemS s').mp hs'
      exact nz_conj this.1 ht

lemma Best.exists_ne (hX : Best z X) (w : G) : ∃ w' ∈ X, w' ≠ w := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hX.cl.two
  by_cases h : x = w
  · exact ⟨y, hy, fun h' ↦ hxy (h.trans h'.symm)⟩
  · exact ⟨x, hx, h⟩

/- Every point has an offender. -/
lemma Best.exists_offender (C : Cen S z) (hX : Best z X) {w : G} (hw : w ∈ X) :
    ∃ A, IsMaxAbelian (nz (JJ (centralizer X)) ⊓ centralizer {w}) A ∧ ¬ A ≤ centralizer X := by
  by_contra hno
  push Not at hno
  have hM := hX.M_eq_of_no C hw hno
  obtain ⟨w', hw', hne⟩ := hX.exists_ne w
  by_cases hno' : ∀ A, IsMaxAbelian (nz (JJ (centralizer X)) ⊓ centralizer {w'}) A →
      A ≤ centralizer X
  · have hM' := hX.M_eq_of_no C hw' hno'
    exact hne (C.eq_of_cent (hX.cl.sub hw) (hX.cl.sub hw') fun c hc ↦ (hM' c).mpr ((hM c).mp hc))
  · push Not at hno'
    obtain ⟨A, hA, hAP⟩ := hno'
    apply hAP
    refine (hX.le_JJ_of_two hw' hw hne hA fun a ha ↦ ?_).trans (JJ_le _)
    exact (hM a).mpr (hA.le ha).1

/- The normalizer of the Thompson subgroup moves every point. -/
lemma Best.move (C : Cen S z) (hX : Best z X) {w : G} (hw : w ∈ X) :
    ∃ m ∈ nz (JJ (centralizer X)), m * w * m⁻¹ ≠ w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨w', hw', hne⟩ := hX.exists_ne w
  obtain ⟨A, hA, hAP⟩ := hX.exists_offender C hw'
  apply hAP
  refine (hX.le_JJ_of_two hw' hw hne hA fun a ha ↦ ?_).trans (JJ_le _)
  exact mul_inv_eq_iff_eq_mul.mp (hcon a (hA.le ha).1)

end Clq

/-! ## Quadratic replacement in the clique -/

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {X : Set G}

omit [Finite G] in
/- The closure of a set of commuting elements is abelian. -/
lemma closure_comm {F : Set G} (hF : ∀ x ∈ F, ∀ y ∈ F, x * y = y * x) :
    ∀ a ∈ closure F, ∀ b ∈ closure F, a * b = b * a := by
  have h1 : closure F ≤ centralizer F := (Subgroup.closure_le _).mpr fun x hx ↦
    Subgroup.mem_centralizer_iff.mpr fun y hy ↦ hF y hy x hx
  have h2 : closure F ≤ centralizer (closure F : Set G) := (Subgroup.closure_le _).mpr fun x hx ↦
    Subgroup.mem_centralizer_iff.mpr fun y hy ↦ (Subgroup.mem_centralizer_iff.mp (h1 hy) x hx).symm
  intro a ha b hb
  exact Subgroup.mem_centralizer_iff.mp (h2 hb) a ha

/-- In a finite group, if `A` is abelian of largest order in `T`, `W ≤ T` is abelian and `B ≤ A`
centralizes `W`, the index of `C_W(A)` in `W` is at most the index of `B` in `A`. -/
public lemma off_gen {T A B W : Subgroup G} (hA : IsMaxAbelian T A) (hBA : B ≤ A) (hW : W ≤ T)
    (hWc : ∀ a ∈ W, ∀ b ∈ W, a * b = b * a) (hBW : ∀ b ∈ B, ∀ x ∈ W, b * x = x * b) :
    (centralizer (A : Set G)).relIndex W ≤ B.relIndex A := by
  have hBc : ∀ a ∈ B, ∀ b ∈ B, a * b = b * a :=
    fun a ha b hb ↦ (maxAb_comm hA) a (hBA ha) b (hBA hb)
  have hsup := sup_comm hBc hWc hBW
  have h1 := maxAb_card_le hA (B ⊔ W) (sup_le (hBA.trans hA.le) hW) hsup
  have h2 := FF.card_sup_mul_card_inf (U₀ := B) (U₁ := W) hBW
  have h3 : B ⊓ W ≤ centralizer (A : Set G) ⊓ W := fun x hx ↦
    ⟨Subgroup.mem_centralizer_iff.mpr fun a ha ↦ (maxAb_comm hA) a ha x (hBA hx.1), hx.2⟩
  have h4 : Nat.card (B ⊓ W : Subgroup G) ≤ Nat.card (centralizer (A : Set G) ⊓ W : Subgroup G) :=
    Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le h3)
  have h5 := Subgroup.relIndex_mul_card (centralizer (A : Set G)) W
  have h6 := Subgroup.relIndex_mul_card B A
  rw [inf_eq_left.mpr hBA] at h6
  set r₁ := (centralizer (A : Set G)).relIndex W
  set r₂ := B.relIndex A
  set c₁ := Nat.card (centralizer (A : Set G) ⊓ W : Subgroup G)
  set cB := Nat.card B
  have hc₁ : 0 < c₁ := Nat.card_pos
  have hcB : 0 < cB := Nat.card_pos
  have h7 : cB * (r₁ * c₁) ≤ (r₂ * cB) * c₁ := by
    rw [h5, h6, ← h2]
    exact Nat.mul_le_mul h1 h4
  have h8 : r₁ * (cB * c₁) ≤ r₂ * (cB * c₁) := by
    calc r₁ * (cB * c₁) = cB * (r₁ * c₁) := by ring
      _ ≤ (r₂ * cB) * c₁ := h7
      _ = r₂ * (cB * c₁) := by ring
  exact Nat.le_of_mul_le_mul_right h8 (Nat.mul_pos hcB hc₁)

lemma Best.closure_le_P (hX : Best z X) : closure X ≤ centralizer X := by
  refine (Subgroup.closure_le _).mpr fun x hx ↦ hX.mem_P hx

lemma Best.comm_closure (hX : Best z X) {a v : G} (ha : a ∈ centralizer X) (hv : v ∈ closure X) :
    a * v = v * a := by
  have h1 : closure X ≤ centralizer (centralizer X : Set G) :=
    (Subgroup.closure_le _).mpr fun x hx ↦ Subgroup.mem_centralizer_iff.mpr fun g hg ↦
      hX.comm_P hx hg
  exact Subgroup.mem_centralizer_iff.mp (h1 hv) a ha

/- **The clique frame meets the FF lemma.** -/
theorem Best.ff (C : Cen S z) (hX : Best z X) {w : G} (hw : w ∈ X) :
    ∃ A, IsMaxAbelian (nz (JJ (centralizer X)) ⊓ centralizer {w}) A ∧ ¬ A ≤ centralizer X ∧
      (∀ w' ∈ X, (∀ a ∈ A, a * w' = w' * a) → w' = w) ∧
      ∃ F ⊆ X, w ∈ F ∧ (∃ v ∈ F, v ≠ w) ∧ (centralizer F).relIndex A ≤ 2 := by
  set P := centralizer X with hP
  set M := nz (JJ P) with hM
  set Mw := M ⊓ centralizer {w} with hMw
  have hPMw : P ≤ Mw :=
    le_inf hX.P_le_M (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hw))
  have hcent : ∀ {A : Subgroup G}, A ≤ centralizer (closure X : Set G) → A ≤ P := fun h a ha ↦
    Subgroup.mem_centralizer_iff.mpr fun x hx ↦
      (Subgroup.mem_centralizer_iff.mp (h ha) x (subset_closure hx))
  obtain ⟨A₀, hA₀, hA₀P⟩ := hX.exists_offender C hw
  have hp : IsPGroup 2 Mw := (C.isPGroup_cent (hX.cl.sub hw)).to_le inf_le_right
  have hVMw : closure X ≤ Mw := hX.closure_le_P.trans hPMw
  have hVn : ∀ g ∈ Mw, ∀ v ∈ closure X, g * v * g⁻¹ ∈ closure X := by
    intro g hg v hv
    have h : closure X ≤ (closure X).comap (MulAut.conj g).toMonoidHom :=
      (Subgroup.closure_le _).mpr fun x hx ↦ subset_closure (hX.conj_mem hg.1 hx)
    exact h hv
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨A, hA, hAV, hquad⟩ := exists_quadratic hp hVMw (closure_comm hX.cl.comm) hVn
    ⟨A₀, hA₀, fun h ↦ hA₀P (hcent h)⟩
  have hAP : ¬ A ≤ P := fun h ↦ hAV fun a ha ↦ Subgroup.mem_centralizer_iff.mpr fun v hv ↦
    (hX.comm_closure (h ha) hv).symm
  have hfix : ∀ w' ∈ X, (∀ a ∈ A, a * w' = w' * a) → w' = w := by
    intro w' hw' h
    by_contra hne
    exact hAP ((hX.le_JJ_of_two hw hw' (Ne.symm hne) hA h).trans (JJ_le _))
  have hSetup : FF.Setup M X w A := {
    conj := fun x hx m hm ↦ hX.conj_mem hm hx
    comm := hX.cl.comm
    stab := fun x hx m _ hmx ↦ C.two_pow (hX.cl.sub hx) hmx
    zmem := hw
    AM := fun a ha ↦ (hA.le ha).1
    Az := fun a ha ↦ by
      have := Subgroup.mem_centralizer_iff.mp (hA.le ha).2 w rfl
      exact this.symm
    Acomm := (maxAb_comm hA)
    A2 := fun a ha ↦ C.two_pow (hX.cl.sub hw) (by
      have := Subgroup.mem_centralizer_iff.mp (hA.le ha).2 w rfl
      exact this.symm)
    inv := fun x hx ↦ C.Zc_sq (hX.cl.sub hx)
    fix := hfix
    quad := fun v hv a ha b hb ↦ by
      have h1 := hquad v hv a ha
      rw [show v * (a * v * a⁻¹)⁻¹ = v * a * v⁻¹ * a⁻¹ by group] at h1
      exact (maxAb_comm hA) _ h1 b hb
    off := fun F hF ↦ by
      have h1 := off_gen hA (B := centralizer F ⊓ A) inf_le_right
        ((Subgroup.closure_mono hF).trans hVMw) (fun a ha b hb ↦
          closure_comm (fun x hx y hy ↦ hX.cl.comm x (hF hx) y (hF hy)) a ha b hb)
        (fun b hb x hx ↦ by
          have h2 : closure F ≤ centralizer (centralizer F : Set G) :=
            (Subgroup.closure_le _).mpr fun y hy ↦ Subgroup.mem_centralizer_iff.mpr fun g hg ↦
              (Subgroup.mem_centralizer_iff.mp hg y hy).symm
          exact Subgroup.mem_centralizer_iff.mp (h2 hx) b hb.1)
      rwa [Subgroup.inf_relIndex_right] at h1
    move := hX.move C hw }
  obtain ⟨F, hF, hwF, hv, h2⟩ := hSetup.two
  exact ⟨A, hA, hAP, hfix, F, hF, hwF, hv, h2⟩

end Clq

/-! ## Excluding the central case -/

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G}

/-- In a finite group with `Cen S z`, the center of `S` contains no subgroup of order four. -/
public theorem Cen.no_central_four (C : Cen S z) {E : Subgroup G} (hES : E ≤ S)
    (hE4 : Nat.card E = 4)
    (hcen : ∀ e ∈ E, ∀ s ∈ S, e * s = s * e) : False := by
  obtain ⟨X, hX⟩ := C.exists_best
  obtain ⟨w, hw, -⟩ := hX.cl.two
  obtain ⟨A, hA, hAP, hfix, F, hF, hwF, ⟨v, hvF, hvw⟩, h2⟩ := hX.ff C hw
  -- conjugates of elements of `S` commute with conjugates of `E`
  have hS : ∀ g x : G, x * (g * z * g⁻¹) = (g * z * g⁻¹) * x → g⁻¹ * x * g ∈ S := by
    intro g x hx
    refine C.mem_iff.mpr ?_
    calc g⁻¹ * x * g * z = g⁻¹ * (x * (g * z * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * z * g⁻¹) * x) * g := by rw [hx]
      _ = _ := by group
  have hcomm : ∀ g x e : G, e ∈ E → g⁻¹ * x * g ∈ S → x * (g * e * g⁻¹) = (g * e * g⁻¹) * x := by
    intro g x e he hx
    have := hcen e he _ hx
    calc x * (g * e * g⁻¹) = g * ((g⁻¹ * x * g) * e) * g⁻¹ := by group
      _ = g * (e * (g⁻¹ * x * g)) * g⁻¹ := by rw [this]
      _ = _ := by group
  let EF : Set G := {y | ∃ g e : G, e ∈ E ∧ g * z * g⁻¹ ∈ F ∧ y = g * e * g⁻¹}
  have hEFP : ∀ y ∈ EF, y ∈ centralizer X := by
    rintro y ⟨g, e, he, hgF, rfl⟩
    refine Subgroup.mem_centralizer_iff.mpr fun x hx ↦ ?_
    exact hcomm g x e he (hS g x (hX.cl.comm x hx _ (hF hgF)))
  have hEFc : ∀ y ∈ EF, ∀ y' ∈ EF, y * y' = y' * y := by
    intro y hy y' hy'
    obtain ⟨g, e, he, hgF, rfl⟩ := hy'
    exact hcomm g y e he (hS g y (hX.comm_P (hF hgF) (hEFP y hy)))
  set W := closure EF with hW
  set P := centralizer X
  have hWP : W ≤ P := (Subgroup.closure_le _).mpr hEFP
  have hPMw : P ≤ nz (JJ P) ⊓ centralizer {w} :=
    le_inf hX.P_le_M (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr hw))
  have hBW : ∀ b ∈ centralizer F ⊓ A, ∀ x ∈ W, b * x = x * b := by
    intro b hb x hx
    have h1 : W ≤ centralizer ({b} : Set G) := (Subgroup.closure_le _).mpr fun y hy ↦ by
      obtain ⟨g, e, he, hgF, rfl⟩ := hy
      refine Subgroup.mem_centralizer_iff.mpr fun b' hb' ↦ ?_
      rw [Set.mem_singleton_iff] at hb'
      rw [hb']
      exact hcomm g b e he (hS g b (Subgroup.mem_centralizer_iff.mp hb.1 _ hgF).symm)
    exact Subgroup.mem_centralizer_iff.mp (h1 hx) b rfl
  have hoff := off_gen hA (B := centralizer F ⊓ A) inf_le_right (hWP.trans hPMw)
    (closure_comm hEFc) hBW
  rw [Subgroup.inf_relIndex_right] at hoff
  -- the conjugate of `E` at `v`
  obtain ⟨g, rfl⟩ := isConj_iff.mp <| hX.cl.sub (hF hvF)
  set Ev := E.map (MulAut.conj g).toMonoidHom with hEv
  have hEvW : Ev ≤ W := by
    rintro _ ⟨e, he, rfl⟩
    exact subset_closure ⟨g, e, he, hvF, rfl⟩
  have hEvA : centralizer (A : Set G) ⊓ Ev = ⊥ := by
    rw [eq_bot_iff]
    rintro _ ⟨hc, ⟨e, he, rfl⟩⟩
    rw [Subgroup.mem_bot]
    change g * e * g⁻¹ = 1
    by_contra hne
    have he1 : e ≠ 1 := by rintro rfl; apply hne; group
    apply hvw
    refine hfix _ (hF hvF) fun a ha ↦ ?_
    have h1 : a * (g * e * g⁻¹) = (g * e * g⁻¹) * a := by
      have := Subgroup.mem_centralizer_iff.mp hc a ha
      simpa [MulAut.conj_apply] using this
    have h2 : g⁻¹ * a * g ∈ S := C.max.mem_of_commute he1 (hES he)
        (fun s hs ↦ (hcen e he s hs).symm)
      (by
        calc g⁻¹ * a * g * e = g⁻¹ * (a * (g * e * g⁻¹)) * g := by group
          _ = g⁻¹ * ((g * e * g⁻¹) * a) * g := by rw [h1]
          _ = e * (g⁻¹ * a * g) := by group)
    have h3 := C.cen _ h2
    calc a * (g * z * g⁻¹) = g * ((g⁻¹ * a * g) * z) * g⁻¹ := by group
      _ = g * (z * (g⁻¹ * a * g)) * g⁻¹ := by rw [h3]
      _ = _ := by group
  have hcardEv : Nat.card Ev = 4 := by
    rw [hEv, Subgroup.card_map_of_injective (MulAut.conj g).injective, hE4]
  have h4 := Subgroup.relIndex_mul_card (centralizer (A : Set G)) Ev
  rw [hEvA, Subgroup.card_bot, mul_one, hcardEv] at h4
  have h5 := Subgroup.relIndex_le_of_le_right (H := centralizer (A : Set G)) hEvW
    (Nat.pos_of_dvd_of_pos (Subgroup.relIndex_dvd_card _ _) Nat.card_pos).ne'
  omega

end Clq

end NilpotentMaximal.Internal
