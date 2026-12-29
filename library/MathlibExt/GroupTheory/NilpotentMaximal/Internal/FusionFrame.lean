/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.CentralFour
public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.SylowAction
import Mathlib.Tactic

/-!
# Stability on intersections of point stabilizers
-/

namespace NilpotentMaximal.Internal

open MathlibExt.GroupTheory.TwoAutomorphismSquare (isPGroup_zpowers)
open Subgroup renaming
  mem_normalizer_fintype → mem_nz_of_conj
open Subgroup renaming
  mem_centralizer_singleton_iff → mem_St
open MathlibExt.GroupTheory.MinimumConditionCountable (cj mem_cj)

/-! ## The action on a normal four-group -/

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G}

/- The data of the non-central case: a normal four-group `E` of `S` with a non-central element
`e`. -/
/-- The condition `NC S z E e` extends `Cen S z` by a normal elementary abelian subgroup `E` of
order four in `S` containing `z` and an element `e` not central in `S`. -/
public structure NC (S : Sylow 2 G) (z : G) (E : Subgroup G) (e : G) : Prop where
  /-- The element `z` is a central involution of `S` with `Cen S z`. -/
  cen : Cen S z
  /-- The subgroup `E` lies in `S`. -/
  le : E ≤ S
  /-- The subgroup `E` has order four. -/
  card : Nat.card E = 4
  /-- The central element `z` belongs to `E`. -/
  zmem : z ∈ E
  /-- Every element of `E` squares to one. -/
  exp : ∀ x ∈ E, x * x = 1
  /-- Conjugation by any element of `S` preserves `E`. -/
  norm : ∀ s ∈ S, ∀ x ∈ E, s * x * s⁻¹ ∈ E
  /-- The element `e` belongs to `E`. -/
  emem : e ∈ E
  /-- Some element of `S` does not commute with `e`. -/
  nc : ∃ s ∈ S, s * e ≠ e * s

variable {E : Subgroup G} {e : G}

/-- The subgroup `K S e` consists of elements of `S` commuting with `e`. -/
@[expose] public def K (S : Sylow 2 G) (e : G) : Subgroup G := (S : Subgroup G) ⊓ centralizer {e}

omit [Finite G] in
/-- Membership in `K S e` means belonging to `S` and commuting with `e`. -/
public lemma mem_K {g : G} : g ∈ K S e ↔ g ∈ S ∧ g * e = e * g := by
  simp only [K, Subgroup.mem_inf, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  exact ⟨fun h ↦ ⟨h.1, h.2.symm⟩, fun h ↦ ⟨h.1, h.2.symm⟩⟩

omit [Finite G] in
lemma NC.e_ne_one (N : NC S z E e) : e ≠ 1 := by
  rintro rfl; obtain ⟨s, -, hs⟩ := N.nc; exact hs (by group)

omit [Finite G] in
lemma NC.e_ne_z (N : NC S z E e) : e ≠ z := by
  rintro rfl; obtain ⟨s, hs, hs'⟩ := N.nc; exact hs' (N.cen.cen s hs)

omit [Finite G] in
lemma NC.ez_ne (N : NC S z E e) : e * z ≠ 1 ∧ e * z ≠ z ∧ e * z ≠ e := by
  refine ⟨fun h ↦ N.e_ne_z ?_, fun h ↦ N.e_ne_one ?_, fun h ↦ N.cen.ne ?_⟩
  · calc e = e * z * z := by rw [mul_assoc, N.cen.sq, mul_one]
      _ = z := by rw [h, one_mul]
  · calc e = e * z * z⁻¹ := by group
      _ = 1 := by rw [h]; group
  · calc z = e⁻¹ * (e * z) := by group
      _ = 1 := by rw [h]; group

/- The four elements of `E`. -/
lemma NC.mem_E (N : NC S z E e) {x : G} (hx : x ∈ E) : x = 1 ∨ x = z ∨ x = e ∨ x = e * z := by
  obtain ⟨h1, h2, h3⟩ := N.ez_ne
  have hsub : ({1, z, e, e * z} : Set G) ⊆ E := by
    rintro y (rfl | rfl | rfl | rfl)
    · exact E.one_mem
    · exact N.zmem
    · exact N.emem
    · exact E.mul_mem N.emem N.zmem
  have hcard : ({1, z, e, e * z} : Set G).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_insert_of_notMem, Set.ncard_pair h3.symm]
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨N.e_ne_z.symm, h2.symm⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨N.cen.ne.symm, N.e_ne_one.symm, h1.symm⟩
  have hE : (E : Set G).ncard = 4 := by rw [← Nat.card_coe_set_eq]; exact N.card
  have heq := Set.eq_of_subset_of_ncard_le hsub (by rw [hcard, hE]) (Set.toFinite _)
  have : x ∈ ({1, z, e, e * z} : Set G) := by rw [heq]; exact hx
  simpa using this

/- Elements of `S` fix `e` or map it to `e z`. -/
lemma NC.conj_e (N : NC S z E e) {s : G} (hs : s ∈ S) : s * e * s⁻¹ = e ∨ s * e * s⁻¹ = e * z := by
  rcases N.mem_E (N.norm s hs e N.emem) with h | h | h | h
  · exfalso; apply N.e_ne_one
    calc e = s⁻¹ * (s * e * s⁻¹) * s := by group
      _ = 1 := by rw [h]; group
  · exfalso; apply N.e_ne_z
    calc e = s⁻¹ * (s * e * s⁻¹) * s := by group
      _ = s⁻¹ * (z * s) := by rw [h]; group
      _ = s⁻¹ * (s * z) := by rw [N.cen.cen s hs]
      _ = z := by group
  · exact Or.inl h
  · exact Or.inr h

lemma NC.notMem_K (N : NC S z E e) {s : G} (hs : s ∈ S) (hK : s ∉ K S e) : s * e * s⁻¹ = e * z := by
  rcases N.conj_e hs with h | h
  · exact absurd (mem_K.mpr ⟨hs, mul_inv_eq_iff_eq_mul.mp h⟩) hK
  · exact h

/- `K` has index two in `S`. -/
lemma NC.mul_mem_K (N : NC S z E e) {s s' : G} (hs : s ∈ S) (hs' : s' ∈ S)
    (h : s ∈ K S e ↔ s' ∈ K S e) :
    s⁻¹ * s' ∈ K S e := by
  refine mem_K.mpr ⟨S.mul_mem (S.inv_mem hs) hs', ?_⟩
  by_cases hK : s ∈ K S e
  · have h1 := (mem_K.mp hK).2
    have h2 := (mem_K.mp (h.mp hK)).2
    calc s⁻¹ * s' * e = s⁻¹ * (s' * e) := by group
      _ = s⁻¹ * (e * s') := by rw [h2]
      _ = s⁻¹ * e * s' := by group
      _ = e * s⁻¹ * s' := by
        rw [show s⁻¹ * e = e * s⁻¹ by
          calc s⁻¹ * e = s⁻¹ * (e * s) * s⁻¹ := by group
            _ = s⁻¹ * (s * e) * s⁻¹ := by rw [h1]
            _ = e * s⁻¹ := by group]
      _ = e * (s⁻¹ * s') := by group
  · have h1 := N.notMem_K hs hK
    have h2 := N.notMem_K hs' (fun h' ↦ hK (h.mpr h'))
    have hz := N.cen.cen
    refine mul_inv_eq_iff_eq_mul.mp ?_
    have hzc : s⁻¹ * z * s = z := by
      calc s⁻¹ * z * s = s⁻¹ * (z * s) := by group
        _ = s⁻¹ * (s * z) := by rw [hz s hs]
        _ = z := by group
    have hzi : z⁻¹ = z := inv_eq_of_mul_eq_one_left N.cen.sq
    have h3 : s⁻¹ * e * s = e * z := by
      have h4 : e = s⁻¹ * e * s * z := by
        calc e = s⁻¹ * (s * e * s⁻¹) * s := by group
          _ = s⁻¹ * (e * z) * s := by rw [h1]
          _ = s⁻¹ * e * s * (s⁻¹ * z * s) := by group
          _ = s⁻¹ * e * s * z := by rw [hzc]
      calc s⁻¹ * e * s = s⁻¹ * e * s * z * z⁻¹ := by group
        _ = e * z⁻¹ := by rw [← h4]
        _ = e * z := by rw [hzi]
    calc s⁻¹ * s' * e * (s⁻¹ * s')⁻¹ = s⁻¹ * (s' * e * s'⁻¹) * s := by group
      _ = s⁻¹ * (e * z) * s := by rw [h2]
      _ = (s⁻¹ * e * s) * (s⁻¹ * z * s) := by group
      _ = e * z * z := by rw [h3, hzc]
      _ = e := by rw [mul_assoc, N.cen.sq, mul_one]

end Clq

/-! ## Stability and the focal subgroup -/

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}

/-- In a finite group with `NC S z E e`, conjugation by elements of `S` preserves `K S e`. -/
public lemma NC.K_conj (N : NC S z E e) {s k : G} (hs : s ∈ S) (hk : k ∈ K S e) :
    s * k * s⁻¹ ∈ K S e := by
  obtain ⟨hkS, hke⟩ := mem_K.mp hk
  refine mem_K.mpr ⟨S.mul_mem (S.mul_mem hs hkS) (S.inv_mem hs), ?_⟩
  have hzk := N.cen.cen k hkS
  -- `k` commutes with `s⁻¹ e s`, which is `e` or `e z`
  have hs' : s⁻¹ ∈ S := S.inv_mem hs
  have h1 : k * (s⁻¹ * e * s) = (s⁻¹ * e * s) * k := by
    rcases N.conj_e hs' with h | h
    · rw [inv_inv] at h; rw [h, hke]
    · rw [inv_inv] at h; rw [h]
      calc k * (e * z) = (k * e) * z := by group
        _ = e * (k * z) := by rw [hke]; group
        _ = e * (z * k) := by rw [hzk]
        _ = e * z * k := by group
  calc s * k * s⁻¹ * e = s * (k * (s⁻¹ * e * s)) * s⁻¹ := by group
    _ = s * ((s⁻¹ * e * s) * k) * s⁻¹ := by rw [h1]
    _ = e * (s * k * s⁻¹) := by group

/-- Some `g` conjugates `z` to `a` and transports `K S e` to a subgroup containing `x`. -/
@[expose] public def inKa (S : Sylow 2 G) (z e a x : G) : Prop :=
    ∃ g : G, a = g * z * g⁻¹ ∧ g⁻¹ * x * g ∈ K S e

/-- In a finite group with `NC S z E e`, for any `g` conjugating `z` to `a`, `inKa S z e a x`
holds exactly when `g⁻¹ * x * g ∈ K S e`. -/
public lemma NC.inKa_iff (N : NC S z E e) {a x g : G} (hg : a = g * z * g⁻¹) :
    inKa S z e a x ↔ g⁻¹ * x * g ∈ K S e := by
  constructor
  · rintro ⟨h, hh, hx⟩
    have hu : h⁻¹ * g ∈ S := N.cen.mem_iff.mpr (by
      have : g * z * g⁻¹ = h * z * h⁻¹ := hg.symm.trans hh
      calc h⁻¹ * g * z = h⁻¹ * (g * z * g⁻¹) * g := by group
        _ = h⁻¹ * (h * z * h⁻¹) * g := by rw [this]
        _ = z * (h⁻¹ * g) := by group)
    have := N.K_conj (S.inv_mem hu) hx
    rw [show (h⁻¹ * g)⁻¹ * (h⁻¹ * x * h) * (h⁻¹ * g)⁻¹⁻¹ = g⁻¹ * x * g by group] at this
    exact this
  · intro h; exact ⟨g, hg, h⟩

/-- For conjugates of `z`, the transported kernels agree on intersections of point stabilizers. -/
@[expose] public def Stable (S : Sylow 2 G) (z e : G) : Prop :=
  ∀ a ∈ conjugatesOf z, ∀ b ∈ conjugatesOf z, ∀ x : G, x * a = a * x → x * b = b * x →
    (inKa S z e a x ↔ inKa S z e b x)

/-- In a finite group with `NC S z E e`, the transported kernels cannot satisfy `Stable S z e`. -/
public theorem NC.not_stable (N : NC S z E e) : ¬ Stable S z e := by
  intro hst
  obtain ⟨s₀, hs₀, hs₀e⟩ := N.nc
  apply hs₀e
  have hSK : (S : Subgroup G) ≤ K S e := by
    refine N.cen.max.focal fun x hx u hu ↦ ?_
    set y := u * x * u⁻¹ with hy
    have h1 : inKa S z e z y ↔ y ∈ K S e := by
      rw [N.inKa_iff (g := 1) (by group)]; simp
    have h2 : inKa S z e (u * z * u⁻¹) y ↔ x ∈ K S e := by
      rw [N.inKa_iff (g := u) rfl, hy]; simp only [show u⁻¹ * (u * x * u⁻¹) * u = x by group]
    have hyz : y * z = z * y := N.cen.cen y hu
    have hyw : y * (u * z * u⁻¹) = (u * z * u⁻¹) * y := by
      have := N.cen.cen x hx
      calc y * (u * z * u⁻¹) = u * (x * z) * u⁻¹ := by rw [hy]; group
        _ = u * (z * x) * u⁻¹ := by rw [this]
        _ = _ := by rw [hy]; group
    have h3 := hst z (IsConj.refl z) (u * z * u⁻¹) (isConj_iff.mpr ⟨u, rfl⟩)
      y hyz hyw
    exact N.mul_mem_K hx hu (by rw [← h2, ← h3, h1])
  exact (mem_K.mp (hSK hs₀)).2

end Clq

/-! ## Stability on a subgroup -/

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}

/-- The two transported kernels agree on the specified subgroup. -/
@[expose] public def StOn (S : Sylow 2 G) (z e a b : G) (Q : Subgroup G) : Prop :=
  ∀ x ∈ Q, inKa S z e a x ↔ inKa S z e b x

/-- In a finite group with `NC S z E e`, simultaneously conjugating `a ∈ conjugatesOf z` and `x`
preserves `inKa S z e a x` in both directions. -/
public lemma NC.inKa_conj (N : NC S z E e) {a x g : G} (ha : a ∈ conjugatesOf z) :
    inKa S z e (g * a * g⁻¹) (g * x * g⁻¹) ↔ inKa S z e a x := by
  obtain ⟨h, rfl⟩ := isConj_iff.mp ha
  rw [N.inKa_iff (g := g * h) (by group), N.inKa_iff (g := h) rfl]
  rw [show (g * h)⁻¹ * (g * x * g⁻¹) * (g * h) = h⁻¹ * x * h by group]

omit [Finite G] in
/- Stability follows from stability of every pair on its own intersection. -/
lemma stable_of {S : Sylow 2 G} {z e : G}
    (h : ∀ a ∈ conjugatesOf z, ∀ b ∈ conjugatesOf z, StOn S z e a b (St a ⊓ St b)) :
    Stable S z e := by
  intro a ha b hb x hxa hxb
  exact h a ha b hb x ⟨mem_St.mpr hxa, mem_St.mpr hxb⟩

/- Conjugating by an element centralizing `Q` preserves the restriction to `Q`. -/
lemma NC.StOn_conj (N : NC S z E e) {a g : G} (ha : a ∈ conjugatesOf z) {Q : Subgroup G}
    (hg : ∀ y ∈ Q, g * y = y * g) : StOn S z e a (g * a * g⁻¹) Q := by
  intro y hy
  have := N.inKa_conj (x := y) (g := g) ha
  rw [show g * y * g⁻¹ = y by rw [hg y hy]; group] at this
  exact this.symm

omit [Finite G] in
/-- Agreement is symmetric in the two points. -/
public lemma StOn.symm {a b : G} {Q : Subgroup G} (h : StOn S z e a b Q) : StOn S z e b a Q :=
  fun x hx ↦ (h x hx).symm

omit [Finite G] in
/-- Agreement is transitive on a fixed subgroup. -/
public lemma StOn.trans {a b c : G} {Q : Subgroup G} (h : StOn S z e a b Q)
    (h' : StOn S z e b c Q) :
    StOn S z e a c Q := fun x hx ↦ (h x hx).trans (h' x hx)

omit [Finite G] in
/-- Agreement restricts to a smaller subgroup. -/
public lemma StOn.mono {a b : G} {Q Q' : Subgroup G} (h : StOn S z e a b Q) (hQ : Q' ≤ Q) :
    StOn S z e a b Q' := fun x hx ↦ h x (hQ hx)

end Clq

/-! ## Point stabilizers -/

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}

/-- In a finite group with `Cen S z`, membership in the stabilizer of `g * z * g⁻¹` is membership
in `S` after conjugation by `g⁻¹`. -/
public lemma Cen.mem_St_iff (C : Cen S z) {g x : G} : x ∈ St (g * z * g⁻¹) ↔ g⁻¹ * x * g ∈ S := by
  rw [mem_St, C.mem_iff]
  constructor
  · intro h
    calc g⁻¹ * x * g * z = g⁻¹ * (x * (g * z * g⁻¹)) * g := by group
      _ = g⁻¹ * ((g * z * g⁻¹) * x) * g := by rw [h]
      _ = z * (g⁻¹ * x * g) := by group
  · intro h
    calc x * (g * z * g⁻¹) = g * ((g⁻¹ * x * g) * z) * g⁻¹ := by group
      _ = g * (z * (g⁻¹ * x * g)) * g⁻¹ := by rw [h]
      _ = _ := by group

/-- In a finite group with `Cen S z`, every 2-subgroup fixes some conjugate of `z`. -/
public lemma Cen.exists_St (C : Cen S z) {R : Subgroup G} (hR : IsPGroup 2 R) :
    ∃ c ∈ conjugatesOf z, R ≤ St c := by
  obtain ⟨Q, hRQ⟩ := hR.exists_le_sylow
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S Q
  refine ⟨g * z * g⁻¹, isConj_iff.mpr ⟨g, rfl⟩, fun x hx ↦ C.mem_St_iff.mpr ?_⟩
  have hxQ : x ∈ g • S := by rw [hg]; exact hRQ hx
  rw [← SetLike.mem_coe, Sylow.coe_smul] at hxQ
  obtain ⟨s, hs, hsx⟩ := hxQ
  change g * s * g⁻¹ = x at hsx
  rw [← hsx, show g⁻¹ * (g * s * g⁻¹) * g = s by group]
  exact hs

/- The point stabilizer has order `|S|`. -/
lemma Cen.card_St (C : Cen S z) {a : G} (ha : a ∈ conjugatesOf z) :
    Nat.card (St a) = Nat.card S := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp ha
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨g⁻¹ * x * g, C.mem_St_iff.mp x.2⟩
      invFun := fun s ↦ ⟨g * s * g⁻¹, C.mem_St_iff.mpr (by
        rw [show g⁻¹ * (g * (s : G) * g⁻¹) * g = s by group]; exact s.2)⟩
      left_inv := fun x ↦ Subtype.ext (by simp only; group)
      right_inv := fun s ↦ Subtype.ext (by simp only; group) }

end Clq

/-! ## An Alperin-style fusion argument for an extremal unstable pair -/

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}

/-- The reduced pair consists of distinct commuting conjugates `a, b` of `z` with `μ P` maximal
among pairs disagreeing on their common stabilizer `P`, conjugate under `N(P)` with `St a ⊓ N(P)` a
maximal 2-subgroup of `N(P)`. -/
public structure Red (S : Sylow 2 G) (z e : G) (μ : Subgroup G → ℕ) (a b : G) : Prop where
  /-- The point `a` is conjugate to `z`. -/
  ha : a ∈ conjugatesOf z
  /-- The point `b` is conjugate to `z`. -/
  hb : b ∈ conjugatesOf z
  /-- The two points commute. -/
  comm : a * b = b * a
  /-- The two points are distinct. -/
  ne : a ≠ b
  /-- The two transported kernels disagree on the common stabilizer. -/
  unst : ¬ StOn S z e a b (St a ⊓ St b)
  /-- For any pair of conjugates of `z` whose common stabilizer has strictly larger measure, the two
  kernels agree there. -/
  max : ∀ c ∈ conjugatesOf z, ∀ d ∈ conjugatesOf z, μ (St a ⊓ St b) < μ (St c ⊓ St d) →
    StOn S z e c d (St c ⊓ St d)
  /-- Some element normalizing the common stabilizer conjugates `a` to `b`. -/
  conj : ∃ k ∈ normalizer ((St a ⊓ St b : Subgroup G) : Set G), b = k * a * k⁻¹
  /-- In the normalizer of the common stabilizer, the stabilizer of `a` is a maximal 2-subgroup. -/
  syl : MaxP (normalizer ((St a ⊓ St b : Subgroup G) : Set G))
    (St a ⊓ normalizer ((St a ⊓ St b : Subgroup G) : Set G))

/- **Reduction to an extremal pair.** -/
/-- In a finite group with `NC S z E e`, if `μ` strictly increases with subgroup inclusion and
`Stable S z e` fails, there exist `a, b` satisfying `Red S z e μ a b`. -/
public theorem NC.reduce (N : NC S z E e) (μ : Subgroup G → ℕ)
    (hμ : ∀ P Q : Subgroup G, P < Q → μ P < μ Q)
    (hns : ¬ Stable S z e) : ∃ a b, Red S z e μ a b := by
  classical
  have C := N.cen
  let U : Set (G × G) :=
    {p | p.1 ∈ conjugatesOf z ∧ p.2 ∈ conjugatesOf z ∧ ¬ StOn S z e p.1 p.2 (St p.1 ⊓ St p.2)}
  have hU : U.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hns
    refine stable_of fun a ha b hb ↦ ?_
    by_contra hu
    have : (a, b) ∈ U := ⟨ha, hb, hu⟩
    rw [h] at this; exact this
  obtain ⟨⟨a₀, b₀⟩, ⟨ha₀, hb₀, hu₀⟩, hmax⟩ := (Set.toFinite U).exists_maximalFor
    (fun p : G × G ↦ μ (St p.1 ⊓ St p.2)) U hU
  set P₀ := St a₀ ⊓ St b₀ with hP₀
  have hmax' : ∀ c ∈ conjugatesOf z, ∀ d ∈ conjugatesOf z, μ P₀ < μ (St c ⊓ St d) →
      StOn S z e c d (St c ⊓ St d) := by
    intro c hc d hd hlt
    by_contra hu
    exact absurd (hmax (show (c, d) ∈ U from ⟨hc, hd, hu⟩) hlt.le) (not_le.mpr hlt)
  have hbig : ∀ c ∈ conjugatesOf z, ∀ d ∈ conjugatesOf z, P₀ < St c ⊓ St d →
      StOn S z e c d P₀ := fun c hc d hd hlt ↦
    (hmax' c hc d hd (hμ _ _ hlt)).mono hlt.le
  have hne₀ : a₀ ≠ b₀ := by
    rintro rfl; exact hu₀ fun x _ ↦ Iff.rfl
  set H := normalizer (P₀ : Set G) with hH
  -- `P₀` is proper in both stabilizers
  have hlt : ∀ {a b : G}, a ∈ conjugatesOf z → b ∈ conjugatesOf z → a ≠ b → St a ⊓ St b < St a := by
    intro a b ha hb hab
    refine lt_of_le_of_ne inf_le_left fun h ↦ hab ?_
    have h1 : St a ≤ St b := by rw [← h]; exact inf_le_right
    have h2 : St a = St b := Subgroup.eq_of_le_of_card_ge h1 (by rw [C.card_St ha, C.card_St hb])
    refine (C.eq_of_cent hb ha fun c hc ↦ ?_)
    have : c ∈ St a := by rw [h2]; exact mem_St.mpr hc
    exact mem_St.mp this
  have hPa : P₀ < St a₀ := hlt ha₀ hb₀ hne₀
  have hPb : P₀ < St b₀ := by
    have := hlt hb₀ ha₀ (Ne.symm hne₀); rwa [inf_comm] at this
  -- normalizers grow
  have hgrow : ∀ {a : G}, a ∈ conjugatesOf z → P₀ < St a → P₀ < St a ⊓ H := by
    intro a ha h
    obtain ⟨g, hg, hgP, hgn⟩ := exists_nz (C.isPGroup_cent ha) h
    exact lt_of_le_of_ne (le_inf h.le Subgroup.le_normalizer) fun h' ↦ hgP (h' ▸ ⟨hg, hgn⟩)
  have hQa := hgrow ha₀ hPa
  have hQb := hgrow hb₀ hPb
  obtain ⟨Ta, hTa, hQaTa⟩ := exists_maxP (H := H) (R := St a₀ ⊓ H)
    ((C.isPGroup_cent ha₀).to_le inf_le_left) inf_le_right
  obtain ⟨Tb, hTb, hQbTb⟩ := exists_maxP (H := H) (R := St b₀ ⊓ H)
    ((C.isPGroup_cent hb₀).to_le inf_le_left) inf_le_right
  obtain ⟨c, hc, hTac⟩ := C.exists_St hTa.2.1
  obtain ⟨k, hk, rfl⟩ := hTa.conj hTb
  set c' := k * c * k⁻¹ with hc'
  have hc'Z : c' ∈ conjugatesOf z := by
    obtain ⟨g, hg⟩ := isConj_iff.mp hc
    exact isConj_iff.mpr ⟨k * g, by rw [hc', ← hg]; group⟩
  have hTbc' : cj k Ta ≤ St c' := fun x hx ↦ mem_St_conj.mpr (hTac (mem_cj.mp hx))
  have hP₀Ta : P₀ ≤ Ta := (le_inf hPa.le Subgroup.le_normalizer).trans hQaTa
  have hP₀Tb : P₀ ≤ cj k Ta := (le_inf hPb.le Subgroup.le_normalizer).trans hQbTb
  -- the chain of stable pairs
  have s1 : StOn S z e a₀ c P₀ := hbig a₀ ha₀ c hc
    (lt_of_lt_of_le hQa (le_inf inf_le_left (hQaTa.trans hTac)))
  have s2 : StOn S z e b₀ c' P₀ := hbig b₀ hb₀ c' hc'Z
    (lt_of_lt_of_le hQb (le_inf inf_le_left (hQbTb.trans hTbc')))
  have hun : ¬ StOn S z e c c' P₀ := fun h ↦ hu₀ ((s1.trans h).trans s2.symm)
  have hcc' : St c ⊓ St c' = P₀ := by
    refine le_antisymm ?_ (le_inf (hP₀Ta.trans hTac) (hP₀Tb.trans hTbc'))
    by_contra hcon
    exact hun (hbig c hc c' hc'Z (lt_of_le_of_ne (le_inf (hP₀Ta.trans hTac) (hP₀Tb.trans hTbc'))
      (fun h ↦ hcon (h ▸ le_rfl))))
  -- the centralizer of `P₀` is normal in `H`
  have hCH : centralizer (P₀ : Set G) ≤ H := fun g hg ↦ Subgroup.mem_normalizer_iff.mpr fun y ↦ by
    have hgy : ∀ y ∈ P₀, g * y * g⁻¹ = y := fun y hy ↦
      mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp hg y hy).symm
    constructor
    · intro hy; rw [hgy y hy]; exact hy
    · intro hy
      have h1 := Subgroup.mem_centralizer_iff.mp hg _ hy
      have h2 : y = g * y * g⁻¹ := by
        calc y = g⁻¹ * (g * y * g⁻¹ * g) := by group
          _ = g⁻¹ * (g * (g * y * g⁻¹)) := by rw [h1]
          _ = g * y * g⁻¹ := by group
      rw [h2]; exact hy
  have hCn : ∀ h ∈ H, ∀ g ∈ centralizer (P₀ : Set G), h * g * h⁻¹ ∈ centralizer (P₀ : Set G) := by
    intro h hh g hg
    refine Subgroup.mem_centralizer_iff.mpr fun y hy ↦ ?_
    have hy' : h⁻¹ * y * h ∈ P₀ := by
      have := (Subgroup.mem_normalizer_iff.mp (H.inv_mem hh) y).mp hy
      rwa [inv_inv] at this
    have := Subgroup.mem_centralizer_iff.mp hg _ hy'
    calc y * (h * g * h⁻¹) = h * ((h⁻¹ * y * h) * g) * h⁻¹ := by group
      _ = h * (g * (h⁻¹ * y * h)) * h⁻¹ := by rw [this]
      _ = _ := by group
  -- `c` lies in `P₀`
  have hcP : c ∈ P₀ := by
    by_contra hcP
    have hc'C : c' ∈ centralizer (P₀ : Set G) := Subgroup.mem_centralizer_iff.mpr fun y hy ↦
      mem_St.mp ((hP₀Tb.trans hTbc') hy)
    obtain ⟨g, hg, hgT⟩ := hTa.conj_into hCH hCn hc'C (C.two_pow hc'Z rfl)
    have hgc : ∀ y ∈ P₀, g * y = y * g := fun y hy ↦ (Subgroup.mem_centralizer_iff.mp hg y hy).symm
    have hc''Z : g * c' * g⁻¹ ∈ conjugatesOf z := by
      obtain ⟨g', hg'⟩ := isConj_iff.mp hc'Z
      exact isConj_iff.mpr ⟨g * g', by rw [← hg']; group⟩
    have s3 : StOn S z e c' (g * c' * g⁻¹) P₀ := N.StOn_conj hc'Z hgc
    have hc''c : g * c' * g⁻¹ ∈ St c := hTac hgT
    have hP₀c'' : P₀ ≤ St (g * c' * g⁻¹) := fun y hy ↦ by
      rw [mem_St]
      have h1 := hgc y hy
      have h2 := mem_St.mp ((hP₀Tb.trans hTbc') hy)
      have h3 : g⁻¹ * y = y * g⁻¹ := by
        calc g⁻¹ * y = g⁻¹ * (y * g) * g⁻¹ := by group
          _ = g⁻¹ * (g * y) * g⁻¹ := by rw [h1]
          _ = y * g⁻¹ := by group
      calc y * (g * c' * g⁻¹) = (y * g) * c' * g⁻¹ := by group
        _ = g * (y * c') * g⁻¹ := by rw [← h1]; group
        _ = g * (c' * y) * g⁻¹ := by rw [h2]
        _ = g * c' * (y * g⁻¹) := by group
        _ = g * c' * (g⁻¹ * y) := by rw [h3]
        _ = _ := by group
    have hlt' : P₀ < St c ⊓ St (g * c' * g⁻¹) := by
      refine lt_of_le_of_ne (le_inf (hP₀Ta.trans hTac) hP₀c'') fun h ↦ hcP ?_
      rw [h]
      exact ⟨mem_St.mpr rfl, mem_St.mpr (mem_St.mp hc''c).symm⟩
    exact hun ((hbig c hc _ hc''Z hlt').trans s3.symm)
  have hc'P : c' ∈ P₀ := (Subgroup.mem_normalizer_iff.mp hk c).mp hcP
  have hcomm : c * c' = c' * c := by
    have : c ∈ St c ⊓ St c' := by rw [hcc']; exact hcP
    exact mem_St.mp this.2
  have hne : c ≠ c' := by
    intro h; apply hun; rw [← h]; exact fun x _ ↦ Iff.rfl
  have hSyl : St c ⊓ H = Ta :=
    hTa.2.2 _ ((C.isPGroup_cent hc).to_le inf_le_left) (le_inf hTac hTa.1) inf_le_right
  refine ⟨c, c', hc, hc'Z, hcomm, hne, ?_, ?_, ?_, ?_⟩
  · rw [hcc']; exact hun
  · rw [hcc']; exact hmax'
  · rw [hcc']; exact ⟨k, hk, rfl⟩
  · rw [hcc', ← hH, hSyl]; exact hTa

end Clq

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}

/-- In a finite group with `NC S z E e`, an element fixing the conjugate of `z` by `g` conjugates
the corresponding image of `e` to itself or to its product with the image of `z`. -/
public lemma NC.conj_ea (N : NC S z E e) {g y : G} (hy : y ∈ St (g * z * g⁻¹)) :
    y * (g * e * g⁻¹) * y⁻¹ = g * e * g⁻¹ ∨
      y * (g * e * g⁻¹) * y⁻¹ = (g * e * g⁻¹) * (g * z * g⁻¹) := by
  have hs : g⁻¹ * y * g ∈ S := N.cen.mem_St_iff.mp hy
  rcases N.conj_e hs with h | h
  · left
    calc y * (g * e * g⁻¹) * y⁻¹ = g * ((g⁻¹ * y * g) * e * (g⁻¹ * y * g)⁻¹) * g⁻¹ := by group
      _ = g * e * g⁻¹ := by rw [h]
  · right
    calc y * (g * e * g⁻¹) * y⁻¹ = g * ((g⁻¹ * y * g) * e * (g⁻¹ * y * g)⁻¹) * g⁻¹ := by group
      _ = g * (e * z) * g⁻¹ := by rw [h]
      _ = _ := by group

omit [Finite G] in
/-- Under `NC S z E e`, every conjugate of `e` squares to one. -/
public lemma NC.ea_sq (N : NC S z E e) (g : G) : (g * e * g⁻¹) * (g * e * g⁻¹) = 1 := by
  have := N.exp e N.emem
  calc g * e * g⁻¹ * (g * e * g⁻¹) = g * (e * e) * g⁻¹ := by group
    _ = 1 := by rw [this]; group

/-- In a finite group with `NC S z E e`, the conjugate of `e` by `g` fixes the conjugate of `z` by
`g`. -/
public lemma NC.ea_mem (N : NC S z E e) (g : G) : g * e * g⁻¹ ∈ St (g * z * g⁻¹) := by
  rw [N.cen.mem_St_iff, show g⁻¹ * (g * e * g⁻¹) * g = e by group]
  exact N.le N.emem

end Clq

/-! ## The two distinguished points -/

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

namespace Red

variable (R : Red S z e μ a b)
include R

omit [Finite G] in
/-- For a reduced pair `a, b`, `a` lies in the common stabilizer. -/
public lemma a_mem : a ∈ St a ⊓ St b := ⟨mem_St.mpr rfl, mem_St.mpr R.comm⟩

omit [Finite G] in
/-- For a reduced pair `a, b`, `b` lies in the common stabilizer. -/
public lemma b_mem : b ∈ St a ⊓ St b := ⟨mem_St.mpr R.comm.symm, mem_St.mpr rfl⟩

omit R [Finite G] in
/-- The common stabilizer centralizes the distinguished point. -/
public lemma a_cen {y : G} (hy : y ∈ St a ⊓ St b) : y * a = a * y := mem_St.mp hy.1

end Red

/- The `e`-element at `a = g z g⁻¹` normalizes every subgroup of `S_a` containing `a`. -/
lemma NC.ea_norm (N : NC S z E e) {g : G} {Q : Subgroup G} (hQ : Q ≤ St (g * z * g⁻¹))
    (haQ : g * z * g⁻¹ ∈ Q) {y : G} (hy : y ∈ Q) : (g * e * g⁻¹) * y * (g * e * g⁻¹)⁻¹ ∈ Q := by
  have hi : (g * e * g⁻¹)⁻¹ = g * e * g⁻¹ := inv_eq_of_mul_eq_one_left (N.ea_sq g)
  rcases N.conj_ea (hQ hy) with h | h
  · -- `y` commutes with `ea`
    have h1 : y * (g * e * g⁻¹) = (g * e * g⁻¹) * y := mul_inv_eq_iff_eq_mul.mp h
    rw [← h1, mul_assoc, hi, N.ea_sq, mul_one]; exact hy
  · have h1 : y * (g * e * g⁻¹) = (g * e * g⁻¹) * (g * z * g⁻¹) * y := mul_inv_eq_iff_eq_mul.mp h
    have h2 : (g * e * g⁻¹) * y * (g * e * g⁻¹)⁻¹ = (g * z * g⁻¹) * y := by
      rw [hi]
      calc (g * e * g⁻¹) * y * (g * e * g⁻¹) = (g * e * g⁻¹) * (y * (g * e * g⁻¹)) := by group
        _ = (g * e * g⁻¹) * ((g * e * g⁻¹) * (g * z * g⁻¹) * y) := by rw [h1]
        _ = ((g * e * g⁻¹) * (g * e * g⁻¹)) * (g * z * g⁻¹) * y := by group
        _ = (g * z * g⁻¹) * y := by rw [N.ea_sq, one_mul]
    rw [h2]; exact Q.mul_mem haQ hy

end Clq

/-! ## Points in the normalizer orbit -/

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

/-- The set `Pts a b` is the orbit of `a` under the normalizer of `St a ⊓ St b`. -/
@[expose] public def Pts (a b : G) : Set G :=
  {c | ∃ h ∈ normalizer ((St a ⊓ St b : Subgroup G) : Set G), c = h * a * h⁻¹}

namespace Red

variable (R : Red S z e μ a b)
include R

omit [Finite G] in
lemma pts_P {c : G} (hc : c ∈ Pts a b) : c ∈ St a ⊓ St b := by
  obtain ⟨h, hh, rfl⟩ := hc
  exact (Subgroup.mem_normalizer_iff.mp hh a).mp R.a_mem

omit R [Finite G] in
/-- Every point of the orbit commutes with the common stabilizer. -/
public lemma pts_cen {c y : G} (hc : c ∈ Pts a b) (hy : y ∈ St a ⊓ St b) : y * c = c * y := by
  obtain ⟨h, hh, rfl⟩ := hc
  have hy' : h⁻¹ * y * h ∈ St a ⊓ St b := by
    have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hh) y).mp hy
    rwa [inv_inv] at this
  have h1 := Red.a_cen hy'
  calc y * (h * a * h⁻¹) = h * ((h⁻¹ * y * h) * a) * h⁻¹ := by group
    _ = h * (a * (h⁻¹ * y * h)) * h⁻¹ := by rw [h1]
    _ = _ := by group

omit [Finite G] in
/-- For a reduced pair `a, b`, every element of `Pts a b` is conjugate to `z`. -/
public lemma pts_Zc {c : G} (hc : c ∈ Pts a b) : c ∈ conjugatesOf z := by
  obtain ⟨h, -, rfl⟩ := hc
  obtain ⟨g, hg⟩ := isConj_iff.mp R.ha
  exact isConj_iff.mpr ⟨h * g, by rw [← hg]; group⟩

omit [Finite G] in
/-- For a reduced pair with strictly increasing `μ`, if the transported kernels of two points of
`Pts a b` disagree on `St a ⊓ St b`, their stabilizers intersect in exactly that subgroup. -/
public lemma inter_eq (hμ : ∀ P Q : Subgroup G, P < Q → μ P < μ Q) {c d : G} (hc : c ∈ Pts a b)
    (hd : d ∈ Pts a b)
    (hcd : ¬ StOn S z e c d (St a ⊓ St b)) : St c ⊓ St d = St a ⊓ St b := by
  have hle : St a ⊓ St b ≤ St c ⊓ St d := fun y hy ↦
    ⟨mem_St.mpr (Red.pts_cen hc hy), mem_St.mpr (Red.pts_cen hd hy)⟩
  refine (le_antisymm ?_ hle)
  by_contra hcon
  have hlt : St a ⊓ St b < St c ⊓ St d := lt_of_le_of_ne hle (fun h ↦ hcon (h ▸ le_rfl))
  exact hcd ((R.max c (R.pts_Zc hc) d (R.pts_Zc hd) (hμ _ _ hlt)).mono hle)

end Red

/-- In a finite group with `NC S z E e`, conjugating two conjugates of `z` by an element
normalizing `St a ⊓ St b` preserves agreement of their kernels on this intersection in both
directions. -/
public lemma StOn_conj_iff (N : NC S z E e) {h c d : G} (hc : c ∈ conjugatesOf z)
    (hd : d ∈ conjugatesOf z)
    (hh : h ∈ normalizer ((St a ⊓ St b : Subgroup G) : Set G)) :
    StOn S z e (h * c * h⁻¹) (h * d * h⁻¹) (St a ⊓ St b) ↔ StOn S z e c d (St a ⊓ St b) := by
  constructor
  · intro H y hy
    have hy' : h * y * h⁻¹ ∈ St a ⊓ St b := (Subgroup.mem_normalizer_iff.mp hh y).mp hy
    have := H _ hy'
    rwa [N.inKa_conj hc, N.inKa_conj hd] at this
  · intro H y hy
    have hy' : h⁻¹ * y * h ∈ St a ⊓ St b := by
      have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hh) y).mp hy
      rwa [inv_inv] at this
    have h1 := H _ hy'
    rw [← N.inKa_conj (g := h) hc, ← N.inKa_conj (g := h) hd,
      show h * (h⁻¹ * y * h) * h⁻¹ = y by group] at h1
    exact h1

/-- The element `ep e g h` is the conjugate of `e` by `h * g`. -/
@[expose] public def ep (e g h : G) : G := (h * g) * e * (h * g)⁻¹

omit [Finite G] in
/-- Under `NC S z E e`, `ep e g h` squares to one. -/
public lemma NC.ep_sq (N : NC S z E e) (g h : G) : ep e g h * ep e g h = 1 := N.ea_sq (h * g)

namespace Red

variable (R : Red S z e μ a b)
include R

omit R in
/-- In a finite group with `NC S z E e`, if `g` conjugates `z` to `a`, then `ep e g h` fixes
`h * a * h⁻¹`. -/
public lemma ep_St (N : NC S z E e) {g h : G} (hg : a = g * z * g⁻¹) :
    ep e g h ∈ St (h * a * h⁻¹) := by
  have := N.ea_mem (h * g)
  rwa [show (h * g) * z * (h * g)⁻¹ = h * a * h⁻¹ by rw [hg]; group] at this

/-- In a finite group with `NC S z E e`, for a reduced pair `a, b`, if `g` conjugates `z` to `a`
and `h` normalizes `St a ⊓ St b`, so does `ep e g h`. -/
public lemma ep_norm (N : NC S z E e) {g h : G} (hg : a = g * z * g⁻¹)
    (hh : h ∈ normalizer ((St a ⊓ St b : Subgroup G) : Set G)) :
    ep e g h ∈ normalizer ((St a ⊓ St b : Subgroup G) : Set G) := by
  have hc : h * a * h⁻¹ ∈ Pts a b := ⟨h, hh, rfl⟩
  have hQ : St a ⊓ St b ≤ St ((h * g) * z * (h * g)⁻¹) := by
    rw [show (h * g) * z * (h * g)⁻¹ = h * a * h⁻¹ by rw [hg]; group]
    exact fun y hy ↦ mem_St.mpr (Red.pts_cen hc hy)
  have hcP : (h * g) * z * (h * g)⁻¹ ∈ St a ⊓ St b := by
    rw [show (h * g) * z * (h * g)⁻¹ = h * a * h⁻¹ by rw [hg]; group]; exact R.pts_P hc
  have hfwd : ∀ y ∈ St a ⊓ St b, ep e g h * y * (ep e g h)⁻¹ ∈ St a ⊓ St b :=
    fun y hy ↦ N.ea_norm hQ hcP hy
  have hi : (ep e g h)⁻¹ = ep e g h := inv_eq_of_mul_eq_one_left (N.ep_sq g h)
  refine Subgroup.mem_normalizer_iff.mpr fun y ↦ ⟨fun hy ↦ hfwd y hy, fun hy ↦ ?_⟩
  have := hfwd _ hy
  rwa [hi, show ep e g h * (ep e g h * y * ep e g h) * ep e g h =
    (ep e g h * ep e g h) * y * (ep e g h * ep e g h) by group, N.ep_sq, one_mul, mul_one] at this

end Red

end Clq

/-! ## The action on stability classes -/

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

namespace Red

variable (R : Red S z e μ a b)
include R

omit [Finite G] R in
/-- The distinguished point lies in the normalizer orbit. -/
public lemma a_pts : a ∈ Pts a b := ⟨1, Subgroup.one_mem _, by group⟩

omit [Finite G] in
/-- For a reduced pair `a, b`, the orbit `Pts a b` also contains `b`. -/
public lemma b_pts : b ∈ Pts a b := by
  obtain ⟨k, hk, hkb⟩ := R.conj; exact ⟨k, hk, hkb⟩

omit [Finite G] in
/-- For a reduced pair `a, b`, any two elements of `Pts a b` commute. -/
public lemma pts_comm {c d : G} (hc : c ∈ Pts a b) (hd : d ∈ Pts a b) : c * d = d * c :=
  Red.pts_cen hd (R.pts_P hc)

omit [Finite G] in
/- A point outside the class of `c`. -/
lemma exists_other {c : G} : ∃ x ∈ Pts a b, ¬ StOn S z e c x (St a ⊓ St b) := by
  by_contra h
  push Not at h
  exact R.unst ((h a Red.a_pts).symm.trans (h b R.b_pts))

/-- In a finite group with `NC S z E e`, for a reduced pair `a, b` with strictly increasing `μ`, if
`g` carries `z` to `a` and `e` outside `P = St a ⊓ St b` by conjugation, and `h ∈ N(P)`, then
conjugation by `ep e g h` sends each `x ∈ Pts a b` whose kernel disagrees on `P` with that of
`c = h * a * h⁻¹` to `c * x`. -/
public lemma ep_moves (N : NC S z E e) (hμ : ∀ P Q : Subgroup G, P < Q → μ P < μ Q) {g : G}
    (hg : a = g * z * g⁻¹) (hVT : g * e * g⁻¹ ∉ St a ⊓ St b) {h : G}
    (hh : h ∈ normalizer ((St a ⊓ St b : Subgroup G) : Set G)) {x : G} (hx : x ∈ Pts a b)
    (hcx : ¬ StOn S z e (h * a * h⁻¹) x (St a ⊓ St b)) :
    ep e g h * x * (ep e g h)⁻¹ = (h * a * h⁻¹) * x := by
  have hc : h * a * h⁻¹ ∈ Pts a b := ⟨h, hh, rfl⟩
  have hnP : ep e g h ∉ St a ⊓ St b := by
    intro hP
    apply hVT
    have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hh) _).mp hP
    rwa [inv_inv, show h⁻¹ * ep e g h * h = g * e * g⁻¹ by unfold ep; group] at this
  have hxc : x ∈ St (h * a * h⁻¹) := mem_St.mpr (R.pts_comm hx hc)
  have hcz : (h * g) * z * (h * g)⁻¹ = h * a * h⁻¹ := by rw [hg]; group
  have hi : (ep e g h)⁻¹ = ep e g h := inv_eq_of_mul_eq_one_left (N.ep_sq g h)
  rcases N.conj_ea (g := h * g) (by rw [hcz]; exact hxc) with h1 | h1
  · exfalso
    apply hnP
    rw [← R.inter_eq hμ hc hx hcx]
    refine ⟨Red.ep_St N hg, mem_St.mpr ?_⟩
    exact (mul_inv_eq_iff_eq_mul.mp h1).symm
  · rw [hcz] at h1
    have h2 : x * ep e g h = ep e g h * (h * a * h⁻¹) * x := mul_inv_eq_iff_eq_mul.mp h1
    rw [hi]
    calc ep e g h * x * ep e g h = ep e g h * (x * ep e g h) := by group
      _ = ep e g h * (ep e g h * (h * a * h⁻¹) * x) := by rw [h2]
      _ = (ep e g h * ep e g h) * (h * a * h⁻¹) * x := by group
      _ = (h * a * h⁻¹) * x := by rw [N.ep_sq, one_mul]

/- In the case `e_a ∉ P`, the `e`-element at `c` fixes every point of its class. -/
lemma ep_fixes (N : NC S z E e) (hμ : ∀ P Q : Subgroup G, P < Q → μ P < μ Q) {g : G}
    (hg : a = g * z * g⁻¹) (hVT : g * e * g⁻¹ ∉ St a ⊓ St b) {h : G}
    (hh : h ∈ normalizer ((St a ⊓ St b : Subgroup G) : Set G)) {d : G} (hd : d ∈ Pts a b)
    (hcd : StOn S z e (h * a * h⁻¹) d (St a ⊓ St b)) : ep e g h * d = d * ep e g h := by
  by_contra hne
  set c := h * a * h⁻¹ with hcdef
  have hc : c ∈ Pts a b := ⟨h, hh, rfl⟩
  have hdc : d ∈ St c := mem_St.mpr (R.pts_comm hd hc)
  have hcz : (h * g) * z * (h * g)⁻¹ = c := by rw [hcdef, hg]; group
  have hi : (ep e g h)⁻¹ = ep e g h := inv_eq_of_mul_eq_one_left (N.ep_sq g h)
  have hmd : ep e g h * d * (ep e g h)⁻¹ = c * d := by
    rcases N.conj_ea (g := h * g) (by rw [hcz]; exact hdc) with h1 | h1
    · exact absurd (mul_inv_eq_iff_eq_mul.mp h1).symm hne
    · rw [hcz] at h1
      have h2 : d * ep e g h = ep e g h * c * d := mul_inv_eq_iff_eq_mul.mp h1
      rw [hi]
      calc ep e g h * d * ep e g h = ep e g h * (d * ep e g h) := by group
        _ = ep e g h * (ep e g h * c * d) := by rw [h2]
        _ = (ep e g h * ep e g h) * c * d := by group
        _ = c * d := by rw [N.ep_sq, one_mul]
  obtain ⟨x, hx, hcx⟩ := R.exists_other (c := c)
  have hdx : ¬ StOn S z e d x (St a ⊓ St b) := fun h' ↦ hcx (hcd.trans h')
  obtain ⟨h', hh', hd'⟩ := hd
  have hmx := R.ep_moves N hμ hg hVT hh' hx (by rw [← hd']; exact hdx)
  rw [← hd'] at hmx
  have hy : d * x ∈ Pts a b := by
    obtain ⟨h'', hh'', rfl⟩ := hx
    refine ⟨ep e g h' * h'', Subgroup.mul_mem _ (R.ep_norm N hg hh') hh'', ?_⟩
    rw [← hmx]; group
  have hdy : ¬ StOn S z e d (d * x) (St a ⊓ St b) := by
    intro h1
    apply hdx
    have h3 : ep e g h' * d * (ep e g h')⁻¹ = d := by
      rw [hd']; exact mul_inv_eq_iff_eq_mul.mpr (mem_St.mp (Red.ep_St N hg))
    refine (StOn_conj_iff N (R.pts_Zc ⟨h', hh', hd'⟩) (R.pts_Zc hx)
      (R.ep_norm N hg hh')).mp ?_
    rw [h3, hmx]; exact h1
  have hcy : ¬ StOn S z e c (d * x) (St a ⊓ St b) := fun h1 ↦ hdy (hcd.symm.trans h1)
  have hmy := R.ep_moves N hμ hg hVT hh hy hcy
  have hmx' := R.ep_moves N hμ hg hVT hh hx hcx
  have h4 : ep e g h * (d * x) * (ep e g h)⁻¹ = d * x := by
    calc ep e g h * (d * x) * (ep e g h)⁻¹ =
          (ep e g h * d * (ep e g h)⁻¹) * (ep e g h * x * (ep e g h)⁻¹) := by group
      _ = c * d * (c * x) := by rw [hmd, hmx']
      _ = (c * c) * d * x := by
          rw [show c * d * (c * x) = c * (d * c) * x by group, ← R.pts_comm hc ⟨h', hh', hd'⟩]
          group
      _ = d * x := by rw [N.cen.Zc_sq (R.pts_Zc hc), one_mul]
  rw [hmy] at h4
  exact N.cen.ne_one (R.pts_Zc hc) (by
    calc c = c * (d * x) * (d * x)⁻¹ := by group
      _ = 1 := by rw [h4]; group)

end Red

end Clq

/-! ## Transvections and 2-subgroups -/

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

omit [Finite G] in
/-- If conjugation by `u` sends each `y ∈ X` to `y` or `f * y`, similarly for `u'` and `f'`, each
fixes the other multiplier, and the multipliers commute, then conjugation by `u * u'` and `u' * u`
agrees on `X`. -/
public lemma transl_comm {X : Set G} {f f' u u' : G}
    (hu : ∀ y ∈ X, u * y * u⁻¹ = y ∨ u * y * u⁻¹ = f * y)
    (hu' : ∀ y ∈ X, u' * y * u'⁻¹ = y ∨ u' * y * u'⁻¹ = f' * y)
    (huf' : u * f' * u⁻¹ = f') (hu'f : u' * f * u'⁻¹ = f) (hff : f * f' = f' * f) {y : G}
    (hy : y ∈ X) : (u * u') * y * (u * u')⁻¹ = (u' * u) * y * (u' * u)⁻¹ := by
  have e1 : (u * u') * y * (u * u')⁻¹ = u * (u' * y * u'⁻¹) * u⁻¹ := by group
  have e2 : (u' * u) * y * (u' * u)⁻¹ = u' * (u * y * u⁻¹) * u'⁻¹ := by group
  have m1 : ∀ w, u * (f' * w) * u⁻¹ = f' * (u * w * u⁻¹) := fun w ↦ by
    calc u * (f' * w) * u⁻¹ = (u * f' * u⁻¹) * (u * w * u⁻¹) := by group
      _ = f' * (u * w * u⁻¹) := by rw [huf']
  have m2 : ∀ w, u' * (f * w) * u'⁻¹ = f * (u' * w * u'⁻¹) := fun w ↦ by
    calc u' * (f * w) * u'⁻¹ = (u' * f * u'⁻¹) * (u' * w * u'⁻¹) := by group
      _ = f * (u' * w * u'⁻¹) := by rw [hu'f]
  rw [e1, e2]
  rcases hu y hy with h1 | h1 <;> rcases hu' y hy with h2 | h2
  · rw [h1, h2, h1]
  · rw [h2, m1, h1, h2]
  · rw [h2, h1, m2, h2]
  · rw [h2, m1, h1, m2, h2, ← mul_assoc, ← mul_assoc, hff]

/-- In a finite group, two 2-elements normalizing a 2-subgroup and commuting modulo it generate a
2-group. -/
public lemma pgroup_pair {P : Subgroup G} (hP : IsPGroup 2 P) {s t : G}
    (hs : s ∈ normalizer (P : Set G)) (ht : t ∈ normalizer (P : Set G))
    (hs2 : ∃ n : ℕ, s ^ 2 ^ n = 1) (ht2 : ∃ n : ℕ, t ^ 2 ^ n = 1)
    (hst : t * s * t⁻¹ * s⁻¹ ∈ P) : IsPGroup 2 (closure ({s, t} : Set G)) := by
  have hQ1 := IsPGroup.to_sup_of_normal_right'
    (isPGroup_zpowers (Classical.choose_spec hs2)) hP (Subgroup.zpowers_le.mpr hs)
  set Q1 := zpowers s ⊔ P with hQ1def
  have htQ : t ∈ normalizer (Q1 : Set G) := by
    refine mem_nz_of_conj fun q hq ↦ ?_
    have hle : Q1 ≤ Q1.comap (MulAut.conj t).toMonoidHom := by
      refine sup_le ?_ ?_
      · refine Subgroup.zpowers_le.mpr ?_
        change t * s * t⁻¹ ∈ Q1
        have : t * s * t⁻¹ = (t * s * t⁻¹ * s⁻¹) * s := by group
        rw [this]
        exact Q1.mul_mem (Subgroup.mem_sup_right hst)
          (Subgroup.mem_sup_left (Subgroup.mem_zpowers s))
      · intro p hp
        change t * p * t⁻¹ ∈ Q1
        exact Subgroup.mem_sup_right ((Subgroup.mem_normalizer_iff.mp ht p).mp hp)
    exact hle hq
  have hQ2 := IsPGroup.to_sup_of_normal_right' (isPGroup_zpowers (Classical.choose_spec ht2)) hQ1
      (Subgroup.zpowers_le.mpr htQ)
  refine hQ2.to_le ((Subgroup.closure_le _).mpr ?_)
  rintro w (rfl | rfl)
  · exact Subgroup.mem_sup_right (Subgroup.mem_sup_left (Subgroup.mem_zpowers _))
  · exact Subgroup.mem_sup_left (Subgroup.mem_zpowers _)

namespace Red

variable (R : Red S z e μ a b)
include R

/- The product of the `e`-elements at two points `a`, `x` of the same class acts on the points as
the translation by `a x` outside the class. -/
/-- In a finite group with `NC S z E e`, for a reduced pair `a, b` with strictly increasing `μ`, if
`g` carries `z` to `a` and `e` outside `P = St a ⊓ St b` by conjugation, and `h' ∈ N(P)` carries `a`
to `x` in the same stability class on `P`, then conjugation by `(g * e * g⁻¹) * ep e g h'` fixes
that class pointwise in `Pts a b` and sends each other point `y` to `x * a * y`. -/
public lemma s_act (N : NC S z E e) (hμ : ∀ P Q : Subgroup G, P < Q → μ P < μ Q) {g : G}
    (hg : a = g * z * g⁻¹) (hVT : g * e * g⁻¹ ∉ St a ⊓ St b) {h' : G}
    (hh' : h' ∈ normalizer ((St a ⊓ St b : Subgroup G) : Set G))
    (hax : StOn S z e a (h' * a * h'⁻¹) (St a ⊓ St b)) {y : G} (hy : y ∈ Pts a b) :
    (StOn S z e a y (St a ⊓ St b) →
      (g * e * g⁻¹ * ep e g h') * y * (g * e * g⁻¹ * ep e g h')⁻¹ = y) ∧
    (¬ StOn S z e a y (St a ⊓ St b) →
      (g * e * g⁻¹ * ep e g h') * y * (g * e * g⁻¹ * ep e g h')⁻¹ = (h' * a * h'⁻¹) * a * y) := by
  have h1 : (1 : G) ∈ normalizer ((St a ⊓ St b : Subgroup G) : Set G) := Subgroup.one_mem _
  have hea : ep e g 1 = g * e * g⁻¹ := by unfold ep; group
  have ha1 : (1 : G) * a * 1⁻¹ = a := by group
  have hx : h' * a * h'⁻¹ ∈ Pts a b := ⟨h', hh', rfl⟩
  constructor
  · intro hay
    have f1 := R.ep_fixes N hμ hg hVT hh' hy (hax.symm.trans hay)
    have f2 := R.ep_fixes N hμ hg hVT h1 hy (by rw [ha1]; exact hay)
    rw [hea] at f2
    calc (g * e * g⁻¹ * ep e g h') * y * (g * e * g⁻¹ * ep e g h')⁻¹ =
          (g * e * g⁻¹) * (ep e g h' * y * (ep e g h')⁻¹) * (g * e * g⁻¹)⁻¹ := by group
      _ = (g * e * g⁻¹) * y * (g * e * g⁻¹)⁻¹ := by rw [mul_inv_eq_iff_eq_mul.mpr f1]
      _ = y := mul_inv_eq_iff_eq_mul.mpr f2
  · intro hay
    have m1 := R.ep_moves N hμ hg hVT hh' hy (fun h ↦ hay (hax.trans h))
    have m2 := R.ep_moves N hμ hg hVT h1 hy (by rw [ha1]; exact hay)
    have f3 := R.ep_fixes N hμ hg hVT h1 hx (by rw [ha1]; exact hax)
    rw [hea, ha1] at m2
    rw [hea] at f3
    calc (g * e * g⁻¹ * ep e g h') * y * (g * e * g⁻¹ * ep e g h')⁻¹ =
          (g * e * g⁻¹) * (ep e g h' * y * (ep e g h')⁻¹) * (g * e * g⁻¹)⁻¹ := by group
      _ = (g * e * g⁻¹) * ((h' * a * h'⁻¹) * y) * (g * e * g⁻¹)⁻¹ := by rw [m1]
      _ = ((g * e * g⁻¹) * (h' * a * h'⁻¹) * (g * e * g⁻¹)⁻¹) *
            ((g * e * g⁻¹) * y * (g * e * g⁻¹)⁻¹) := by group
      _ = (h' * a * h'⁻¹) * (a * y) := by rw [mul_inv_eq_iff_eq_mul.mpr f3, m2]
      _ = _ := by group

end Red

end Clq

end NilpotentMaximal.Internal
