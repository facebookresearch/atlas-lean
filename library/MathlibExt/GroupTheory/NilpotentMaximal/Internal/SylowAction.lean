/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MinimumConditionCountable.Extensions
public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.Normalizers
public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.OrbitBound
import Mathlib.Tactic

/-!
# Actions of Sylow subgroups and their normal closures
-/

namespace NilpotentMaximal.Internal

open MathlibExt.GroupTheory.TwoAutomorphismSquare
  (IsMaxAbelian IsSylowTwo exists_isSylowTwo isPGroup_zpowers)
open MathlibExt.GroupTheory.TwoAutomorphismSquare renaming
  thompson → JJ
open Subgroup renaming
  mem_normalizer_fintype → mem_nz_of_conj
open Subgroup renaming
  mem_centralizer_singleton_iff → mem_St
open MathlibExt.GroupTheory.MinimumConditionCountable (cj mem_cj)

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G] {a b : G}

/-- The subgroup `St a` is the stabilizer of `a` under conjugation. -/
public abbrev St (a : G) : Subgroup G := centralizer {a}

end Clq

/-! ## Sylow subgroups inside subgroups of the ambient group -/

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G]

/-- The condition `MaxP H T` says that `T` is maximal by inclusion among 2-subgroups of `H`. -/
@[expose] public def MaxP (H T : Subgroup G) : Prop :=
  T ≤ H ∧ IsPGroup 2 T ∧ ∀ R : Subgroup G, IsPGroup 2 R → T ≤ R → R ≤ H → R = T

/- In a finite ambient group, maximality among 2-subgroups of `H` is equivalent to being
an odd-index 2-subgroup of `H`. -/
private lemma maxP_iff {H T : Subgroup G} : MaxP H T ↔ IsSylowTwo T H := by
  constructor
  · intro h
    obtain ⟨U, hTU, hU⟩ := exists_isSylowTwo h.1 h.2.1
    rwa [← h.2.2 U hU.isPGroup hTU hU.le]
  · exact fun h ↦ ⟨h.le, h.isPGroup, fun R hp ht hr ↦ (h.le_of_isPGroup hr hp ht).antisymm ht⟩

/-- In a finite group, extend `R ≤ H` with `R` a 2-group to a maximal 2-subgroup of `H`. -/
public lemma exists_maxP {H R : Subgroup G} (hR : IsPGroup 2 R) (hRH : R ≤ H) :
    ∃ T, MaxP H T ∧ R ≤ T := by
  obtain ⟨T, hRT, hT⟩ := exists_isSylowTwo hRH hR
  exact ⟨T, maxP_iff.mpr hT, hRT⟩

/-- In a finite group, two maximal 2-subgroups of `H` are conjugate in `H`. -/
public lemma MaxP.conj {H T T' : Subgroup G} (hT : MaxP H T) (hT' : MaxP H T') :
    ∃ h ∈ H, T' = cj h T := by
  obtain ⟨h, hh, hconj⟩ := (maxP_iff.mp hT').exists_conj_mem hT.1 hT.2.1
  have hle : cj h T ≤ T' := by
    rintro _ ⟨t, ht, rfl⟩
    exact hconj t ht
  have hmap := (maxP_iff.mp hT).map (f := (MulAut.conj h).toMonoidHom) (MulAut.conj h).injective
  have he : H.map (MulAut.conj h).toMonoidHom = H :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (Subgroup.le_normalizer hh)
  rw [he] at hmap
  exact ⟨h, hh, (maxP_iff.mpr hmap).2.2 _ hT'.2.1 hle hT'.1⟩

/- **Frattini-type conjugation.** In a normal subgroup `C` of `H`, every `2`-element is
conjugate in `C` into a given maximal `2`-subgroup `T` of `H`. -/
/-- In a finite group, if `C` is normal in `H`, a 2-element of `C` can be conjugated by an element
of `C` into any given maximal 2-subgroup of `H`. -/
public lemma MaxP.conj_into {H C T : Subgroup G} (hT : MaxP H T) (hCH : C ≤ H)
    (hCn : ∀ h ∈ H, ∀ c ∈ C, h * c * h⁻¹ ∈ C) {y : G} (hy : y ∈ C)
    (hy2 : ∃ n : ℕ, y ^ 2 ^ n = 1) : ∃ c ∈ C, c * y * c⁻¹ ∈ T := by
  have hTC : IsPGroup 2 (T ⊓ C : Subgroup G) := hT.2.1.to_le inf_le_left
  obtain ⟨Q, hQ, hTCQ⟩ := exists_maxP hTC inf_le_right
  obtain ⟨T₁, hT₁, hQT₁⟩ := exists_maxP hQ.2.1 (hQ.1.trans hCH)
  obtain ⟨h, hh, rfl⟩ := hT.conj hT₁
  -- `h⁻¹ Q h` lies in `T ⊓ C`, so `T ⊓ C = Q`
  have hle : cj h⁻¹ Q ≤ T ⊓ C := by
    intro g hg
    rw [mem_cj, inv_inv] at hg
    have h1 : h * g * h⁻¹ ∈ cj h T := hQT₁ hg
    rw [mem_cj] at h1
    refine ⟨by rwa [show h⁻¹ * (h * g * h⁻¹) * h = g by group] at h1, ?_⟩
    have := hCn h⁻¹ (H.inv_mem hh) _ (hQ.1 hg)
    rwa [show h⁻¹ * (h * g * h⁻¹) * h⁻¹⁻¹ = g by group] at this
  have hQeq : T ⊓ C = Q := Subgroup.eq_of_le_of_card_ge hTCQ (by
    have hc : Nat.card (cj h⁻¹ Q) = Nat.card Q :=
      Subgroup.card_map_of_injective (MulAut.conj h⁻¹).injective
    rw [← hc]
    exact Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hle))
  -- conjugate `y` into `Q` inside `C`
  obtain ⟨_, hpow⟩ := hy2
  have hyp := isPGroup_zpowers hpow
  obtain ⟨Q', hQ', hyQ'⟩ := exists_maxP hyp (Subgroup.zpowers_le.mpr hy)
  obtain ⟨c, hc, rfl⟩ := hQ.conj hQ'
  have h2 := hyQ' (Subgroup.mem_zpowers y)
  rw [mem_cj, ← hQeq] at h2
  exact ⟨c⁻¹, C.inv_mem hc, by rw [inv_inv]; exact h2.1⟩

end Clq

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G] {a b : G}

omit [Finite G] in
/-- Conjugating a point transports its stabilizer. -/
public lemma mem_St_conj {k c x : G} : x ∈ St (k * c * k⁻¹) ↔ k⁻¹ * x * k ∈ St c := by
  rw [mem_St, mem_St]
  constructor
  · intro h
    calc k⁻¹ * x * k * c = k⁻¹ * (x * (k * c * k⁻¹)) * k := by group
      _ = k⁻¹ * ((k * c * k⁻¹) * x) * k := by rw [h]
      _ = c * (k⁻¹ * x * k) := by group
  · intro h
    calc x * (k * c * k⁻¹) = k * ((k⁻¹ * x * k) * c) * k⁻¹ := by group
      _ = k * (c * (k⁻¹ * x * k)) * k⁻¹ := by rw [h]
      _ = _ := by group

/-- In a finite group, a normal 2-subgroup of `H` lies in every maximal 2-subgroup of `H`. -/
public lemma MaxP.normal_le {H T N : Subgroup G} (hT : MaxP H T) (hN : IsPGroup 2 N) (hNH : N ≤ H)
    (hn : ∀ h ∈ H, ∀ x ∈ N, h * x * h⁻¹ ∈ N) : N ≤ T := by
  have hTN : T ≤ normalizer (N : Set G) := fun t ht ↦ mem_nz_of_conj (hn t (hT.1 ht))
  have hp := IsPGroup.to_sup_of_normal_right' hT.2.1 hN hTN
  have h1 := hT.2.2 _ hp le_sup_left (sup_le hT.1 hNH)
  rw [← h1]; exact le_sup_right

omit [Finite G] in
/-- Conjugation inside a subgroup preserves its maximal 2-subgroups. -/
public lemma MaxP.conjBy {H T : Subgroup G} (hT : MaxP H T) {h : G} (hh : h ∈ H) :
    MaxP H (cj h T) := by
  refine ⟨fun g hg ↦ ?_, hT.2.1.map _, fun R hR hTR hRH ↦ ?_⟩
  · rw [mem_cj] at hg
    have := H.mul_mem (H.mul_mem hh (hT.1 hg)) (H.inv_mem hh)
    rwa [show h * (h⁻¹ * g * h) * h⁻¹ = g by group] at this
  · have h1 : cj h⁻¹ R = T := by
      refine hT.2.2 _ (hR.map _) (fun t ht ↦ ?_) (fun g hg ↦ ?_)
      · rw [mem_cj, inv_inv]
        exact hTR (by rw [mem_cj]; rw [show h⁻¹ * (h * t * h⁻¹) * h = t by group]; exact ht)
      · rw [mem_cj, inv_inv] at hg
        have := H.mul_mem (H.mul_mem (H.inv_mem hh) (hRH hg)) hh
        rwa [show h⁻¹ * (h * g * h⁻¹) * h = g by group] at this
    ext g
    rw [← h1, mem_cj, mem_cj, inv_inv]
    rw [show h * (h⁻¹ * g * h) * h⁻¹ = g by group]

omit [Finite G] in
/-- Conjugation preserving a set also preserves the subgroup it generates. -/
public lemma closure_conj_mem {X : Set G} {k : G} (hX : ∀ u ∈ X, k * u * k⁻¹ ∈ X) {u : G}
    (hu : u ∈ closure X) : k * u * k⁻¹ ∈ closure X := by
  have h : closure X ≤ (closure X).comap (MulAut.conj k).toMonoidHom :=
    (Subgroup.closure_le _).mpr fun w hw ↦ subset_closure (hX w hw)
  exact h hu

end Clq

/-! ## The action of the Thompson normalizer -/

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G]

/-- The subgroup `frame P` is the normalizer of the Thompson subgroup of `P`. -/
public abbrev frame (P : Subgroup G) := nz (JJ P)

/-- The subgroup `axis M a` is generated by the conjugation orbit of `a` under `M`. -/
public abbrev axis (M : Subgroup G) (a : G) := closure (FF.orb M a)

/-- The subgroup `Cent K` consists of elements centralizing all of `K`. -/
public abbrev Cent (K : Subgroup G) := centralizer (K : Set G)

/-- The subgroup `spread T A` is generated by all conjugates of `A` by elements of `T`. -/
public abbrev spread (T A : Subgroup G) := closure {x | ∃ t ∈ T, x ∈ cj t A}

/-- All displacements of the given element centralize the acting subgroup. -/
@[expose] public def Together (D : Subgroup G) (u : G) : Prop := ∀ d ∈ D, d * u * d⁻¹ * u⁻¹ ∈ Cent D

/-- The stabilizer `T` of `a` in `M` is a maximal 2-subgroup containing the abelian orbit span `V`,
which some abelian subgroup of largest order in `T` does not centralize. -/
public structure ActionData (M T V : Subgroup G) (a : G) : Prop where
  /-- The subgroup `T` is a maximal 2-subgroup of `M`. -/
  syl : MaxP M T
  /-- The subgroup `T` is the stabilizer of `a` in `M` under conjugation. -/
  point : T = St a ⊓ M
  /-- The subgroup `V` is generated by the conjugates of `a` under `M`. -/
  span : V = axis M a
  /-- The subgroup `V` lies in `T`. -/
  sub : V ≤ T
  /-- Any two elements of `V` commute. -/
  comm : ∀ u ∈ V, ∀ v ∈ V, u * v = v * u
  /-- Some abelian subgroup of largest order in `T` does not centralize `V`. -/
  move : ∃ A, IsMaxAbelian T A ∧ ¬ A ≤ Cent V

/-- The subgroups `A` and `(A ⊓ Cent V) ⊔ V` are abelian of largest order in `T`, with `A` not
centralizing `V` and all displacements of elements of `V` by `spread T A` centralizing `spread T A`.
-/
public structure Pack (T V A : Subgroup G) : Prop where
  /-- The subgroup `A` is abelian of largest order in `T`. -/
  max : IsMaxAbelian T A
  /-- The subgroup `A` does not centralize `V`. -/
  move : ¬ A ≤ Cent V
  /-- The join of `A ⊓ Cent V` and `V` is abelian of largest order in `T`. -/
  exchange : IsMaxAbelian T ((A ⊓ Cent V) ⊔ V)
  /-- Every displacement of an element of `V` by `spread T A` centralizes `spread T A`. -/
  quad : ∀ u ∈ V, Together (spread T A) u

variable {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

end Clq

open Subgroup PNilp

namespace Clq

variable {G : Type} [Group G] [Finite G] {a b : G}

/-- In a finite group, `T` normalizes the subgroup generated by the `T`-conjugates of `A`. -/
public lemma spread_normal {T A : Subgroup G} : T ≤ nz (spread T A) := by
  intro t ht
  refine mem_nz_of_conj fun x hx ↦ closure_conj_mem ?_ hx
  rintro _ ⟨u, hu, y, hy, rfl⟩
  exact ⟨t * u, T.mul_mem ht hu, y, hy,
    by simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]; group⟩

omit [Finite G] in
/-- The original subgroup occurs among its conjugates. -/
public lemma le_spread (T A : Subgroup G) : A ≤ spread T A := by
  intro a ha
  exact subset_closure ⟨1, T.one_mem, a, ha, by simp⟩

omit [Finite G] in
/-- The normal closure stays inside the containing subgroup. -/
public lemma spread_le {T A : Subgroup G} (h : A ≤ T) : spread T A ≤ T := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨t, ht, u, hu, rfl⟩
  exact T.mul_mem (T.mul_mem ht (h hu)) (T.inv_mem ht)

/-- In a finite group, each element of the join of elementwise commuting subgroups `U, V` is a
product of an element of `U` and an element of `V`. -/
public lemma decomp {U V : Subgroup G} (h : ∀ x ∈ U, ∀ y ∈ V, x * y = y * x)
    {x : G} (hx : x ∈ U ⊔ V) : ∃ u ∈ U, ∃ v ∈ V, u * v = x := by
  have hn : U ≤ nz V := fun u hu ↦ mem_nz_of_conj fun v hv ↦ by
    rw [mul_inv_eq_iff_eq_mul.mpr (h u hu v hv)]; exact hv
  rw [← SetLike.mem_coe, coe_mul_of_left_le_normalizer_right U V hn] at hx
  exact hx

/-- In a finite group, `M` normalizes the subgroup generated by its orbit of `a`. -/
public lemma acts_axis {M : Subgroup G} : M ≤ nz (axis M a) := fun _ hm ↦
  mem_nz_of_conj fun _ hv ↦ closure_conj_mem (fun _ hx ↦ FF.orb_conj hx hm) hv

omit [Finite G] in
/-- If `y` commutes with `f`, then `x * y` commutes with `f` exactly when `x` does. -/
public lemma prod_comm {x y f : G} (h : y * f = f * y) :
    x * y * f = f * (x * y) ↔ x * f = f * x := by
  rw [mul_assoc, h, ← mul_assoc, ← mul_assoc, mul_left_inj]

/-- In a finite group, an element normalizing `D` also normalizes its centralizer. -/
public lemma nz_cent {D : Subgroup G} : nz D ≤ nz (Cent D) := by
  intro g hg
  refine mem_nz_of_conj fun u hu ↦ Subgroup.mem_centralizer_iff.mpr fun d hd ↦ ?_
  rw [← commute_iff_eq, ← mem_St, mem_St_conj, mem_St, commute_iff_eq]
  exact Subgroup.mem_centralizer_iff.mp hu _ (by
    have := nz_conj (Subgroup.inv_mem _ hg) hd; rwa [inv_inv] at this)

/-- In a finite group, if each `x ∈ X` has displacement `x * u * x⁻¹ * u⁻¹` centralizing `⟨X⟩`,
the same holds for every `x ∈ ⟨X⟩`. -/
public lemma together_gen {X : Set G} {u : G}
    (h : ∀ x ∈ X, x * u * x⁻¹ * u⁻¹ ∈ Cent (closure X)) : Together (closure X) u := by
  intro d hd
  induction hd using Subgroup.closure_induction with
  | mem x hx => exact h x hx
  | one => simp
  | mul x y hx hy hi hj =>
    have hh := nz_conj (nz_cent (Subgroup.le_normalizer hx)) hj
    rw [show x * y * u * (x * y)⁻¹ * u⁻¹ = x * (y * u * y⁻¹ * u⁻¹) * x⁻¹ *
      (x * u * x⁻¹ * u⁻¹) by group]
    exact Subgroup.mul_mem _ hh hi
  | inv x hx hi =>
    have hh := nz_conj (nz_cent (Subgroup.le_normalizer ((closure X).inv_mem hx)))
      ((Cent (closure X)).inv_mem hi)
    rwa [show x⁻¹ * (x * u * x⁻¹ * u⁻¹)⁻¹ * x⁻¹⁻¹ = x⁻¹ * u * x⁻¹⁻¹ * u⁻¹ by group] at hh

end Clq

end NilpotentMaximal.Internal
