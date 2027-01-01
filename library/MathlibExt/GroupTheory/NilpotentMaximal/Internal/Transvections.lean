/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.NilpotentMaximal.Internal.FusionFrame
import MathlibExt.GroupTheory.BaerSuzukiBinaryFinite
import Mathlib.Tactic

/-!
# The action of a normal four-group on the orbit
-/

namespace NilpotentMaximal.Internal

open MathlibExt.GroupTheory.TwoAutomorphismSquare (isPGroup_zpowers)
open Subgroup renaming
  mem_normalizer_fintype → mem_nz_of_conj
open Subgroup renaming
  mem_centralizer_singleton_iff → mem_St
open MathlibExt.GroupTheory.MinimumConditionCountable (cj mem_cj)

/-! ## Splitting the centralizer of a four-group -/

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}

/- The data of an `S₃`-configuration: commuting involutions `a`, `b` and involutions `ea`, `eb`
in their centralizers, normalizing them up to `a`, `b`, with `ea` moving `b` and `eb` moving `a`. -/
structure S3C (a b ea eb : G) : Prop where
  comm : a * b = b * a
  ne : a ≠ b
  a2 : a * a = 1
  b2 : b * b = 1
  ea2 : ea * ea = 1
  eb2 : eb * eb = 1
  eaa : ea * a = a * ea
  ebb : eb * b = b * eb
  ea_norm : ∀ y, y * a = a * y → y * ea * y⁻¹ = ea ∨ y * ea * y⁻¹ = ea * a
  eb_norm : ∀ y, y * b = b * y → y * eb * y⁻¹ = eb ∨ y * eb * y⁻¹ = eb * b
  mova : eb * a * eb⁻¹ = a * b
  movb : ea * b * ea⁻¹ = a * b

namespace S3C

variable {a b ea eb : G}

omit [Finite G] in
lemma conj_d_a (C : S3C a b ea eb) {d : G} (hda : d * a = a * d) :
    ea * d * ea⁻¹ = d ∨ ea * d * ea⁻¹ = a * d := by
  have hi : ea⁻¹ = ea := inv_eq_of_mul_eq_one_left C.ea2
  rcases C.ea_norm d hda with h | h
  · left
    have h1 : d * ea = ea * d := mul_inv_eq_iff_eq_mul.mp h
    rw [hi, ← h1, mul_assoc, C.ea2, mul_one]
  · right
    have h1 : d * ea = ea * a * d := mul_inv_eq_iff_eq_mul.mp h
    calc ea * d * ea⁻¹ = ea * (d * ea) := by rw [hi, mul_assoc]
      _ = ea * (ea * a * d) := by rw [h1]
      _ = (ea * ea) * a * d := by group
      _ = a * d := by rw [C.ea2, one_mul]

omit [Finite G] in
lemma conj_d_b (C : S3C a b ea eb) {d : G} (hdb : d * b = b * d) :
    eb * d * eb⁻¹ = d ∨ eb * d * eb⁻¹ = b * d := by
  have hi : eb⁻¹ = eb := inv_eq_of_mul_eq_one_left C.eb2
  rcases C.eb_norm d hdb with h | h
  · left
    have h1 : d * eb = eb * d := mul_inv_eq_iff_eq_mul.mp h
    rw [hi, ← h1, mul_assoc, C.eb2, mul_one]
  · right
    have h1 : d * eb = eb * b * d := mul_inv_eq_iff_eq_mul.mp h
    calc eb * d * eb⁻¹ = eb * (d * eb) := by rw [hi, mul_assoc]
      _ = eb * (eb * b * d) := by rw [h1]
      _ = (eb * eb) * b * d := by group
      _ = b * d := by rw [C.eb2, one_mul]

omit [Finite G] in
lemma k_a (C : S3C a b ea eb) : (ea * eb) * a * (ea * eb)⁻¹ = b := by
  have hi : ea⁻¹ = ea := inv_eq_of_mul_eq_one_left C.ea2
  calc (ea * eb) * a * (ea * eb)⁻¹ = ea * (eb * a * eb⁻¹) * ea⁻¹ := by group
    _ = ea * (a * b) * ea⁻¹ := by rw [C.mova]
    _ = (ea * a * ea⁻¹) * (ea * b * ea⁻¹) := by group
    _ = a * (a * b) := by rw [C.movb, mul_inv_eq_iff_eq_mul.mpr C.eaa]
    _ = b := by rw [← mul_assoc, C.a2, one_mul]

omit [Finite G] in
lemma k_b (C : S3C a b ea eb) : (ea * eb) * b * (ea * eb)⁻¹ = a * b := by
  calc (ea * eb) * b * (ea * eb)⁻¹ = ea * (eb * b * eb⁻¹) * ea⁻¹ := by group
    _ = ea * b * ea⁻¹ := by rw [mul_inv_eq_iff_eq_mul.mpr C.ebb]
    _ = a * b := C.movb

omit [Finite G] in
/- `e_a` centralizes `C_D(e_a e_b)`. -/
lemma comm_F (C : S3C a b ea eb) {f : G} (hfa : f * a = a * f)
    (hk : f * (ea * eb) = (ea * eb) * f) : f * ea = ea * f := by
  have hi : ea⁻¹ = ea := inv_eq_of_mul_eq_one_left C.ea2
  have hk' : ea * (ea * eb) * ea⁻¹ = (ea * eb)⁻¹ := by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left C.eb2, hi]
    calc ea * (ea * eb) * ea = (ea * ea) * eb * ea := by group
      _ = eb * ea := by rw [C.ea2, one_mul]
  rcases C.conj_d_a hfa with h | h
  · exact (mul_inv_eq_iff_eq_mul.mp h).symm
  · exfalso
    -- `a f` commutes with `k⁻¹`, so `a` commutes with `k`
    have h1 : (a * f) * (ea * eb)⁻¹ = (ea * eb)⁻¹ * (a * f) := by
      rw [← h, ← hk']
      calc ea * f * ea⁻¹ * (ea * (ea * eb) * ea⁻¹) = ea * (f * (ea * eb)) * ea⁻¹ := by group
        _ = ea * ((ea * eb) * f) * ea⁻¹ := by rw [hk]
        _ = _ := by group
    have h2 : f * (ea * eb)⁻¹ = (ea * eb)⁻¹ * f := by
      calc f * (ea * eb)⁻¹ = (ea * eb)⁻¹ * ((ea * eb) * f) * (ea * eb)⁻¹ := by group
        _ = (ea * eb)⁻¹ * (f * (ea * eb)) * (ea * eb)⁻¹ := by rw [hk]
        _ = _ := by group
    have h3 : a * (ea * eb)⁻¹ = (ea * eb)⁻¹ * a := by
      have : a * f * (ea * eb)⁻¹ = (ea * eb)⁻¹ * a * f := by
        rw [h1]; group
      calc a * (ea * eb)⁻¹ = a * f * (ea * eb)⁻¹ * ((ea * eb) * f⁻¹ * (ea * eb)⁻¹) := by group
        _ = (ea * eb)⁻¹ * a * f * ((ea * eb) * f⁻¹ * (ea * eb)⁻¹) := by rw [this]
        _ = (ea * eb)⁻¹ * a * (f * (ea * eb) * f⁻¹) * (ea * eb)⁻¹ := by group
        _ = (ea * eb)⁻¹ * a * (ea * eb) * (ea * eb)⁻¹ := by rw [hk]; group
        _ = (ea * eb)⁻¹ * a := by group
    apply C.ne
    have h4 := C.k_a
    rw [show (ea * eb) * a * (ea * eb)⁻¹ = a by
      calc (ea * eb) * a * (ea * eb)⁻¹ = (ea * eb) * (a * (ea * eb)⁻¹) := by group
        _ = (ea * eb) * ((ea * eb)⁻¹ * a) := by rw [h3]
        _ = a := by group] at h4
    exact h4

omit [Finite G] in
/- `e_a e_b` acts trivially on `D` modulo `W`. -/
lemma k_conj_d (C : S3C a b ea eb) {d : G} (hda : d * a = a * d) (hdb : d * b = b * d) :
    (ea * eb) * d * (ea * eb)⁻¹ = d ∨ (ea * eb) * d * (ea * eb)⁻¹ = a * d ∨
      (ea * eb) * d * (ea * eb)⁻¹ = b * d ∨ (ea * eb) * d * (ea * eb)⁻¹ = a * b * d := by
  have h1 : (ea * eb) * d * (ea * eb)⁻¹ = ea * (eb * d * eb⁻¹) * ea⁻¹ := by group
  have hab : ea * b * ea⁻¹ = a * b := C.movb
  have hsplit : ea * (b * d) * ea⁻¹ = (a * b) * (ea * d * ea⁻¹) := by
    rw [← hab]; group
  rw [h1]
  rcases C.conj_d_b hdb with h | h <;> rw [h] <;> rcases C.conj_d_a hda with h' | h'
  · left; exact h'
  · right; left; exact h'
  · right; right; right; rw [hsplit, h']
  · right; right; left
    rw [hsplit, h']
    calc a * b * (a * d) = (a * a) * b * d := by
          rw [show a * b * (a * d) = a * (b * a) * d by group, ← C.comm]; group
      _ = b * d := by rw [C.a2, one_mul]

omit [Finite G] in
lemma k_ab (C : S3C a b ea eb) : (ea * eb) * (a * b) * (ea * eb)⁻¹ = a := by
  calc (ea * eb) * (a * b) * (ea * eb)⁻¹ =
        ((ea * eb) * a * (ea * eb)⁻¹) * ((ea * eb) * b * (ea * eb)⁻¹) := by group
    _ = b * (a * b) := by rw [C.k_a, C.k_b]
    _ = a := by rw [← mul_assoc, ← C.comm, mul_assoc, C.b2, mul_one]

omit [Finite G] in
/- Under `S3C a b ea eb`, if `d` centralizes `a` and `b`, some `w ∈ {1, a, b, a * b}` makes
`d * w` commute with `ea * eb`. -/
lemma exists_F (C : S3C a b ea eb) {d : G} (hda : d * a = a * d) (hdb : d * b = b * d) :
    ∃ w, (w = 1 ∨ w = a ∨ w = b ∨ w = a * b) ∧ (d * w) * (ea * eb) = (ea * eb) * (d * w) := by
  have hcd : ∀ w, (w = 1 ∨ w = a ∨ w = b ∨ w = a * b) → w * d = d * w := by
    rintro w (rfl | rfl | rfl | rfl)
    · group
    · exact hda.symm
    · exact hdb.symm
    · rw [mul_assoc, ← hdb, ← mul_assoc, ← hda, mul_assoc]
  have key : ∀ w₁ w, (w₁ = 1 ∨ w₁ = a ∨ w₁ = b ∨ w₁ = a * b) →
      (ea * eb) * d * (ea * eb)⁻¹ = w₁ * d → w₁ * ((ea * eb) * w * (ea * eb)⁻¹) = w →
      (d * w) * (ea * eb) = (ea * eb) * (d * w) := by
    intro w₁ w hw₁ h1 h2
    have h3 : (ea * eb) * (d * w) * (ea * eb)⁻¹ = d * w := by
      calc (ea * eb) * (d * w) * (ea * eb)⁻¹ =
            ((ea * eb) * d * (ea * eb)⁻¹) * ((ea * eb) * w * (ea * eb)⁻¹) := by group
        _ = w₁ * d * ((ea * eb) * w * (ea * eb)⁻¹) := by rw [h1]
        _ = d * (w₁ * ((ea * eb) * w * (ea * eb)⁻¹)) := by rw [hcd w₁ hw₁]; group
        _ = d * w := by rw [h2]
    exact (mul_inv_eq_iff_eq_mul.mp h3).symm
  rcases C.k_conj_d hda hdb with h | h | h | h
  · exact ⟨1, Or.inl rfl, key 1 1 (Or.inl rfl) (by rw [h]; group) (by group)⟩
  · exact ⟨b, Or.inr (Or.inr (Or.inl rfl)), key a b (Or.inr (Or.inl rfl)) h (by
      rw [C.k_b, ← mul_assoc, C.a2, one_mul])⟩
  · exact ⟨a * b, Or.inr (Or.inr (Or.inr rfl)), key b (a * b) (Or.inr (Or.inr (Or.inl rfl))) h (by
      rw [C.k_ab]; exact C.comm.symm)⟩
  · exact ⟨a, Or.inr (Or.inl rfl), key (a * b) a (Or.inr (Or.inr (Or.inr rfl))) h (by
      rw [C.k_a, mul_assoc, C.b2, mul_one])⟩

end S3C

end Clq

/-! ## The Baer–Suzuki argument -/

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

open MathlibExt.GroupTheory.BaerSuzukiWanted.GroupTheory in
/- **Baer–Suzuki in a normalizer.** If every two `H`-conjugates of a `2`-element `s` of
`H = N(P)` generate a `2`-group, then `s` lies in every maximal `2`-subgroup of `H`. -/
lemma bs_le {P T : Subgroup G} (hT : MaxP (normalizer (P : Set G)) T) {s : G}
    (hs : s ∈ normalizer (P : Set G))
    (hpair : ∀ h ∈ normalizer (P : Set G), IsPGroup 2 (closure ({s, h * s * h⁻¹} : Set G))) :
    ∀ h ∈ normalizer (P : Set G), h * s * h⁻¹ ∈ T := by
  set H := normalizer (P : Set G) with hHdef
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let s' : H := ⟨s, hs⟩
  have hBS : ∀ g' : H, IsPGroup 2 (closure ({s', g' * s' * g'⁻¹} : Set H)) := by
    intro g'
    have h1 := hpair g'.1 g'.2
    have h2 : closure ({s', g' * s' * g'⁻¹} : Set H) ≤
        (closure ({s, (g' : G) * s * (g' : G)⁻¹} : Set G)).comap H.subtype := by
      rw [← Subgroup.map_le_iff_le_comap, MonoidHom.map_closure, Set.image_pair]
      exact le_rfl
    exact (h1.comap_of_injective H.subtype (Subgroup.subtype_injective H)).to_le h2
  have hmem := (baer_suzuki s').mpr hBS
  have hN : (Defs.pCore 2 H).Normal := Subgroup.sSup_normal _ fun _ h ↦ h.1
  have hp : IsPGroup 2 (Defs.pCore 2 H) := Sylow.sSup_of_normal _ (fun _ h ↦ h.2) fun _ h ↦ h.1
  have hle := hT.normal_le (N := (Defs.pCore 2 H).map H.subtype) (hp.map _)
    (by rintro _ ⟨x, -, rfl⟩; exact x.2)
    (by
      rintro h hh _ ⟨x, hx, rfl⟩
      exact ⟨⟨h, hh⟩ * x * ⟨h, hh⟩⁻¹, hN.conj_mem x hx ⟨h, hh⟩, rfl⟩)
  intro h hh
  exact hle ⟨⟨h, hh⟩ * s' * ⟨h, hh⟩⁻¹, hN.conj_mem s' hmem ⟨h, hh⟩, rfl⟩

namespace Red

variable (R : Red S z e μ a b)
include R

omit [Finite G] R in
lemma pts_conj {h y : G} (hh : h ∈ normalizer ((St a ⊓ St b : Subgroup G) : Set G))
    (hy : y ∈ Pts a b) : h * y * h⁻¹ ∈ Pts a b := by
  obtain ⟨h', hh', rfl⟩ := hy
  exact ⟨h * h', Subgroup.mul_mem _ hh hh', by group⟩

/- In the moving case for a reduced pair with `NC` and strictly increasing `μ`, the stability
class of `a` in the orbit is a singleton. -/
theorem class_single (N : NC S z E e) (hμ : ∀ P Q : Subgroup G, P < Q → μ P < μ Q) {g : G}
    (hg : a = g * z * g⁻¹) (hVT : g * e * g⁻¹ ∉ St a ⊓ St b) {x : G} (hx : x ∈ Pts a b)
    (hax : StOn S z e a x (St a ⊓ St b)) : x = a := by
  by_contra hne
  obtain ⟨h', hh', rfl⟩ := hx
  set H := normalizer ((St a ⊓ St b : Subgroup G) : Set G) with hHdef
  set x := h' * a * h'⁻¹ with hxdef
  have hxP : x ∈ Pts a b := ⟨h', hh', rfl⟩
  set s := g * e * g⁻¹ * ep e g h' with hsdef
  set f := x * a with hfdef
  have hact := fun y (hy : y ∈ Pts a b) ↦ R.s_act N hμ hg hVT hh' hax hy
  have hrule : ∀ y ∈ Pts a b, s * y * s⁻¹ = y ∨ s * y * s⁻¹ = f * y := by
    intro y hy
    by_cases hay : StOn S z e a y (St a ⊓ St b)
    · exact Or.inl ((hact y hy).1 hay)
    · exact Or.inr ((hact y hy).2 hay)
  have hea : g * e * g⁻¹ = ep e g 1 := by unfold ep; group
  have hsH : s ∈ H := Subgroup.mul_mem _ (hea ▸ R.ep_norm N hg (Subgroup.one_mem _))
      (R.ep_norm N hg hh')
  have hsa : s * a * s⁻¹ = a := (hact a Red.a_pts).1 (fun _ _ ↦ Iff.rfl)
  have hsx : s * x * s⁻¹ = x := (hact x hxP).1 hax
  have hsf : s * f * s⁻¹ = f := by
    rw [show s * f * s⁻¹ = (s * x * s⁻¹) * (s * a * s⁻¹) by rw [hfdef]; group, hsx, hsa]
  have hf1 : f ≠ 1 := by
    intro h; apply hne
    have h2 := N.cen.Zc_sq (R.pts_Zc Red.a_pts)
    calc x = x * a * a⁻¹ := by group
      _ = a⁻¹ := by rw [← hfdef, h, one_mul]
      _ = a := inv_eq_of_mul_eq_one_left h2
  have hf2 : f * f = 1 := by
    have hcomm : a * x = x * a := R.pts_comm Red.a_pts hxP
    calc f * f = x * (a * x) * a := by rw [hfdef]; group
      _ = x * (x * a) * a := by rw [hcomm]
      _ = (x * x) * (a * a) := by group
      _ = 1 := by rw [N.cen.Zc_sq (R.pts_Zc hxP), N.cen.Zc_sq (R.pts_Zc Red.a_pts), one_mul]
  have hsnP : s ∉ St a ⊓ St b := by
    intro hP
    have h1 : s * b * s⁻¹ = b := mul_inv_eq_iff_eq_mul.mpr (mem_St.mp hP.2)
    have h2 := (hact b R.b_pts).2 (fun h ↦ R.unst h)
    rw [h1] at h2
    apply hf1
    calc f = f * b * b⁻¹ := by group
      _ = 1 := by rw [show f * b = x * a * b by rw [hfdef], ← h2]; group
  have hs2 : ∃ n : ℕ, s ^ 2 ^ n = 1 :=
    N.cen.two_pow (R.pts_Zc Red.a_pts) (mul_inv_eq_iff_eq_mul.mp hsa)
  have hfy : ∀ y ∈ Pts a b, f * y = y * f := by
    intro y hy
    have h1 := R.pts_comm hxP hy
    have h2 := R.pts_comm Red.a_pts hy
    calc f * y = x * (a * y) := by rw [hfdef]; group
      _ = x * (y * a) := by rw [h2]
      _ = (x * y) * a := by group
      _ = (y * x) * a := by rw [h1]
      _ = y * f := by rw [hfdef]; group
  have hcanc : ∀ p ∈ Pts a b, ∀ q : G, (f * p) * (f * q) = p * q := by
    intro p hp q
    calc (f * p) * (f * q) = f * (p * f) * q := by group
      _ = f * (f * p) * q := by rw [hfy p hp]
      _ = (f * f) * p * q := by group
      _ = p * q := by rw [hf2, one_mul]
  -- `s` fixes the product of two points of one class
  have hfix2 : ∀ p₁ ∈ Pts a b, ∀ p₂ ∈ Pts a b, StOn S z e p₁ p₂ (St a ⊓ St b) →
      s * (p₁ * p₂) * s⁻¹ = p₁ * p₂ := by
    intro p₁ hp₁ p₂ hp₂ hcl
    have e1 : s * (p₁ * p₂) * s⁻¹ = (s * p₁ * s⁻¹) * (s * p₂ * s⁻¹) := by group
    rw [e1]
    by_cases hap : StOn S z e a p₂ (St a ⊓ St b)
    · rw [(hact _ hp₁).1 (hap.trans hcl.symm), (hact _ hp₂).1 hap]
    · rw [(hact _ hp₁).2 (fun h0 ↦ hap (h0.trans hcl)), (hact _ hp₂).2 hap, ← hfdef]
      exact hcanc p₁ hp₁ p₂
  have hP2 : IsPGroup 2 (St a ⊓ St b : Subgroup G) := (N.cen.isPGroup_cent R.ha).to_le inf_le_left
  have hpair : ∀ h ∈ H, IsPGroup 2 (closure ({s, h * s * h⁻¹} : Set G)) := by
    intro h hh
    set s₁ := h * s * h⁻¹ with hs₁def
    set f' := h * f * h⁻¹ with hf'def
    have hrule₁ : ∀ y ∈ Pts a b, s₁ * y * s₁⁻¹ = y ∨ s₁ * y * s₁⁻¹ = f' * y := by
      intro y hy
      have hy' : h⁻¹ * y * h ∈ Pts a b := by
        have := Red.pts_conj (Subgroup.inv_mem _ hh) hy; rwa [inv_inv] at this
      have e1 : s₁ * y * s₁⁻¹ = h * (s * (h⁻¹ * y * h) * s⁻¹) * h⁻¹ := by rw [hs₁def]; group
      rcases hrule _ hy' with h1 | h1
      · left; rw [e1, h1]; group
      · right; rw [e1, h1, hf'def]; group
    have hp1 : h * x * h⁻¹ ∈ Pts a b := Red.pts_conj hh hxP
    have hp2 : h * a * h⁻¹ ∈ Pts a b := Red.pts_conj hh Red.a_pts
    have hsf' : s * f' * s⁻¹ = f' := by
      have hf'eq : f' = (h * x * h⁻¹) * (h * a * h⁻¹) := by rw [hf'def, hfdef]; group
      rw [hf'eq]
      exact hfix2 _ hp1 _ hp2
        ((StOn_conj_iff N (R.pts_Zc hxP) (R.pts_Zc Red.a_pts) hh).mpr hax.symm)
    have hs₁f : s₁ * f * s₁⁻¹ = f := by
      have hq1 : h⁻¹ * x * h ∈ Pts a b := by
        have := Red.pts_conj (Subgroup.inv_mem _ hh) hxP; rwa [inv_inv] at this
      have hq2 : h⁻¹ * a * h ∈ Pts a b := by
        have := Red.pts_conj (Subgroup.inv_mem _ hh) Red.a_pts; rwa [inv_inv] at this
      have hcl : StOn S z e (h⁻¹ * x * h) (h⁻¹ * a * h) (St a ⊓ St b) := by
        have := (StOn_conj_iff N (R.pts_Zc hxP) (R.pts_Zc Red.a_pts) (Subgroup.inv_mem _ hh)).mpr
          hax.symm
        rwa [inv_inv] at this
      have h1 := hfix2 _ hq1 _ hq2 hcl
      calc s₁ * f * s₁⁻¹ = h * (s * ((h⁻¹ * x * h) * (h⁻¹ * a * h)) * s⁻¹) * h⁻¹ := by
            rw [hs₁def, hfdef]; group
        _ = f := by rw [h1, hfdef]; group
    have hff : f * f' = f' * f := by
      have hf'eq : f' = (h * x * h⁻¹) * (h * a * h⁻¹) := by rw [hf'def, hfdef]; group
      rw [hf'eq]
      calc f * ((h * x * h⁻¹) * (h * a * h⁻¹)) = (f * (h * x * h⁻¹)) * (h * a * h⁻¹) := by group
        _ = ((h * x * h⁻¹) * f) * (h * a * h⁻¹) := by rw [hfy _ hp1]
        _ = (h * x * h⁻¹) * (f * (h * a * h⁻¹)) := by group
        _ = (h * x * h⁻¹) * ((h * a * h⁻¹) * f) := by rw [hfy _ hp2]
        _ = _ := by group
    have hs₁H : s₁ ∈ H := Subgroup.mul_mem _ (Subgroup.mul_mem _ hh hsH) (Subgroup.inv_mem _ hh)
    have hd : s₁ * s * s₁⁻¹ * s⁻¹ ∈ St a ⊓ St b := by
      have hfixd : ∀ y ∈ Pts a b, (s₁ * s * s₁⁻¹ * s⁻¹) * y * (s₁ * s * s₁⁻¹ * s⁻¹)⁻¹ = y := by
        intro y hy
        have hss : s * s₁ ∈ H := Subgroup.mul_mem _ hsH hs₁H
        have hy' : (s * s₁)⁻¹ * y * (s * s₁) ∈ Pts a b := by
          have := Red.pts_conj (Subgroup.inv_mem _ hss) hy; rwa [inv_inv] at this
        have h1 := transl_comm hrule hrule₁ hsf' hs₁f hff hy'
        rw [show (s * s₁) * ((s * s₁)⁻¹ * y * (s * s₁)) * (s * s₁)⁻¹ = y by group] at h1
        calc (s₁ * s * s₁⁻¹ * s⁻¹) * y * (s₁ * s * s₁⁻¹ * s⁻¹)⁻¹ =
              (s₁ * s) * ((s * s₁)⁻¹ * y * (s * s₁)) * (s₁ * s)⁻¹ := by group
          _ = y := h1.symm
      exact ⟨mem_St.mpr (mul_inv_eq_iff_eq_mul.mp (hfixd a Red.a_pts)),
        mem_St.mpr (mul_inv_eq_iff_eq_mul.mp (hfixd b R.b_pts))⟩
    have hs₁2 : ∃ n : ℕ, s₁ ^ 2 ^ n = 1 := by
      obtain ⟨n, hn⟩ := hs2
      exact ⟨n, by rw [hs₁def, conj_pow, hn]; group⟩
    exact pgroup_pair hP2 hsH hs₁H hs2 hs₁2 hd
  have hT := bs_le R.syl hsH hpair
  obtain ⟨k, hk, hkb⟩ := R.conj
  have h1 := hT k⁻¹ (Subgroup.inv_mem _ hk)
  rw [inv_inv] at h1
  apply hsnP
  refine ⟨(hT 1 (Subgroup.one_mem _) |> fun h ↦ by simpa using h.1), ?_⟩
  rw [hkb]
  exact mem_St_conj.mpr h1.1

end Red

end Clq

/-! ## The three-point orbit -/

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

namespace Red

variable (R : Red S z e μ a b)
include R

/- In the case `e_a ∉ P`, `e_a` moves every point other than `a`. -/
lemma ea_moves (N : NC S z E e) (hμ : ∀ P Q : Subgroup G, P < Q → μ P < μ Q) {g : G}
    (hg : a = g * z * g⁻¹) (hVT : g * e * g⁻¹ ∉ St a ⊓ St b) {x : G} (hx : x ∈ Pts a b)
    (hxa : x ≠ a) : (g * e * g⁻¹) * x * (g * e * g⁻¹)⁻¹ = a * x := by
  have h1 := R.ep_moves N hμ hg hVT (h := 1) (Subgroup.one_mem _) hx (by
    rw [show (1 : G) * a * 1⁻¹ = a by group]
    exact fun h ↦ hxa (R.class_single N hμ hg hVT hx h))
  rwa [show ep e g 1 = g * e * g⁻¹ by unfold ep; group,
    show (1 : G) * a * 1⁻¹ = a by group] at h1

/- In the case `e_a ∉ P`, the points are `a`, `b`, `a b`. -/
lemma pts_three (N : NC S z E e) (hμ : ∀ P Q : Subgroup G, P < Q → μ P < μ Q) {g : G}
    (hg : a = g * z * g⁻¹) (hVT : g * e * g⁻¹ ∉ St a ⊓ St b) {c : G} (hc : c ∈ Pts a b) :
    c = a ∨ c = b ∨ c = a * b := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hca, hcb, hcab⟩ := hcon
  have hba : b ≠ a := Ne.symm R.ne
  -- `c b` is a point, different from `a`
  obtain ⟨h, hh, rfl⟩ := hc
  set c := h * a * h⁻¹ with hcdef
  have hcP : c ∈ Pts a b := ⟨h, hh, rfl⟩
  have hcbn : ¬ StOn S z e c b (St a ⊓ St b) := by
    intro hcl
    have h1 : StOn S z e a (h⁻¹ * b * h) (St a ⊓ St b) := by
      have := (StOn_conj_iff N (R.pts_Zc hcP) (R.pts_Zc R.b_pts) (Subgroup.inv_mem _ hh)).mpr hcl
      rwa [inv_inv, show h⁻¹ * (h * a * h⁻¹) * h = a by group] at this
    have h2 := R.class_single N hμ hg hVT
      (by have := Red.pts_conj (Subgroup.inv_mem _ hh) R.b_pts; rwa [inv_inv] at this) h1
    apply hcb
    calc c = h * a * h⁻¹ := rfl
      _ = h * (h⁻¹ * b * h) * h⁻¹ := by rw [h2]
      _ = b := by group
  have hm := R.ep_moves N hμ hg hVT hh R.b_pts hcbn
  have hcb' : c * b ∈ Pts a b := by
    rw [← hm]; exact Red.pts_conj (R.ep_norm N hg hh) R.b_pts
  have hcba : c * b ≠ a := by
    intro h1; apply hcab
    have hb2 := N.cen.Zc_sq (R.pts_Zc R.b_pts)
    calc c = c * b * b⁻¹ := by group
      _ = a * b := by rw [h1, inv_eq_of_mul_eq_one_left hb2]
  have m1 := R.ea_moves N hμ hg hVT hcb' hcba
  have m2 := R.ea_moves N hμ hg hVT hcP hca
  have m3 := R.ea_moves N hμ hg hVT R.b_pts hba
  have h4 : (g * e * g⁻¹) * (c * b) * (g * e * g⁻¹)⁻¹ = c * b := by
    calc (g * e * g⁻¹) * (c * b) * (g * e * g⁻¹)⁻¹ =
          ((g * e * g⁻¹) * c * (g * e * g⁻¹)⁻¹) * ((g * e * g⁻¹) * b * (g * e * g⁻¹)⁻¹) := by group
      _ = (a * c) * (a * b) := by rw [m2, m3]
      _ = (a * a) * c * b := by
          rw [show a * c * (a * b) = a * (c * a) * b by group, ← R.pts_comm Red.a_pts hcP]; group
      _ = c * b := by rw [N.cen.Zc_sq (R.pts_Zc Red.a_pts), one_mul]
  rw [m1] at h4
  exact N.cen.ne_one (R.pts_Zc Red.a_pts) (by
    calc a = a * (c * b) * (c * b)⁻¹ := by group
      _ = 1 := by rw [h4]; group)

end Red

end Clq

/-! ## The subgroup generated by the two points -/

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

namespace S3C

variable {ea eb : G} (C : S3C a b ea eb)
include C

/- Membership in `W = {1, a, b, a b}`. -/
def inW (a b w : G) : Prop := w = 1 ∨ w = a ∨ w = b ∨ w = a * b

omit C [Finite G] in
lemma inW_inv {w : G} (hw : inW a b w) (ha : a * a = 1) (hb : b * b = 1) (hab : a * b = b * a) :
    inW a b w⁻¹ := by
  unfold inW at hw ⊢
  rcases hw with h | h | h | h <;> rw [h]
  · left; simp
  · right; left; exact inv_eq_of_mul_eq_one_left ha
  · right; right; left; exact inv_eq_of_mul_eq_one_left hb
  · right; right; right
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_left ha, inv_eq_of_mul_eq_one_left hb, hab]

omit [Finite G] in
lemma inW_mul {w w' : G} (hw : inW a b w) (hw' : inW a b w') : inW a b (w * w') := by
  have ha := C.a2; have hb := C.b2; have hab := C.comm
  have e1 : a * (a * b) = b := by rw [← mul_assoc, ha, one_mul]
  have e2 : b * (a * b) = a := by rw [hab, ← mul_assoc, hb, one_mul]
  have e3 : a * b * a = b := by rw [hab, mul_assoc, ha, mul_one]
  have e4 : a * b * b = a := by rw [mul_assoc, hb, mul_one]
  have e5 : a * b * (a * b) = 1 := by
    rw [show a * b * (a * b) = a * (b * a) * b by group, ← hab,
      show a * (a * b) * b = (a * a) * (b * b) by group, ha, hb, one_mul]
  unfold inW at hw hw' ⊢
  have e6 : b * a = a * b := hab.symm
  rcases hw with h | h | h | h <;> rcases hw' with h' | h' | h' | h' <;> rw [h, h'] <;>
    simp only [one_mul, mul_one, ha, hb, e1, e2, e3, e4, e5, e6, true_or, or_true]

omit [Finite G] in
lemma a_ne_one : a ≠ 1 := by
  intro h
  have := C.mova
  rw [h, mul_one, one_mul, mul_inv_cancel] at this
  exact C.ne (h.trans this)

omit [Finite G] in
lemma b_ne_one : b ≠ 1 := by
  intro h
  have := C.movb
  rw [h, mul_one, mul_one, mul_inv_cancel] at this
  exact C.ne (this.symm.trans h.symm)

omit [Finite G] in
/- `W` meets `F = C_D(e_a e_b)` trivially. -/
lemma inW_F {w : G} (hw : inW a b w) (hk : w * (ea * eb) = (ea * eb) * w) : w = 1 := by
  have hfix : (ea * eb) * w * (ea * eb)⁻¹ = w := mul_inv_eq_iff_eq_mul.mpr hk.symm
  rcases hw with h | h | h | h <;> rw [h] at hfix ⊢
  · exfalso; rw [C.k_a] at hfix; exact C.ne hfix.symm
  · exfalso; rw [C.k_b] at hfix
    apply C.a_ne_one
    calc a = a * b * b⁻¹ := by group
      _ = 1 := by rw [hfix]; group
  · exfalso; rw [C.k_ab] at hfix
    apply C.b_ne_one
    calc b = a⁻¹ * (a * b) := by group
      _ = 1 := by rw [← hfix]; group

end S3C

end Clq

/-! ## Excluding a nontrivial action on the orbit -/

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

namespace Red

variable (R : Red S z e μ a b)
include R

/- The `S₃`-configuration of the frame in the case `e_a ∉ P`. -/
lemma s3c (N : NC S z E e) (hμ : ∀ P Q : Subgroup G, P < Q → μ P < μ Q) {g : G}
    (hg : a = g * z * g⁻¹) (hVT : g * e * g⁻¹ ∉ St a ⊓ St b) {k : G}
    (hk : k ∈ normalizer ((St a ⊓ St b : Subgroup G) : Set G)) (hkb : b = k * a * k⁻¹) :
    S3C a b (g * e * g⁻¹) (ep e g k) := by
  have hba : b ≠ a := Ne.symm R.ne
  refine ⟨R.comm, R.ne, N.cen.Zc_sq R.ha, N.cen.Zc_sq R.hb, N.ea_sq g, N.ep_sq g k, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · have := N.ea_mem g; rw [← hg] at this; exact mem_St.mp this
  · have := Red.ep_St N hg (h := k); rw [← hkb] at this; exact mem_St.mp this
  · intro y hy
    have h1 := N.conj_ea (g := g) (y := y) (by rw [← hg]; exact mem_St.mpr hy)
    rwa [← hg] at h1
  · intro y hy
    have hkg : (k * g) * z * (k * g)⁻¹ = b := by rw [hkb, hg]; group
    have h1 := N.conj_ea (g := k * g) (y := y) (by rw [hkg]; exact mem_St.mpr hy)
    rw [hkg] at h1
    exact h1
  · have h1 := R.ep_moves N hμ hg hVT hk Red.a_pts (by rw [← hkb]; exact fun h ↦ R.unst h.symm)
    rw [h1, ← hkb]; exact R.comm.symm
  · exact R.ea_moves N hμ hg hVT R.b_pts hba

/-- In a finite group with `NC S z E e`, for a reduced pair `a, b` with strictly increasing `μ`,
no conjugation can carry `z` to `a` and `e` outside `St a ⊓ St b`. -/
public theorem vtrans_false (N : NC S z E e) (hμ : ∀ P Q : Subgroup G, P < Q → μ P < μ Q) {g : G}
    (hg : a = g * z * g⁻¹) (hVT : g * e * g⁻¹ ∉ St a ⊓ St b) : False := by
  obtain ⟨k, hk, hkb⟩ := R.conj
  have C3 := R.s3c N hμ hg hVT hk hkb
  set ea := g * e * g⁻¹ with headef
  set eb := ep e g k with hebdef
  set P := St a ⊓ St b with hPdef
  set H := normalizer (P : Set G) with hHdef
  set T := St a ⊓ H with hTdef
  have hei : ea⁻¹ = ea := inv_eq_of_mul_eq_one_left C3.ea2
  have heaH : ea ∈ H := by
    have := R.ep_norm N hg (h := 1) (Subgroup.one_mem _)
    rwa [show ep e g 1 = ea by unfold ep; rw [headef]; group] at this
  have heaT : ea ∈ T := ⟨mem_St.mpr C3.eaa, heaH⟩
  -- elements of `T` lie in `P` or in `e_a P`
  have hTc : ∀ t ∈ T, t ∈ P ∨ ea * t ∈ P := by
    intro t ht
    have htb : t * b * t⁻¹ ∈ Pts a b := Red.pts_conj ht.2 R.b_pts
    have hta : t * a * t⁻¹ = a := mul_inv_eq_iff_eq_mul.mpr (mem_St.mp ht.1)
    have htba : t * b * t⁻¹ ≠ a := by
      intro h; apply R.ne
      have h3 : t⁻¹ * a * t = a := by conv_lhs => rw [← hta]
                                      group
      calc a = t⁻¹ * a * t := h3.symm
        _ = t⁻¹ * (t * b * t⁻¹) * t := by rw [h]
        _ = b := by group
    rcases R.pts_three N hμ hg hVT htb with h | h | h
    · exact absurd h htba
    · left; exact ⟨ht.1, mem_St.mpr (mul_inv_eq_iff_eq_mul.mp h)⟩
    · right
      refine ⟨mem_St.mpr ?_, mem_St.mpr ?_⟩
      · rw [commute_iff_eq, mul_assoc, mem_St.mp ht.1, ← mul_assoc, C3.eaa, mul_assoc]
      · have h2 : (ea * t) * b * (ea * t)⁻¹ = b := by
          calc (ea * t) * b * (ea * t)⁻¹ = ea * (t * b * t⁻¹) * ea⁻¹ := by group
            _ = ea * (a * b) * ea⁻¹ := by rw [h]
            _ = (ea * a * ea⁻¹) * (ea * b * ea⁻¹) := by group
            _ = a * (a * b) := by rw [C3.movb, mul_inv_eq_iff_eq_mul.mpr C3.eaa]
            _ = b := by rw [← mul_assoc, C3.a2, one_mul]
        exact mul_inv_eq_iff_eq_mul.mp h2
  have hsplit : ∀ p ∈ P, ∃ w, S3C.inW a b w ∧ (p * w) * (ea * eb) = (ea * eb) * (p * w) :=
    fun p hp ↦ C3.exists_F (Red.a_cen hp) (mem_St.mp hp.2)
  have hWc : ∀ w, S3C.inW a b w → ∀ p ∈ P, p * w = w * p := by
    intro w hw p hp
    unfold S3C.inW at hw
    rcases hw with h | h | h | h <;> rw [h]
    · group
    · exact Red.a_cen hp
    · exact mem_St.mp hp.2
    · rw [← mul_assoc, Red.a_cen hp, mul_assoc, mem_St.mp hp.2, mul_assoc]
  have hWP : ∀ w, S3C.inW a b w → w ∈ P := by
    intro w hw
    unfold S3C.inW at hw
    rcases hw with h | h | h | h <;> rw [h]
    · exact P.one_mem
    · exact R.a_mem
    · exact R.b_mem
    · exact P.mul_mem R.a_mem R.b_mem
  have hwinv : ∀ w, S3C.inW a b w → w⁻¹ = w := fun w hw ↦ by
    have := C3.inW_mul hw hw
    have h2 : w * w = 1 := by
      unfold S3C.inW at hw
      rcases hw with h | h | h | h <;> rw [h]
      · group
      · exact C3.a2
      · exact C3.b2
      · rw [show a * b * (a * b) = a * (b * a) * b by group, ← C3.comm,
          show a * (a * b) * b = (a * a) * (b * b) by group, C3.a2, C3.b2, one_mul]
    exact inv_eq_of_mul_eq_one_left h2
  have heaW : ∀ w, S3C.inW a b w → S3C.inW a b (ea * w * ea⁻¹) := by
    intro w hw
    unfold S3C.inW at hw ⊢
    rcases hw with h | h | h | h <;> rw [h]
    · left; group
    · right; left; exact mul_inv_eq_iff_eq_mul.mpr C3.eaa
    · right; right; right; exact C3.movb
    · right; right; left
      calc ea * (a * b) * ea⁻¹ = (ea * a * ea⁻¹) * (ea * b * ea⁻¹) := by group
        _ = a * (a * b) := by rw [mul_inv_eq_iff_eq_mul.mpr C3.eaa, C3.movb]
        _ = b := by rw [← mul_assoc, C3.a2, one_mul]
  -- `T` is a proper subgroup of `S_a`
  have hTlt : T < St a := by
    refine lt_of_le_of_ne inf_le_left fun h ↦ R.ne ?_
    have hall : ∀ s, s * a = a * s → s ∈ H := fun s hs ↦ by
      have : s ∈ T := by rw [h]; exact mem_St.mpr hs
      exact this.2
    have hP1 : P ≠ ⊥ := by
      intro hb
      have := R.a_mem
      rw [← hPdef, hb, Subgroup.mem_bot] at this
      exact N.cen.ne_one R.ha this
    have hka := N.cen.comm_of_normalize R.ha (T := P) hP1 (fun t ht ↦ Red.a_cen ht)
      (fun s hs t ht ↦ (Subgroup.mem_normalizer_iff.mp (hall s hs) t).mp ht)
      (k := k) (fun t ht ↦ (Subgroup.mem_normalizer_iff.mp hk t).mp ht)
    rw [hkb]; exact (mul_inv_eq_iff_eq_mul.mpr hka).symm
  obtain ⟨y, hy, hyT, hyn⟩ := PNilp.exists_nz (N.cen.isPGroup_cent R.ha) hTlt
  have hbT : b ∈ T := ⟨mem_St.mpr R.comm.symm, Subgroup.le_normalizer R.b_mem⟩
  have hbe : b * ea * b⁻¹ = ea * a := by
    have h1 : ea * b⁻¹ * ea⁻¹ = (a * b)⁻¹ := by rw [← C3.movb]; group
    have ha1 : a⁻¹ = a := inv_eq_of_mul_eq_one_left C3.a2
    calc b * ea * b⁻¹ = b * (ea * b⁻¹ * ea⁻¹) * ea := by group
      _ = b * (a * b)⁻¹ * ea := by rw [h1]
      _ = a⁻¹ * ea := by group
      _ = ea * a := by rw [ha1, C3.eaa]
  obtain ⟨y', hy', hy'T, hy'n, hy'e⟩ : ∃ y', y' ∈ St a ∧ y' ∉ T ∧ y' ∈ PNilp.nz T ∧
      y' * ea = ea * y' := by
    have hyc := N.conj_ea (g := g) (y := y) (by rw [← hg]; exact hy)
    rw [← hg] at hyc
    rcases hyc with h | h
    · exact ⟨y, hy, hyT, hyn, mul_inv_eq_iff_eq_mul.mp h⟩
    · refine ⟨y * b, (St a).mul_mem hy (mem_St.mpr R.comm.symm), fun h' ↦ hyT ?_,
        (PNilp.nz T).mul_mem hyn (Subgroup.le_normalizer hbT), ?_⟩
      · have := T.mul_mem h' (T.inv_mem hbT); rwa [mul_inv_cancel_right] at this
      · refine mul_inv_eq_iff_eq_mul.mp ?_
        calc (y * b) * ea * (y * b)⁻¹ = y * (b * ea * b⁻¹) * y⁻¹ := by group
          _ = y * (ea * a) * y⁻¹ := by rw [hbe]
          _ = (y * ea * y⁻¹) * (y * a * y⁻¹) := by group
          _ = ea * a * a := by rw [h, mul_inv_eq_iff_eq_mul.mpr (mem_St.mp hy)]
          _ = ea := by rw [mul_assoc, C3.a2, mul_one]
  set b' := y' * b * y'⁻¹ with hb'def
  have hb'T : b' ∈ T := (Subgroup.mem_normalizer_iff.mp hy'n b).mp hbT
  have hbne : ¬ (b * ea = ea * b) := by
    intro h
    have h1 := C3.movb
    rw [mul_inv_eq_iff_eq_mul.mpr h.symm] at h1
    exact C3.a_ne_one (by
      calc a = a * b * b⁻¹ := by group
        _ = 1 := by rw [← h1]; group)
  have hb'ne : ¬ (b' * ea = ea * b') := by
    intro h; apply hbne
    have hy'i : y'⁻¹ * ea = ea * y'⁻¹ := by
      calc y'⁻¹ * ea = y'⁻¹ * (ea * y') * y'⁻¹ := by group
        _ = y'⁻¹ * (y' * ea) * y'⁻¹ := by rw [hy'e]
        _ = ea * y'⁻¹ := by group
    have e1 : b * ea = y'⁻¹ * (b' * ea) * y' := by
      rw [hb'def]
      calc b * ea = y'⁻¹ * (y' * b * (y'⁻¹ * ea)) * y' := by rw [hy'i]; group
        _ = _ := by group
    have e2 : y'⁻¹ * (ea * b') * y' = ea * b := by
      rw [hb'def]
      calc y'⁻¹ * (ea * (y' * b * y'⁻¹)) * y' = y'⁻¹ * ((ea * y') * b * y'⁻¹) * y' := by group
        _ = y'⁻¹ * ((y' * ea) * b * y'⁻¹) * y' := by rw [hy'e]
        _ = ea * b := by group
    rw [e1, h, e2]
  have hb'2 : b' * b' = 1 := by
    rw [hb'def]
    calc y' * b * y'⁻¹ * (y' * b * y'⁻¹) = y' * (b * b) * y'⁻¹ := by group
      _ = 1 := by rw [C3.b2]; group
  have hfP : ∀ p ∈ P, ∀ w, S3C.inW a b w → p * w ∈ P := fun p hp w hw ↦ P.mul_mem hp (hWP w hw)
  have hfkey : ∀ p ∈ P, ∀ w, S3C.inW a b w → (p * w) * (ea * eb) = (ea * eb) * (p * w) →
      (p * w) * ea = ea * (p * w) :=
    fun p hp w hw hk ↦ C3.comm_F (Red.a_cen (hfP p hp w hw)) hk
  have hww : ∀ w, S3C.inW a b w → w * w = 1 := fun w hw ↦ by
    have := hwinv w hw
    calc w * w = w * w⁻¹ := by rw [this]
      _ = 1 := mul_inv_cancel w
  -- `b'` lies in `P`
  have hb'P : b' ∈ P := by
    rcases hTc b' hb'T with h | h
    · exact h
    · exfalso; apply hb'ne
      set q := ea * b' with hqdef
      obtain ⟨w, hw, hf⟩ := hsplit q h
      set f := q * w with hfdef
      have hqf : q = f * w := by rw [hfdef, mul_assoc, hww w hw, mul_one]
      have hfe : f * ea = ea * f := hfkey q h w hw hf
      have hb'q : b' = ea * q := by rw [hqdef, ← mul_assoc, C3.ea2, one_mul]
      have hfPP : f ∈ P := hfP q h w hw
      set w'' := ea * w * ea⁻¹ with hw''def
      have hw'' := heaW w hw
      have h2 : ea * q * ea⁻¹ = f * w'' := by
        rw [hqf, hw''def]
        calc ea * (f * w) * ea⁻¹ = (ea * f * ea⁻¹) * (ea * w * ea⁻¹) := by group
          _ = f * (ea * w * ea⁻¹) := by rw [mul_inv_eq_iff_eq_mul.mpr hfe.symm]
      have h1 : ea * q * ea⁻¹ * q = 1 := by
        have := hb'2
        rw [hb'q] at this
        calc ea * q * ea⁻¹ * q = ea * q * ea * q := by rw [hei]
          _ = 1 := by rw [← this]; group
      have h3 : f * f * (w'' * w) = 1 := by
        rw [h2, hqf] at h1
        calc f * f * (w'' * w) = f * (f * w'') * w := by group
          _ = f * (w'' * f) * w := by rw [hWc w'' hw'' f hfPP]
          _ = f * w'' * (f * w) := by group
          _ = 1 := h1
      have hff : (f * f) * (ea * eb) = (ea * eb) * (f * f) := by
        calc (f * f) * (ea * eb) = f * (f * (ea * eb)) := by group
          _ = f * ((ea * eb) * f) := by rw [hf]
          _ = (f * (ea * eb)) * f := by group
          _ = ((ea * eb) * f) * f := by rw [hf]
          _ = _ := by group
      have h4 : f * f = (w'' * w)⁻¹ := eq_inv_of_mul_eq_one_left h3
      have hW4 : S3C.inW a b (f * f) := by
        rw [h4]; exact S3C.inW_inv (C3.inW_mul hw'' hw) C3.a2 C3.b2 C3.comm
      have h5 : f * f = 1 := C3.inW_F hW4 hff
      have h6 : w'' = w := by
        rw [h5, one_mul] at h3
        calc w'' = w'' * w * w⁻¹ := by group
          _ = w := by rw [h3, one_mul, hwinv w hw]
      have h7 : ea * q * ea⁻¹ = q := by rw [h2, h6, hqf]
      rw [hb'q]
      calc ea * q * ea = ea * q * ea⁻¹ := by rw [hei]
        _ = q := h7
  -- `b' = f₁ w₁` with `f₁` central in `P`
  obtain ⟨w₁, hw₁, hf₁k⟩ := hsplit b' hb'P
  set f₁ := b' * w₁ with hf₁def
  have hb'f : b' = f₁ * w₁ := by rw [hf₁def, mul_assoc, hww w₁ hw₁, mul_one]
  have hf₁P : f₁ ∈ P := hfP b' hb'P w₁ hw₁
  have hf₁e : f₁ * ea = ea * f₁ := hfkey b' hb'P w₁ hw₁ hf₁k
  have hw₁ne : ea * w₁ * ea⁻¹ ≠ w₁ := by
    intro h; apply hb'ne
    have : ea * b' * ea⁻¹ = b' := by
      calc ea * b' * ea⁻¹ = (ea * f₁ * ea⁻¹) * (ea * w₁ * ea⁻¹) := by rw [hb'f]; group
        _ = f₁ * w₁ := by rw [mul_inv_eq_iff_eq_mul.mpr hf₁e.symm, h]
        _ = b' := hb'f.symm
    exact (mul_inv_eq_iff_eq_mul.mp this).symm
  have hw₁v : w₁ = b ∨ w₁ = a * b := by
    unfold S3C.inW at hw₁
    rcases hw₁ with h | h | h | h
    · exact absurd (by rw [h]; group) hw₁ne
    · exact absurd (by rw [h]; exact mul_inv_eq_iff_eq_mul.mpr C3.eaa) hw₁ne
    · exact Or.inl h
    · exact Or.inr h
  -- `y'` normalizes `P`, a contradiction
  apply hy'T
  refine ⟨hy', mem_nz_of_conj fun p hp ↦ ?_⟩
  have hpT : y' * p * y'⁻¹ ∈ T := (Subgroup.mem_normalizer_iff.mp hy'n p).mp
    ⟨mem_St.mpr (Red.a_cen hp), Subgroup.le_normalizer hp⟩
  set p' := y' * p * y'⁻¹ with hp'def
  have h1 : p' * b' = b' * p' := by
    have := mem_St.mp hp.2
    calc p' * b' = y' * (p * b) * y'⁻¹ := by rw [hp'def, hb'def]; group
      _ = y' * (b * p) * y'⁻¹ := by rw [this]
      _ = b' * p' := by rw [hp'def, hb'def]; group
  rcases hTc p' hpT with h | h
  · exact h
  · exfalso
    set q := ea * p' with hqdef
    have hp'q : p' = ea * q := by rw [hqdef, ← mul_assoc, C3.ea2, one_mul]
    obtain ⟨wq, hwq, hfq⟩ := hsplit q h
    set fq := q * wq with hfqdef
    have hfqP : fq ∈ P := hfP q h wq hwq
    have hqf : q = fq * wq := by rw [hfqdef, mul_assoc, hww wq hwq, mul_one]
    set f₂ := fq * f₁ * fq⁻¹ with hf₂def
    have hf₂P : f₂ ∈ P := P.mul_mem (P.mul_mem hfqP hf₁P) (P.inv_mem hfqP)
    have hfqk' : fq⁻¹ * (ea * eb) = (ea * eb) * fq⁻¹ := by
      calc fq⁻¹ * (ea * eb) = fq⁻¹ * ((ea * eb) * fq) * fq⁻¹ := by group
        _ = fq⁻¹ * (fq * (ea * eb)) * fq⁻¹ := by rw [hfq]
        _ = (ea * eb) * fq⁻¹ := by group
    have hf₂k : f₂ * (ea * eb) = (ea * eb) * f₂ := by
      calc f₂ * (ea * eb) = fq * f₁ * (fq⁻¹ * (ea * eb)) := by rw [hf₂def]; group
        _ = fq * f₁ * ((ea * eb) * fq⁻¹) := by rw [hfqk']
        _ = fq * (f₁ * (ea * eb)) * fq⁻¹ := by group
        _ = fq * ((ea * eb) * f₁) * fq⁻¹ := by rw [hf₁k]
        _ = (fq * (ea * eb)) * f₁ * fq⁻¹ := by group
        _ = ((ea * eb) * fq) * f₁ * fq⁻¹ := by rw [hfq]
        _ = (ea * eb) * f₂ := by rw [hf₂def]; group
    have hf₂e : f₂ * ea = ea * f₂ := C3.comm_F (Red.a_cen hf₂P) hf₂k
    have hqf₁ : q * f₁ * q⁻¹ = f₂ := by
      have := hWc wq hwq f₁ hf₁P
      rw [hqf, hf₂def]
      calc fq * wq * f₁ * (fq * wq)⁻¹ = fq * (wq * f₁) * wq⁻¹ * fq⁻¹ := by group
        _ = fq * (f₁ * wq) * wq⁻¹ * fq⁻¹ := by rw [this]
        _ = fq * f₁ * fq⁻¹ := by group
    have hqw₁ : q * w₁ * q⁻¹ = w₁ := mul_inv_eq_iff_eq_mul.mpr (hWc w₁ hw₁ q h)
    have h2 : p' * b' * p'⁻¹ = f₂ * (ea * w₁ * ea⁻¹) := by
      calc p' * b' * p'⁻¹ = ea * ((q * f₁ * q⁻¹) * (q * w₁ * q⁻¹)) * ea⁻¹ := by
            rw [hp'q, hb'f]; group
        _ = ea * (f₂ * w₁) * ea⁻¹ := by rw [hqf₁, hqw₁]
        _ = (ea * f₂ * ea⁻¹) * (ea * w₁ * ea⁻¹) := by group
        _ = f₂ * (ea * w₁ * ea⁻¹) := by rw [mul_inv_eq_iff_eq_mul.mpr hf₂e.symm]
    have h3 : p' * b' * p'⁻¹ = f₁ * w₁ := by rw [mul_inv_eq_iff_eq_mul.mpr h1, hb'f]
    rw [h3] at h2
    set d := f₁⁻¹ * f₂ with hddef
    have hdW : S3C.inW a b d := by
      have : d = w₁ * (ea * w₁ * ea⁻¹)⁻¹ := by
        rw [hddef]
        calc f₁⁻¹ * f₂ = f₁⁻¹ * (f₂ * (ea * w₁ * ea⁻¹)) * (ea * w₁ * ea⁻¹)⁻¹ := by group
          _ = f₁⁻¹ * (f₁ * w₁) * (ea * w₁ * ea⁻¹)⁻¹ := by rw [← h2]
          _ = _ := by group
      rw [this]
      exact C3.inW_mul hw₁ (S3C.inW_inv (heaW w₁ hw₁) C3.a2 C3.b2 C3.comm)
    have hf₁k' : f₁⁻¹ * (ea * eb) = (ea * eb) * f₁⁻¹ := by
      calc f₁⁻¹ * (ea * eb) = f₁⁻¹ * ((ea * eb) * f₁) * f₁⁻¹ := by group
        _ = f₁⁻¹ * (f₁ * (ea * eb)) * f₁⁻¹ := by rw [hf₁k]
        _ = (ea * eb) * f₁⁻¹ := by group
    have hdk : d * (ea * eb) = (ea * eb) * d := by
      calc d * (ea * eb) = f₁⁻¹ * (f₂ * (ea * eb)) := by rw [hddef]; group
        _ = f₁⁻¹ * ((ea * eb) * f₂) := by rw [hf₂k]
        _ = (f₁⁻¹ * (ea * eb)) * f₂ := by group
        _ = ((ea * eb) * f₁⁻¹) * f₂ := by rw [hf₁k']
        _ = (ea * eb) * d := by rw [hddef]; group
    have hd1 := C3.inW_F hdW hdk
    apply hw₁ne
    have h4 : f₂ = f₁ := by
      calc f₂ = f₁ * (f₁⁻¹ * f₂) := by group
        _ = f₁ := by rw [← hddef, hd1, mul_one]
    rw [h4] at h2
    exact (mul_left_cancel h2).symm

end Red

end Clq

/-! ## Stabilizers of stability classes -/

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

namespace Red

variable (R : Red S z e μ a b)
include R

/- The stabilizer in `N(P)` of the stability class of a point `c`. -/
def clStab (N : NC S z E e) {c : G} (hc : c ∈ Pts a b) : Subgroup G where
  carrier := {h | h ∈ normalizer ((St a ⊓ St b : Subgroup G) : Set G) ∧
    StOn S z e c (h * c * h⁻¹) (St a ⊓ St b)}
  one_mem' := ⟨Subgroup.one_mem _,
    by rw [show (1 : G) * c * 1⁻¹ = c by group]; exact fun _ _ ↦ Iff.rfl⟩
  mul_mem' := by
    rintro h h' ⟨hh, h1⟩ ⟨hh', h2⟩
    refine ⟨Subgroup.mul_mem _ hh hh', ?_⟩
    have hcZ := R.pts_Zc hc
    have h3 := (StOn_conj_iff N hcZ (R.pts_Zc (Red.pts_conj hh' hc)) hh).mpr h2
    rw [show h * (h' * c * h'⁻¹) * h⁻¹ = h * h' * c * (h * h')⁻¹ by group] at h3
    exact h1.trans h3
  inv_mem' := by
    rintro h ⟨hh, h1⟩
    refine ⟨Subgroup.inv_mem _ hh, ?_⟩
    have hcZ := R.pts_Zc hc
    have h2 := (StOn_conj_iff N (R.pts_Zc (Red.pts_conj (Subgroup.inv_mem _ hh) hc)) hcZ hh).mp
    rw [show h * (h⁻¹ * c * h⁻¹⁻¹) * h⁻¹ = c by group] at h2
    exact (h2 h1).symm

/- A `2`-element of `N(P)` fixing the class of `c` fixes a point of that class. -/
lemma fix_in_class (N : NC S z E e) {c : G} (hc : c ∈ Pts a b) {g : G}
    (hg : g ∈ R.clStab N hc) (hg2 : ∃ n : ℕ, g ^ 2 ^ n = 1) :
    ∃ d ∈ Pts a b, StOn S z e c d (St a ⊓ St b) ∧ g * d = d * g := by
  obtain ⟨h₀, hh₀, rfl⟩ := hc
  set H := normalizer ((St a ⊓ St b : Subgroup G) : Set G)
  set c := h₀ * a * h₀⁻¹ with hcdef
  have hc : c ∈ Pts a b := ⟨h₀, hh₀, rfl⟩
  set B := R.clStab N hc
  have hBH : B ≤ H := fun g hg ↦ hg.1
  -- the stabilizer of `c` is a maximal `2`-subgroup of `B`
  have hTc : MaxP H (cj h₀ (St a ⊓ H)) := R.syl.conjBy hh₀
  have hTcB : cj h₀ (St a ⊓ H) ≤ B := by
    intro t ht
    refine ⟨hTc.1 ht, ?_⟩
    rw [mem_cj] at ht
    have h1 : t * c * t⁻¹ = c := by
      have := mem_St.mp ht.1
      calc t * c * t⁻¹ = h₀ * ((h₀⁻¹ * t * h₀) * a * (h₀⁻¹ * t * h₀)⁻¹) * h₀⁻¹ := by
            rw [hcdef]; group
        _ = c := by rw [mul_inv_eq_iff_eq_mul.mpr this, hcdef]
    rw [h1]; exact fun _ _ ↦ Iff.rfl
  have hTcmax : MaxP B (cj h₀ (St a ⊓ H)) :=
    ⟨hTcB, hTc.2.1, fun R' hR' h1 h2 ↦ hTc.2.2 R' hR' h1 (h2.trans hBH)⟩
  obtain ⟨T', hT', hgT'⟩ := exists_maxP (H := B) (R := zpowers g)
    (isPGroup_zpowers (Classical.choose_spec hg2))
    (Subgroup.zpowers_le.mpr hg)
  obtain ⟨h, hh, rfl⟩ := hTcmax.conj hT'
  have hgT := hgT' (Subgroup.mem_zpowers g)
  rw [mem_cj, mem_cj] at hgT
  refine ⟨h * c * h⁻¹, Red.pts_conj (hBH hh) hc, hh.2, ?_⟩
  have h1 := mem_St.mp hgT.1
  calc g * (h * c * h⁻¹) = h * h₀ * ((h₀⁻¹ * (h⁻¹ * g * h) * h₀) * a) * h₀⁻¹ * h⁻¹ := by
        rw [hcdef]; group
    _ = h * h₀ * (a * (h₀⁻¹ * (h⁻¹ * g * h) * h₀)) * h₀⁻¹ * h⁻¹ := by rw [h1]
    _ = (h * c * h⁻¹) * g := by rw [hcdef]; group

end Red

end Clq

/-! ## Detection by the action on four-groups -/

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

namespace Red

variable (R : Red S z e μ a b)
include R

/- **Detection by the transported kernels.** -/
/-- In a finite group with `NC S z E e`, for a reduced pair `a, b` with strictly increasing `μ` and
`P = St a ⊓ St b`, any `g ∈ St a ⊓ N(P)` preserving kernel membership on `P` by conjugation for
every point of `Pts a b` lies in `P`. -/
public theorem key (N : NC S z E e) (hμ : ∀ P Q : Subgroup G, P < Q → μ P < μ Q) {g : G}
    (hgT : g ∈ St a ⊓ normalizer ((St a ⊓ St b : Subgroup G) : Set G))
    (hinv : ∀ c ∈ Pts a b, ∀ y ∈ St a ⊓ St b, inKa S z e c (g * y * g⁻¹) ↔ inKa S z e c y) :
    g ∈ St a ⊓ St b := by
  have hgH := hgT.2
  have hb := R.b_pts
  -- `g` fixes the class of `b`
  have hcl : g ∈ R.clStab N hb := by
    refine ⟨hgH, fun y hy ↦ ?_⟩
    have hy' : g⁻¹ * y * g ∈ St a ⊓ St b := by
      have := (Subgroup.mem_normalizer_iff.mp (Subgroup.inv_mem _ hgH) y).mp hy
      rwa [inv_inv] at this
    have h1 := (N.inKa_conj (x := g⁻¹ * y * g) (g := g) (R.pts_Zc hb))
    rw [show g * (g⁻¹ * y * g) * g⁻¹ = y by group] at h1
    rw [h1]
    have h2 := hinv b hb _ hy'
    rw [show g * (g⁻¹ * y * g) * g⁻¹ = y by group] at h2
    exact h2
  have hg2 : ∃ n : ℕ, g ^ 2 ^ n = 1 := N.cen.two_pow R.ha (mem_St.mp hgT.1)
  obtain ⟨d, hd, hbd, hgd⟩ := R.fix_in_class N hb hcl hg2
  have had : ¬ StOn S z e a d (St a ⊓ St b) := fun h ↦ R.unst (h.trans hbd.symm)
  have heq := R.inter_eq hμ Red.a_pts hd had
  rw [← heq]
  exact ⟨hgT.1, mem_St.mpr hgd⟩

end Red
end Clq

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

/-- In a finite group with `NC S z E e`, an element fixing `k * z * k⁻¹` lies in the kernel there
exactly when it commutes with `k * e * k⁻¹`. -/
public lemma NC.inKa_iff_comm (N : NC S z E e) {k y : G} (hy : y ∈ St (k * z * k⁻¹)) :
    inKa S z e (k * z * k⁻¹) y ↔ y * (k * e * k⁻¹) = (k * e * k⁻¹) * y := by
  rw [N.inKa_iff rfl, mem_K]
  have hs : k⁻¹ * y * k ∈ S := N.cen.mem_St_iff.mp hy
  constructor
  · rintro ⟨-, h⟩
    calc y * (k * e * k⁻¹) = k * ((k⁻¹ * y * k) * e) * k⁻¹ := by group
      _ = k * (e * (k⁻¹ * y * k)) * k⁻¹ := by rw [h]
      _ = _ := by group
  · intro h
    refine ⟨hs, ?_⟩
    calc k⁻¹ * y * k * e = k⁻¹ * (y * (k * e * k⁻¹)) * k := by group
      _ = k⁻¹ * ((k * e * k⁻¹) * y) * k := by rw [h]
      _ = e * (k⁻¹ * y * k) := by group

/-- In a finite group with `NC S z E e`, conjugation by an element fixing `c ∈ conjugatesOf z`
preserves kernel membership at `c` in both directions. -/
public lemma NC.inKa_conj_mem (N : NC S z E e) {c g y : G} (hc : c ∈ conjugatesOf z)
    (hg : g ∈ St c) :
    inKa S z e c (g * y * g⁻¹) ↔ inKa S z e c y := by
  obtain ⟨h, rfl⟩ := isConj_iff.mp hc
  rw [N.inKa_iff rfl, N.inKa_iff rfl]
  have hs : h⁻¹ * g * h ∈ S := N.cen.mem_St_iff.mp hg
  constructor
  · intro hk
    have := N.K_conj (S.inv_mem hs) hk
    rwa [show (h⁻¹ * g * h)⁻¹ * (h⁻¹ * (g * y * g⁻¹) * h) * (h⁻¹ * g * h)⁻¹⁻¹ = h⁻¹ * y * h by
      group] at this
  · intro hk
    have := N.K_conj hs hk
    rwa [show h⁻¹ * g * h * (h⁻¹ * y * h) * (h⁻¹ * g * h)⁻¹ = h⁻¹ * (g * y * g⁻¹) * h by group]
      at this

end Clq

open Subgroup

namespace Clq

variable {G : Type} [Group G] [Finite G] {S : Sylow 2 G} {z : G} {E : Subgroup G} {e : G}
variable {μ : Subgroup G → ℕ} {a b : G}

end Clq

end NilpotentMaximal.Internal
