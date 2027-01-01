/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Singer's cyclic difference-set theorem, via the classical projective-plane
argument: a 2-dimensional subspace of a degree-3 field extension picks out a
`(q + 1)`-element difference set in `ZMod (q ^ 2 + q + 1)`.
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Algebra.Subalgebra.IsSimpleOrder
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.RingTheory.SimpleRing.Basic

/-!
# Singer's cyclic difference-set theorem

Source: Harri Haanpää, *Minimum Sum and Difference Covers of Abelian Groups*,
Journal of Integer Sequences 7 (2004), Article 04.2.6,
<https://cs.uwaterloo.ca/journals/JIS/VOL7/Haanpaa/haanpaa.tex>,
difference-set definition and Singer prime-power construction, lines 209–215.

For `q` a prime power, there is a `(q + 1)`-element subset `D` of the cyclic
group `ZMod (q ^ 2 + q + 1)` in which every nonzero element is uniquely an
ordered difference of two members of `D`, via the classical projective-plane
argument over the degree-3 extension of the field with `q` elements.
-/

namespace MetaMathlibExt

section SingerPrivate

variable {K L : Type*} [Field K] [Field L] [Fintype K] [Fintype L] [Algebra K L]

omit [Algebra K L] in
/-- A finite field has at least two elements. -/
private lemma sgN2_two_le {q : ℕ} (hqK : Fintype.card K = q) : 2 ≤ q := by
  classical
  have h := Fintype.one_lt_card (α := K)
  omega

/-- The degree-3 extension has `q ^ 3` elements. -/
private lemma sgN2_cardL {q : ℕ} (hqK : Fintype.card K = q)
    (hfr : Module.finrank K L = 3) : Fintype.card L = q ^ 3 := by
  classical
  have h := Module.card_eq_pow_finrank (K := K) (V := L)
  rw [hfr, hqK] at h
  exact h

omit [Algebra K L] in
/-- The unit group of `K` has one fewer element than `K`. -/
private lemma sgN2_cardKu {q : ℕ} [DecidableEq K] (hqK : Fintype.card K = q) :
    Fintype.card Kˣ + 1 = q := by
  classical
  have h := Fintype.card_eq_card_units_add_one K
  omega

omit [Algebra K L] in
/-- `|Kˣ| * N = |Lˣ|` where `N = q ^ 2 + q + 1`. -/
private lemma sgN2_mul {q : ℕ} [DecidableEq K] [DecidableEq L]
    (hqK : Fintype.card K = q) (hcardL : Fintype.card L = q ^ 3) :
    Fintype.card Kˣ * (q ^ 2 + q + 1) = Fintype.card Lˣ := by
  classical
  have hK := sgN2_cardKu hqK
  have hL : Fintype.card Lˣ + 1 = q ^ 3 := by
    have h := Fintype.card_eq_card_units_add_one L
    omega
  have hq : q = Fintype.card Kˣ + 1 := by omega
  have key : Fintype.card Kˣ * (q ^ 2 + q + 1) + 1 = q ^ 3 := by rw [hq]; ring
  omega

omit [Fintype L] in
omit [Algebra K L] in
/-- Every nonzero element of `L` is a natural-number power of the generator. -/
private lemma sgN3 [Finite L] (g : Lˣ) (hg : ∀ x : Lˣ, x ∈ Subgroup.zpowers g) :
    ∀ y : L, y ≠ 0 → ∃ k : ℕ, (g : L) ^ k = y := by
  classical
  intro y hy
  have hmem := hg (Units.mk0 y hy)
  rw [← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff] at hmem
  obtain ⟨k, hk⟩ := hmem
  refine ⟨k, ?_⟩
  have hcongr := congrArg Units.val hk
  rw [Units.val_pow_eq_pow_val, Units.val_mk0] at hcongr
  exact hcongr

omit [Fintype L] in
/-- `γ ^ k` lies in `K` iff `N` divides `k`. -/
private lemma sgN4 {q : ℕ} [Finite L]
    (hqK : Fintype.card K = q) (hfr : Module.finrank K L = 3)
    (g : Lˣ) (hg : ∀ x : Lˣ, x ∈ Subgroup.zpowers g) (k : ℕ) :
    (g : L) ^ k ∈ Set.range (algebraMap K L) ↔ (q ^ 2 + q + 1) ∣ k := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have hmul := sgN2_mul hqK (sgN2_cardL hqK hfr)
  let e : Kˣ →* Lˣ := Units.map (algebraMap K L)
  have he : Function.Injective e := Units.map_injective (algebraMap K L).injective
  have hindex : e.range.index = q ^ 2 + q + 1 := by
    have h := e.range.card_mul_index
    rw [← Nat.card_congr (MonoidHom.ofInjective he).toEquiv, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, ← hmul] at h
    exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos h
  have hord : q ^ 2 + q + 1 ∣ orderOf g := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ← hmul]
    exact dvd_mul_left _ _
  have hmem : (g : L) ^ k ∈ Set.range (algebraMap K L) ↔ g ^ k ∈ e.range := by
    constructor
    · rintro ⟨c, hc⟩
      have hc0 : c ≠ 0 := by
        rintro rfl
        exact pow_ne_zero k g.ne_zero (hc.symm.trans (map_zero _))
      exact ⟨Units.mk0 c hc0, Units.ext hc⟩
    · rintro ⟨c, hc⟩
      exact ⟨c, congrArg Units.val hc⟩
  rw [hmem, ← Subgroup.zpowers_le, IsCyclic.subgroup_le_iff_index_dvd, hindex, ← zpow_natCast,
    Subgroup.index_zpowers_zpow ((Subgroup.eq_top_iff' _).mpr hg), Int.gcd_natCast_natCast,
    Nat.dvd_gcd_iff, and_iff_left hord]

omit [Fintype L] in
/-- Let `K` be a field with `q` elements and `L` a finite field extending `K` with degree 3.
If `g` generates `Lˣ`, then for each `k : ℕ` there is a unit `c : Kˣ` whose image in `L`
times `g ^ (k % N)` equals `g ^ k`, where `N = q ^ 2 + q + 1`. -/
private lemma pow_eq_algebraMap_unit_mul_pow_mod {q : ℕ} [Finite L]
    (hqK : Fintype.card K = q) (hfr : Module.finrank K L = 3)
    (g : Lˣ) (hg : ∀ x : Lˣ, x ∈ Subgroup.zpowers g) (k : ℕ) :
    ∃ c : Kˣ, (g : L) ^ k = algebraMap K L (c : K) * (g : L) ^ (k % (q ^ 2 + q + 1)) := by
  obtain ⟨c, hc⟩ := (sgN4 hqK hfr g hg ((q ^ 2 + q + 1) * (k / (q ^ 2 + q + 1)))).mpr
    (dvd_mul_right _ _)
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc
    exact pow_ne_zero _ (Units.ne_zero g) hc.symm
  refine ⟨Units.mk0 c hc0, ?_⟩
  rw [Units.val_mk0, hc, ← pow_add, Nat.div_add_mod]

omit [Fintype L] in
/-- Membership of `γ ^ k` in `W` depends only on `k % N`. -/
private lemma sgN5 {q : ℕ} [Finite L]
    (hqK : Fintype.card K = q) (hfr : Module.finrank K L = 3)
    (g : Lˣ) (hg : ∀ x : Lˣ, x ∈ Subgroup.zpowers g)
    (W : Submodule K L) (k : ℕ) :
    (g : L) ^ k ∈ W ↔ (g : L) ^ (k % (q ^ 2 + q + 1)) ∈ W := by
  classical
  obtain ⟨c, hdecomp⟩ := pow_eq_algebraMap_unit_mul_pow_mod hqK hfr g hg k
  rw [hdecomp, ← Algebra.smul_def]
  exact Submodule.smul_mem_iff W c.ne_zero

omit [Fintype L] in
/-- Corollary: shifting the exponent by `x.val` matches addition in `ZMod N`. -/
private lemma sgN5cor {q : ℕ} [Finite L]
    (hqK : Fintype.card K = q) (hfr : Module.finrank K L = 3)
    (g : Lˣ) (hg : ∀ x : Lˣ, x ∈ Subgroup.zpowers g)
    (W : Submodule K L) (i x : ZMod (q ^ 2 + q + 1)) :
    (g : L) ^ ((i + x).val) ∈ W ↔ (g : L) ^ (x.val + i.val) ∈ W := by
  classical
  have : NeZero (q ^ 2 + q + 1) := ⟨by positivity⟩
  have hmod : (x.val + i.val) % (q ^ 2 + q + 1) = (i + x).val := by
    rw [add_comm x.val i.val, ← ZMod.val_add]
  have h2 := sgN5 hqK hfr g hg W (x.val + i.val)
  rw [hmod] at h2
  exact h2.symm

omit [Fintype K] [Fintype L] in
/-- The trace of `W` in `ZMod N`: indices `i` with `γ ^ i.val ∈ W`. -/
private noncomputable def sgT (q : ℕ) (g : Lˣ) (W : Submodule K L) :
    Finset (ZMod (q ^ 2 + q + 1)) :=
  @Finset.filter _ (fun i => (g : L) ^ i.val ∈ W) (Classical.decPred _) Finset.univ

omit [Fintype K] in
/-- The elements of `L` lying in `W`, as a finset. -/
private noncomputable def sgC (W : Submodule K L) : Finset L :=
  @Finset.filter _ (fun y => y ∈ W) (Classical.decPred _) Finset.univ

omit [Fintype K] [Fintype L] in
/-- Membership in the trace unfolds. -/
private lemma sgTmem {q : ℕ} (g : Lˣ) (W : Submodule K L) :
    ∀ i : ZMod (q ^ 2 + q + 1), i ∈ sgT q g W ↔ (g : L) ^ i.val ∈ W := by
  intro i
  simp only [sgT, Finset.mem_filter, Finset.mem_univ, true_and]

omit [Fintype K] in
/-- Membership in the element finset unfolds. -/
private lemma sgCmem (W : Submodule K L) :
    ∀ y : L, y ∈ sgC W ↔ y ∈ W := by
  intro y
  simp only [sgC, Finset.mem_filter, Finset.mem_univ, true_and]


omit [Fintype L] in
/-- Injectivity core for the counting map: agreement of two values with ordered
exponents forces equality of indices and scalars. -/
private lemma sgPsiCore {q : ℕ} [Finite L]
    (hqK : Fintype.card K = q) (hfr : Module.finrank K L = 3)
    (g : Lˣ) (hg : ∀ x : Lˣ, x ∈ Subgroup.zpowers g)
    (i j : ZMod (q ^ 2 + q + 1)) (c d : Kˣ)
    (h : algebraMap K L (c : K) * (g : L) ^ i.val
      = algebraMap K L (d : K) * (g : L) ^ j.val)
    (hle : i.val ≤ j.val) : i = j ∧ c = d := by
  have hd : algebraMap K L (d : K) ≠ 0 := by simp
  have hmem : (g : L) ^ (j.val - i.val) ∈ Set.range (algebraMap K L) := by
    refine ⟨c / d, ?_⟩
    rw [map_div₀, div_eq_iff hd]
    refine mul_right_cancel₀ (pow_ne_zero i.val g.ne_zero) ?_
    rw [h, mul_right_comm, ← pow_add, Nat.sub_add_cancel hle, mul_comm]
  have hsub := Nat.eq_zero_of_dvd_of_lt ((sgN4 hqK hfr g hg _).mp hmem)
    ((Nat.sub_le _ _).trans_lt (ZMod.val_lt j))
  obtain rfl : i = j := ZMod.val_injective _ (by omega)
  exact ⟨rfl, Units.ext ((algebraMap K L).injective
    (mul_right_cancel₀ (pow_ne_zero _ g.ne_zero) h))⟩

/-- The trace times `Kˣ`, plus zero, counts the elements of `W`. -/
private lemma sgN6count {q : ℕ} [DecidableEq K] [Finite L]
    (hqK : Fintype.card K = q) (hfr : Module.finrank K L = 3)
    (g : Lˣ) (hg : ∀ x : Lˣ, x ∈ Subgroup.zpowers g)
    (W : Submodule K L) :
    (sgT q g W).card * Fintype.card Kˣ + 1 = (sgC W).card := by
  classical
  have halg_inj : Function.Injective (algebraMap K L) := RingHom.injective _
  have hg0 : (g : L) ≠ 0 := Units.ne_zero g
  have hcA : ∀ c : Kˣ, algebraMap K L (c : K) ≠ 0 := by
    intro c hz
    exact Units.ne_zero c (halg_inj (by rw [hz, map_zero]))
  have hPsiinj : Function.Injective
      (fun p : ZMod (q ^ 2 + q + 1) × Kˣ =>
        algebraMap K L (p.2 : K) * (g : L) ^ p.1.val) := by
    intro ⟨i, c⟩ ⟨j, d⟩ h
    dsimp only at h
    rcases le_total i.val j.val with hle | hle
    · obtain ⟨hij, hcd⟩ := sgPsiCore hqK hfr g hg i j c d h hle
      exact Prod.ext hij hcd
    · obtain ⟨hji, hdc⟩ := sgPsiCore hqK hfr g hg j i d c h.symm hle
      exact Prod.ext hji.symm hdc.symm
  have himg : Finset.image
      (fun p : ZMod (q ^ 2 + q + 1) × Kˣ =>
        algebraMap K L (p.2 : K) * (g : L) ^ p.1.val)
      (sgT q g W ×ˢ Finset.univ) = (sgC W).erase 0 := by
    ext y
    rw [Finset.mem_image]
    constructor
    · rintro ⟨⟨i, c⟩, hprod, rfl⟩
      rw [Finset.mem_product] at hprod
      have hiT : i ∈ sgT q g W := hprod.1
      rw [sgTmem g W i] at hiT
      rw [Finset.mem_erase]
      refine ⟨?_, ?_⟩
      · change algebraMap K L (c : K) * (g : L) ^ i.val ≠ 0
        exact mul_ne_zero (hcA c) (pow_ne_zero _ hg0)
      · rw [sgCmem W _]
        change algebraMap K L (c : K) * (g : L) ^ i.val ∈ W
        rw [← Algebra.smul_def]
        exact W.smul_mem _ hiT
    · intro hy
      rw [Finset.mem_erase] at hy
      rw [sgCmem W y] at hy
      obtain ⟨hy0, hyW⟩ := hy
      obtain ⟨k, hk⟩ := sgN3 g hg y hy0
      have hyWk : (g : L) ^ k ∈ W := hk ▸ hyW
      have hmod : (k : ZMod (q ^ 2 + q + 1)).val = k % (q ^ 2 + q + 1) :=
        ZMod.val_natCast _ _
      have hTW : (k : ZMod (q ^ 2 + q + 1)) ∈ sgT q g W := by
        rw [sgTmem g W _, hmod]
        exact (sgN5 hqK hfr g hg W k).mp hyWk
      obtain ⟨c, hdecomp⟩ := pow_eq_algebraMap_unit_mul_pow_mod hqK hfr g hg k
      refine ⟨⟨(k : ZMod (q ^ 2 + q + 1)), c⟩,
        Finset.mem_product.mpr ⟨hTW, Finset.mem_univ _⟩, ?_⟩
      change algebraMap K L (c : K) * (g : L) ^ ((k : ZMod (q ^ 2 + q + 1)).val) = y
      rw [hmod, ← hdecomp, hk]
  have hcard_img : (Finset.image
      (fun p : ZMod (q ^ 2 + q + 1) × Kˣ =>
        algebraMap K L (p.2 : K) * (g : L) ^ p.1.val)
      (sgT q g W ×ˢ Finset.univ)).card
      = (sgT q g W).card * Fintype.card Kˣ := by
    rw [Finset.card_image_of_injective _ hPsiinj, Finset.card_product,
      Finset.card_univ]
  have h0mem : (0 : L) ∈ sgC W := by
    rw [sgCmem W _]
    exact W.zero_mem
  have hfin : (sgT q g W).card * Fintype.card Kˣ = ((sgC W).erase 0).card := by
    rw [← hcard_img, himg]
  rw [Finset.card_erase_of_mem h0mem] at hfin
  have hCpos : 0 < (sgC W).card := Finset.card_pos.mpr ⟨0, h0mem⟩
  omega

/-- The element finset has `q ^ finrank` elements. -/
private lemma sgN6card {q : ℕ} [Finite L]
    (hqK : Fintype.card K = q) (W : Submodule K L) :
    (sgC W).card = q ^ Module.finrank K ↥W := by
  classical
  have h2 : (sgC W).card = Fintype.card ↥W := by
    unfold sgC
    rw [← Fintype.card_subtype]
  have h3 := Module.card_eq_pow_finrank (K := K) (V := ↥W)
  rw [hqK] at h3
  rw [h2, h3]

omit [Fintype L] in
/-- A 2-dimensional subspace and its trace of size `q + 1`. -/
private lemma sgN7 {q : ℕ} [Finite L]
    (hqK : Fintype.card K = q) (hfr : Module.finrank K L = 3)
    (g : Lˣ) (hg : ∀ x : Lˣ, x ∈ Subgroup.zpowers g) :
    ∃ H : Submodule K L, Module.finrank K ↥H = 2 ∧ (sgT q g H).card = q + 1 := by
  classical
  have : Fintype L := Fintype.ofFinite L
  let b := Module.finBasisOfFinrankEq K L hfr
  let f : Fin 2 → Fin 3 := fun i => ⟨i.val, by have h := i.isLt; omega⟩
  have hf : Function.Injective f := by
    intro a c hab
    have h2 : (f a).val = (f c).val := congrArg Fin.val hab
    exact Fin.ext h2
  have hli : LinearIndependent K (b ∘ f) := b.linearIndependent.comp f hf
  have hfr2 : Module.finrank K ↥(Submodule.span K (Set.range (b ∘ f))) = 2 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨Submodule.span K (Set.range (b ∘ f)), hfr2, ?_⟩
  set H : Submodule K L := Submodule.span K (Set.range (b ∘ f))
  have hcount := sgN6count hqK hfr g hg H
  have hcard := sgN6card hqK H
  have hK := sgN2_cardKu hqK
  have h2le := sgN2_two_le hqK
  rw [hfr2] at hcard
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hmK : Fintype.card Kˣ = m := by omega
  rw [hmK] at hcount
  have hexpand : (m + 1) ^ 2 = m * (m + 2) + 1 := by ring
  have key : (sgT (m + 1) g H).card * m = m * (m + 2) := by omega
  rw [mul_comm m (m + 2)] at key
  have hmpos : 0 < m := by omega
  have hTeq : (sgT (m + 1) g H).card = m + 2 :=
    Nat.eq_of_mul_eq_mul_right hmpos key
  omega

omit [Fintype L] in
/-- The translate of `H` by a nonzero exponent differs from `H`. -/
private lemma sgN8 {q : ℕ} [Finite L]
    (hqK : Fintype.card K = q) (hfr : Module.finrank K L = 3)
    (g : Lˣ) (hg : ∀ x : Lˣ, x ∈ Subgroup.zpowers g)
    (H : Submodule K L) (hHfr : Module.finrank K ↥H = 2)
    (x : ZMod (q ^ 2 + q + 1)) (hx : x ≠ 0) :
    H.comap (LinearMap.mulLeft K ((g : L) ^ x.val)) ≠ H := by
  intro hcon
  have hu : (g : L) ^ x.val ∉ (⊥ : Subalgebra K L) := by
    rw [Algebra.mem_bot, sgN4 hqK hfr g hg]
    exact fun h => hx ((ZMod.val_eq_zero x).mp (Nat.eq_zero_of_dvd_of_lt h (ZMod.val_lt x)))
  have := Subalgebra.isSimpleOrder_of_finrank_prime K L (hfr ▸ Nat.prime_three)
  have htop : Algebra.adjoin K {(g : L) ^ x.val} = ⊤ := (eq_bot_or_eq_top _).resolve_left
    fun h => hu (h ▸ Algebra.self_mem_adjoin_singleton K _)
  have hstab (z : L) : ∀ y ∈ H, z * y ∈ H := by
    have hz : z ∈ Algebra.adjoin K {(g : L) ^ x.val} := htop ▸ Algebra.mem_top
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      rw [Set.mem_singleton_iff.mp hz]
      exact hcon.ge
    | algebraMap c => exact fun y hy => Algebra.smul_def c y ▸ H.smul_mem c hy
    | add a b _ _ ha hb => exact fun y hy => add_mul a b y ▸ H.add_mem (ha y hy) (hb y hy)
    | mul a b _ _ ha hb => exact fun y hy => mul_assoc a b y ▸ ha _ (hb y hy)
  obtain ⟨y, hy, hy0⟩ := H.exists_mem_ne_zero_of_ne_bot (by rintro rfl; simp at hHfr)
  have hH : H = ⊤ := Submodule.eq_top_iff'.mpr fun z => by
    simpa [hy0] using hstab (z * y⁻¹) y hy
  rw [hH, finrank_top, hfr] at hHfr
  omega

omit [Fintype K] in
omit [Fintype L] in
/-- The translate has the same rank as `H`. -/
private lemma sgN9fin (H : Submodule K L) (u : L) (hu : u ≠ 0) :
    Module.finrank K ↥(H.comap (LinearMap.mulLeft K u))
      = Module.finrank K ↥H := by
  change Module.finrank K
    ↥(H.comap (Units.mulLeftLinearEquiv K L (Units.mk0 u hu)).toLinearMap) = _
  rw [Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

omit [Fintype L] in
/-- The intersection of `H` with its nonzero translate is a point. -/
private lemma sgN9 {q : ℕ} [Finite L]
    (hqK : Fintype.card K = q) (hfr : Module.finrank K L = 3)
    (g : Lˣ) (hg : ∀ x : Lˣ, x ∈ Subgroup.zpowers g)
    (H : Submodule K L) (hHfr : Module.finrank K ↥H = 2)
    (x : ZMod (q ^ 2 + q + 1)) (hx : x ≠ 0) :
    Module.finrank K ↥(H ⊓ H.comap (LinearMap.mulLeft K ((g : L) ^ x.val))) = 1 := by
  have hfr' := (sgN9fin H _ (pow_ne_zero x.val g.ne_zero)).trans hHfr
  have hlt := Submodule.finrank_lt_finrank_of_lt (inf_lt_left.mpr fun hle =>
    sgN8 hqK hfr g hg H hHfr x hx
      (Submodule.eq_of_le_of_finrank_eq hle (hHfr.trans hfr'.symm)).symm)
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq H
    (H.comap (LinearMap.mulLeft K ((g : L) ^ x.val)))
  have hle := Submodule.finrank_le (H ⊔ H.comap (LinearMap.mulLeft K ((g : L) ^ x.val)))
  omega

omit [Fintype L] in
/-- Unique translate landing back in the trace. -/
private lemma sgN10 {q : ℕ} [Finite L]
    (hqK : Fintype.card K = q) (hfr : Module.finrank K L = 3)
    (g : Lˣ) (hg : ∀ x : Lˣ, x ∈ Subgroup.zpowers g)
    (H : Submodule K L) (hHfr : Module.finrank K ↥H = 2)
    (x : ZMod (q ^ 2 + q + 1)) (hx : x ≠ 0) :
    ∃! b : ZMod (q ^ 2 + q + 1), b ∈ sgT q g H ∧ b + x ∈ sgT q g H := by
  classical
  have : Fintype L := Fintype.ofFinite L
  have hchar : ∀ i : ZMod (q ^ 2 + q + 1),
      i ∈ sgT q g (H ⊓ H.comap (LinearMap.mulLeft K ((g : L) ^ x.val))) ↔
        (i ∈ sgT q g H ∧ i + x ∈ sgT q g H) := by
    intro i
    rw [sgTmem g _ i, Submodule.mem_inf, sgTmem g H i]
    constructor
    · rintro ⟨hiH, hiH'⟩
      refine ⟨hiH, ?_⟩
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply] at hiH'
      have hpow : (g : L) ^ x.val * (g : L) ^ i.val = (g : L) ^ (x.val + i.val) :=
        (pow_add _ _ _).symm
      rw [hpow] at hiH'
      exact (sgTmem g H (i + x)).mpr ((sgN5cor hqK hfr g hg H i x).mpr hiH')
    · rintro ⟨hiH, hiHx⟩
      refine ⟨hiH, ?_⟩
      rw [Submodule.mem_comap, LinearMap.mulLeft_apply]
      have hmem := (sgTmem g H (i + x)).mp hiHx
      have hmem2 := (sgN5cor hqK hfr g hg H i x).mp hmem
      have hpow : (g : L) ^ (x.val + i.val)
          = (g : L) ^ x.val * (g : L) ^ i.val := pow_add _ _ _
      rw [hpow] at hmem2
      exact hmem2
  have hWfr :
      Module.finrank K ↥(H ⊓ H.comap (LinearMap.mulLeft K ((g : L) ^ x.val))) = 1 :=
    sgN9 hqK hfr g hg H hHfr x hx
  have hcount :=
    sgN6count hqK hfr g hg (H ⊓ H.comap (LinearMap.mulLeft K ((g : L) ^ x.val)))
  have hcard :=
    sgN6card hqK (H ⊓ H.comap (LinearMap.mulLeft K ((g : L) ^ x.val)))
  have hK := sgN2_cardKu hqK
  rw [hWfr, pow_one] at hcard
  have hm0 : Fintype.card Kˣ ≠ 0 := by
    have h2 := sgN2_two_le hqK
    omega
  have hT1 : (sgT q g (H ⊓ H.comap (LinearMap.mulLeft K ((g : L) ^ x.val)))).card
      = 1 := by
    have key : (sgT q g (H ⊓ H.comap (LinearMap.mulLeft K ((g : L) ^ x.val)))).card
        * Fintype.card Kˣ = 1 * Fintype.card Kˣ := by
      rw [one_mul]
      omega
    exact mul_right_cancel₀ hm0 key
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hT1
  have hmem : b ∈ sgT q g (H ⊓ H.comap (LinearMap.mulLeft K ((g : L) ^ x.val))) := by
    rw [hb]
    exact Finset.mem_singleton_self b
  obtain ⟨hbH, hbxH⟩ := (hchar b).mp hmem
  refine ⟨b, ⟨hbH, hbxH⟩, ?_⟩
  intro c hc
  have hcW : c ∈ sgT q g (H ⊓ H.comap (LinearMap.mulLeft K ((g : L) ^ x.val))) :=
    (hchar c).mpr hc
  rw [hb] at hcW
  exact Finset.mem_singleton.mp hcW

omit [Fintype L] in
/-- Core: the trace of a plane is the wanted difference set. -/
private theorem sgCore {q : ℕ} [Finite L]
    (hqK : Fintype.card K = q) (hfr : Module.finrank K L = 3) :
    ∃ D : Finset (ZMod (q ^ 2 + q + 1)), D.card = q + 1 ∧
      ∀ x : ZMod (q ^ 2 + q + 1), x ≠ 0 →
        ∃! ab : D × D, (ab.1 : ZMod (q ^ 2 + q + 1)) -
          (ab.2 : ZMod (q ^ 2 + q + 1)) = x := by
  classical
  have : Fintype L := Fintype.ofFinite L
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
  obtain ⟨H, hHfr, hHcard⟩ := sgN7 hqK hfr g hg
  refine ⟨sgT q g H, hHcard, ?_⟩
  intro x hx
  obtain ⟨b, hbmem, hbuniq⟩ := sgN10 hqK hfr g hg H hHfr x hx
  obtain ⟨hbH, hbxH⟩ := hbmem
  refine ⟨(⟨b + x, hbxH⟩, ⟨b, hbH⟩), ?_, ?_⟩
  · exact add_sub_cancel_left b x
  · intro ⟨a', b'⟩ hpair
    have ha'eq : (a' : ZMod (q ^ 2 + q + 1)) = (b' : ZMod (q ^ 2 + q + 1)) + x := by
      linear_combination hpair
    have hb'x : (b' : ZMod (q ^ 2 + q + 1)) + x ∈ sgT q g H := ha'eq ▸ a'.2
    have hb'eq : (b' : ZMod (q ^ 2 + q + 1)) = b := hbuniq _ ⟨b'.2, hb'x⟩
    have ha'x : (a' : ZMod (q ^ 2 + q + 1)) = b + x := by rw [ha'eq, hb'eq]
    exact Prod.ext (Subtype.ext ha'x) (Subtype.ext hb'eq)

end SingerPrivate

@[expose]
public section

/-- **Singer's difference set theorem.** For every prime power $q$, there is a subset $D$ of the
cyclic group $\mathbb{Z}/(q^2 + q + 1)\mathbb{Z}$ with $q + 1$ elements such that every nonzero
element $x$ of this group can be written as $x = a - b$ for exactly one ordered pair $(a, b)$ of
elements of $D$.

Proves `Wanted` entry `singer_cyclic_difference_set_exists`. -/
public theorem singer_cyclic_difference_set_exists
    (q : ℕ) (hq : IsPrimePow q) :
    ∃ D : Finset (ZMod (q ^ 2 + q + 1)), D.card = q + 1 ∧
      ∀ x : ZMod (q ^ 2 + q + 1), x ≠ 0 →
        ∃! ab : D × D, (ab.1 : ZMod (q ^ 2 + q + 1)) -
          (ab.2 : ZMod (q ^ 2 + q + 1)) = x := by
  obtain ⟨p, n, hp, hn, hpn⟩ := (isPrimePow_nat_iff q).mp hq
  subst hpn
  have : Fact p.Prime := ⟨hp⟩
  have hn0 : n ≠ 0 := ne_of_gt hn
  have h3n0 : 3 * n ≠ 0 := mul_ne_zero three_ne_zero hn0
  have hfrn : Module.finrank (ZMod p) (GaloisField p n) = n :=
    GaloisField.finrank (p := p) (n := n) hn0
  have hfr3n : Module.finrank (ZMod p) (GaloisField p (3 * n)) = 3 * n :=
    GaloisField.finrank (p := p) (n := 3 * n) h3n0
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod p)
    (K := GaloisField p n) (L := GaloisField p (3 * n)) (by
      rw [hfrn, hfr3n]
      exact dvd_mul_left n 3)
  let : Fintype (GaloisField p n) := Fintype.ofFinite _
  let : Fintype (GaloisField p (3 * n)) := Fintype.ofFinite _
  let : Algebra (GaloisField p n) (GaloisField p (3 * n)) :=
    RingHom.toAlgebra φ.toRingHom
  have hqK : Fintype.card (GaloisField p n) = p ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card (p := p) (n := n) hn0
  have hcardL : Fintype.card (GaloisField p (3 * n)) = p ^ (3 * n) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card (p := p) (n := 3 * n) h3n0
  have hfr : Module.finrank (GaloisField p n) (GaloisField p (3 * n)) = 3 := by
    have hL := Module.card_eq_pow_finrank (K := GaloisField p n)
      (V := GaloisField p (3 * n))
    rw [hqK, hcardL, ← pow_mul] at hL
    have hmul : 3 * n
        = n * Module.finrank (GaloisField p n) (GaloisField p (3 * n)) :=
      Nat.pow_right_injective hp.two_le hL
    have hmul2 : n * 3
        = n * Module.finrank (GaloisField p n) (GaloisField p (3 * n)) :=
      (mul_comm n 3).trans hmul
    exact (Nat.eq_of_mul_eq_mul_left hn hmul2).symm
  exact sgCore hqK hfr

end

end MetaMathlibExt
