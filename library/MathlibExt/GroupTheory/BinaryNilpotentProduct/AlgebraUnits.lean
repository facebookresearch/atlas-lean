/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BinaryNilpotentProduct.RelationBudget
public import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Tactic.Abel

/-!
# Principal units of the sparse quotient

Left multiplication realizes the quotient on a vector space. The two principal units generate
an infinite 2-group. Restricting the linear term to either coordinate line gives a normal
subgroup in which each pair generates a finite group.
-/

noncomputable section

namespace MathlibExt.GroupTheory.BinaryNilpotentProduct

open Subgroup
open scoped Pointwise

local notation "k" => ZMod 2
local notation "P" => MonoidAlgebra k (FreeMonoid Bool)

private def action (I : Submodule k P) (hl : ∀ a x, x ∈ I → a * x ∈ I) :
    P →ₐ[k] Module.End k (P ⧸ I) where
  toFun a := I.mapQ I (LinearMap.mulLeft k a) (fun x hx => hl a x hx)
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := I.mkQ_surjective x
    change I.mkQ (1 * y) = I.mkQ y
    rw [one_mul]
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := I.mkQ_surjective x
    change I.mkQ (a * b * y) = I.mkQ (a * (b * y))
    rw [mul_assoc]
  map_zero' := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := I.mkQ_surjective x
    change I.mkQ (0 * y) = 0
    rw [zero_mul, map_zero]
  map_add' a b := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := I.mkQ_surjective x
    change I.mkQ ((a + b) * y) = I.mkQ (a * y) + I.mkQ (b * y)
    rw [add_mul, map_add]
  commutes' c := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := I.mkQ_surjective x
    change I.mkQ (algebraMap k P c * y) = c • I.mkQ y
    rw [← Algebra.smul_def, map_smul]

variable {R : Type} [Ring R] [Algebra k R] (φ : P →ₐ[k] R)

private def KillsPairs : Prop :=
  ∀ f : Bool → P, f false ∈ level 1 → f true ∈ level 2 →
    ∃ L : ℕ, ∀ w : List Bool, L ≤ w.length → φ (w.map f).prod = 0

private lemma nil (h : KillsPairs φ) {a : P} (ha : a ∈ level 1) : IsNilpotent (φ a) := by
  let f : Bool → P := fun s => if s then 0 else a
  obtain ⟨L, hL⟩ := h f ha ((level 2).zero_mem)
  refine ⟨L, ?_⟩
  simpa [f] using hL (List.replicate L false) (by simp)

private lemma two_power (h : KillsPairs φ) {u : Rˣ} {a : P} (ha : a ∈ level 1)
    (hu : (u : R) = 1 + φ a) : ∃ n : ℕ, u ^ 2 ^ n = 1 := by
  have : CharP P 2 := by
    apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    rw [← map_natCast (algebraMap k P), CharP.cast_eq_zero k 2, map_zero]
  obtain ⟨n, hn⟩ := nil φ h ha
  refine ⟨n, Units.ext ?_⟩
  rw [Units.val_pow_eq_pow_val, hu, ← map_one φ, ← map_add, ← map_pow,
    add_pow_char_pow_of_commute 2 n (Commute.one_left a), one_pow, map_add, map_one, map_pow,
    pow_eq_zero_of_le Nat.lt_two_pow_self.le hn, add_zero, Units.val_one]

private lemma inv_closed {G : Type} [Group G] {p : G → Prop} (one : p 1)
    (mul : ∀ {x y}, p x → p y → p (x * y)) {x : G} (hx : p x) (ht : ∃ n : ℕ, x ^ 2 ^ n = 1) :
    p x⁻¹ := by
  obtain ⟨n, hn⟩ := ht
  have hp (m : ℕ) : p (x ^ m) := by
    induction m with
    | zero => rwa [pow_zero]
    | succ m ih => rw [pow_succ]; exact mul ih hx
  have he : x⁻¹ = x ^ (2 ^ n - 1) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_two_pow), hn]
  rw [he]
  exact hp _

private lemma prod_high {a b : P} (ha : a ∈ level 1) (hb : b ∈ level 1) :
    a * b ∈ level 1 ∧ a * b ∈ level 2 :=
  ⟨mul_mem_level (m := 1) (n := 0) ha (by simp [level]), mul_mem_level ha hb⟩

private def principal (h : KillsPairs φ) (W : Submodule k P) (hw : W ≤ level 1)
    (hw' : level 1 ⊓ level 2 ≤ W) : Subgroup Rˣ := by
  let p (u : Rˣ) := ∃ a ∈ W, (u : R) = 1 + φ a
  have one : p 1 := ⟨0, W.zero_mem, by simp⟩
  have mul : ∀ {x y}, p x → p y → p (x * y) := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a + b + a * b, W.add_mem (W.add_mem ha hb) (hw' (prod_high (hw ha) (hw hb))), ?_⟩
    rw [Units.val_mul, hx, hy, map_add, map_add, map_mul, add_mul, one_mul, mul_add, mul_one]
    abel
  refine ⟨⟨⟨{u | p u}, fun hx hy => mul hx hy⟩, one⟩, ?_⟩
  intro x hx
  apply inv_closed (p := p) one mul hx
  obtain ⟨a, ha, he⟩ := hx
  exact two_power φ h (hw ha) he

private def line (s : Bool) : Submodule k P := level 1 ⊓ (level 2 ⊔ k ∙ letter s)

private lemma line_high (s : Bool) : level 1 ⊓ level 2 ≤ line s :=
  inf_le_inf_left _ le_sup_left

private lemma line_letter (s : Bool) : letter s ∈ line s :=
  ⟨letter_mem s, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))⟩

private lemma line_repr (s : Bool) {a : P} (ha : a ∈ line s) :
    ∃ c : k, a - c • letter s ∈ level 2 := by
  obtain ⟨b, hb, u, hu, rfl⟩ := Submodule.mem_sup.mp ha.2
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  exact ⟨c, by simpa using hb⟩

private abbrev pos (h : KillsPairs φ) :=
  principal φ h (level 1) le_rfl inf_le_left

private abbrev onLine (h : KillsPairs φ) (s : Bool) :=
  principal φ h (line s) inf_le_left (line_high s)

-- Membership only requires one representative on the line. Conjugating by a principal unit
-- changes this representative by terms of degree at least two, so no choice of lift is needed.
private lemma normal (h : KillsPairs φ) {G : Subgroup Rˣ} (hg : G ≤ pos φ h) (s : Bool) :
    ((onLine φ h s).comap G.subtype).Normal := by
  constructor
  intro x hx u
  obtain ⟨a, ha, hx'⟩ : ∃ a ∈ line s, (x.val : R) = 1 + φ a := hx
  obtain ⟨b, hb, hu⟩ : ∃ b ∈ level 1, (u.val : R) = 1 + φ b := hg u.property
  obtain ⟨c, hc, hv⟩ : ∃ c ∈ level 1, (u.val⁻¹ : Rˣ).val = 1 + φ c := hg (G.inv_mem u.property)
  have hba : (1 + b) * a ∈ line s := by
    rw [add_mul, one_mul]
    exact (line s).add_mem ha (line_high s (prod_high hb ha.1))
  refine ⟨(1 + b) * a * (1 + c), ?_, ?_⟩
  · rw [mul_add, mul_one]
    exact (line s).add_mem hba (line_high s (prod_high hba.1 hc))
  · change (u.val : R) * (x.val : R) * (u.val⁻¹ : Rˣ).val = _
    rw [hx', mul_add, mul_one, add_mul, Units.mul_inv, map_mul, map_mul, map_add, map_add,
      map_one, ← hu, ← hv]

private lemma span_mul {S : Set R} (hs : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S)
    {a b : R} (ha : a ∈ Submodule.span k S) (hb : b ∈ Submodule.span k S) :
    a * b ∈ Submodule.span k S := by
  have h : Submodule.span k S * Submodule.span k S ≤ Submodule.span k S := by
    rw [Submodule.span_mul_span]
    exact Submodule.span_mono (Set.mul_subset_iff.mpr hs)
  exact h (Submodule.mul_mem_mul ha hb)

private lemma finite_words (h : KillsPairs φ) (f : Bool → P) (hf : f false ∈ level 1)
    (hg : f true ∈ level 2) :
    ∃ U : Submodule k R, Finite U ∧ (1 : R) ∈ U ∧ φ (f false) ∈ U ∧ φ (f true) ∈ U ∧
      ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U := by
  obtain ⟨L, hL⟩ := h f hf hg
  let v (w : List Bool) := φ (w.map f).prod
  let S := Set.range v
  have hs : S.Finite := by
    let g (j : Σ i : Fin L, Fin i.val → Bool) := v (List.ofFn j.2)
    apply ((Set.finite_range g).insert 0).subset
    rintro _ ⟨w, rfl⟩
    by_cases hw : w.length < L
    · right
      exact ⟨⟨⟨w.length, hw⟩, w.get⟩, by simp [g]⟩
    · exact Or.inl (hL w (le_of_not_gt hw))
  have hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    rintro _ ⟨u, rfl⟩ _ ⟨w, rfl⟩
    exact ⟨u ++ w, by simp [v, List.prod_append]⟩
  have := Module.Finite.span_of_finite k hs
  refine ⟨Submodule.span k S, Module.finite_of_finite k, ?_, ?_, ?_,
    fun _ ha _ hb => span_mul hm ha hb⟩
  · exact Submodule.subset_span ⟨[], by simp [v]⟩
  · exact Submodule.subset_span ⟨[false], by simp [v]⟩
  · exact Submodule.subset_span ⟨[true], by simp [v]⟩

private lemma finite_line (h : KillsPairs φ) (s : Bool) {a b : P} (ha : a ∈ line s)
    (hb : b ∈ line s) :
    ∃ U : Submodule k R, Finite U ∧ (1 : R) ∈ U ∧ φ a ∈ U ∧ φ b ∈ U ∧
      ∀ x ∈ U, ∀ y ∈ U, x * y ∈ U := by
  obtain ⟨c, hc⟩ := line_repr s ha
  obtain ⟨d, hd⟩ := line_repr s hb
  by_cases hzero : c = 0
  · have h₂ : a ∈ level 2 := by simpa [hzero] using hc
    obtain ⟨U, hu, ho, h₁, h₂, hm⟩ :=
      finite_words φ h (fun t => if t then a else b) hb.1 h₂
    exact ⟨U, hu, ho, h₂, h₁, hm⟩
  have h₂ : b - (d / c) • a ∈ level 2 := by
    have ht := (level 2).sub_mem hd ((level 2).smul_mem (d / c) hc)
    rw [smul_sub, smul_smul, div_mul_cancel₀ _ hzero] at ht
    convert ht using 1
    abel
  obtain ⟨U, hu, ho, ha', hb', hm⟩ :=
    finite_words φ h (fun t => if t then b - (d / c) • a else a) ha.1 h₂
  refine ⟨U, hu, ho, ha', ?_, hm⟩
  change φ (b - (d / c) • a) ∈ U at hb'
  rw [map_sub, map_smul] at hb'
  simpa using U.add_mem hb' (U.smul_mem (d / c) ha')

private lemma pair_finite (h : KillsPairs φ) (s : Bool) {H : Type} [Group H]
    (e : H →* Rˣ) (he : Function.Injective e) (hl : ∀ z, e z ∈ onLine φ h s) (x y : H) :
    Finite (closure ({x, y} : Set H)) := by
  obtain ⟨a, ha, hx⟩ : ∃ a ∈ line s, (e x : R) = 1 + φ a := hl x
  obtain ⟨b, hb, hy⟩ : ∃ b ∈ line s, (e y : R) = 1 + φ b := hl y
  obtain ⟨U, hu, ho, ha', hb', hm⟩ := finite_line φ h s ha hb
  have hmul {u v : H} (hu : (e u : R) ∈ U) (hv : (e v : R) ∈ U) : (e (u * v) : R) ∈ U := by
    rw [map_mul, Units.val_mul]
    exact hm _ hu _ hv
  have h1 : (e 1 : R) ∈ U := by simpa using ho
  have hmem {z : H} (hz : z ∈ closure ({x, y} : Set H)) : (e z : R) ∈ U := by
    induction hz using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with rfl | hz
      · rw [hx]; exact U.add_mem ho ha'
      · obtain rfl : z = y := hz
        rw [hy]; exact U.add_mem ho hb'
    | one => exact h1
    | mul _ _ _ _ h₁ h₂ => exact hmul h₁ h₂
    | inv z _ ih =>
      apply inv_closed (p := fun z : H => (e z : R) ∈ U) h1 hmul ih
      obtain ⟨c, hc, hz⟩ : ∃ c ∈ line s, (e z : R) = 1 + φ c := hl z
      obtain ⟨n, hn⟩ := two_power φ h hc.1 hz
      exact ⟨n, he (by rw [map_pow, hn, map_one])⟩
  exact Finite.of_injective (fun z : closure ({x, y} : Set H) => (⟨e z.val, hmem z.property⟩ : U))
    fun _ _ hz => Subtype.ext (he (Units.ext (congrArg Subtype.val hz)))

private lemma infinite_group (hi : (Set.range φ).Infinite) (G : Subgroup Rˣ)
    (hg : ∀ s, ∃ x : G, (x.val : R) = 1 + φ (letter s)) : Infinite G := by
  constructor
  intro hfin
  let S := Set.range (fun x : G => (x.val : R))
  let U := Submodule.span k S
  have := Module.Finite.span_of_finite k (Set.finite_range (fun x : G => (x.val : R)))
  have hu : Finite U := Module.finite_of_finite k
  have hm : ∀ a ∈ S, ∀ b ∈ S, a * b ∈ S := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨x * y, rfl⟩
  have ho : (1 : R) ∈ U := Submodule.subset_span ⟨1, rfl⟩
  have ht (s : Bool) : φ (letter s) ∈ U := by
    obtain ⟨x, hx⟩ := hg s
    have : 1 + φ (letter s) ∈ U := Submodule.subset_span ⟨x, hx⟩
    simpa using U.sub_mem this ho
  apply hi
  apply (Set.finite_coe_iff.mp hu).subset
  rintro _ ⟨a, rfl⟩
  change φ a ∈ U
  refine word_induction (p := fun x => φ x ∈ U) ?_ ?_ ?_ ?_ a
  · rwa [map_one]
  · intro s y hy
    rw [map_mul]
    exact span_mul hm (ht s) hy
  · intro x y hx hy
    rw [map_add]
    exact U.add_mem hx hy
  · intro c x hx
    rw [map_smul]
    exact U.smul_mem _ hx

private def Witness : Prop :=
  ∃ (G : Type) (_ : Group G) (x y : G) (A B : Subgroup G),
    Infinite G ∧ IsPGroup 2 G ∧ closure ({x, y} : Set G) = ⊤ ∧ x ∈ A ∧ y ∈ B ∧
    A.Normal ∧ B.Normal ∧ (∀ a b : A, Finite (closure ({a, b} : Set A))) ∧
      ∀ a b : B, Finite (closure ({a, b} : Set B))

private lemma build_group (h : KillsPairs φ) (hi : (Set.range φ).Infinite) : Witness := by
  let u (s : Bool) : Rˣ := (nil φ h (letter_mem s)).isUnit_one_add.unit
  have hu (s : Bool) : (u s : R) = 1 + φ (letter s) := IsUnit.unit_spec _
  let G := closure ({u false, u true} : Set Rˣ)
  have hmem (s : Bool) : u s ∈ G := subset_closure (by cases s <;> simp)
  let x (s : Bool) : G := ⟨u s, hmem s⟩
  have hg : G ≤ pos φ h := by
    apply (Subgroup.closure_le _).mpr
    rintro v (hv | hv)
    · exact ⟨letter false, letter_mem _, by rw [show v = u false from hv, hu]⟩
    · exact ⟨letter true, letter_mem _, by rw [show v = u true from hv, hu]⟩
  let A (s : Bool) := (onLine φ h s).comap G.subtype
  have hline (s : Bool) : x s ∈ A s := ⟨letter s, line_letter s, hu s⟩
  have hp : IsPGroup 2 G := by
    intro z
    obtain ⟨a, ha, hz⟩ : ∃ a ∈ level 1, (z.val : R) = 1 + φ a := hg z.property
    obtain ⟨n, hn⟩ := two_power φ h ha hz
    exact ⟨n, Subtype.ext (by rw [Subgroup.coe_pow, hn, Subgroup.coe_one])⟩
  have hf (s : Bool) : ∀ a b : A s, Finite (closure ({a, b} : Set (A s))) :=
    pair_finite φ h s (G.subtype.comp (A s).subtype)
      (G.subtype_injective.comp (A s).subtype_injective) (fun z => z.property)
  have hgen : closure ({x false, x true} : Set G) = ⊤ := by
    have he : ({x false, x true} : Set G) = G.subtype ⁻¹' {u false, u true} := by
      ext z
      simp [x, Subtype.ext_iff]
    rw [he]
    exact Subgroup.closure_preimage_eq_top _
  exact ⟨G, inferInstance, x false, x true, A false, A true,
    infinite_group φ hi G (fun s => ⟨x s, hu s⟩), hp, hgen, hline false, hline true,
    normal φ h hg false, normal φ h hg true, hf false, hf true⟩

/-- An infinite two-generated 2-group with one generator in each of two normal subgroups,
inside either of which every pair generates a finite subgroup. -/
public theorem exists_group :
    ∃ (G : Type) (_ : Group G) (x y : G) (A B : Subgroup G),
      Infinite G ∧ IsPGroup 2 G ∧ closure ({x, y} : Set G) = ⊤ ∧ x ∈ A ∧ y ∈ B ∧
      A.Normal ∧ B.Normal ∧ (∀ a b : A, Finite (closure ({a, b} : Set A))) ∧
        ∀ a b : B, Finite (closure ({a, b} : Set B)) := by
  obtain ⟨I, hl, hi, hk⟩ := exists_sparse_relations
  apply build_group (action I hl)
  · intro f hf hg
    obtain ⟨L, hL⟩ := hk f hf hg
    refine ⟨L, fun w hw => LinearMap.ext fun x => ?_⟩
    obtain ⟨y, rfl⟩ := I.mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero I).mpr (hL w hw y)
  · intro hfin
    have := Set.finite_coe_iff.mpr hfin
    have hs : Function.Surjective (fun z : Set.range (action I hl) => z.val (I.mkQ 1)) := by
      intro x
      obtain ⟨y, rfl⟩ := I.mkQ_surjective x
      refine ⟨⟨action I hl y, y, rfl⟩, ?_⟩
      change I.mkQ (y * 1) = I.mkQ y
      rw [mul_one]
    have := Finite.of_surjective _ hs
    exact hi Module.Finite.of_finite

end MathlibExt.GroupTheory.BinaryNilpotentProduct
