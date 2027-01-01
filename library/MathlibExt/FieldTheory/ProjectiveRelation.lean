/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Multiplicative relations between fields preserving linear relations

Let `F` and `F'` be fields with subfields `k` and `k'`, where `F` has dimension at least three over
`k`, so that the projective space of `F` over `k` has dimension at least two. A relation `R` between
nonzero elements of `F` and of `F'` that induces a multiplicative bijection between the projective
spaces of `F` over `k` and of `F'` over `k'` and preserves linear relations in both directions comes
from a ring isomorphism `F ≃+* F'` (`ProjRel.exists_ringEquiv`). This is a multiplicative form of
the fundamental theorem of projective geometry.

The dimension hypothesis is used in the form: some element lies outside `k`, and every element `χ`
outside `k` has a partner `χ'` with `1, χ, χ'` linearly independent over `k` (`ProjRel.Indep3`,
which is `LinearIndependent` by `ProjRel.Indep3.iff_linearIndependent`). It cannot be dropped: for
`k = F` and `k' = F'` both projective spaces are points, and relating all nonzero elements of two
fields satisfies the other conditions.

## References

* [J. Kollár, M. Lieblich, M. Olsson and W. Sawin, *What Determines an Algebraic Variety?* (web
  version, Theorem 1.1.2, p. 6; §1.6, p. 18)][kollar2023determines].
* [E. Artin, *Geometric Algebra* (Chapter II, §10, Theorem 2.26, pp. 88–91)][artin1957geometric]
  (not read; unverified).
-/

@[expose] public section

namespace MathlibExt.FieldTheory

variable {F F' : Type*} [Field F] [Field F']

/-- The hypotheses on a relation `R` between `F` and `F'` relative to subfields `k` and `k'`:
`R` relates nonzero elements, induces a bijection between the projective spaces of `F` over `k`
and of `F'` over `k'` (every nonzero element is related to some element, related elements are
determined up to nonzero scalars, and nonzero scalars may be applied freely), relates `1` to
`1`, is multiplicative, and carries linear relations over `k` to linear relations over `k'`, and
back. -/
structure ProjRel (k : Subfield F) (k' : Subfield F') (R : F → F' → Prop) : Prop where
  ne_zero : ∀ φ ψ, R φ ψ → φ ≠ 0 ∧ ψ ≠ 0
  exists_right : ∀ φ, φ ≠ 0 → ∃ ψ, R φ ψ
  exists_left : ∀ ψ, ψ ≠ 0 → ∃ φ, R φ ψ
  unique_right : ∀ φ ψ ψ', R φ ψ → R φ ψ' → ∃ c ∈ k', ψ' = c * ψ
  unique_left : ∀ φ φ' ψ, R φ ψ → R φ' ψ → ∃ a ∈ k, φ' = a * φ
  smul_right : ∀ φ ψ c, R φ ψ → c ∈ k' → c ≠ 0 → R φ (c * ψ)
  smul_left : ∀ φ ψ a, R φ ψ → a ∈ k → a ≠ 0 → R (a * φ) ψ
  one : R 1 1
  mul : ∀ φ φ' ψ ψ', R φ ψ → R φ' ψ' → R (φ * φ') (ψ * ψ')
  lin : ∀ φ₁ φ₂ a b ψ₁ ψ₂ ψ₃, a ∈ k → b ∈ k → R φ₁ ψ₁ → R φ₂ ψ₂ →
    R (a * φ₁ + b * φ₂) ψ₃ → ∃ c ∈ k', ∃ d ∈ k', ψ₃ = c * ψ₁ + d * ψ₂
  lin' : ∀ ψ₁ ψ₂ c d φ₁ φ₂ φ₃, c ∈ k' → d ∈ k' → R φ₁ ψ₁ → R φ₂ ψ₂ →
    R φ₃ (c * ψ₁ + d * ψ₂) → ∃ a ∈ k, ∃ b ∈ k, φ₃ = a * φ₁ + b * φ₂

namespace ProjRel

variable {k : Subfield F} {k' : Subfield F'} {R : F → F' → Prop}

-- An element related to an element outside `k` lies outside `k'`.
private theorem not_mem_right (hR : ProjRel k k' R) {χ : F} {ψ : F'} (hχ : χ ∉ k) (h : R χ ψ) :
    ψ ∉ k' := by
  intro hψ
  have h1 : R 1 ψ := by simpa using hR.smul_right 1 1 ψ hR.one hψ (hR.ne_zero _ _ h).2
  obtain ⟨a, ha, e⟩ := hR.unique_left 1 χ ψ h1 h
  exact hχ (by rw [e, mul_one]; exact ha)

-- An element related to an element outside `k'` lies outside `k`.
private theorem not_mem_left (hR : ProjRel k k' R) {χ : F} {ψ : F'} (hψ : ψ ∉ k') (h : R χ ψ) :
    χ ∉ k := by
  intro hχ
  have h1 : R χ 1 := by simpa using hR.smul_left 1 1 χ hR.one hχ (hR.ne_zero _ _ h).1
  obtain ⟨c, hc, e⟩ := hR.unique_right χ 1 ψ h1 h
  exact hψ (by rw [e, mul_one]; exact hc)

-- Normalized lift. For `χ ∉ k` there is a unique `ψ` with `R χ ψ` and `R (1 + χ) (1 + ψ)`.
private theorem existsUnique_lift (hR : ProjRel k k' R) {χ : F} (hχ : χ ∉ k) :
    ∃! ψ, R χ ψ ∧ R (1 + χ) (1 + ψ) := by
  have hχ0 : χ ≠ 0 := fun h ↦ hχ (h ▸ k.zero_mem)
  have h1χ : 1 + χ ≠ 0 := fun h ↦ hχ (by
    rw [show χ = -1 by linear_combination h]; exact k.neg_mem k.one_mem)
  obtain ⟨ψ₀, h₀⟩ := hR.exists_right χ hχ0
  obtain ⟨ψ₁, h₁⟩ := hR.exists_right (1 + χ) h1χ
  obtain ⟨c, hc, d, hd, e⟩ := hR.lin 1 χ 1 1 1 ψ₀ ψ₁ k.one_mem k.one_mem hR.one h₀
    (by simpa using h₁)
  have hψ₀ : ψ₀ ∉ k' := hR.not_mem_right hχ h₀
  have hd0 : d ≠ 0 := by
    rintro rfl
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact (hR.ne_zero _ _ h₁).2 (by simpa using e)
    have hc1 : R 1 c := by simpa using hR.smul_right 1 1 c hR.one hc hc0
    obtain ⟨a, ha, ea⟩ := hR.unique_left 1 (1 + χ) c hc1 (by simpa [e] using h₁)
    exact hχ (by rw [show χ = a - 1 by linear_combination ea]; exact k.sub_mem ha k.one_mem)
  have hc0 : c ≠ 0 := by
    rintro rfl
    have hdψ : R χ (d * ψ₀) := hR.smul_right χ ψ₀ d h₀ hd hd0
    obtain ⟨a, ha, ea⟩ := hR.unique_left χ (1 + χ) (d * ψ₀) hdψ (by simpa [e] using h₁)
    have ha1 : a - 1 ≠ 0 := by
      intro h
      have : (1 : F) = 0 := by linear_combination ea + χ * h
      exact one_ne_zero this
    exact hχ (by
      rw [show χ = (a - 1)⁻¹ by field_simp; linear_combination -ea]
      exact k.inv_mem (k.sub_mem ha k.one_mem))
  refine ⟨c⁻¹ * d * ψ₀, ⟨?_, ?_⟩, ?_⟩
  · exact hR.smul_right χ ψ₀ _ h₀ (k'.mul_mem (k'.inv_mem hc) hd)
      (mul_ne_zero (inv_ne_zero hc0) hd0)
  · have : 1 + c⁻¹ * d * ψ₀ = c⁻¹ * ψ₁ := by
      rw [e]
      field_simp
    rw [this]
    exact hR.smul_right _ _ _ h₁ (k'.inv_mem hc) (inv_ne_zero hc0)
  · rintro ψ ⟨hψ, hψ1⟩
    have hR₁ : R χ (c⁻¹ * d * ψ₀) := hR.smul_right χ ψ₀ _ h₀ (k'.mul_mem (k'.inv_mem hc) hd)
      (mul_ne_zero (inv_ne_zero hc0) hd0)
    obtain ⟨l, hl, el⟩ := hR.unique_right χ _ ψ hR₁ hψ
    have hR₂ : R (1 + χ) (c⁻¹ * ψ₁) := hR.smul_right _ _ _ h₁ (k'.inv_mem hc) (inv_ne_zero hc0)
    obtain ⟨m, hm, em⟩ := hR.unique_right (1 + χ) _ (1 + ψ) hR₂ hψ1
    -- `1 + l ψ' = m (1 + ψ')` with `ψ' = c⁻¹ d ψ₀`
    set ψ' := c⁻¹ * d * ψ₀ with hψ'
    have key : (1 - m) = (m - l) * ψ' := by
      have : c⁻¹ * ψ₁ = 1 + ψ' := by rw [e, hψ']; field_simp
      rw [this, el] at em
      linear_combination em
    have hψ'k : ψ' ∉ k' := hR.not_mem_right hχ hR₁
    have hml : m - l = 0 := by
      by_contra hml
      exact hψ'k (by
        rw [show ψ' = (1 - m) / (m - l) by field_simp; linear_combination -key]
        exact k'.div_mem (k'.sub_mem k'.one_mem hm) (k'.sub_mem hm hl))
    have hm1 : m = 1 := by
      rw [hml, zero_mul] at key
      linear_combination -key
    rw [el, show l = 1 by linear_combination hm1 - hml, one_mul]

/-- `x`, `y`, `z` are linearly independent over the subfield `k`. -/
def Indep3 {E : Type*} [Field E] (k : Subfield E) (x y z : E) : Prop :=
  ∀ a ∈ k, ∀ b ∈ k, ∀ c ∈ k, a * x + b * y + c * z = 0 → a = 0 ∧ b = 0 ∧ c = 0

/-- `Indep3 k x y z` is the linear independence of `![x, y, z]` over `k`. -/
theorem Indep3.iff_linearIndependent {E : Type*} [Field E] {k : Subfield E} {x y z : E} :
    Indep3 k x y z ↔ LinearIndependent k ![x, y, z] := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h g hg
    have h' := h (g 0) (g 0).2 (g 1) (g 1).2 (g 2) (g 2).2 (by
      simpa [Fin.sum_univ_three, Subfield.smul_def] using hg)
    intro i
    fin_cases i
    · exact Subtype.ext h'.1
    · exact Subtype.ext h'.2.1
    · exact Subtype.ext h'.2.2
  · intro h a ha b hb c hc e
    have h' := h ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩] (by
      simpa [Fin.sum_univ_three, Subfield.smul_def] using e)
    exact ⟨congrArg Subtype.val (h' 0), congrArg Subtype.val (h' 1), congrArg Subtype.val (h' 2)⟩

/-- If `1, χ, χ'` are linearly independent over `k`, then `χ` does not lie in `k`. -/
theorem Indep3.not_mem {E : Type*} [Field E] {k : Subfield E} {χ χ' : E}
    (h : Indep3 k 1 χ χ') : χ ∉ k := by
  intro hχ
  have := h χ hχ (-1) (k.neg_mem k.one_mem) 0 k.zero_mem (by ring)
  exact one_ne_zero (neg_eq_zero.mp this.2.1)

private theorem Indep3.swap {E : Type*} [Field E] {k : Subfield E} {χ χ' : E}
    (h : Indep3 k 1 χ χ') : Indep3 k 1 χ' χ := fun a ha b hb c hc e ↦ by
  obtain ⟨h1, h2, h3⟩ := h a ha c hc b hb (by linear_combination e)
  exact ⟨h1, h3, h2⟩

-- The normalized lift of `χ ∉ k`: the unique `ψ` with `R χ ψ` and `R (1 + χ) (1 + ψ)`.
private noncomputable def lift (hR : ProjRel k k' R) (χ : F) : F' :=
  open scoped Classical in
  if hχ : χ ∈ k then 0 else (hR.existsUnique_lift hχ).exists.choose

private theorem lift_spec (hR : ProjRel k k' R) {χ : F} (hχ : χ ∉ k) :
    R χ (hR.lift χ) ∧ R (1 + χ) (1 + hR.lift χ) := by
  unfold lift
  rw [dite_eq_right hχ]
  exact (hR.existsUnique_lift hχ).exists.choose_spec

private theorem lift_eq (hR : ProjRel k k' R) {χ : F} (hχ : χ ∉ k) {ψ : F'} (h₁ : R χ ψ)
    (h₂ : R (1 + χ) (1 + ψ)) : hR.lift χ = ψ :=
  (hR.existsUnique_lift hχ).unique (hR.lift_spec hχ) ⟨h₁, h₂⟩

-- Linear independence of `1, χ, χ'` passes to related elements.
private theorem indep3_right (hR : ProjRel k k' R) {χ χ' : F} {ψ ψ' : F'} (h : Indep3 k 1 χ χ')
    (hψ : R χ ψ) (hψ' : R χ' ψ') : Indep3 k' 1 ψ ψ' := by
  intro c₀ hc₀ c₁ hc₁ c₂ hc₂ e
  by_cases hc2 : c₂ = 0
  · subst hc2
    by_cases hc1 : c₁ = 0
    · subst hc1
      exact ⟨by simpa using e, rfl, rfl⟩
    · exfalso
      have hψk : ψ ∈ k' := by
        rw [show ψ = -c₀ / c₁ by field_simp; linear_combination e]
        exact k'.div_mem (k'.neg_mem hc₀) hc₁
      exact hR.not_mem_right h.not_mem hψ hψk
  · exfalso
    have e' : ψ' = (-c₀ / c₂) * 1 + (-c₁ / c₂) * ψ := by
      field_simp
      linear_combination e
    obtain ⟨a, ha, b, hb, eab⟩ := hR.lin' 1 ψ (-c₀ / c₂) (-c₁ / c₂) 1 χ χ'
      (k'.div_mem (k'.neg_mem hc₀) hc₂) (k'.div_mem (k'.neg_mem hc₁) hc₂) hR.one hψ (e' ▸ hψ')
    have := h a ha b hb (-1) (k.neg_mem k.one_mem) (by linear_combination -eab)
    exact one_ne_zero (neg_eq_zero.mp this.2.2)

-- Plane lemma. If `1, χ, χ'` are linearly independent over `k`, the normalized lift is additive on
-- `χ` and `χ'`.
private theorem lift_add (hR : ProjRel k k' R) {χ χ' : F} (h : Indep3 k 1 χ χ') :
    hR.lift (χ + χ') = hR.lift χ + hR.lift χ' := by
  have hχ := h.not_mem
  have hχ' := h.swap.not_mem
  obtain ⟨hψ, hψ1⟩ := hR.lift_spec hχ
  obtain ⟨hψ', hψ'1⟩ := hR.lift_spec hχ'
  set ψ := hR.lift χ
  set ψ' := hR.lift χ'
  have hind := hR.indep3_right h hψ hψ'
  have hsum : χ + χ' ∉ k := by
    intro hs
    have := h (χ + χ') hs (-1) (k.neg_mem k.one_mem) (-1) (k.neg_mem k.one_mem) (by ring)
    exact one_ne_zero (neg_eq_zero.mp this.2.1)
  have h1sum : 1 + χ + χ' ≠ 0 := by
    intro hs
    have := h 1 k.one_mem 1 k.one_mem 1 k.one_mem (by linear_combination hs)
    exact one_ne_zero this.1
  -- the point `1 + χ + χ'`
  obtain ⟨ψ₃, h₃⟩ := hR.exists_right _ h1sum
  obtain ⟨α, hα, β, hβ, e₁⟩ := hR.lin (1 + χ) χ' 1 1 (1 + ψ) ψ' ψ₃ k.one_mem k.one_mem hψ1 hψ'
    (by simpa [add_assoc] using h₃)
  obtain ⟨γ, hγ, δ, hδ, e₂⟩ := hR.lin (1 + χ') χ 1 1 (1 + ψ') ψ ψ₃ k.one_mem k.one_mem hψ'1 hψ
    (by convert h₃ using 1; ring)
  obtain ⟨i1, i2, i3⟩ := hind (α - γ) (k'.sub_mem hα hγ) (α - δ) (k'.sub_mem hα hδ) (β - γ)
    (k'.sub_mem hβ hγ) (by linear_combination e₂ - e₁)
  have hα0 : α ≠ 0 := by
    rintro rfl
    have : ψ₃ = 0 := by linear_combination e₁ + ψ' * i3 - ψ' * i1
    exact (hR.ne_zero _ _ h₃).2 this
  have h₃' : R (1 + χ + χ') (1 + ψ + ψ') := by
    have hβ' : β = α := by linear_combination i3 - i1
    have : 1 + ψ + ψ' = α⁻¹ * ψ₃ := by
      rw [e₁, hβ', ← mul_add, inv_mul_cancel_left₀ hα0]
    rw [this]
    exact hR.smul_right _ _ _ h₃ (k'.inv_mem hα) (inv_ne_zero hα0)
  -- the point `χ + χ'`
  have hs0 : χ + χ' ≠ 0 := fun hs ↦ hsum (hs ▸ k.zero_mem)
  obtain ⟨ψ₄, h₄⟩ := hR.exists_right _ hs0
  obtain ⟨ε, hε, ζ, hζ, e₃⟩ := hR.lin χ χ' 1 1 ψ ψ' ψ₄ k.one_mem k.one_mem hψ hψ'
    (by simpa using h₄)
  obtain ⟨η, hη, ι, hι, e₄⟩ := hR.lin 1 (1 + χ + χ') (-1) 1 1 (1 + ψ + ψ') ψ₄
    (k.neg_mem k.one_mem) k.one_mem hR.one h₃' (by convert h₄ using 1; ring)
  obtain ⟨j1, j2, j3⟩ := hind (η + ι) (k'.add_mem hη hι) (ι - ε) (k'.sub_mem hι hε) (ι - ζ)
    (k'.sub_mem hι hζ) (by linear_combination e₃ - e₄)
  have hε0 : ε ≠ 0 := by
    rintro rfl
    have : ψ₄ = 0 := by linear_combination e₃ + ψ' * (j2 - j3)
    exact (hR.ne_zero _ _ h₄).2 this
  have h₄' : R (χ + χ') (ψ + ψ') := by
    have hζ' : ζ = ε := by linear_combination j2 - j3
    have : ψ + ψ' = ε⁻¹ * ψ₄ := by
      rw [e₃, hζ', ← mul_add, inv_mul_cancel_left₀ hε0]
    rw [this]
    exact hR.smul_right _ _ _ h₄ (k'.inv_mem hε) (inv_ne_zero hε0)
  exact hR.lift_eq hsum h₄' (by simpa [add_assoc] using h₃')

/-- If `1, χ, χ'` are dependent with `χ ∉ k`, then `χ'` lies in `k + k χ`. -/
theorem exists_eq_of_not_indep3 {E : Type*} [Field E] {k : Subfield E} {χ χ' : E}
    (hχ : χ ∉ k) (h : ¬ Indep3 k 1 χ χ') : ∃ a ∈ k, ∃ b ∈ k, χ' = a + b * χ := by
  simp only [Indep3, not_forall, not_and_or] at h
  obtain ⟨a, ha, b, hb, c, hc, e, hne⟩ := h
  by_cases hc0 : c = 0
  · exfalso
    subst hc0
    by_cases hb0 : b = 0
    · subst hb0
      have ha0 : a = 0 := by simpa using e
      rcases hne with h | h | h
      · exact h ha0
      · exact h rfl
      · exact h rfl
    · exact hχ (by
        rw [show χ = -a / b by field_simp; linear_combination e]
        exact k.div_mem (k.neg_mem ha) hb)
  · refine ⟨-a / c, k.div_mem (k.neg_mem ha) hc, -b / c, k.div_mem (k.neg_mem hb) hc, ?_⟩
    field_simp
    linear_combination e

/-- Replacing `χ` by `a + b χ`, with `a` and `b` in `k` and `b ≠ 0`, keeps `1, χ, χ''`
independent. -/
theorem Indep3.of_eq_add {E : Type*} [Field E] {k : Subfield E} {χ χ' χ'' : E}
    (h : Indep3 k 1 χ χ'') {a b : E} (ha : a ∈ k) (hb : b ∈ k) (hb0 : b ≠ 0)
    (e : χ' = a + b * χ) : Indep3 k 1 χ' χ'' := by
  intro c₀ hc₀ c₁ hc₁ c₂ hc₂ eq
  obtain ⟨h0, h1, h2⟩ := h (c₀ + c₁ * a) (k.add_mem hc₀ (k.mul_mem hc₁ ha)) (c₁ * b)
    (k.mul_mem hc₁ hb) c₂ hc₂ (by rw [e] at eq; linear_combination eq)
  have hc1 : c₁ = 0 := (mul_eq_zero.mp h1).resolve_right hb0
  exact ⟨by rw [hc1, zero_mul, add_zero] at h0; exact h0, hc1, h2⟩

-- Adding `a ∈ k` to the second element keeps `1, χ, χ'` independent.
private theorem Indep3.add_left {E : Type*} [Field E] {k : Subfield E} {χ χ' : E}
    (h : Indep3 k 1 χ χ') {a : E} (ha : a ∈ k) : Indep3 k 1 (a + χ) χ' :=
  h.of_eq_add ha k.one_mem one_ne_zero (by ring)

-- If `1, χ, χ'` are independent, so are `1, χ + χ', -χ`.
private theorem Indep3.add_neg {E : Type*} [Field E] {k : Subfield E} {χ χ' : E}
    (h : Indep3 k 1 χ χ') : Indep3 k 1 (χ + χ') (-χ) := by
  intro c₀ hc₀ c₁ hc₁ c₂ hc₂ eq
  obtain ⟨h0, h1, h2⟩ := h c₀ hc₀ (c₁ - c₂) (k.sub_mem hc₁ hc₂) c₁ hc₁
    (by linear_combination eq)
  exact ⟨h0, h2, by linear_combination h2 - h1⟩

private theorem lift_neg (hR : ProjRel k k' R) {χ χ' : F} (h : Indep3 k 1 χ χ') :
    hR.lift (-χ) = -hR.lift χ := by
  have e := hR.lift_add h.add_neg
  rw [show χ + χ' + -χ = χ' by ring, hR.lift_add h] at e
  linear_combination -e

-- Exchange. If `1, χ, χ'` are independent and `a ∈ k`, then `g (a + χ) - g χ = g (a + χ') - g χ'`.
private theorem lift_add_const_exchange (hR : ProjRel k k' R) {χ χ' : F} (h : Indep3 k 1 χ χ')
    {a : F} (ha : a ∈ k) :
    hR.lift (a + χ) - hR.lift χ = hR.lift (a + χ') - hR.lift χ' := by
  have e₁ := hR.lift_add (h.add_left ha)
  have e₂ := hR.lift_add (h.swap.add_left ha).swap
  rw [show χ + (a + χ') = a + χ + χ' by ring, e₁] at e₂
  linear_combination e₂

section Scalars

variable (hR : ProjRel k k' R) (hdim : ∀ χ : F, χ ∉ k → ∃ χ', Indep3 k 1 χ χ') {φ₀ : F}
  (hφ₀ : φ₀ ∉ k)

-- The scalar map `τ a = g (a + φ₀) - g φ₀`.
private noncomputable def tau (φ₀ a : F) : F' := hR.lift (a + φ₀) - hR.lift φ₀

include hdim hφ₀ in
private theorem lift_add_const {χ : F} (hχ : χ ∉ k) {a : F} (ha : a ∈ k) :
    hR.lift (a + χ) = hR.tau φ₀ a + hR.lift χ := by
  by_cases h : Indep3 k 1 φ₀ χ
  · have := hR.lift_add_const_exchange h ha
    rw [tau]
    linear_combination -this
  · obtain ⟨c, hc, d, hd, e⟩ := exists_eq_of_not_indep3 hφ₀ h
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hχ (by rw [e, zero_mul, add_zero]; exact hc)
    obtain ⟨χ'', h''⟩ := hdim φ₀ hφ₀
    have h₁ := hR.lift_add_const_exchange h'' ha
    have h₂ := hR.lift_add_const_exchange (h''.of_eq_add hc hd hd0 e) ha
    rw [tau]
    linear_combination h₂ - h₁

include hdim hφ₀ in
private theorem tau_add {a b : F} (ha : a ∈ k) (hb : b ∈ k) :
    hR.tau φ₀ (a + b) = hR.tau φ₀ a + hR.tau φ₀ b := by
  have hbφ : b + φ₀ ∉ k := fun h ↦ hφ₀ (by
    rw [show φ₀ = (b + φ₀) - b by ring]; exact k.sub_mem h hb)
  have e := hR.lift_add_const hdim hφ₀ hbφ ha
  simp only [tau] at e ⊢
  rw [show a + b + φ₀ = a + (b + φ₀) by ring, e]
  ring

private theorem tau_zero : hR.tau φ₀ 0 = 0 := by simp [tau]

include hdim hφ₀ in
private theorem tau_mem {a : F} (ha : a ∈ k) : hR.tau φ₀ a ∈ k' := by
  obtain ⟨χ', h'⟩ := hdim φ₀ hφ₀
  have hχ' : χ' ∉ k := h'.swap.not_mem
  have haφ : a + φ₀ ∉ k := fun h ↦ hφ₀ (by
    rw [show φ₀ = (a + φ₀) - a by ring]; exact k.sub_mem h ha)
  have haχ : a + χ' ∉ k := fun h ↦ hχ' (by
    rw [show χ' = (a + χ') - a by ring]; exact k.sub_mem h ha)
  obtain ⟨c, hc, d, hd, e⟩ := hR.lin 1 φ₀ a 1 1 (hR.lift φ₀) (hR.lift (a + φ₀)) ha k.one_mem
    hR.one (hR.lift_spec hφ₀).1 (by simpa using (hR.lift_spec haφ).1)
  obtain ⟨c', hc', d', hd', e'⟩ := hR.lin 1 χ' a 1 1 (hR.lift χ') (hR.lift (a + χ')) ha
    k.one_mem hR.one (hR.lift_spec hχ').1 (by simpa using (hR.lift_spec haχ).1)
  have e'' := hR.lift_add_const hdim hφ₀ hχ' ha
  have hind := hR.indep3_right h' (hR.lift_spec hφ₀).1 (hR.lift_spec hχ').1
  obtain ⟨i1, i2, i3⟩ := hind (c - c') (k'.sub_mem hc hc') (d - 1) (k'.sub_mem hd k'.one_mem)
    (1 - d') (k'.sub_mem k'.one_mem hd')
    (by rw [tau] at e''; linear_combination e' - e - e'')
  have : hR.tau φ₀ a = c := by
    rw [tau, e]
    linear_combination hR.lift φ₀ * i2
  rw [this]
  exact hc

include hdim hφ₀ in
private theorem tau_one : hR.tau φ₀ 1 = 1 := by
  have h1φ : 1 + φ₀ ∉ k := fun h ↦ hφ₀ (by
    rw [show φ₀ = (1 + φ₀) - 1 by ring]; exact k.sub_mem h k.one_mem)
  obtain ⟨l, hl, el⟩ := hR.unique_right _ _ _ (hR.lift_spec hφ₀).2 (hR.lift_spec h1φ).1
  have e := hR.lift_add_const hdim hφ₀ hφ₀ k.one_mem
  have hψ : hR.lift φ₀ ∉ k' := hR.not_mem_right hφ₀ (hR.lift_spec hφ₀).1
  have ht := hR.tau_mem hdim hφ₀ k.one_mem
  have hl1 : l = 1 := by
    by_contra hl1
    exact hψ (by
      rw [show hR.lift φ₀ = (l - hR.tau φ₀ 1) / (1 - l) by
        field_simp [sub_ne_zero.mpr (Ne.symm hl1)]; linear_combination el - e]
      exact k'.div_mem (k'.sub_mem hl ht) (k'.sub_mem k'.one_mem hl))
  rw [hl1] at el
  linear_combination el - e

include hdim hφ₀ in
private theorem lift_smul {χ : F} (hχ : χ ∉ k) {a : F} (ha : a ∈ k) (ha0 : a ≠ 0) :
    hR.lift (a * χ) = hR.tau φ₀ a * hR.lift χ := by
  have haχ : a * χ ∉ k := fun h ↦ hχ (by
    rw [show χ = a⁻¹ * (a * χ) by field_simp]; exact k.mul_mem (k.inv_mem ha) h)
  have h1χ : 1 + χ ∉ k := fun h ↦ hχ (by
    rw [show χ = (1 + χ) - 1 by ring]; exact k.sub_mem h k.one_mem)
  have ha1χ : a * (1 + χ) ∉ k := fun h ↦ h1χ (by
    rw [show 1 + χ = a⁻¹ * (a * (1 + χ)) by field_simp]; exact k.mul_mem (k.inv_mem ha) h)
  obtain ⟨μ, hμ, eμ⟩ := hR.unique_right _ _ _ (hR.smul_left _ _ a (hR.lift_spec hχ).1 ha ha0)
    (hR.lift_spec haχ).1
  obtain ⟨μ', hμ', eμ'⟩ := hR.unique_right _ _ _
    (hR.smul_left _ _ a (hR.lift_spec h1χ).1 ha ha0) (hR.lift_spec ha1χ).1
  have e₁ := hR.lift_add_const hdim hφ₀ hχ k.one_mem
  have e₂ := hR.lift_add_const hdim hφ₀ haχ ha
  rw [hR.tau_one hdim hφ₀] at e₁
  rw [show a * (1 + χ) = a + a * χ by ring, e₂, e₁, eμ] at eμ'
  have hψ : hR.lift χ ∉ k' := hR.not_mem_right hχ (hR.lift_spec hχ).1
  have ht := hR.tau_mem hdim hφ₀ ha
  have hμμ : μ = μ' := by
    by_contra hne
    exact hψ (by
      rw [show hR.lift χ = (μ' - hR.tau φ₀ a) / (μ - μ') by
        field_simp [sub_ne_zero.mpr hne]; linear_combination eμ']
      exact k'.div_mem (k'.sub_mem hμ' ht) (k'.sub_mem hμ hμ'))
  rw [eμ, hμμ]
  rw [hμμ] at eμ'
  have : hR.tau φ₀ a = μ' := by linear_combination eμ'
  rw [this]

include hdim hφ₀ in
private theorem tau_mul {a b : F} (ha : a ∈ k) (hb : b ∈ k) :
    hR.tau φ₀ (a * b) = hR.tau φ₀ a * hR.tau φ₀ b := by
  obtain rfl | ha0 := eq_or_ne a 0
  · simp [tau_zero]
  obtain rfl | hb0 := eq_or_ne b 0
  · simp [tau_zero]
  have hbφ : b * φ₀ ∉ k := fun h ↦ hφ₀ (by
    rw [show φ₀ = b⁻¹ * (b * φ₀) by field_simp]; exact k.mul_mem (k.inv_mem hb) h)
  have e₁ := hR.lift_smul hdim hφ₀ hφ₀ (k.mul_mem ha hb) (mul_ne_zero ha0 hb0)
  have e₂ := hR.lift_smul hdim hφ₀ hbφ ha ha0
  have e₃ := hR.lift_smul hdim hφ₀ hφ₀ hb hb0
  rw [mul_assoc, e₂, e₃] at e₁
  have hψ0 : hR.lift φ₀ ≠ 0 := (hR.ne_zero _ _ (hR.lift_spec hφ₀).1).2
  have := mul_right_cancel₀ hψ0 (show hR.tau φ₀ (a * b) * hR.lift φ₀ =
    (hR.tau φ₀ a * hR.tau φ₀ b) * hR.lift φ₀ by rw [← e₁]; ring)
  exact this

include hdim hφ₀ in
private theorem tau_ne_zero {a : F} (ha : a ∈ k) (ha0 : a ≠ 0) : hR.tau φ₀ a ≠ 0 := by
  intro h
  have := hR.tau_mul hdim hφ₀ ha (k.inv_mem ha)
  rw [mul_inv_cancel₀ ha0, hR.tau_one hdim hφ₀, h, zero_mul] at this
  exact one_ne_zero this

include hdim hφ₀ in
private theorem exists_tau_eq {c : F'} (hc : c ∈ k') : ∃ a ∈ k, hR.tau φ₀ a = c := by
  obtain rfl | hc0 := eq_or_ne c 0
  · exact ⟨0, k.zero_mem, hR.tau_zero⟩
  have hψ : hR.lift φ₀ ∉ k' := hR.not_mem_right hφ₀ (hR.lift_spec hφ₀).1
  have hcψ : c + hR.lift φ₀ ∉ k' := fun h ↦ hψ (by
    rw [show hR.lift φ₀ = (c + hR.lift φ₀) - c by ring]; exact k'.sub_mem h hc)
  have hcψ0 : c + hR.lift φ₀ ≠ 0 := fun h ↦ hcψ (h ▸ k'.zero_mem)
  obtain ⟨φ, hφ⟩ := hR.exists_left _ hcψ0
  obtain ⟨a, ha, b, hb, e⟩ := hR.lin' 1 (hR.lift φ₀) c 1 1 φ₀ φ hc k'.one_mem hR.one
    (hR.lift_spec hφ₀).1 (by simpa using hφ)
  have hφk : φ ∉ k := hR.not_mem_left hcψ hφ
  have hb0 : b ≠ 0 := by
    rintro rfl
    exact hφk (by rw [e]; simpa using ha)
  have h1 : R (b⁻¹ * a + φ₀) (c + hR.lift φ₀) := by
    have := hR.smul_left _ _ b⁻¹ hφ (k.inv_mem hb) (inv_ne_zero hb0)
    convert this using 1
    rw [e]
    field_simp
  have hbaφ : b⁻¹ * a + φ₀ ∉ k := hR.not_mem_left hcψ h1
  have e₂ := hR.lift_add_const hdim hφ₀ hφ₀ (k.mul_mem (k.inv_mem hb) ha)
  obtain ⟨l, hl, el⟩ := hR.unique_right _ _ _ h1 (hR.lift_spec hbaφ).1
  rw [e₂] at el
  have ht := hR.tau_mem hdim hφ₀ (k.mul_mem (k.inv_mem hb) ha)
  have hl1 : l = 1 := by
    by_contra hl1
    exact hψ (by
      rw [show hR.lift φ₀ = (l * c - hR.tau φ₀ (b⁻¹ * a)) / (1 - l) by
        rw [eq_div_iff (sub_ne_zero.mpr (Ne.symm hl1))]; linear_combination el]
      exact k'.div_mem (k'.sub_mem (k'.mul_mem hl hc) ht) (k'.sub_mem k'.one_mem hl))
  rw [hl1] at el
  exact ⟨b⁻¹ * a, k.mul_mem (k.inv_mem hb) ha, by linear_combination el⟩

open scoped Classical in
-- The map `F → F'`: the scalar map `τ` on `k` and the normalized lift outside `k`.
private noncomputable def toFun (φ₀ x : F) : F' := if x ∈ k then hR.tau φ₀ x else hR.lift x

private theorem toFun_of_mem {x : F} (hx : x ∈ k) : hR.toFun φ₀ x = hR.tau φ₀ x := by
  rw [toFun, ite_eq_left hx]

private theorem toFun_of_not_mem {x : F} (hx : x ∉ k) : hR.toFun φ₀ x = hR.lift x := by
  rw [toFun, ite_eq_right hx]

private theorem toFun_zero : hR.toFun φ₀ 0 = 0 := by
  rw [hR.toFun_of_mem k.zero_mem, hR.tau_zero]

include hdim hφ₀ in
private theorem toFun_one : hR.toFun φ₀ 1 = 1 := by
  rw [hR.toFun_of_mem k.one_mem, hR.tau_one hdim hφ₀]

include hdim hφ₀ in
private theorem toFun_add (x y : F) : hR.toFun φ₀ (x + y) = hR.toFun φ₀ x + hR.toFun φ₀ y := by
  by_cases hx : x ∈ k
  · by_cases hy : y ∈ k
    · rw [hR.toFun_of_mem (k.add_mem hx hy), hR.toFun_of_mem hx, hR.toFun_of_mem hy,
        hR.tau_add hdim hφ₀ hx hy]
    · have hxy : x + y ∉ k := fun h ↦ hy (by
        rw [show y = (x + y) - x by ring]; exact k.sub_mem h hx)
      rw [hR.toFun_of_not_mem hxy, hR.toFun_of_mem hx, hR.toFun_of_not_mem hy,
        hR.lift_add_const hdim hφ₀ hy hx]
  · by_cases hy : y ∈ k
    · have hxy : x + y ∉ k := fun h ↦ hx (by
        rw [show x = (x + y) - y by ring]; exact k.sub_mem h hy)
      rw [hR.toFun_of_not_mem hxy, hR.toFun_of_not_mem hx, hR.toFun_of_mem hy, add_comm x y,
        hR.lift_add_const hdim hφ₀ hx hy, add_comm]
    · rw [hR.toFun_of_not_mem hx, hR.toFun_of_not_mem hy]
      by_cases h : Indep3 k 1 x y
      · have hxy : x + y ∉ k := by
          intro hs
          have := h (x + y) hs (-1) (k.neg_mem k.one_mem) (-1) (k.neg_mem k.one_mem) (by ring)
          exact one_ne_zero (neg_eq_zero.mp this.2.1)
        rw [hR.toFun_of_not_mem hxy, hR.lift_add h]
      · obtain ⟨a, ha, b, hb, e⟩ := exists_eq_of_not_indep3 hx h
        have hb0 : b ≠ 0 := by
          rintro rfl
          exact hy (by rw [e, zero_mul, add_zero]; exact ha)
        have hbx : b * x ∉ k := fun h ↦ hx (by
          rw [show x = b⁻¹ * (b * x) by field_simp]; exact k.mul_mem (k.inv_mem hb) h)
        rw [e, hR.lift_add_const hdim hφ₀ hbx ha, hR.lift_smul hdim hφ₀ hx hb hb0]
        have h1b := hR.tau_add hdim hφ₀ k.one_mem hb
        rw [hR.tau_one hdim hφ₀] at h1b
        by_cases hb1 : 1 + b = 0
        · rw [show x + (a + b * x) = a + (1 + b) * x by ring, hb1, zero_mul, add_zero,
            hR.toFun_of_mem ha]
          rw [hb1, hR.tau_zero] at h1b
          linear_combination hR.lift x * h1b
        · have h1bx : (1 + b) * x ∉ k := fun h ↦ hx (by
            rw [show x = (1 + b)⁻¹ * ((1 + b) * x) by field_simp]
            exact k.mul_mem (k.inv_mem (k.add_mem k.one_mem hb)) h)
          have hs : a + (1 + b) * x ∉ k := fun h ↦ h1bx (by
            rw [show (1 + b) * x = (a + (1 + b) * x) - a by ring]; exact k.sub_mem h ha)
          rw [show x + (a + b * x) = a + (1 + b) * x by ring, hR.toFun_of_not_mem hs,
            hR.lift_add_const hdim hφ₀ h1bx ha,
            hR.lift_smul hdim hφ₀ hx (k.add_mem k.one_mem hb) hb1, h1b]
          ring

include hdim hφ₀ in
private theorem toFun_smul {a : F} (ha : a ∈ k) (x : F) :
    hR.toFun φ₀ (a * x) = hR.tau φ₀ a * hR.toFun φ₀ x := by
  obtain rfl | ha0 := eq_or_ne a 0
  · rw [zero_mul, hR.toFun_zero, hR.tau_zero, zero_mul]
  by_cases hx : x ∈ k
  · rw [hR.toFun_of_mem (k.mul_mem ha hx), hR.toFun_of_mem hx, hR.tau_mul hdim hφ₀ ha hx]
  · have hax : a * x ∉ k := fun h ↦ hx (by
      rw [show x = a⁻¹ * (a * x) by field_simp]; exact k.mul_mem (k.inv_mem ha) h)
    rw [hR.toFun_of_not_mem hax, hR.toFun_of_not_mem hx, hR.lift_smul hdim hφ₀ hx ha ha0]

include hdim hφ₀ in
private theorem rel_toFun {x : F} (hx0 : x ≠ 0) : R x (hR.toFun φ₀ x) := by
  by_cases hx : x ∈ k
  · rw [hR.toFun_of_mem hx]
    have h1 : R (x * 1) 1 := hR.smul_left 1 1 x hR.one hx hx0
    have h2 := hR.smul_right _ _ _ h1 (hR.tau_mem hdim hφ₀ hx) (hR.tau_ne_zero hdim hφ₀ hx hx0)
    simpa using h2
  · rw [hR.toFun_of_not_mem hx]
    exact (hR.lift_spec hx).1

include hdim hφ₀ in
private theorem toFun_mul (x y : F) : hR.toFun φ₀ (x * y) = hR.toFun φ₀ x * hR.toFun φ₀ y := by
  obtain rfl | hx0 := eq_or_ne x 0
  · rw [zero_mul, hR.toFun_zero, zero_mul]
  obtain rfl | hy0 := eq_or_ne y 0
  · rw [mul_zero, hR.toFun_zero, mul_zero]
  by_cases hy : y ∈ k
  · rw [mul_comm x y, hR.toFun_smul hdim hφ₀ hy, hR.toFun_of_mem hy, mul_comm]
  have hΦx : hR.toFun φ₀ x ≠ 0 := (hR.ne_zero _ _ (hR.rel_toFun hdim hφ₀ hx0)).2
  have h1y : 1 + y ≠ 0 := fun h ↦ hy (by
    rw [show y = -1 by linear_combination h]; exact k.neg_mem k.one_mem)
  obtain ⟨μ, hμ, eμ⟩ := hR.unique_right _ _ _
    (hR.mul _ _ _ _ (hR.rel_toFun hdim hφ₀ hx0) (hR.rel_toFun hdim hφ₀ hy0))
    (hR.rel_toFun hdim hφ₀ (mul_ne_zero hx0 hy0))
  obtain ⟨μ₁, hμ₁, eμ₁⟩ := hR.unique_right _ _ _
    (hR.mul _ _ _ _ (hR.rel_toFun hdim hφ₀ hx0) (hR.rel_toFun hdim hφ₀ h1y))
    (hR.rel_toFun hdim hφ₀ (mul_ne_zero hx0 h1y))
  rw [mul_add, mul_one, hR.toFun_add hdim hφ₀, hR.toFun_add hdim hφ₀, hR.toFun_one hdim hφ₀,
    eμ] at eμ₁
  have hψ : hR.toFun φ₀ y ∉ k' := by
    rw [hR.toFun_of_not_mem hy]
    exact hR.not_mem_right hy (hR.lift_spec hy).1
  have key : (1 - μ₁) + (μ - μ₁) * hR.toFun φ₀ y = 0 := by
    have := mul_left_cancel₀ hΦx (show hR.toFun φ₀ x * (1 + μ * hR.toFun φ₀ y) =
      hR.toFun φ₀ x * (μ₁ * (1 + hR.toFun φ₀ y)) by linear_combination eμ₁)
    linear_combination this
  have hμμ : μ - μ₁ = 0 := by
    by_contra hne
    exact hψ (by
      rw [show hR.toFun φ₀ y = (μ₁ - 1) / (μ - μ₁) by
        rw [eq_div_iff hne]; linear_combination key]
      exact k'.div_mem (k'.sub_mem hμ₁ k'.one_mem) (k'.sub_mem hμ hμ₁))
  have hμ1 : μ = 1 := by
    rw [hμμ, zero_mul, add_zero] at key
    linear_combination hμμ - key
  rw [eμ, hμ1, one_mul]

include hdim hφ₀ in
private theorem toFun_surjective : Function.Surjective (hR.toFun φ₀) := by
  intro ψ
  obtain rfl | hψ0 := eq_or_ne ψ 0
  · exact ⟨0, hR.toFun_zero⟩
  obtain ⟨φ, hφ⟩ := hR.exists_left ψ hψ0
  have hφ0 := (hR.ne_zero _ _ hφ).1
  obtain ⟨c, hc, ec⟩ := hR.unique_right _ _ _ (hR.rel_toFun hdim hφ₀ hφ0) hφ
  obtain ⟨a, ha, ea⟩ := hR.exists_tau_eq hdim hφ₀ hc
  exact ⟨a * φ, by rw [hR.toFun_smul hdim hφ₀ ha, ea, ec]⟩

end Scalars

/-- **Fundamental theorem of projective geometry, multiplicative form.** A projective relation
`R` between `F` and `F'` relative to subfields `k` and `k'`, where every element outside `k` has
a partner making `1, χ, χ'` independent and some element lies outside `k`, that is, where `F` has
dimension at least three over `k`, comes from a ring isomorphism `Φ : F ≃+* F'`: `R φ (Φ φ)` for
every nonzero `φ`.

Source: [J. Kollár, M. Lieblich, M. Olsson and W. Sawin, *What Determines an Algebraic Variety?*
(web version, Theorem 1.1.2, p. 6)][kollar2023determines], for bijections between projective spaces
of dimension at least two that map linear subspaces to linear subspaces; also [E. Artin, *Geometric
Algebra* (Chapter II, §10, Theorem 2.26, pp. 88–91)][artin1957geometric] (not read; unverified).
Studying a function field through its units modulo constants, at once a group and a projective
space, is presented as an extension of the program of F. Bogomolov and Y. Tschinkel in [J. Kollár,
M. Lieblich, M. Olsson and W. Sawin, *What Determines an Algebraic Variety?* (web version, §1.6,
p. 18)][kollar2023determines]. The statement for a relation between two fields is formalized
here. -/
theorem exists_ringEquiv (hR : ProjRel k k' R) (hdim : ∀ χ : F, χ ∉ k → ∃ χ', Indep3 k 1 χ χ')
    {φ₀ : F} (hφ₀ : φ₀ ∉ k) : ∃ Φ : F ≃+* F', ∀ φ, φ ≠ 0 → R φ (Φ φ) := by
  let f : F →+* F' :=
    { toFun := hR.toFun φ₀
      map_one' := hR.toFun_one hdim hφ₀
      map_mul' := hR.toFun_mul hdim hφ₀
      map_zero' := hR.toFun_zero
      map_add' := hR.toFun_add hdim hφ₀ }
  exact ⟨RingEquiv.ofBijective f ⟨f.injective, hR.toFun_surjective hdim hφ₀⟩,
    fun φ hφ ↦ hR.rel_toFun hdim hφ₀ hφ⟩

end ProjRel

end MathlibExt.FieldTheory
