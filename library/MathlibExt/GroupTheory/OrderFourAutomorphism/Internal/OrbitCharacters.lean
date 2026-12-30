/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.CharacterCounting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Characters in an orbit under a group acting with vanishing triple commutators

Let a group `B` act on abelian groups `V` and `F`, `V` finite, and let `f : V × V → F` be
`B`-equivariant and biadditive. For a character `φ` of `F` let `k φ` be the index of the radical of
`φ ∘ f`. If `k χ₀ ≤ K₀`, and the elements `β b c = (b - 1)(c - 1) χ₀`, `b, c ∈ B₃`, lie in a group
of characters on which `k` is bounded, then `k` is bounded on the span of the orbit `B₃ χ₀`
(`index_rad_le_of_mem_span`). If the triple commutators of a subgroup `B₂` of `B` vanish on `F`,
then `β` is additive in each argument on `B₂` (`beta_mul_left`, `beta_mul_right`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.OrbitCharacters

open AddChar CharacterCounting

variable {B F V : Type*} [Group B] [AddCommGroup F] [DistribMulAction B F] [AddCommGroup V]
  [DistribMulAction B V]

/-- The translate `b • φ` of a character `φ`, with values `(b • φ) z = φ (b⁻¹ • z)`. -/
def trc (b : B) (φ : AddChar F ℂ) : AddChar F ℂ :=
  φ.compAddMonoidHom (DistribSMul.toAddMonoidHom F b⁻¹)

private theorem trc_apply (b : B) (φ : AddChar F ℂ) (z : F) : trc b φ z = φ (b⁻¹ • z) :=
  compAddMonoidHom_apply φ _ z

/-- The translate by a product `b * c` is the translate by `c`, then by `b`. -/
theorem trc_mul (b c : B) (φ : AddChar F ℂ) : trc (b * c) φ = trc b (trc c φ) := by
  ext z
  simp only [trc_apply, mul_inv_rev, mul_smul]

/-- The translate by the identity is the character itself. -/
theorem trc_one (φ : AddChar F ℂ) : trc (1 : B) φ = φ := by
  ext z
  simp only [trc_apply, inv_one, one_smul]

/-- The translate of a sum of characters is the sum of their translates. -/
theorem trc_add (b : B) (φ ψ : AddChar F ℂ) : trc b (φ + ψ) = trc b φ + trc b ψ := by
  ext z
  rfl

/-- The translate of the opposite of a character is the opposite of its translate. -/
theorem trc_neg (b : B) (φ : AddChar F ℂ) : trc b (-φ) = -trc b φ := by
  ext z
  simp only [trc_apply, AddChar.neg_apply, smul_neg]

/-- The translate of the trivial character is trivial. -/
theorem trc_zero (b : B) : trc b (0 : AddChar F ℂ) = 0 := by
  ext z
  rfl

section Radicals

variable [Finite V] (f : V →+ V →+ F) (hf : ∀ (b : B) (x y : V), f (b • x) (b • y) = b • f x y)
include hf

omit [Finite V] in
private theorem mem_rad_trc {b : B} {φ : AddChar F ℂ} {x : V} :
    x ∈ rad f (trc b φ) ↔ b⁻¹ • x ∈ rad f φ := by
  rw [mem_rad, mem_rad]
  constructor
  · intro h y
    have h1 := h (b • y)
    rw [trc_apply, ← hf, inv_smul_smul] at h1
    exact h1
  · intro h y
    rw [trc_apply, ← hf]
    exact h _

omit [Finite V] in
/-- If `f` is `B`-equivariant, the radicals of a character and of its translates have the same
index. -/
theorem index_rad_trc (b : B) (φ : AddChar F ℂ) : (rad f (trc b φ)).index = (rad f φ).index := by
  have h : rad f (trc b φ) = (rad f φ).comap (DistribSMul.toAddMonoidHom V b⁻¹) := by
    ext x
    rw [mem_rad_trc f hf]
    rfl
  rw [h]
  exact AddSubgroup.index_comap_of_surjective _ fun y => ⟨b • y, by
    change b⁻¹ • b • y = y
    rw [inv_smul_smul]⟩

end Radicals

section Kappa

variable [Finite V] (f : V →+ V →+ F)

omit [Finite V] in
private theorem rad_add_ge (φ ψ : AddChar F ℂ) : rad f φ ⊓ rad f ψ ≤ rad f (φ + ψ) :=
    fun x hx y => by
  rw [AddChar.add_apply, hx.1 y, hx.2 y, mul_one]

/-- If `V` is finite, the radical of `φ + ψ` has index at most the product of the indices of the
radicals of `φ` and `ψ`. -/
theorem index_rad_add_le (φ ψ : AddChar F ℂ) :
    (rad f (φ + ψ)).index ≤ (rad f φ).index * (rad f ψ).index :=
  (Nat.le_of_dvd (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)
    (AddSubgroup.index_dvd_of_le (rad_add_ge f φ ψ))).trans AddSubgroup.index_inf_le

omit [Finite V] in
private theorem rad_zsmul_ge (n : ℤ) (φ : AddChar F ℂ) : rad f φ ≤ rad f (n • φ) := by
  intro x hx y
  rw [zsmul_apply, hx y, one_zpow]

private theorem index_rad_zsmul_le (n : ℤ) (φ : AddChar F ℂ) :
    (rad f (n • φ)).index ≤ (rad f φ).index :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite)
    (AddSubgroup.index_dvd_of_le (rad_zsmul_ge f n φ))

/-- If `V` is finite, the radical of `-φ` has index at most that of the radical of `φ`. -/
theorem index_rad_neg (φ : AddChar F ℂ) : (rad f (-φ)).index ≤ (rad f φ).index := by
  have h := index_rad_zsmul_le f (-1) φ
  rwa [neg_one_zsmul] at h

omit [Finite V] in
private theorem index_rad_zero : (rad f (0 : AddChar F ℂ)).index = 1 := by
  rw [AddSubgroup.index_eq_one]
  exact top_unique fun x _ y => rfl

/-- For a biadditive map `f : V × V → F` of finite abelian groups and `1 ≤ K`, if the radical
index is at most `K` on a set `T` of characters, it is at most `K ^ |⟨T⟩|` on the additive
subgroup `⟨T⟩` generated by `T`. -/
theorem index_rad_le_of_mem_closure [Finite F] (T : Set (AddChar F ℂ)) {K : ℕ} (hK : 1 ≤ K)
    (hT : ∀ t ∈ T, (rad f t).index ≤ K) :
    ∀ φ ∈ AddSubgroup.closure T, (rad f φ).index ≤ K ^ Nat.card (AddSubgroup.closure T) := by
  classical
  -- grow a subgroup inside the span, one generator at a time
  have key : ∀ (d : ℕ) (S : AddSubgroup (AddChar F ℂ)) (a : ℕ), S ≤ AddSubgroup.closure T →
      Nat.card (AddSubgroup.closure T) - Nat.card S ≤ d → (∀ s ∈ S, (rad f s).index ≤ K ^ a) →
      ∀ φ ∈ AddSubgroup.closure T, (rad f φ).index ≤ K ^ (a + d) := by
    intro d
    induction d with
    | zero =>
      intro S a hS hd hSa φ hφ
      have h1 : Nat.card (AddSubgroup.closure T) ≤ Nat.card S := by omega
      have h2 : S = AddSubgroup.closure T := AddSubgroup.eq_of_le_of_card_ge hS h1
      rw [add_zero]
      exact hSa φ (h2 ▸ hφ)
    | succ d ih =>
      intro S a hS hd hSa φ hφ
      by_cases hT' : T ⊆ S
      · have h2 : AddSubgroup.closure T ≤ S := (AddSubgroup.closure_le S).mpr hT'
        exact (hSa φ (h2 hφ)).trans (Nat.pow_le_pow_right hK (by omega))
      · obtain ⟨t, htT, htS⟩ := Set.not_subset.mp hT'
        let S' := S ⊔ AddSubgroup.zmultiples t
        have hS' : S' ≤ AddSubgroup.closure T := sup_le hS (by
          rw [AddSubgroup.zmultiples_le]
          exact AddSubgroup.subset_closure htT)
        have hlt : S < S' := lt_of_le_of_ne le_sup_left fun he =>
          htS (he ▸ AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples t))
        have hcard : Nat.card S < Nat.card S' := AddSubgroup.card_lt_of_lt hlt
        refine (ih S' (a + 1) hS' (by omega) ?_ φ hφ).trans
          (Nat.pow_le_pow_right hK (by omega))
        intro s hs
        obtain ⟨u, hu, v, hv, rfl⟩ := AddSubgroup.mem_sup.mp hs
        obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hv
        refine (index_rad_add_le f u (n • t)).trans ?_
        rw [pow_succ]
        exact Nat.mul_le_mul (hSa u hu) ((index_rad_zsmul_le f n t).trans (hT t htT))
  refine fun φ hφ => (key _ ⊥ 0 bot_le le_rfl (fun s hs => ?_) φ hφ).trans
    (Nat.pow_le_pow_right hK (by omega))
  rw [(AddSubgroup.mem_bot).mp hs, index_rad_zero, pow_zero]

end Kappa

/-- The character `(b - 1)(c - 1) χ₀`, written with translates of `χ₀`. -/
def beta (χ₀ : AddChar F ℂ) (b c : B) : AddChar F ℂ :=
  trc (b * c) χ₀ - trc b χ₀ - trc c χ₀ + χ₀

section Span

variable [Finite V] (f : V →+ V →+ F) (hf : ∀ (b : B) (x y : V), f (b • x) (b • y) = b • f x y)
include hf

/-- **Bounded on the span of an orbit.** Let `V` be finite and `f` be `B`-equivariant. Suppose that
the radical of `χ₀` has index at most `K₀`, and that some group `W` of characters contains
`beta χ₀ b c` for all `b, c` in a subgroup `B₃` and all its elements have radicals of index at most
`KW`. Then every element of the group generated by the translates of `χ₀` by `B₃` has a radical of
index at most `K₀ * (K₀ * K₀ * KW)`. -/
theorem index_rad_le_of_mem_span (χ₀ : AddChar F ℂ) {K₀ KW : ℕ}
    (hχ₀ : (rad f χ₀).index ≤ K₀) (B₃ : Subgroup B) (W : AddSubgroup (AddChar F ℂ))
    (hW : ∀ b ∈ B₃, ∀ c ∈ B₃, beta χ₀ b c ∈ W) (hKW : ∀ w ∈ W, (rad f w).index ≤ KW) :
    ∀ φ ∈ AddSubgroup.closure {φ | ∃ b ∈ B₃, φ = trc b χ₀},
      (rad f φ).index ≤ K₀ * (K₀ * K₀ * KW) := by
  let Λ' : AddSubgroup (AddChar F ℂ) :=
    { carrier := {φ | ∃ (n : ℤ), ∃ b ∈ B₃, ∃ w ∈ W, φ = n • χ₀ + (trc b χ₀ - χ₀) + w}
      zero_mem' := ⟨0, 1, one_mem _, 0, zero_mem _, by rw [trc_one, zero_zsmul]; abel⟩
      add_mem' := by
        rintro _ _ ⟨n, b, hb, w, hw, rfl⟩ ⟨n', b', hb', w', hw', rfl⟩
        refine ⟨n + n', b * b', mul_mem hb hb', w + w' - beta χ₀ b b',
          sub_mem (add_mem hw hw') (hW b hb b' hb'), ?_⟩
        rw [add_zsmul, beta]
        abel
      neg_mem' := by
        rintro _ ⟨n, b, hb, w, hw, rfl⟩
        refine ⟨-n, b⁻¹, inv_mem hb, beta χ₀ b b⁻¹ - w, sub_mem (hW b hb _ (inv_mem hb)) hw, ?_⟩
        rw [neg_zsmul, beta, mul_inv_cancel, trc_one]
        abel }
  have hle : AddSubgroup.closure {φ | ∃ b ∈ B₃, φ = trc b χ₀} ≤ Λ' := by
    refine (AddSubgroup.closure_le _).mpr ?_
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨1, b, hb, 0, zero_mem _, by rw [one_zsmul]; abel⟩
  intro φ hφ
  obtain ⟨n, b, hb, w, hw, rfl⟩ := hle hφ
  have h1 : (rad f (n • χ₀)).index ≤ K₀ := (index_rad_zsmul_le f n χ₀).trans hχ₀
  have h2 : (rad f (trc b χ₀ - χ₀)).index ≤ K₀ * K₀ := by
    rw [sub_eq_add_neg]
    refine (index_rad_add_le f _ _).trans (Nat.mul_le_mul ?_ ((index_rad_neg f χ₀).trans hχ₀))
    rw [index_rad_trc f hf]
    exact hχ₀
  calc (rad f (n • χ₀ + (trc b χ₀ - χ₀) + w)).index
      ≤ (rad f (n • χ₀ + (trc b χ₀ - χ₀))).index * (rad f w).index := index_rad_add_le f _ _
    _ ≤ ((rad f (n • χ₀)).index * (rad f (trc b χ₀ - χ₀)).index) * KW :=
        Nat.mul_le_mul (index_rad_add_le f _ _) (hKW w hw)
    _ ≤ (K₀ * (K₀ * K₀)) * KW := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) le_rfl
    _ = K₀ * (K₀ * K₀ * KW) := by ring

end Span

/-- The additive endomorphism of `F` whose composite with `χ₀` is `beta χ₀ b c`. -/
private def betaHom (b c : B) : F →+ F where
  toFun z := (b * c)⁻¹ • z - b⁻¹ • z - c⁻¹ • z + z
  map_zero' := by simp
  map_add' x y := by simp only [smul_add]; abel

private theorem beta_eq (χ₀ : AddChar F ℂ) (b c : B) :
    beta χ₀ b c = χ₀.compAddMonoidHom (betaHom b c) := by
  ext z
  rw [beta, AddChar.add_apply, AddChar.sub_apply, AddChar.sub_apply, trc_apply, trc_apply,
    trc_apply, compAddMonoidHom_apply]
  change _ = χ₀ ((b * c)⁻¹ • z - b⁻¹ • z - c⁻¹ • z + z)
  rw [sub_eq_add_neg, sub_eq_add_neg, map_add_eq_mul, map_add_eq_mul, map_add_eq_mul, smul_neg,
    smul_neg]

private theorem compAddMonoidHom_add (χ : AddChar F ℂ) (g h : F →+ F) :
    χ.compAddMonoidHom (g + h) = χ.compAddMonoidHom g + χ.compAddMonoidHom h := by
  ext z
  simp only [compAddMonoidHom_apply, AddMonoidHom.add_apply, map_add_eq_mul, AddChar.add_apply]

section Triple

variable {B₂ : Subgroup B}
  (htrip : ∀ b ∈ B₂, ∀ b' ∈ B₂, ∀ b'' ∈ B₂, ∀ z : F,
    b • (b' • (b'' • z - z) - (b'' • z - z)) - (b' • (b'' • z - z) - (b'' • z - z)) = 0)
include htrip

/-- If `(b - 1)(b' - 1)(b'' - 1)` is zero on `F` for all `b, b', b''` in the subgroup `B₂`, then
`beta χ₀ (b * b') c = beta χ₀ b c + beta χ₀ b' c` for `b, b', c ∈ B₂`. -/
theorem beta_mul_left (χ₀ : AddChar F ℂ) {b b' c : B} (hb : b ∈ B₂) (hb' : b' ∈ B₂)
    (hc : c ∈ B₂) : beta χ₀ (b * b') c = beta χ₀ b c + beta χ₀ b' c := by
  rw [beta_eq, beta_eq, beta_eq, ← compAddMonoidHom_add]
  congr 1
  ext z
  have h := htrip c⁻¹ (inv_mem hc) b'⁻¹ (inv_mem hb') b⁻¹ (inv_mem hb) z
  simp only [betaHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply]
  rw [← sub_eq_zero]
  rw [← h]
  simp only [mul_inv_rev, mul_smul, smul_sub]
  abel

/-- If `(b - 1)(b' - 1)(b'' - 1)` is zero on `F` for all `b, b', b''` in the subgroup `B₂`, then
`beta χ₀ b (c * c') = beta χ₀ b c + beta χ₀ b c'` for `b, c, c' ∈ B₂`. -/
theorem beta_mul_right (χ₀ : AddChar F ℂ) {b c c' : B} (hb : b ∈ B₂) (hc : c ∈ B₂)
    (hc' : c' ∈ B₂) : beta χ₀ b (c * c') = beta χ₀ b c + beta χ₀ b c' := by
  rw [beta_eq, beta_eq, beta_eq, ← compAddMonoidHom_add]
  congr 1
  ext z
  have h := htrip c'⁻¹ (inv_mem hc') c⁻¹ (inv_mem hc) b⁻¹ (inv_mem hb) z
  simp only [betaHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply]
  rw [← sub_eq_zero]
  rw [← h]
  simp only [mul_inv_rev, mul_smul, smul_sub]
  abel

omit htrip in
/-- The character `beta χ₀ 1 c` is trivial. -/
theorem beta_one_left (χ₀ : AddChar F ℂ) (c : B) : beta χ₀ 1 c = 0 := by
  rw [beta, one_mul, trc_one]
  abel

/-- If `(b - 1)(b' - 1)(b'' - 1)` is zero on `F` for all `b, b', b''` in the subgroup `B₂`, then
`beta χ₀ b⁻¹ c = -beta χ₀ b c` for `b, c ∈ B₂`. -/
theorem beta_inv_left (χ₀ : AddChar F ℂ) {b c : B} (hb : b ∈ B₂) (hc : c ∈ B₂) :
    beta χ₀ b⁻¹ c = -beta χ₀ b c := by
  have h := beta_mul_left htrip χ₀ hb (inv_mem hb) hc
  rw [mul_inv_cancel, beta_one_left] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

omit htrip in
/-- The character `beta χ₀ b 1` is trivial. -/
theorem beta_one_right (χ₀ : AddChar F ℂ) (b : B) : beta χ₀ b 1 = 0 := by
  rw [beta, mul_one, trc_one]
  abel

/-- If `(b - 1)(b' - 1)(b'' - 1)` is zero on `F` for all `b, b', b''` in the subgroup `B₂`, then
`beta χ₀ b c⁻¹ = -beta χ₀ b c` for `b, c ∈ B₂`. -/
theorem beta_inv_right (χ₀ : AddChar F ℂ) {b c : B} (hb : b ∈ B₂) (hc : c ∈ B₂) :
    beta χ₀ b c⁻¹ = -beta χ₀ b c := by
  have h := beta_mul_right htrip χ₀ hb hc (inv_mem hc)
  rw [mul_inv_cancel, beta_one_right] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

end Triple

section Involution

variable (s : F →+ F) (τ : MulAut B)

/-- The composite `φ ∘ s` of a character `φ` of `F` with an endomorphism `s` of `F`: Mathlib's
`AddChar.compAddMonoidHom`. -/
abbrev sc (φ : AddChar F ℂ) : AddChar F ℂ := φ.compAddMonoidHom s

/-- The composite of a sum of characters with `s` is the sum of their composites with `s`. -/
theorem sc_add (φ ψ : AddChar F ℂ) : sc s (φ + ψ) = sc s φ + sc s ψ := by
  ext z
  rfl

/-- The composite of the opposite of a character with `s` is the opposite of its composite with `s`.
-/
theorem sc_neg (φ : AddChar F ℂ) : sc s (-φ) = -sc s φ := by
  ext z
  simp only [compAddMonoidHom_apply, AddChar.neg_apply, map_neg]

private theorem sc_sub (φ ψ : AddChar F ℂ) : sc s (φ - ψ) = sc s φ - sc s ψ := by
  rw [sub_eq_add_neg, sc_add, sc_neg, ← sub_eq_add_neg]

private theorem sc_trc (hτ : ∀ b, τ (τ b) = b) (hc : ∀ (b : B) (z : F), s (b • z) = τ b • s z)
    (b : B)
    (φ : AddChar F ℂ) : sc s (trc b φ) = trc (τ b) (sc s φ) := by
  ext z
  rw [compAddMonoidHom_apply, trc_apply, trc_apply, compAddMonoidHom_apply, hc, map_inv, hτ]

/-- If `τ² = 1`, `s (b • z) = τ b • s z` for all `b`, `z`, and `sc s χ₀ = χ₀`, then
`sc s (beta χ₀ b c) = beta χ₀ (τ b) (τ c)`. -/
theorem sc_beta (hτ : ∀ b, τ (τ b) = b) (hc : ∀ (b : B) (z : F), s (b • z) = τ b • s z)
    {χ₀ : AddChar F ℂ} (hχ : sc s χ₀ = χ₀) (b c : B) :
    sc s (beta χ₀ b c) = beta χ₀ (τ b) (τ c) := by
  simp only [beta, sc_add, sc_sub, sc_trc s τ hτ hc, hχ, map_mul]

/-- For finite abelian `F`, the number of characters fixed by precomposition with an endomorphism
`s` is at most the number of fixed points of `s`. -/
theorem card_fixed_sc_le [Finite F] :
    Nat.card {φ : AddChar F ℂ // sc s φ = φ} ≤ Nat.card {z : F // s z = z} := by
  classical
  let R : AddSubgroup F := (s - AddMonoidHom.id F).range
  -- fixed characters vanish on `R`, so they are characters of `F / R`
  have hR : ∀ φ : {φ : AddChar F ℂ // sc s φ = φ}, ∀ z ∈ R, (φ : AddChar F ℂ) z = 1 := by
    rintro ⟨φ, hφ⟩ _ ⟨z, rfl⟩
    have h1 : φ (s z) = φ z := congrArg (fun ψ : AddChar F ℂ => ψ z) hφ
    change φ (s z - z) = 1
    rw [sub_eq_add_neg, map_add_eq_mul, map_neg_eq_inv, h1, mul_inv_cancel₀]
    exact (AddChar.val_isUnit φ z).ne_zero
  let lift : {φ : AddChar F ℂ // sc s φ = φ} → AddChar (F ⧸ R) ℂ := fun φ =>
    { toFun := fun c => Quotient.liftOn' c (φ : AddChar F ℂ) (by
        intro a b hab
        have h1 := hR φ _ (QuotientAddGroup.leftRel_apply.mp hab)
        rw [map_add_eq_mul, map_neg_eq_inv] at h1
        have h2 : ((φ : AddChar F ℂ) a)⁻¹ * (φ : AddChar F ℂ) b = 1 := h1
        exact (inv_mul_eq_one₀ (AddChar.val_isUnit _ a).ne_zero).mp h2)
      map_zero_eq_one' := map_zero_eq_one (φ : AddChar F ℂ)
      map_add_eq_mul' := fun x y => by
        obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
        obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
        exact map_add_eq_mul (φ : AddChar F ℂ) x y }
  have hinj : Function.Injective lift := by
    intro φ ψ h
    refine Subtype.ext (DFunLike.ext _ _ fun z => ?_)
    exact congrArg (fun χ : AddChar (F ⧸ R) ℂ => χ (z : F ⧸ R)) h
  have hcard : Nat.card (AddChar (F ⧸ R) ℂ) = Nat.card (F ⧸ R) := by
    have := Fintype.ofFinite (F ⧸ R)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, AddChar.card_eq]
  -- `|F / R| = |ker (s - 1)|`
  have hker : Nat.card (F ⧸ R) = Nat.card (s - AddMonoidHom.id F).ker := by
    have h1 := AddSubgroup.card_mul_index (s - AddMonoidHom.id F).ker
    have h2 := AddSubgroup.card_mul_index R
    rw [AddSubgroup.index_ker] at h1
    rw [← AddSubgroup.index_eq_card]
    refine Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := R)) ?_
    rw [h2, ← h1, mul_comm]
  have hfix : Nat.card (s - AddMonoidHom.id F).ker = Nat.card {z : F // s z = z} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun z => by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, sub_eq_zero])
  calc Nat.card {φ : AddChar F ℂ // sc s φ = φ} ≤ Nat.card (AddChar (F ⧸ R) ℂ) :=
        Nat.card_le_card_of_injective _ hinj
    _ = Nat.card {z : F // s z = z} := by rw [hcard, hker, hfix]

end Involution

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.OrbitCharacters
