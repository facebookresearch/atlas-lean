/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Defs
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Finsupp.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic

/-!
# Non-passable varieties of groups (Kourovka Notebook Problem 8.26)

A. V. Kuznetsov calls a variety of groups passable when its subvarieties contain a maximal chain
that inclusion well-orders, and asks in Problem 8.26 of the Kourovka Notebook whether some variety
of groups fails to be passable. This module proves `nonPassableVarietyExists_holds`: such a variety
exists.
-/

namespace MathlibExt.GroupTheory.NonPassableVarietyKourovka8Problem26Wanted

/-!
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 8.26 (A. V.
Kuznetsov) (not read; unverified). UnsolvedMath record UM-00700478 (`KOU-8.26`), dataset
ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Subvarieties of the variety with laws `V` are given by their laws, the fully invariant subgroups `U
≥ V` of `FreeGroup ℕ` (`IsFullyInvariant` of Kourovka 3.53);
inclusion of varieties reverses inclusion of laws. An unrefinable chain of subvarieties is a maximal
chain of such `U`; it is well-ordered by inclusion of varieties when every nonempty subset has a
smallest variety, i.e. a largest set of laws.
-/

open MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Wanted
  (IsFullyInvariant)

/-- The variety with set of laws `V` is passable (A. V. Kuznetsov): some unrefinable (maximal)
chain of its subvarieties is well-ordered by inclusion. Subvarieties are given by their sets of
laws, the fully invariant subgroups `U ≥ V` of `FreeGroup ℕ`, a smaller variety having more laws;
so the chain `C` is a maximal chain of such `U` in which every nonempty subset has a largest
member (a smallest variety). -/
@[expose] public def IsPassable (V : Subgroup (FreeGroup ℕ)) : Prop :=
  ∃ C : Set (Subgroup (FreeGroup ℕ)), (∀ U ∈ C, IsFullyInvariant U ∧ V ≤ U) ∧
    IsChain (· ≤ ·) C ∧
    (∀ D : Set (Subgroup (FreeGroup ℕ)), (∀ U ∈ D, IsFullyInvariant U ∧ V ≤ U) →
      IsChain (· ≤ ·) D → C ⊆ D → D = C) ∧
    ∀ D ⊆ C, D.Nonempty → ∃ U ∈ D, ∀ U' ∈ D, U' ≤ U

/-- Kourovka 8.26 (A. V. Kuznetsov): there is a non-passable variety of groups. -/
@[expose] public def nonPassableVarietyExists : Prop :=
  ∃ V : Subgroup (FreeGroup ℕ), IsFullyInvariant V ∧ ¬ IsPassable V

open scoped commutatorElement

section Criterion

/-- A criterion for non-passability. The variety with laws `V` is not passable if there are words
`W n` with `W 0 ∉ V` and an endomorphism `τ` such that, modulo `V`, `τ` maps `W (n + 1)` to `W n`,
kills every substitution instance of `W 0`, and maps every substitution instance of `W (n + 1)` to
a substitution instance of `W n`. -/
private theorem not_isPassable_of_words {V : Subgroup (FreeGroup ℕ)} (hV : IsFullyInvariant V)
    (W : ℕ → FreeGroup ℕ) (τ : FreeGroup ℕ →* FreeGroup ℕ) (h0 : W 0 ∉ V)
    (h1 : ∀ n, (τ (W (n + 1)))⁻¹ * W n ∈ V)
    (h2 : ∀ φ : FreeGroup ℕ →* FreeGroup ℕ, τ (φ (W 0)) ∈ V)
    (h3 : ∀ n, ∀ φ : FreeGroup ℕ →* FreeGroup ℕ, ∃ φ' : FreeGroup ℕ →* FreeGroup ℕ,
      (φ' (W n))⁻¹ * τ (φ (W (n + 1))) ∈ V) : ¬ IsPassable V := by
  rintro ⟨C, hC, hchain, hmax, hwo⟩
  -- any admissible subgroup comparable with every member of `C` lies in `C`
  have hmem : ∀ L : Subgroup (FreeGroup ℕ), IsFullyInvariant L → V ≤ L →
      (∀ K ∈ C, K ≤ L ∨ L ≤ K) → L ∈ C := by
    intro L hL hVL hcomp
    have := hmax (insert L C) (by
      rintro U (rfl | hU)
      exacts [⟨hL, hVL⟩, hC U hU]) (hchain.insert fun K hK _ => (hcomp K hK).symm)
      (Set.subset_insert _ _)
    exact this ▸ Set.mem_insert L C
  have hVC : V ∈ C := hmem V hV le_rfl fun K hK => Or.inr (hC K hK).2
  obtain ⟨K₀, ⟨hK₀C, hK₀W⟩, hK₀max⟩ := hwo {K | K ∈ C ∧ ¬ ∀ n, W n ∈ K} (fun K hK => hK.1)
    ⟨V, hVC, fun h => h0 (h 0)⟩
  obtain ⟨hK₀inv, hVK₀⟩ := hC K₀ hK₀C
  -- an admissible subgroup above `K₀` and below every member containing all the words
  have hdich : ∀ L : Subgroup (FreeGroup ℕ), IsFullyInvariant L → K₀ ≤ L →
      (∀ K ∈ C, (∀ n, W n ∈ K) → L ≤ K) → ¬ L ≤ K₀ → ∀ n, W n ∈ L := by
    intro L hL hKL hLK hne
    by_contra hcon
    refine hne (hK₀max L ⟨hmem L hL (hVK₀.trans hKL) fun K hK => ?_, hcon⟩)
    by_cases hKW : ∀ n, W n ∈ K
    · exact Or.inr (hLK K hK hKW)
    · exact Or.inl ((hK₀max K ⟨hK, hKW⟩).trans hKL)
  classical
  push Not at hK₀W
  set n := Nat.find hK₀W
  have hnK : W n ∉ K₀ := Nat.find_spec hK₀W
  have hlt : ∀ k < n, W k ∈ K₀ := fun k hk => not_not.1 (Nat.find_min hK₀W hk)
  let L : Subgroup (FreeGroup ℕ) :=
    Subgroup.closure (K₀ ∪ Set.range fun φ : FreeGroup ℕ →* FreeGroup ℕ => φ (W n))
  have hLinv : IsFullyInvariant L := by
    intro φ
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨g, hg | ⟨φ', rfl⟩, rfl⟩
    · exact Subgroup.subset_closure (Or.inl (hK₀inv φ ⟨g, hg, rfl⟩))
    · exact Subgroup.subset_closure (Or.inr ⟨φ.comp φ', rfl⟩)
  have hK₀L : K₀ ≤ L := fun g hg => Subgroup.subset_closure (Or.inl hg)
  have hWL : W n ∈ L := Subgroup.subset_closure (Or.inr ⟨MonoidHom.id _, rfl⟩)
  have hall : ∀ k, W k ∈ L := by
    refine hdich L hLinv hK₀L (fun K hK hKW => ?_) fun h => hnK (h hWL)
    rw [Subgroup.closure_le]
    rintro g (hg | ⟨φ, rfl⟩)
    · rcases hchain.total hK₀C hK with h | h
      · exact h hg
      · exact absurd (h (hKW n)) hnK
    · exact (hC K hK).1 φ ⟨_, hKW n, rfl⟩
  have hτ : L.map τ ≤ K₀ := by
    rw [MonoidHom.map_closure, Subgroup.closure_le]
    rintro _ ⟨g, hg | ⟨φ, rfl⟩, rfl⟩
    · exact hK₀inv τ ⟨g, hg, rfl⟩
    · change τ (φ (W n)) ∈ K₀
      cases hnn : n with
      | zero => exact hVK₀ (h2 φ)
      | succ k =>
        obtain ⟨φ', hφ'⟩ := h3 k φ
        have : φ' (W k) ∈ K₀ := hK₀inv φ' ⟨_, hlt k (by omega), rfl⟩
        simpa using K₀.mul_mem this (hVK₀ hφ')
  refine hnK ?_
  simpa using K₀.mul_mem (hτ ⟨_, hall (n + 1), rfl⟩) (hVK₀ (h1 n))

end Criterion

section Extension

/-- An equivariant biadditive map `M × M → Q` of modules over a group `H`. -/
private class Pairing (H M Q : Type*) [Group H] [AddCommGroup M] [AddCommGroup Q]
    [DistribMulAction H M] [DistribMulAction H Q] where
  σ : M →+ M →+ Q
  smul : ∀ (h : H) (m m' : M), σ (h • m) (h • m') = h • σ m m'

/-- The extension of `H` by the group on `M × Q` with product
`(m, q) (m', q') = (m + m', q + q' + σ m m')`. -/
@[ext] private structure Ext (H M Q : Type*) where
  h : H
  m : M
  q : Q

variable {H M Q : Type*} [Group H] [AddCommGroup M] [AddCommGroup Q]
  [DistribMulAction H M] [DistribMulAction H Q] [Pairing H M Q]

/-- The pairing, with the acting group explicit. -/
private abbrev pr (H : Type*) {M Q : Type*} [Group H] [AddCommGroup M] [AddCommGroup Q]
    [DistribMulAction H M] [DistribMulAction H Q] [Pairing H M Q] : M →+ M →+ Q :=
  Pairing.σ H

private instance instMulExt : Mul (Ext H M Q) :=
  ⟨fun a b => ⟨a.h * b.h, a.m + a.h • b.m, a.q + a.h • b.q + pr H a.m (a.h • b.m)⟩⟩

private instance instOneExt : One (Ext H M Q) := ⟨⟨1, 0, 0⟩⟩

private instance instInvExt : Inv (Ext H M Q) :=
  ⟨fun a => ⟨a.h⁻¹, -(a.h⁻¹ • a.m), -(a.h⁻¹ • a.q) + a.h⁻¹ • pr H a.m a.m⟩⟩

@[simp] private lemma mul_h (a b : Ext H M Q) : (a * b).h = a.h * b.h := rfl
@[simp] private lemma mul_m (a b : Ext H M Q) : (a * b).m = a.m + a.h • b.m := rfl
@[simp] private lemma mul_q (a b : Ext H M Q) :
    (a * b).q = a.q + a.h • b.q + pr H a.m (a.h • b.m) := rfl
omit [DistribMulAction H M] [DistribMulAction H Q] [Pairing H M Q] in
@[simp] private lemma one_h : (1 : Ext H M Q).h = 1 := rfl
omit [DistribMulAction H M] [DistribMulAction H Q] [Pairing H M Q] in
@[simp] private lemma one_m : (1 : Ext H M Q).m = 0 := rfl
omit [DistribMulAction H M] [DistribMulAction H Q] [Pairing H M Q] in
@[simp] private lemma one_q : (1 : Ext H M Q).q = 0 := rfl
@[simp] private lemma inv_h (a : Ext H M Q) : a⁻¹.h = a.h⁻¹ := rfl
@[simp] private lemma inv_m (a : Ext H M Q) : a⁻¹.m = -(a.h⁻¹ • a.m) := rfl
@[simp] private lemma inv_q (a : Ext H M Q) :
    a⁻¹.q = -(a.h⁻¹ • a.q) + a.h⁻¹ • pr H a.m a.m := rfl

private instance instGroupExt : Group (Ext H M Q) :=
  Group.ofLeftAxioms
    (fun a b c => by
      ext
      · simp [mul_assoc]
      · simp [mul_smul, add_assoc]
      · simp only [mul_q, mul_h, mul_m, smul_add, map_add, AddMonoidHom.add_apply, mul_smul,
          ← Pairing.smul]
        abel)
    (fun a => by ext <;> simp)
    (fun a => by
      ext
      · simp
      · simp
      · simp only [mul_q, inv_q, inv_h, inv_m, map_neg, AddMonoidHom.neg_apply, Pairing.smul,
          one_q]
        abel)

/-- The projection of the extension onto `H`. -/
private def toH : Ext H M Q →* H where
  toFun := Ext.h
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] private lemma toH_apply (a : Ext H M Q) : toH a = a.h := rfl

@[simp] private lemma pow_h (a : Ext H M Q) (n : ℕ) : (a ^ n).h = a.h ^ n :=
  map_pow toH a n

private lemma commutator_h (a b : Ext H M Q) : ⁅a, b⁆.h = ⁅a.h, b.h⁆ :=
  map_commutatorElement toH a b

/-- The `M`-coordinate of a commutator whose `H`-coordinates commute. -/
private lemma commutator_m {a b : Ext H M Q} (hab : a.h * b.h = b.h * a.h) :
    ⁅a, b⁆.m = a.m + a.h • b.m - (b.m + b.h • a.m) := by
  have : ⁅a, b⁆ = (a * b) * (b * a)⁻¹ := by
    rw [commutatorElement_def, mul_inv_rev, mul_assoc, mul_assoc]
  rw [this, mul_m, inv_m, mul_h, mul_h, ← hab, smul_neg, smul_inv_smul, mul_m, mul_m]
  abel

/-- The commutator of two elements of the kernel of `toH`. -/
private lemma commutator_ker {a b : Ext H M Q} (ha : a.h = 1) (hb : b.h = 1) :
    ⁅a, b⁆ = ⟨1, 0, pr H a.m b.m - pr H b.m a.m⟩ := by
  have : ⁅a, b⁆ = (a * b) * (b * a)⁻¹ := by
    rw [commutatorElement_def, mul_inv_rev, mul_assoc, mul_assoc]
  rw [this]
  ext
  · simp [ha, hb]
  · simp [ha, hb]
    abel
  · simp [ha, hb]
    abel

/-- The action of the extension on `M × Q` by "affine" maps. -/
private instance instSMulExt : SMul (Ext H M Q) (M × Q) :=
  ⟨fun a p => (a.m + a.h • p.1, a.q + a.h • p.2 + pr H a.m (a.h • p.1))⟩

private lemma smul_def' (a : Ext H M Q) (p : M × Q) :
    a • p = (a.m + a.h • p.1, a.q + a.h • p.2 + pr H a.m (a.h • p.1)) := rfl

private instance instMulActionExt : MulAction (Ext H M Q) (M × Q) where
  one_smul p := by simp [smul_def']
  mul_smul a b p := by
    simp only [smul_def', mul_q, mul_h, mul_m, smul_add, map_add, AddMonoidHom.add_apply,
      mul_smul, ← Pairing.smul, Prod.mk.injEq]
    constructor <;> abel

end Extension

section Field

/-- The field with four elements. -/
private abbrev 𝕜 := GaloisField 2 2

private noncomputable instance instFintype𝕜 : Fintype 𝕜 := Fintype.ofFinite 𝕜

private lemma card_𝕜 : Fintype.card 𝕜 = 4 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]
  norm_num

private lemma pow_four_eq (x : 𝕜) : x ^ 4 = x := by
  simpa [card_𝕜] using FiniteField.pow_card x

private lemma units_pow_three (u : 𝕜ˣ) : u ^ 3 = 1 := by
  have h := FiniteField.pow_card_sub_one_eq_one (u : 𝕜) u.ne_zero
  rw [card_𝕜] at h
  exact Units.ext (by simpa using h)

private lemma exists_unit_ne_one : ∃ u : 𝕜ˣ, u ≠ 1 := by
  classical
  by_contra h
  push Not at h
  have h1 : Fintype.card 𝕜ˣ = 3 := by rw [Fintype.card_units, card_𝕜]
  have h2 : Fintype.card 𝕜ˣ ≤ 1 := Fintype.card_le_one_iff.2 fun a b => (h a).trans (h b).symm
  omega

end Field

section Lamps

/-- The top group: scalars and shifts. -/
private abbrev Top := 𝕜ˣ × Multiplicative ℤ

/-- Finitely supported functions on `ℤ`, a module under scalars and shifts. -/
private abbrev Lamp := ℤ →₀ 𝕜

/-- Functions on `ℤ × ℤ`, a module under squared scalars and diagonal shifts. -/
private abbrev Pat := ℤ → ℤ → 𝕜

private noncomputable instance instSMulTopLamp : SMul Top Lamp :=
  ⟨fun g v => (g.1 : 𝕜) • v.equivMapDomain (Equiv.addRight g.2.toAdd)⟩

private noncomputable instance instSMulTopPat : SMul Top Pat :=
  ⟨fun g p i j => (g.1 : 𝕜) ^ 2 * p (i - g.2.toAdd) (j - g.2.toAdd)⟩

private lemma lamp_smul_apply (g : Top) (v : Lamp) (i : ℤ) :
    (g • v) i = (g.1 : 𝕜) * v (i - g.2.toAdd) := by
  change ((g.1 : 𝕜) • v.equivMapDomain (Equiv.addRight g.2.toAdd)) i = _
  simp [Finsupp.equivMapDomain_apply, sub_eq_add_neg]

private lemma pat_smul_apply (g : Top) (p : Pat) (i j : ℤ) :
    (g • p) i j = (g.1 : 𝕜) ^ 2 * p (i - g.2.toAdd) (j - g.2.toAdd) := rfl

private noncomputable instance instDistribMulActionTopLamp : DistribMulAction Top Lamp where
  one_smul v := by ext i; simp [lamp_smul_apply]
  mul_smul g h v := by
    ext i
    simp only [lamp_smul_apply, Prod.fst_mul, Prod.snd_mul, toAdd_mul, Units.val_mul]
    rw [mul_assoc, sub_sub]
  smul_zero g := by ext i; simp [lamp_smul_apply]
  smul_add g v w := by ext i; simp [lamp_smul_apply, mul_add]

private noncomputable instance instDistribMulActionTopPat : DistribMulAction Top Pat where
  one_smul v := by funext i j; simp [pat_smul_apply]
  mul_smul g h v := by
    funext i j
    simp only [pat_smul_apply, Prod.fst_mul, Prod.snd_mul, toAdd_mul, Units.val_mul]
    rw [mul_pow, mul_assoc, sub_sub, sub_sub]
  smul_zero g := by funext i j; simp [pat_smul_apply]
  smul_add g v w := by funext i j; simp [pat_smul_apply, mul_add]

private noncomputable instance instPairingTopLampPat : Pairing Top Lamp Pat where
  σ := AddMonoidHom.mk' (fun v => AddMonoidHom.mk' (fun w i j => v i * w j)
    (fun w w' => by funext i j; simp [mul_add])) (fun v v' => by ext w i j; simp [add_mul])
  smul g v w := by
    funext i j
    simp only [AddMonoidHom.mk'_apply, pat_smul_apply, lamp_smul_apply]
    ring

private lemma pr_lamp (v w : Lamp) (i j : ℤ) : (pr Top v w : Pat) i j = v i * w j := rfl

/-- `v` is supported at exactly one point. -/
private def IsLamp (v : Lamp) : Prop := ∃ i, ∀ j, v j ≠ 0 ↔ j = i

/-- The support of `p` is a star with a centre `i` and the two leaves `i ± 7 ^ n` and
`i ± (n + 2) 7 ^ n`, for some `n` and one choice of sign. -/
private def IsStar (p : Pat) : Prop :=
  ∃ (i s : ℤ) (n : ℕ), (s = 1 ∨ s = -1) ∧ ∀ a b, p a b ≠ 0 ↔
    (a = i ∧ (b = i + s * 7 ^ n ∨ b = i + (n + 2) * (s * 7 ^ n))) ∨
    (b = i ∧ (a = i + s * 7 ^ n ∨ a = i + (n + 2) * (s * 7 ^ n)))

private lemma isStar_of_smul {g : Top} {p : Pat} (h : IsStar (g • p)) : IsStar p := by
  obtain ⟨i, s, n, hs, h⟩ := h
  refine ⟨i - g.2.toAdd, s, n, hs, fun a b => ?_⟩
  have h' := h (a + g.2.toAdd) (b + g.2.toAdd)
  rw [pat_smul_apply, add_sub_cancel_right, add_sub_cancel_right, mul_ne_zero_iff,
    and_iff_right (pow_ne_zero 2 g.1.ne_zero)] at h'
  rw [h']
  constructor <;> rintro (⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩) <;> omega

private lemma isStar_smul (g : Top) (p : Pat) : IsStar (g • p) ↔ IsStar p :=
  ⟨isStar_of_smul, fun h => isStar_of_smul (g := g⁻¹) (by rwa [inv_smul_smul])⟩

private lemma star_leaf_ne {s : ℤ} (hs : s = 1 ∨ s = -1) (n : ℕ) :
    s * 7 ^ n ≠ 0 ∧ ((n : ℤ) + 2) * (s * 7 ^ n) ≠ 0 := by
  have h7 : (7 : ℤ) ^ n ≠ 0 := by positivity
  have h2 : (n : ℤ) + 2 ≠ 0 := by positivity
  rcases hs with rfl | rfl <;> simp [h2]

private lemma not_isStar_of_diag {p : Pat} {a : ℤ} (h : p a a ≠ 0) : ¬ IsStar p := by
  rintro ⟨i, s, n, hs, hp⟩
  obtain ⟨h1, h2⟩ := star_leaf_ne hs n
  rcases (hp a a).1 h with ⟨h3, h4 | h4⟩ | ⟨h3, h4 | h4⟩ <;> omega

private lemma not_isStar_zero : ¬ IsStar 0 := by
  rintro ⟨i, s, n, hs, hp⟩
  exact (hp i (i + s * 7 ^ n)).2 (Or.inl ⟨rfl, Or.inl rfl⟩) rfl

private lemma isStar_neg (p : Pat) : IsStar (-p) ↔ IsStar p := by
  simp [IsStar]

/-- The extreme points of a nonempty support, ordered by the sign of `m`. -/
private lemma exists_extreme {v : Lamp} (hv : v ≠ 0) {m : ℤ} (hm : m ≠ 0) :
    ∃ lo hi : ℤ, v lo ≠ 0 ∧ v hi ≠ 0 ∧
      ((0 < m ∧ ∀ j, v j ≠ 0 → lo ≤ j ∧ j ≤ hi) ∨ (m < 0 ∧ ∀ j, v j ≠ 0 → hi ≤ j ∧ j ≤ lo)) := by
  have hs : v.support.Nonempty := Finsupp.support_nonempty_iff.2 hv
  have h1 := Finsupp.mem_support_iff.1 (v.support.min'_mem hs)
  have h2 := Finsupp.mem_support_iff.1 (v.support.max'_mem hs)
  have h3 : ∀ j, v j ≠ 0 → v.support.min' hs ≤ j ∧ j ≤ v.support.max' hs := fun j hj =>
    ⟨Finset.min'_le _ _ (Finsupp.mem_support_iff.2 hj),
      Finset.le_max' _ _ (Finsupp.mem_support_iff.2 hj)⟩
  rcases lt_or_gt_of_ne hm with h | h
  · exact ⟨_, _, h2, h1, Or.inr ⟨h, h3⟩⟩
  · exact ⟨_, _, h1, h2, Or.inl ⟨h, h3⟩⟩

/-- For `w = k • v + k ^ (n + 2) • v`, the antisymmetric pattern `v ⊗ w - w ⊗ v` is a star exactly
when `v` is supported at one point and `k` shifts by `7 ^ n` or `-7 ^ n`. -/
private lemma isStar_iff (n : ℕ) (k : Top) (v : Lamp) :
    IsStar (pr Top v (k • v + k ^ (n + 2) • v) - pr Top (k • v + k ^ (n + 2) • v) v) ↔
      IsLamp v ∧ (k.2.toAdd = 7 ^ n ∨ k.2.toAdd = -7 ^ n) := by
  obtain ⟨m, hm'⟩ : ∃ m, m = k.2.toAdd := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℤ, P = (n + 2) * m := ⟨_, rfl⟩
  have hc₁ : (k.1 : 𝕜) ≠ 0 := k.1.ne_zero
  have hc₂ : (k.1 : 𝕜) ^ (n + 2) ≠ 0 := pow_ne_zero _ hc₁
  have hq : ∀ a b, (pr Top v (k • v + k ^ (n + 2) • v) - pr Top (k • v + k ^ (n + 2) • v) v : Pat)
      a b = v a * ((k.1 : 𝕜) * v (b - m) + (k.1 : 𝕜) ^ (n + 2) * v (b - P)) -
        ((k.1 : 𝕜) * v (a - m) + (k.1 : 𝕜) ^ (n + 2) * v (a - P)) * v b := by
    intro a b
    simp only [Pi.sub_apply, pr_lamp, Finsupp.add_apply, lamp_smul_apply, Prod.pow_fst,
      Prod.pow_snd, toAdd_pow, Units.val_pow_eq_pow_val, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_ofNat, ← hm', ← hP]
  rw [← hm']
  generalize (pr Top v (k • v + k ^ (n + 2) • v) - pr Top (k • v + k ^ (n + 2) • v) v : Pat) = q
    at hq ⊢
  generalize (k.1 : 𝕜) ^ (n + 2) = c₂ at hq hc₂
  generalize (k.1 : 𝕜) = c₁ at hq hc₁
  have hPm : (0 < m → 2 * m ≤ P) ∧ (m < 0 → P ≤ 2 * m) := by
    constructor <;> intro h <;> nlinarith [Int.natCast_nonneg n]
  constructor
  · rintro ⟨i, s, n', hs, hp⟩
    obtain ⟨hS, hS'⟩ := star_leaf_ne hs n'
    obtain ⟨S, hSdef⟩ : ∃ S, S = s * (7 : ℤ) ^ n' := ⟨_, rfl⟩
    obtain ⟨S', hSdef'⟩ : ∃ S', S' = ((n' : ℤ) + 2) * S := ⟨_, rfl⟩
    rw [← hSdef] at hS
    rw [← hSdef, ← hSdef'] at hS'
    simp only [← hSdef, ← hSdef'] at hp
    have hne := (hp i (i + S)).2 (Or.inl ⟨rfl, Or.inl rfl⟩)
    have hm : m ≠ 0 := by
      rintro rfl
      refine hne ?_
      rw [hq, hP]
      simp only [mul_zero, sub_zero]
      ring
    have hv : v ≠ 0 := by
      rintro rfl
      exact hne (by rw [hq]; simp)
    obtain ⟨lo, hi, hlo, hhi, hext⟩ := exists_extreme hv hm
    have hz : ∀ j, (0 < m → j < lo ∨ hi < j) → (m < 0 → j < hi ∨ lo < j) → v j = 0 :=
      fun j h₁ h₂ => not_not.1 fun h => by
        rcases hext with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> have := h4 j h <;> omega
    have e1 : q lo (lo + m) ≠ 0 := by
      rw [hq, hz (lo + m - P) (by omega) (by omega), hz (lo - m) (by omega) (by omega),
        hz (lo - P) (by omega) (by omega), add_sub_cancel_right]
      simp [hlo, hc₁]
    have e2 : q lo (hi + P) ≠ 0 := by
      rw [hq, hz (hi + P - m) (by omega) (by omega), hz (lo - m) (by omega) (by omega),
        hz (lo - P) (by omega) (by omega), add_sub_cancel_right]
      simp [hlo, hhi, hc₂]
    have e3 : q hi (hi + P) ≠ 0 := by
      rw [hq, hz (hi + P - m) (by omega) (by omega), hz (hi + P) (by omega) (by omega),
        add_sub_cancel_right]
      simp [hhi, hc₂]
    have e1' := (hp _ _).1 e1
    have e2' := (hp _ _).1 e2
    have e3' := (hp _ _).1 e3
    have hlohi : lo = hi := by
      rcases hext with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> have h3 := h2 _ hlo <;> omega
    subst hlohi
    refine ⟨⟨lo, fun j => ⟨fun h => ?_, by rintro rfl; exact hlo⟩⟩, ?_⟩
    · rcases hext with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> have h3 := h2 _ h <;> omega
    · have key : (m = S ∧ P = S') ∨ (m = S' ∧ P = S) := by omega
      rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h4 : ((n : ℤ) + 2) = n' + 2 := by
          refine mul_right_cancel₀ hm ?_
          rw [← hP, h2, hSdef', h1]
        have h5 : n' = n := by omega
        subst h5
        rw [h1, hSdef]
        rcases hs with rfl | rfl <;> simp
      · exfalso
        have h4 : (((n : ℤ) + 2) * (n' + 2)) * S = 1 * S := by
          rw [one_mul, mul_assoc, ← hSdef', ← h1, ← hP, h2]
        have h5 := mul_right_cancel₀ hS h4
        nlinarith [Int.natCast_nonneg n, Int.natCast_nonneg n']
  · rintro ⟨⟨i, hi⟩, hm⟩
    obtain ⟨s, hs, hms⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ m = s * 7 ^ n := by
      rcases hm with h | h
      · exact ⟨1, Or.inl rfl, by rw [h, one_mul]⟩
      · exact ⟨-1, Or.inr rfl, by rw [h, neg_one_mul]⟩
    obtain ⟨hS, hS'⟩ := star_leaf_ne hs n
    rw [← hms] at hS
    rw [← hms, ← hP] at hS'
    refine ⟨i, s, n, hs, fun a b => ?_⟩
    rw [← hms, ← hP, hq]
    have h0 : ∀ j, j ≠ i → v j = 0 := fun j hj => not_not.1 fun h => hj ((hi j).1 h)
    have hvi : v i ≠ 0 := (hi i).2 rfl
    have hPm' : P ≠ m := by omega
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb, h0 (i - m) (by omega), h0 (i - P) (by omega)]
      simp only [mul_zero, zero_mul, add_zero, sub_zero, ne_eq, not_true_eq_false, false_iff]
      omega
    · subst ha
      rw [h0 b hb]
      by_cases h1 : b = a + m
      · subst h1
        rw [h0 (a + m - P) (by omega), add_sub_cancel_right]
        simp [hvi, hc₁]
      · by_cases h2 : b = a + P
        · subst h2
          rw [h0 (a + P - m) (by omega), add_sub_cancel_right]
          simp [hvi, hc₂]
        · rw [h0 (b - m) (by omega), h0 (b - P) (by omega)]
          simp [h1, h2, hb]
    · subst hb
      rw [h0 a ha]
      by_cases h1 : a = b + m
      · subst h1
        rw [h0 (b + m - P) (by omega), add_sub_cancel_right]
        simp [hvi, hc₁]
      · by_cases h2 : a = b + P
        · subst h2
          rw [h0 (b + P - m) (by omega), add_sub_cancel_right]
          simp [hvi, hc₂]
        · rw [h0 (a - m) (by omega), h0 (a - P) (by omega)]
          simp [h1, h2, ha]
    · rw [h0 a ha, h0 b hb]
      simp [ha, hb]

end Lamps

section Forms

/-- The first extension, acting on `Pt`. -/
private abbrev Base := Ext Top Lamp Pat

/-- The points on which `Base` acts. -/
private abbrev Pt := Lamp × Pat

/-- The permutation module of `Base` on `Pt`, twisted by the scalar part of `Top`. -/
private abbrev Coef := Pt →₀ 𝕜

/-- Finitely supported functions on pairs of points, twisted in the same way. -/
private abbrev Form := (Pt × Pt) →₀ 𝕜

private noncomputable instance instSMulBaseCoef : SMul Base Coef :=
  ⟨fun r m => (r.h.1 : 𝕜) • m.equivMapDomain (MulAction.toPerm r)⟩

private noncomputable instance instSMulBaseForm : SMul Base Form :=
  ⟨fun r q => (r.h.1 : 𝕜) •
    q.equivMapDomain ((MulAction.toPerm r).prodCongr (MulAction.toPerm r))⟩

private lemma coef_smul_apply (r : Base) (m : Coef) (a : Pt) :
    (r • m) a = (r.h.1 : 𝕜) * m (r⁻¹ • a) := rfl

private lemma form_smul_apply (r : Base) (q : Form) (a b : Pt) :
    (r • q) (a, b) = (r.h.1 : 𝕜) * q (r⁻¹ • a, r⁻¹ • b) := rfl

private lemma coef_smul_single (r : Base) (a : Pt) (x : 𝕜) :
    r • (Finsupp.single a x : Coef) = Finsupp.single (r • a) ((r.h.1 : 𝕜) * x) := by
  change (r.h.1 : 𝕜) • (Finsupp.single a x).equivMapDomain (MulAction.toPerm r) = _
  rw [Finsupp.equivMapDomain_single, Finsupp.smul_single, smul_eq_mul]
  rfl

private lemma form_smul_single (r : Base) (p : Pt × Pt) (x : 𝕜) :
    r • (Finsupp.single p x : Form) =
      Finsupp.single (r • p.1, r • p.2) ((r.h.1 : 𝕜) * x) := by
  change (r.h.1 : 𝕜) • (Finsupp.single p x).equivMapDomain
    ((MulAction.toPerm r).prodCongr (MulAction.toPerm r)) = _
  rw [Finsupp.equivMapDomain_single, Finsupp.smul_single, smul_eq_mul]
  rfl

private noncomputable instance instDistribMulActionBaseCoef : DistribMulAction Base Coef where
  one_smul m := by ext a; simp [coef_smul_apply]
  mul_smul r s m := by
    ext a
    simp only [coef_smul_apply, mul_h, Prod.fst_mul, Units.val_mul, mul_inv_rev, mul_smul,
      mul_assoc]
  smul_zero r := by ext a; simp [coef_smul_apply]
  smul_add r m m' := by ext a; simp [coef_smul_apply, mul_add]

private noncomputable instance instDistribMulActionBaseForm : DistribMulAction Base Form where
  one_smul m := by ext ⟨a, b⟩; simp [form_smul_apply]
  mul_smul r s m := by
    ext ⟨a, b⟩
    simp only [form_smul_apply, mul_h, Prod.fst_mul, Units.val_mul, mul_inv_rev, mul_smul,
      mul_assoc]
  smul_zero r := by ext ⟨a, b⟩; simp [form_smul_apply]
  smul_add r m m' := by ext ⟨a, b⟩; simp [form_smul_apply, mul_add]

private noncomputable instance instPairingBaseCoefForm : Pairing Base Coef Form where
  σ := AddMonoidHom.mk' (fun m => AddMonoidHom.mk'
    (fun m' => Finsupp.onFinset (m.support ×ˢ m'.support) (fun p => (m p.1 * m' p.2) ^ 2)
      (fun p hp => by
        rw [ne_eq, pow_eq_zero_iff two_ne_zero, mul_eq_zero, not_or] at hp
        simpa using hp))
    (fun m' m'' => by ext p; simp [mul_add, CharTwo.add_sq]))
    (fun m m' => by ext m'' p; simp [add_mul, CharTwo.add_sq])
  smul r m m' := by
    ext ⟨a, b⟩
    change ((r • m) a * (r • m') b) ^ 2 = (r.h.1 : 𝕜) * (m (r⁻¹ • a) * m' (r⁻¹ • b)) ^ 2
    rw [coef_smul_apply, coef_smul_apply]
    linear_combination (m (r⁻¹ • a) * m' (r⁻¹ • b)) ^ 2 * pow_four_eq (r.h.1 : 𝕜)

private lemma smul_coef_mul (r s : Base) (m : Coef) : r • s • m = (r * s) • m :=
  (mul_smul r s m).symm

private lemma one_smul_coef (m : Coef) : (1 : Base) • m = m := one_smul Base m

private lemma pr_coef (m m' : Coef) (a b : Pt) :
    (pr Base m m' : Form) (a, b) = (m a * m' b) ^ 2 := rfl

open Classical in
/-- The weight of a pair of points: `1` if the points have the same lamp coordinate and their
patterns differ by a star, and `0` otherwise. -/
private noncomputable def weight (p : Pt × Pt) : 𝕜 :=
  if p.1.1 = p.2.1 ∧ IsStar (p.2.2 - p.1.2) then 1 else 0

private lemma weight_smul (r : Base) (a b : Pt) : weight (r • a, r • b) = weight (a, b) := by
  unfold weight
  congr 1
  simp only [smul_def', add_right_inj, smul_left_cancel_iff, eq_iff_iff]
  refine and_congr_right fun h => ?_
  rw [h, add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, ← smul_sub, isStar_smul]

private lemma weight_swap (a b : Pt) : weight (b, a) = weight (a, b) := by
  unfold weight
  congr 1
  simp only [eq_iff_iff]
  rw [eq_comm, ← isStar_neg, neg_sub]

/-- The weighted sum of the values of a form. -/
private noncomputable def total : Form →+ 𝕜 :=
  Finsupp.liftAddHom fun p => AddMonoidHom.mulLeft (weight p)

private lemma total_single (p : Pt × Pt) (x : 𝕜) :
    total (Finsupp.single p x) = weight p * x := by
  simp [total]

private lemma total_smul (r : Base) (q : Form) : total (r • q) = (r.h.1 : 𝕜) * total q := by
  induction q using Finsupp.induction_linear with
  | zero => simp
  | add q q' h h' => rw [smul_add, map_add, map_add, h, h', mul_add]
  | single p x =>
    rw [form_smul_single, total_single, total_single, weight_smul]
    ring

/-- The bilinear form obtained from `total`. -/
private noncomputable def bil (m m' : Coef) : 𝕜 := total (pr Base m m')

private lemma bil_add_left (m m' n : Coef) : bil (m + m') n = bil m n + bil m' n := by
  simp [bil]

private lemma bil_add_right (m n n' : Coef) : bil m (n + n') = bil m n + bil m n' := by
  simp [bil]

private lemma bil_sub_right (m n n' : Coef) : bil m (n - n') = bil m n - bil m n' := by
  simp [bil]

private lemma bil_smul (r : Base) (m m' : Coef) :
    bil (r • m) (r • m') = (r.h.1 : 𝕜) * bil m m' := by
  rw [bil, Pairing.smul, total_smul, bil]

private lemma bil_single (a b : Pt) (x y : 𝕜) :
    bil (Finsupp.single a x) (Finsupp.single b y) = weight (a, b) * (x * y) ^ 2 := by
  have : (pr Base (Finsupp.single a x) (Finsupp.single b y) : Form) =
      Finsupp.single (a, b) ((x * y) ^ 2) := by
    classical
    ext ⟨c, d⟩
    rw [pr_coef, Finsupp.single_apply, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h1 : a = c <;> by_cases h2 : b = d <;> simp [h1, h2]
  rw [bil, this, total_single]

private lemma bil_comm (m m' : Coef) : bil m m' = bil m' m := by
  induction m using Finsupp.induction_linear with
  | zero => simp [bil]
  | add m n h h' => rw [bil_add_left, bil_add_right, h, h']
  | single a x =>
    induction m' using Finsupp.induction_linear with
    | zero => simp [bil]
    | add m n h h' => rw [bil_add_left, bil_add_right, h, h']
    | single b y => rw [bil_single, bil_single, weight_swap, mul_comm x y]

/-- The sum of the coefficients. -/
private noncomputable def aug : Coef →+ 𝕜 := Finsupp.liftAddHom fun _ => AddMonoidHom.id 𝕜

private lemma aug_single (a : Pt) (x : 𝕜) : aug (Finsupp.single a x) = x := by simp [aug]

private lemma aug_smul (r : Base) (m : Coef) : aug (r • m) = (r.h.1 : 𝕜) * aug m := by
  induction m using Finsupp.induction_linear with
  | zero => simp
  | add q q' h h' => rw [smul_add, map_add, map_add, h, h', mul_add]
  | single a x => rw [coef_smul_single, aug_single, aug_single]

/-- Contributions of an element and of its inverse cancel. -/
private lemma bil_add_bil_inv {r : Base} (hr : r.h = 1) (m : Coef) :
    bil (r • m) m + bil (r⁻¹ • m) m = 0 := by
  have h := bil_smul r (r⁻¹ • m) m
  rw [smul_inv_smul, hr, Prod.fst_one, Units.val_one, one_mul] at h
  rw [← h, bil_comm m, CharTwo.add_self_eq_zero]

open Classical in
/-- A translation by `s` contributes the sum of the coefficients when `s` is a star. -/
private lemma bil_translation (s : Pat) (m : Coef) :
    bil ((⟨1, 0, s⟩ : Base) • m) m = if IsStar s then aug m else 0 := by
  have hθ : (⟨1, 0, s⟩ : Base) * ⟨1, 0, s⟩ = 1 := by
    ext i j
    · simp
    · simp
    · simp
    · simp [CharTwo.add_self_eq_zero]
  induction m using Finsupp.induction_linear with
  | zero => simp [bil]
  | add m n hm hn =>
    have hc : bil ((⟨1, 0, s⟩ : Base) • m) n + bil ((⟨1, 0, s⟩ : Base) • n) m = 0 := by
      have hm' : (⟨1, 0, s⟩ : Base) • (⟨1, 0, s⟩ : Base) • m = m := by
        rw [smul_coef_mul, hθ, one_smul_coef]
      have h := bil_smul ⟨1, 0, s⟩ ((⟨1, 0, s⟩ : Base) • m) n
      rw [hm', Prod.fst_one, Units.val_one, one_mul] at h
      rw [← h, bil_comm m, CharTwo.add_self_eq_zero]
    rw [smul_add, bil_add_left, bil_add_right, bil_add_right, hm, hn, map_add]
    split_ifs <;> linear_combination hc
  | single a x =>
    have hw : weight ((⟨1, 0, s⟩ : Base) • a, a) = if IsStar s then 1 else 0 := by
      have : (⟨1, 0, s⟩ : Base) • a = (a.1, s + a.2) := by simp [smul_def']
      rw [this, weight]
      simp [isStar_neg]
    rw [coef_smul_single, bil_single, aug_single, hw, Prod.fst_one, Units.val_one, one_mul]
    split_ifs
    · linear_combination pow_four_eq x
    · rw [zero_mul]

end Forms

section Evaluation

/-- The second extension. -/
private abbrev Big := Ext Base Coef Form

/-- The symmetrisation of a form. -/
private noncomputable def symmetrise : Form →+ Form :=
  AddMonoidHom.id Form + Finsupp.mapDomain.addMonoidHom Prod.swap

private lemma symmetrise_apply (q : Form) (a b : Pt) :
    symmetrise q (a, b) = q (a, b) + q (b, a) :=
  congrArg (q (a, b) + ·) (Finsupp.mapDomain_apply_of_injective Prod.swap_injective q (b, a))

private lemma weight_self (a : Pt) : weight (a, a) = 0 := by
  simp [weight, not_isStar_zero]

/-- Symmetric forms have weighted sum `0`, so `total q` depends only on `symmetrise q`. -/
private lemma total_eq_zero {q : Form} (hq : symmetrise q = 0) : total q = 0 := by
  have h : ∀ a b, q (b, a) = q (a, b) := fun a b => by
    have := symmetrise_apply q a b
    rw [hq, Finsupp.zero_apply] at this
    exact (CharTwo.add_eq_zero.1 this.symm).symm
  change q.sum (fun p x => weight p * x) = 0
  refine Finset.sum_involution (fun p _ => p.swap) (fun p _ => ?_) (fun p _ hp hps => hp ?_)
    (fun p hp => ?_) (fun p _ => Prod.swap_swap p)
  · change weight p * q p + weight (p.2, p.1) * q (p.2, p.1) = 0
    rw [h p.1 p.2, weight_swap p.1 p.2, CharTwo.add_self_eq_zero]
  · obtain ⟨a, b⟩ := p
    obtain rfl : b = a := congrArg Prod.fst hps
    change weight (b, b) * q (b, b) = 0
    rw [weight_self, zero_mul]
  · rw [Finsupp.mem_support_iff] at hp ⊢
    change q (p.2, p.1) ≠ 0
    rwa [h p.1 p.2]

/-- The central subgroup of the symmetrised forms with weighted sum `0`. -/
private noncomputable def central : Subgroup Big where
  carrier := {g | g.h = 1 ∧ g.m = 0 ∧ ∃ q, total q = 0 ∧ g.q = symmetrise q}
  one_mem' := ⟨rfl, rfl, 0, by simp, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, ha', q, hq, hq'⟩ ⟨hb, hb', r, hr, hr'⟩
    refine ⟨by simp [ha, hb], by simp [ha', hb'], q + r, by simp [hq, hr], ?_⟩
    simp [ha, ha', hq', hr']
  inv_mem' := by
    rintro a ⟨ha, ha', q, hq, hq'⟩
    exact ⟨by simp [ha], by simp [ha'], -q, by simp [hq], by simp [ha, ha', hq']⟩

private lemma inv_mul_mem_central {q r : Form} (h : total q = total r) :
    (⟨1, 0, symmetrise q⟩ : Big)⁻¹ * ⟨1, 0, symmetrise r⟩ ∈ central := by
  refine ⟨by simp, by simp, r - q, by simp [h], ?_⟩
  simp only [mul_q, inv_q, inv_h, inv_m, inv_one, one_smul, neg_zero, map_zero, smul_zero,
    add_zero, map_sub]
  abel

private lemma mem_central_iff (q : Form) :
    (⟨1, 0, symmetrise q⟩ : Big) ∈ central ↔ total q = 0 := by
  constructor
  · rintro ⟨-, -, r, hr, hqr⟩
    have h : symmetrise (q - r) = 0 := by rw [map_sub, sub_eq_zero]; exact hqr
    have := total_eq_zero h
    rwa [map_sub, hr, sub_zero] at this
  · exact fun h => ⟨rfl, rfl, q, h, rfl⟩

open Classical in
/-- The value of `⁅y ^ 4, ⁅y, g⁆⁆` when `y` has trivial top part and `g` acts on points as the
translation by a pattern `s` with zero diagonal. -/
private lemma basic_commutator {y g : Big} {s : Pat} (hy : y.h.h = 1) (hg : g.h = ⟨1, 0, s⟩)
    (hs : ∀ a, s a a = 0) (hs' : y.h.m = 0 → s = 0) :
    ∃ q, ⁅y ^ 4, ⁅y, g⁆⁆ = ⟨1, 0, symmetrise q⟩ ∧
      total q = if IsStar s then aug y.m else 0 := by
  obtain ⟨⟨k, v, p⟩, m, q₀⟩ := y
  obtain ⟨ρ, m₁, q₁⟩ := g
  obtain rfl : k = 1 := hy
  obtain rfl : ρ = ⟨1, 0, s⟩ := hg
  change v = 0 → s = 0 at hs'
  change ∃ q, _ ∧ total q = if IsStar s then aug m else 0
  have hvv : v ≠ 0 → ∃ a, (pr Top v v : Pat) a a ≠ 0 := fun h => by
    obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 h
    exact ⟨a, mul_self_ne_zero.2 ha⟩
  have hstar₁ : ¬ IsStar (pr Top v v : Pat) := by
    by_cases h : v = 0
    · rw [h, map_zero]
      exact not_isStar_zero
    · obtain ⟨a, ha⟩ := hvv h
      exact not_isStar_of_diag ha
  have hstar₂ : ¬ IsStar (s + pr Top v v : Pat) := by
    by_cases h : v = 0
    · rw [h, hs' h, map_zero, add_zero]
      exact not_isStar_zero
    · obtain ⟨a, ha⟩ := hvv h
      exact not_isStar_of_diag (a := a) (by rwa [Pi.add_apply, Pi.add_apply, hs, zero_add])
  obtain ⟨r, hr⟩ : ∃ r : Base, r = ⟨1, v, p⟩ := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Base, ρ = ⟨1, 0, s⟩ := ⟨_, rfl⟩
  have hr1 : r.h = 1 := by rw [hr]
  have hρ1 : ρ.h = 1 := by rw [hρ]
  rw [← hr, ← hρ]
  have hr2 : r * r = ⟨1, 0, pr Top v v⟩ := by
    rw [hr]
    ext i j
    · simp
    · simp
    · simp [CharTwo.add_self_eq_zero]
    · simp [CharTwo.add_self_eq_zero]
  have hρ2 : ρ * ρ = 1 := by
    rw [hρ]
    ext i j
    · simp
    · simp
    · simp
    · simp [CharTwo.add_self_eq_zero]
  have hcomm : r * ρ = ρ * r := by
    rw [hr, hρ]
    ext i j
    · simp
    · simp
    · simp
    · simp [add_comm]
  have hρr2 : ρ * (r * r) = ⟨1, 0, s + pr Top v v⟩ := by
    rw [hr2, hρ]
    ext i j <;> simp
  have hr4 : r * (r * (r * r)) = 1 := by
    rw [← mul_assoc, hr2]
    ext i j
    · simp
    · simp
    · simp
    · simp [CharTwo.add_self_eq_zero]
  have hr3 : r * (r * r) = r⁻¹ := eq_inv_of_mul_eq_one_right hr4
  have hρr3 : ρ * (r * (r * r)) = (ρ * r)⁻¹ := by
    rw [hr3, mul_inv_rev, inv_eq_of_mul_eq_one_left hρ2]
    exact (show Commute ρ r from hcomm.symm).inv_right.eq
  obtain ⟨ν, hν⟩ : ∃ ν : Coef, ν = m + r • m + r • r • m + r • r • r • m := ⟨_, rfl⟩
  have hrν : r • ν = ν := by
    have h : r • r • r • r • m = m := by
      simp only [smul_coef_mul, hr4, one_smul_coef]
    rw [hν, smul_add, smul_add, smul_add, h]
    abel
  have e₁ : bil ν (r • m₁) = bil ν m₁ := by
    have h := bil_smul r ν m₁
    rwa [hrν, hr1, Prod.fst_one, Units.val_one, one_mul] at h
  have e₂ : bil ν m = 0 := by
    have h₀ : bil m m = 0 := by
      have h := bil_translation 0 m
      rw [ite_eq_right not_isStar_zero] at h
      rw [← h]
      congr 1
      exact (one_smul_coef m).symm
    have h₂ : bil (r • r • m) m = 0 := by
      rw [smul_coef_mul, hr2, bil_translation, ite_eq_right hstar₁]
    have h₃ : bil (r • m) m + bil (r • r • r • m) m = 0 := by
      rw [smul_coef_mul, smul_coef_mul, mul_assoc, hr3]
      exact bil_add_bil_inv hr1 m
    rw [hν, bil_add_left, bil_add_left, bil_add_left]
    linear_combination h₀ + h₂ + h₃
  have e₃ : bil ν (ρ • m) = if IsStar s then aug m else 0 := by
    have h : bil ν (ρ • m) = bil (ρ • ν) m := by
      have h := bil_smul ρ (ρ • ν) m
      rwa [smul_coef_mul, hρ2, one_smul_coef, hρ1, Prod.fst_one, Units.val_one, one_mul] at h
    have h₀ : bil (ρ • m) m = if IsStar s then aug m else 0 := by rw [hρ, bil_translation]
    have h₂ : bil (ρ • r • r • m) m = 0 := by
      rw [smul_coef_mul r, smul_coef_mul, hρr2, bil_translation, ite_eq_right hstar₂]
    have h₃ : bil (ρ • r • m) m + bil (ρ • r • r • r • m) m = 0 := by
      have h : ρ • r • r • r • m = (ρ * r)⁻¹ • m := by
        simp only [smul_coef_mul, ← hρr3]
      rw [h, smul_coef_mul]
      exact bil_add_bil_inv (by rw [mul_h, hρ1, hr1, one_mul]) m
    rw [h, hν, smul_add, smul_add, smul_add, bil_add_left, bil_add_left, bil_add_left]
    linear_combination h₀ + h₂ + h₃
  have h4 : ((⟨r, m, q₀⟩ : Big) ^ 4).h = 1 := by
    rw [pow_h]
    change r ^ 4 = 1
    simpa only [pow_succ', pow_zero, mul_one] using hr4
  have h4m : ((⟨r, m, q₀⟩ : Big) ^ 4).m = ν := by
    rw [hν]
    simp only [pow_succ', pow_zero, mul_one, mul_m, smul_add]
    abel
  have hc : ⁅(⟨r, m, q₀⟩ : Big), (⟨ρ, m₁, q₁⟩ : Big)⁆.h = 1 := by
    rw [commutator_h]
    exact commutatorElement_eq_one_iff_mul_comm.2 hcomm
  have hcm : ⁅(⟨r, m, q₀⟩ : Big), (⟨ρ, m₁, q₁⟩ : Big)⁆.m = m + r • m₁ - (m₁ + ρ • m) :=
    commutator_m (a := (⟨r, m, q₀⟩ : Big)) (b := ⟨ρ, m₁, q₁⟩) hcomm
  rw [commutator_ker h4 hc, h4m, hcm]
  refine ⟨pr Base ν (m + r • m₁ - (m₁ + ρ • m)), ?_, ?_⟩
  · congr 1
    ext ⟨a, b⟩
    rw [Finsupp.sub_apply, symmetrise_apply, pr_coef, pr_coef, pr_coef, CharTwo.sub_eq_add,
      mul_comm (ν b)]
  · change bil ν (m + r • m₁ - (m₁ + ρ • m)) = _
    rw [bil_sub_right, bil_add_right, bil_add_right, e₁, e₂, e₃, zero_add, sub_add_cancel_left,
      CharTwo.neg_eq]

end Evaluation

section Words

variable {G G' : Type*} [Group G] [Group G']

/-- The product of `c` and its conjugates by `a` and `a ^ 3`. -/
private def twist (a c : G) : G := c * (a * c * a⁻¹) * (a ^ 3 * c * (a ^ 3)⁻¹)

/-- The commutator of `x` and `w`, twisted by `x` and then by `w`. -/
private def core (x w : G) : G := twist w (twist x ⁅x, w⁆)

/-- The commutator of `y` with the product of its conjugates by `z` and `z ^ (n + 2)`. -/
private def probe (n : ℕ) (z y : G) : G :=
  ⁅y, z * y * z⁻¹ * (z ^ (n + 2) * y * (z ^ (n + 2))⁻¹)⁆

/-- The `n`-th word, evaluated at three elements of a group. -/
private def word (n : ℕ) (z x w : G) : G := ⁅core x w ^ 4, ⁅core x w, probe n z (core x w)⁆⁆

private lemma map_twist (f : G →* G') (a c : G) : f (twist a c) = twist (f a) (f c) := by
  simp [twist]

private lemma map_core (f : G →* G') (x w : G) : f (core x w) = core (f x) (f w) := by
  simp [core, map_twist, map_commutatorElement]

private lemma map_probe (f : G →* G') (n : ℕ) (z y : G) :
    f (probe n z y) = probe n (f z) (f y) := by
  simp [probe, map_commutatorElement]

private lemma map_word (f : G →* G') (n : ℕ) (z x w : G) :
    f (word n z x w) = word n (f z) (f x) (f w) := by
  simp [word, map_commutatorElement, map_core, map_probe]

end Words

section Values

/-- The scalar part of an element of `Big`. -/
private noncomputable def scal (a : Big) : 𝕜 := (a.h.h.1 : 𝕜)

/-- The shift part of an element of `Big`. -/
private def shift (a : Big) : ℤ := a.h.h.2.toAdd

private lemma scal_pow_three (a : Big) : scal a ^ 3 = 1 := by
  rw [scal, ← Units.val_pow_eq_pow_val, units_pow_three, Units.val_one]

private lemma aug_mul (a b : Big) : aug (a * b).m = aug a.m + scal a * aug b.m := by
  rw [mul_m, map_add, aug_smul, scal]

private lemma aug_inv (a : Big) : aug a⁻¹.m = -((scal a)⁻¹ * aug a.m) := by
  rw [inv_m, map_neg, aug_smul, scal, inv_h, Prod.fst_inv, Units.val_inv_eq_inv_val]

private lemma scal_mul (a b : Big) : scal (a * b) = scal a * scal b := by simp [scal]

private lemma scal_inv (a : Big) : scal a⁻¹ = (scal a)⁻¹ := by simp [scal]

private lemma scal_ne_zero (a : Big) : scal a ≠ 0 := a.h.h.1.ne_zero

private lemma scal_eq_one {a : Big} (ha : a.h.h = 1) : scal a = 1 := by simp [scal, ha]

private lemma top_mul (a b : Big) : (a * b).h.h = a.h.h * b.h.h := rfl

private lemma lamp_mul (a b : Big) : (a * b).h.m = a.h.m + a.h.h • b.h.m := rfl

private lemma conj_top (a : Big) {c : Big} (hc : c.h.h = 1) : (a * c * a⁻¹).h.h = 1 := by
  simp [hc]

private lemma conj_lamp (a : Big) {c : Big} (hc : c.h.h = 1) :
    (a * c * a⁻¹).h.m = a.h.h • c.h.m := by
  simp [hc]

private lemma conj_aug (a : Big) {c : Big} (hc : c.h.h = 1) :
    aug (a * c * a⁻¹).m = scal a * aug c.m := by
  rw [aug_mul, aug_mul, aug_inv, scal_mul, scal_eq_one hc]
  field_simp [scal_ne_zero a]
  ring

/-- The effect of `twist` on lamp configurations. -/
private noncomputable def spread (t : Top) (v : Lamp) : Lamp := v + t • v + t ^ 3 • v

private lemma twist_top (a : Big) {c : Big} (hc : c.h.h = 1) : (twist a c).h.h = 1 := by
  simp [twist, hc]

private lemma twist_lamp (a : Big) {c : Big} (hc : c.h.h = 1) :
    (twist a c).h.m = spread a.h.h c.h.m := by
  rw [twist, lamp_mul, lamp_mul, conj_lamp _ hc, conj_lamp _ hc, top_mul, conj_top _ hc, hc,
    one_mul, one_smul, one_smul, spread, pow_h, pow_h]

private lemma twist_aug (a : Big) {c : Big} (hc : c.h.h = 1) :
    aug (twist a c).m = scal a * aug c.m := by
  have h : scal (a ^ 3) = 1 := by
    rw [pow_succ, pow_two, scal_mul, scal_mul, ← scal_pow_three a]
    ring
  rw [twist, aug_mul, aug_mul, conj_aug _ hc, conj_aug _ hc, scal_mul, scal_eq_one hc,
    scal_eq_one (conj_top _ hc), h]
  linear_combination aug c.m * (CharTwo.two_eq_zero : (2 : 𝕜) = 0)

private lemma commutator_top (x w : Big) : ⁅x, w⁆.h.h = 1 := by
  rw [commutator_h, commutator_h]
  exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)

private lemma commutator_lamp (x w : Big) :
    ⁅x, w⁆.h.m = x.h.m + x.h.h • w.h.m - (w.h.m + w.h.h • x.h.m) := by
  rw [commutator_h]
  exact commutator_m (mul_comm _ _)

private lemma commutator_aug (x w : Big) :
    aug ⁅x, w⁆.m = aug x.m + scal x * aug w.m - (aug w.m + scal w * aug x.m) := by
  simp only [commutatorElement_def, aug_mul, aug_inv, scal_mul, scal_inv]
  field_simp [scal_ne_zero x, scal_ne_zero w]
  ring

private lemma core_top (x w : Big) : (core x w).h.h = 1 :=
  twist_top _ (twist_top _ (commutator_top x w))

private lemma core_lamp (x w : Big) : (core x w).h.m = spread w.h.h (spread x.h.h
    (x.h.m + x.h.h • w.h.m - (w.h.m + w.h.h • x.h.m))) := by
  rw [core, twist_lamp _ (twist_top _ (commutator_top x w)), twist_lamp _ (commutator_top x w),
    commutator_lamp]

private lemma core_aug (x w : Big) : aug (core x w).m = scal w * (scal x *
    (aug x.m + scal x * aug w.m - (aug w.m + scal w * aug x.m))) := by
  rw [core, twist_aug _ (twist_top _ (commutator_top x w)), twist_aug _ (commutator_top x w),
    commutator_aug]

private lemma spread_apply (t : Top) (v : Lamp) (i : ℤ) : spread t v i =
    v i + (t.1 : 𝕜) * v (i - t.2.toAdd) + v (i - 3 * t.2.toAdd) := by
  have h : (t ^ 3).1 = 1 := units_pow_three t.1
  rw [spread, Finsupp.add_apply, Finsupp.add_apply, lamp_smul_apply, lamp_smul_apply, h,
    Units.val_one, one_mul, Prod.pow_snd, toAdd_pow, nsmul_eq_mul, Nat.cast_ofNat]

/-- If `spread t v` is supported at one point, then `t` has no shift. -/
private lemma shift_eq_zero_of_isLamp {t : Top} {v : Lamp} (h : IsLamp (spread t v)) :
    t.2.toAdd = 0 := by
  by_contra ht
  obtain ⟨i, hi⟩ := h
  have hv : v ≠ 0 := by
    rintro rfl
    exact (hi i).2 rfl (by simp [spread])
  obtain ⟨lo, hi', hlo, hhi, hext⟩ := exists_extreme hv ht
  obtain ⟨m, hm⟩ : ∃ m, m = t.2.toAdd := ⟨_, rfl⟩
  rw [← hm] at hext
  have hz : ∀ j, (0 < m → j < lo ∨ hi' < j) → (m < 0 → j < hi' ∨ lo < j) → v j = 0 :=
    fun j h₁ h₂ => not_not.1 fun h => by
      rcases hext with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> have := h4 j h <;> omega
  have e₁ : spread t v lo ≠ 0 := by
    rw [spread_apply, ← hm, hz (lo - m) (by omega) (by omega),
      hz (lo - 3 * m) (by omega) (by omega)]
    simpa using hlo
  have e₂ : spread t v (hi' + 3 * m) ≠ 0 := by
    rw [spread_apply, ← hm, hz (hi' + 3 * m) (by omega) (by omega),
      hz (hi' + 3 * m - m) (by omega) (by omega), add_sub_cancel_right]
    simpa using hhi
  have h₁ := (hi _).1 e₁
  have h₂ := (hi _).1 e₂
  rcases hext with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> have := h2 _ hlo <;> omega

private lemma isLamp_spread {t : Top} {v : Lamp} (ht : t.2.toAdd = 0) :
    IsLamp (spread t v) ↔ IsLamp v := by
  have h : ∀ i, spread t v i = (t.1 : 𝕜) * v i := fun i => by
    rw [spread_apply, ht, mul_zero, sub_zero]
    linear_combination v i * (CharTwo.two_eq_zero : (2 : 𝕜) = 0)
  simp [IsLamp, h]

private lemma pow_seven_top (a : Big) (ha : shift a = 0) : (a ^ 7).h.h = a.h.h := by
  rw [pow_h, pow_h]
  refine Prod.ext ?_ ?_
  · rw [Prod.pow_fst, pow_succ, show 6 = 3 * 2 from rfl, pow_mul, units_pow_three, one_pow, one_mul]
  · have h : a.h.h.2 = 1 := toAdd_eq_zero.1 ha
    rw [Prod.pow_snd, h, one_pow]

private lemma geom_seven (a : Big) (x : 𝕜) : x + scal a * (x + scal a * (x + scal a * (x +
    scal a * (x + scal a * (x + scal a * x))))) = x := by
  linear_combination x * (scal a + scal a ^ 2 + scal a ^ 3) * scal_pow_three a +
    x * (scal a + scal a ^ 2 + scal a ^ 3) * (CharTwo.two_eq_zero : (2 : 𝕜) = 0)

private lemma pow_seven_lamp (a : Big) (ha : shift a = 0) : (a ^ 7).h.m = a.h.m := by
  have h : ∀ (v : Lamp) i, (a.h.h • v) i = scal a * v i := fun v i => by
    rw [lamp_smul_apply, show a.h.h.2.toAdd = 0 from ha, sub_zero, scal]
  ext i
  rw [← geom_seven a (a.h.m i)]
  simp only [pow_succ', pow_zero, mul_one, mul_h, mul_m, Finsupp.add_apply, h]

private lemma pow_seven_aug (a : Big) : aug (a ^ 7).m = aug a.m := by
  rw [← geom_seven a (aug a.m)]
  simp only [pow_succ', pow_zero, mul_one, aug_mul]

private lemma shift_pow (a : Big) (n : ℕ) : shift (a ^ n) = n * shift a := by
  simp [shift]

open Classical in
/-- The common value of the words at `x` and `w`. -/
private noncomputable def value (x w : Big) : 𝕜 :=
  if IsLamp (core x w).h.m then aug (core x w).m else 0

private lemma shift_eq_zero_of_isLamp_core {x w : Big} (h : IsLamp (core x w).h.m) :
    shift x = 0 ∧ shift w = 0 := by
  rw [core_lamp] at h
  have hw := shift_eq_zero_of_isLamp h
  exact ⟨shift_eq_zero_of_isLamp ((isLamp_spread hw).1 h), hw⟩

private lemma value_pow_seven (x w : Big) : value (x ^ 7) (w ^ 7) = value x w := by
  by_cases h : shift x = 0 ∧ shift w = 0
  · have hl : (core (x ^ 7) (w ^ 7)).h.m = (core x w).h.m := by
      rw [core_lamp, core_lamp, pow_seven_lamp _ h.1, pow_seven_lamp _ h.2, pow_seven_top _ h.1,
        pow_seven_top _ h.2]
    have ha : aug (core (x ^ 7) (w ^ 7)).m = aug (core x w).m := by
      rw [core_aug, core_aug, pow_seven_aug, pow_seven_aug, scal, scal, pow_seven_top _ h.1,
        pow_seven_top _ h.2, scal, scal]
    rw [value, value, hl, ha]
  · have h' : ¬ (shift (x ^ 7) = 0 ∧ shift (w ^ 7) = 0) := by
      rw [shift_pow, shift_pow]
      push_cast
      omega
    rw [value, value, ite_eq_right fun hl => h (shift_eq_zero_of_isLamp_core hl),
      ite_eq_right fun hl => h' (shift_eq_zero_of_isLamp_core hl)]

open Classical in
/-- The word takes the value `value x w` when `z` shifts by `7 ^ n` or `-7 ^ n`, and is trivial
otherwise. -/
private lemma word_eq (n : ℕ) (z x w : Big) : ∃ q, word n z x w = ⟨1, 0, symmetrise q⟩ ∧
    total q = if shift z = 7 ^ n ∨ shift z = -7 ^ n then value x w else 0 := by
  have hy := core_top x w
  obtain ⟨y, hyx⟩ : ∃ y, y = core x w := ⟨_, rfl⟩
  rw [← hyx] at hy
  obtain ⟨u, hu⟩ : ∃ u, u = z.h.h • y.h.m + z.h.h ^ (n + 2) • y.h.m := ⟨_, rfl⟩
  have hg : (probe n z y).h = ⟨1, 0, pr Top y.h.m u - pr Top u y.h.m⟩ := by
    have h₁ : (z * y * z⁻¹ * (z ^ (n + 2) * y * (z ^ (n + 2))⁻¹)).h.h = 1 := by
      rw [mul_h, mul_h, conj_top _ hy, conj_top _ hy, one_mul]
    have h₂ : (z * y * z⁻¹ * (z ^ (n + 2) * y * (z ^ (n + 2))⁻¹)).h.m = u := by
      rw [mul_h, mul_m, conj_top _ hy, conj_lamp _ hy, conj_lamp _ hy, one_smul, pow_h, pow_h, hu]
    rw [probe, commutator_h, commutator_ker hy h₁, h₂]
  obtain ⟨q, hq, hq'⟩ := basic_commutator hy hg
    (fun a => by
      rw [Pi.sub_apply, Pi.sub_apply, pr_lamp, pr_lamp, mul_comm, sub_self])
    (fun h => by rw [h]; simp)
  refine ⟨q, by rw [word, ← hyx, hq], ?_⟩
  rw [hq', value, ← hyx, hu]
  have h := isStar_iff n z.h.h y.h.m
  by_cases h₁ : IsLamp y.h.m <;> by_cases h₂ : shift z = 7 ^ n ∨ shift z = -7 ^ n
  · rw [ite_eq_left (h.2 ⟨h₁, h₂⟩), ite_eq_left h₂, ite_eq_left h₁]
  · rw [ite_eq_right fun h' => h₂ (h.1 h').2, ite_eq_right h₂]
  · rw [ite_eq_right fun h' => h₁ (h.1 h').1, ite_eq_left h₂, ite_eq_right h₁]
  · rw [ite_eq_right fun h' => h₂ (h.1 h').2, ite_eq_right h₂]

private lemma exists_value_ne_zero : ∃ x w : Big, value x w ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_unit_ne_one
  have hu' : (1 : 𝕜) - u ≠ 0 := sub_ne_zero.2 fun h => hu (Units.ext h.symm)
  refine ⟨⟨⟨1, Finsupp.single 0 1, 0⟩, Finsupp.single 0 1, 0⟩, ⟨⟨(u, 1), 0, 0⟩, 0, 0⟩, ?_⟩
  rw [value, ite_eq_left]
  · rw [core_aug]
    simp [scal, aug_single, hu']
  · rw [core_lamp, isLamp_spread rfl, isLamp_spread rfl]
    refine ⟨0, fun j => ?_⟩
    by_cases h : j = 0
    · simp [lamp_smul_apply, h, hu']
    · simp [lamp_smul_apply, h]

private lemma exists_shift_one : ∃ z : Big, shift z = 1 :=
  ⟨⟨⟨(1, Multiplicative.ofAdd 1), 0, 0⟩, 0, 0⟩, rfl⟩

end Values

section Main

/-- The laws of `Big` modulo `central`. -/
private noncomputable def laws : Subgroup (FreeGroup ℕ) where
  carrier := {u | ∀ ψ : FreeGroup ℕ →* Big, ψ u ∈ central}
  one_mem' ψ := by rw [map_one]; exact central.one_mem
  mul_mem' ha hb ψ := by rw [map_mul]; exact central.mul_mem (ha ψ) (hb ψ)
  inv_mem' ha ψ := by rw [map_inv]; exact central.inv_mem (ha ψ)

private lemma laws_isFullyInvariant : IsFullyInvariant laws := by
  rintro φ _ ⟨u, hu, rfl⟩ ψ
  exact hu (ψ.comp φ)

/-- The `n`-th word in the first three generators. -/
private def lawWord (n : ℕ) : FreeGroup ℕ := word n (.of 0) (.of 1) (.of 2)

/-- The endomorphism that raises every generator to its seventh power. -/
private noncomputable def seventh : FreeGroup ℕ →* FreeGroup ℕ :=
  FreeGroup.lift fun i => .of i ^ 7

private lemma shift_seventh (ψ : FreeGroup ℕ →* Big) (u : FreeGroup ℕ) :
    shift (ψ (seventh u)) = 7 * shift (ψ u) := by
  let e : Big →* Multiplicative ℤ := (MonoidHom.snd 𝕜ˣ (Multiplicative ℤ)).comp (toH.comp toH)
  have h : (e.comp ψ).comp seventh = (powMonoidHom 7).comp (e.comp ψ) :=
    FreeGroup.ext_hom _ _ fun i => by simp [seventh]
  have := congrArg Multiplicative.toAdd (DFunLike.congr_fun h u)
  simpa [e, shift] using this

/--
Resolved true: the Kourovka Archive answers 8.26 positively, citing Anokhin (1996). (The problem
notes that every variety generated by its finite groups is passable; that is not proved here.)
Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 8.26 (A. V.
Kuznetsov) (not read; unverified); resolution: M. I. Anokhin, A remark on lattices and the existence
of impassable varieties of groups, Moscow Univ. Math. Bull. 51, no. 1 (1996), 48-49 (not read;
unverified), as credited in the Kourovka Archive, Problem 8.26.
-/
public theorem nonPassableVarietyExists_holds : nonPassableVarietyExists := by
  refine ⟨laws, laws_isFullyInvariant,
    not_isPassable_of_words laws_isFullyInvariant lawWord seventh ?_ ?_ ?_ ?_⟩
  · intro h
    obtain ⟨x, w, hxw⟩ := exists_value_ne_zero
    obtain ⟨z, hz⟩ := exists_shift_one
    have h := h (FreeGroup.lift fun i => if i = 0 then z else if i = 1 then x else w)
    rw [lawWord, map_word] at h
    simp only [FreeGroup.lift_apply_of, ite_true, one_ne_zero, ite_false, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one] at h
    obtain ⟨q, hq, hq'⟩ := word_eq 0 z x w
    rw [hq, mem_central_iff, hq', hz] at h
    simp [hxw] at h
  · intro n ψ
    rw [map_mul, map_inv, lawWord, lawWord, map_word, map_word, map_word]
    simp only [seventh, FreeGroup.lift_apply_of, map_pow]
    obtain ⟨q, hq, hq'⟩ := word_eq (n + 1) (ψ (.of 0) ^ 7) (ψ (.of 1) ^ 7) (ψ (.of 2) ^ 7)
    obtain ⟨r, hr, hr'⟩ := word_eq n (ψ (.of 0)) (ψ (.of 1)) (ψ (.of 2))
    rw [hq, hr]
    refine inv_mul_mem_central ?_
    rw [hq', hr', value_pow_seven, shift_pow]
    congr 1
    rw [eq_iff_iff, pow_succ]
    push_cast
    constructor <;> rintro (h | h) <;> omega
  · intro φ ψ
    rw [lawWord, map_word, map_word, map_word]
    obtain ⟨q, hq, hq'⟩ := word_eq 0 (ψ (seventh (φ (.of 0)))) (ψ (seventh (φ (.of 1))))
      (ψ (seventh (φ (.of 2))))
    rw [hq, mem_central_iff, hq', ite_eq_right]
    rw [shift_seventh, pow_zero]
    omega
  · intro n φ
    refine ⟨FreeGroup.lift fun i => if i = 0 then φ (.of 0) else seventh (φ (.of i)),
      fun ψ => ?_⟩
    rw [map_mul, map_inv, lawWord, lawWord, map_word, map_word, map_word, map_word, map_word]
    simp only [FreeGroup.lift_apply_of, ite_true, one_ne_zero, ite_false, OfNat.ofNat_ne_zero]
    obtain ⟨q, hq, hq'⟩ := word_eq n (ψ (φ (.of 0))) (ψ (seventh (φ (.of 1))))
      (ψ (seventh (φ (.of 2))))
    obtain ⟨r, hr, hr'⟩ := word_eq (n + 1) (ψ (seventh (φ (.of 0)))) (ψ (seventh (φ (.of 1))))
      (ψ (seventh (φ (.of 2))))
    rw [hq, hr]
    refine inv_mul_mem_central ?_
    rw [hq', hr', shift_seventh]
    congr 1
    rw [eq_iff_iff, pow_succ]
    constructor <;> rintro (h | h) <;> omega

end Main

end MathlibExt.GroupTheory.NonPassableVarietyKourovka8Problem26Wanted
