/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import MathlibExt.GroupTheory.SmallCancellation.Internal.ConeOff
public import MathlibExt.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15.Internal.Stage

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.GroupTheory.SmallCancellation.Internal.Displacement
import MathlibExt.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15.Internal.PrimitiveRoots

/-!
# Relators of a stage and their axes

This file defines the relators of a stage: loxodromic elements that generate their centraliser
modulo `N⟨z⟩` and move the base point by at most a threshold `T`, chosen up to conjugacy and
inversion modulo `N⟨z⟩` (`Admissible`). The next normal subgroup `nextN` adds the relations `Rⁿ = z`
for all relators `R`; it is called `N'` below. For an admissible relator set, the file proves that
two points both within `ε` of each of two distinct axes are less than `D + 4 C (2 ε + T)` apart
(`axes_overlap`), and bounds the overlaps of the axes with the elements whose `n`-th power is not in
`N'⟨z⟩` (`survivor_overlap`). For `T ≥ 2 D + 7 δ + 1` it proves that such elements move the base
point by more than `T` (`kill_T`) and every point by more than `T - 2 D` (`survivor_far`).
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.PeriodicCentralQuotient.Internal

open SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

section SC
variable {z : Γ} {δ D ρ n C : ℕ} {T : ℕ}

/-- The relator elements of a stage at threshold `T`: the loxodromic elements that generate their
centraliser modulo `N⟨z⟩` and move the base point by at most `T`. -/
def relSet (z : Γ) (n : ℕ) (N : Subgroup Γ) (S : GSpace Γ δ) (x₀ : S.V) (T : ℕ) : Set Γ :=
  {A | A ^ n ∉ N ⊔ zpowers z ∧
    (∀ h : Γ, (A * h)⁻¹ * (h * A) ∈ N ⊔ zpowers z → ∃ j : ℤ, h⁻¹ * A ^ j ∈ N ⊔ zpowers z) ∧
    S.d x₀ (S.act A x₀) ≤ T}

/-- An admissible relator set at threshold `T`: a set of relator elements such that two of them that
are conjugate modulo `N⟨z⟩` are equal, none is conjugate modulo `N⟨z⟩` to the inverse of one of
them, and every relator element at threshold `T` is conjugate modulo `N⟨z⟩` to one of them or to the
inverse of one of them. -/
def Admissible (z : Γ) (n : ℕ) (N : Subgroup Γ) (S : GSpace Γ δ) (x₀ : S.V) (T : ℕ) (Rel : Set Γ) :
    Prop :=
  Rel ⊆ relSet z n N S x₀ T ∧
  (∀ A ∈ Rel, ∀ B ∈ Rel, ∀ c : Γ, (c * A * c⁻¹)⁻¹ * B ∈ N ⊔ zpowers z → A = B) ∧
  (∀ A ∈ Rel, ∀ B ∈ Rel, ∀ c : Γ, (c * A * c⁻¹) * B ∈ N ⊔ zpowers z → False) ∧
  (∀ A ∈ relSet z n N S x₀ T, ∃ R ∈ Rel, ∃ c : Γ,
    (c * R * c⁻¹)⁻¹ * A ∈ N ⊔ zpowers z ∨ (c * R * c⁻¹) * A ∈ N ⊔ zpowers z)

/-- The join of `N` and the normal closure of the elements `Aⁿ z⁻¹` for `A ∈ Rel`. When `N` is
normal, this is the normal closure of `N` together with those elements. -/
def nextN (z : Γ) (n : ℕ) (N : Subgroup Γ) (Rel : Set Γ) : Subgroup Γ :=
  N ⊔ normalClosure ((fun A => A ^ n * z⁻¹) '' Rel)

/-- The next normal subgroup is normal, if `N` is. -/
theorem nextN_normal {N : Subgroup Γ} (hN : N.Normal) (Rel : Set Γ) :
    (nextN z n N Rel).Normal := by
  unfold nextN; infer_instance

/-- **Piece bound**: let `s` be the sum of the displacements of `x` and `y` under two relator
elements `A` and `B`. If `D + C s ≤ d(x, y)`, then `A` and `B` are equal or inverse to each other
modulo `N⟨z⟩`. -/
private theorem piece_bound {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}
    (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z)
    {A B : Γ} (hA : A ∈ relSet z n N S x₀ T) (hB : B ∈ relSet z n N S x₀ T) (x y : S.V)
    (hxy : D + C * (S.d x (S.act A x) + S.d y (S.act A y) + S.d x (S.act B x) +
      S.d y (S.act B y)) ≤ S.d x y) :
    A⁻¹ * B ∈ N ⊔ zpowers z ∨ A * B ∈ N ⊔ zpowers z := by
  have hNz := nz_normal hz hs.normal
  set P := N ⊔ zpowers z
  have hc : A * B * A⁻¹ * B⁻¹ ∈ N := hs.comm x y A B hxy
  have commq : ∀ a b : Γ, Commute (a : Γ ⧸ P) (b : Γ ⧸ P) ↔ (a * b)⁻¹ * (b * a) ∈ P := by
    intro a b
    rw [Commute, SemiconjBy, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
  have hAB : Commute (A : Γ ⧸ P) (B : Γ ⧸ P) := by
    have : ((A * B * A⁻¹ * B⁻¹ : Γ) : Γ ⧸ P) = 1 := (QuotientGroup.eq_one_iff _).2 (mem_sup_left hc)
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at this
    rw [Commute, SemiconjBy]
    calc (A : Γ ⧸ P) * B = (A : Γ ⧸ P) * B * (A : Γ ⧸ P)⁻¹ * (B : Γ ⧸ P)⁻¹ * B * A := by group
      _ = B * A := by rw [this, one_mul]
  obtain ⟨j, hj⟩ := hA.2.1 B ((commq A B).1 hAB)
  obtain ⟨i, hi⟩ := hB.2.1 A ((commq B A).1 hAB.symm)
  have ej : (B : Γ ⧸ P) = (A : Γ ⧸ P) ^ j := by
    rw [← QuotientGroup.mk_zpow]; exact QuotientGroup.eq.2 hj
  have ei : (A : Γ ⧸ P) = (B : Γ ⧸ P) ^ i := by
    rw [← QuotientGroup.mk_zpow]; exact QuotientGroup.eq.2 hi
  have h1 : ((A ^ (j * i - 1) : Γ) : Γ ⧸ P) = 1 := by
    rw [QuotientGroup.mk_zpow, zpow_sub, zpow_mul, ← ej, ← ei, zpow_one, mul_inv_cancel]
  have h2 := lox_zpow hs hA.1 ((QuotientGroup.eq_one_iff _).1 h1)
  have hji : j * i = 1 := by linarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hji with hj1 | hj1
  · left
    rw [← QuotientGroup.eq]; rw [ej, hj1, zpow_one]
  · right
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, ej, hj1, zpow_neg, zpow_one,
      mul_inv_cancel]

/-- **Bounded overlaps**: let `x` and `y` both lie within `ε` of points moved by at most `τ` by a
relator element `A`, and within `ε` of points moved by at most `τ` by a relator element `B`. If
`D + 4 C (2 ε + τ) ≤ d(x, y)`, then `A` and `B` are equal or inverse to each other modulo `N⟨z⟩`. -/
private theorem overlap_bound {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}
    (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z) {T : ℕ}
    {A B : Γ} (hA : A ∈ relSet z n N S x₀ T) (hB : B ∈ relSet z n N S x₀ T) (ε τ : ℕ)
    (x y a a' b b' : S.V) (hxa : S.d x a ≤ ε) (hya : S.d y a' ≤ ε) (hxb : S.d x b ≤ ε)
    (hyb : S.d y b' ≤ ε) (hAa : S.d a (S.act A a) ≤ τ) (hAa' : S.d a' (S.act A a') ≤ τ)
    (hBb : S.d b (S.act B b) ≤ τ) (hBb' : S.d b' (S.act B b') ≤ τ)
    (hxy : D + C * (4 * (2 * ε + τ)) ≤ S.d x y) :
    A⁻¹ * B ∈ N ⊔ zpowers z ∨ A * B ∈ N ⊔ zpowers z := by
  have near : ∀ (g : Γ) (u w : S.V), S.d u w ≤ ε → S.d w (S.act g w) ≤ τ →
      S.d u (S.act g u) ≤ 2 * ε + τ := by
    intro g u w huw hw
    have t1 := S.d_tri u w (S.act g u)
    have t2 := S.d_tri w (S.act g w) (S.act g u)
    have e := S.act_iso g w u
    have c := S.d_comm w u
    omega
  have h1 := near A x a hxa hAa
  have h2 := near A y a' hya hAa'
  have h3 := near B x b hxb hBb
  have h4 := near B y b' hyb hBb'
  have key := piece_bound hs hz hA hB x y (le_trans (by nlinarith) hxy)
  rcases key with h | h
  · left; exact h
  · right; exact h

/-- The relator elements at threshold `T` form finitely many classes modulo `N⟨z⟩`. -/
theorem relSet_finite {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}
    (hs : Stage z δ D ρ n C N S x₀) (T : ℕ) :
    Set.Finite ((fun A : Γ => (A : Γ ⧸ (N ⊔ zpowers z))) '' relSet z n N S x₀ T) :=
  (hs.proper T).subset (Set.image_mono (fun _ hA => hA.2.2))

/-- For a stage with central `z` and odd `n`, admissible relator sets exist at every threshold. -/
theorem exists_admissible {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}
    (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z) (hodd : Odd n) :
    ∃ Rel : Set Γ, Admissible z n N S x₀ T Rel := by
  classical
  have hNz := nz_normal hz hs.normal
  set P := N ⊔ zpowers z
  let q : Γ → Γ ⧸ P := fun x => (x : Γ ⧸ P)
  have q1 : q 1 = 1 := QuotientGroup.mk_one _
  have qinv : ∀ c, q c⁻¹ = (q c)⁻¹ := fun c => QuotientGroup.mk_inv _ c
  have qmul : ∀ a b, q (a * b) = q a * q b := fun a b => QuotientGroup.mk_mul _ a b
  let rel : relSet z n N S x₀ T → relSet z n N S x₀ T → Prop := fun A B =>
    ∃ c : Γ, q c * q A * (q c)⁻¹ = q B ∨ q c * q A * (q c)⁻¹ = (q B)⁻¹
  have iseqv : Equivalence rel := by
    refine ⟨fun A => ⟨1, Or.inl (by rw [q1]; group)⟩, ?_, ?_⟩
    · rintro A B ⟨c, h | h⟩
      · exact ⟨c⁻¹, Or.inl (by rw [qinv, ← h]; group)⟩
      · refine ⟨c⁻¹, Or.inr ?_⟩
        have hB : q B = (q c * q A * (q c)⁻¹)⁻¹ := by rw [h, inv_inv]
        rw [qinv, hB]; group
    · rintro A B D ⟨c, h⟩ ⟨c', h'⟩
      refine ⟨c' * c, ?_⟩
      have e : q (c' * c) * q A * (q (c' * c))⁻¹ =
          q c' * (q c * q A * (q c)⁻¹) * (q c')⁻¹ := by rw [qmul]; group
      rcases h with h | h <;> rcases h' with h' | h'
      · left; rw [e, h, h']
      · right; rw [e, h, h']
      · right; rw [e, h, ← MulAut.conj_apply, map_inv, MulAut.conj_apply, h']
      · left; rw [e, h, ← MulAut.conj_apply, map_inv, MulAut.conj_apply, h', inv_inv]
  let st : Setoid (relSet z n N S x₀ T) := ⟨rel, iseqv⟩
  let Rel : Set Γ :=
    Set.range (fun cl : Quotient st => ((Quotient.out cl : relSet z n N S x₀ T) : Γ))
  have hconj : ∀ A B : Γ, ∀ c : Γ, ((c * A * c⁻¹)⁻¹ * B ∈ P ↔ q c * q A * (q c)⁻¹ = q B) := by
    intro A B c
    rw [← QuotientGroup.eq]
    change q (c * A * c⁻¹) = q B ↔ _
    rw [qmul, qmul, qinv]
  have hconj' : ∀ A B : Γ, ∀ c : Γ, ((c * A * c⁻¹) * B ∈ P ↔ q c * q A * (q c)⁻¹ = (q B)⁻¹) := by
    intro A B c
    rw [← QuotientGroup.eq_one_iff]
    change q (c * A * c⁻¹ * B) = 1 ↔ _
    rw [qmul, qmul, qmul, qinv]
    exact ⟨eq_inv_of_mul_eq_one_left, fun h => by rw [h, inv_mul_cancel]⟩
  have same : ∀ cl₁ cl₂ : Quotient st, rel (Quotient.out cl₁) (Quotient.out cl₂) → cl₁ = cl₂ := by
    intro cl₁ cl₂ h
    rw [← Quotient.out_eq cl₁, ← Quotient.out_eq cl₂]
    exact Quotient.sound h
  refine ⟨Rel, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨cl, rfl⟩; exact (Quotient.out cl).2
  · rintro _ ⟨cl₁, rfl⟩ _ ⟨cl₂, rfl⟩ c h
    have := same cl₁ cl₂ ⟨c, Or.inl ((hconj _ _ c).1 h)⟩
    rw [this]
  · rintro _ ⟨cl₁, rfl⟩ _ ⟨cl₂, rfl⟩ c h
    have e := same cl₁ cl₂ ⟨c, Or.inr ((hconj' _ _ c).1 h)⟩
    subst e
    exact no_inversion hs hz hodd (Quotient.out cl₁).2.1 h
  · intro A hA
    refine ⟨_, ⟨⟦⟨A, hA⟩⟧, rfl⟩, ?_⟩
    have h : rel (Quotient.out (⟦⟨A, hA⟩⟧ : Quotient st)) ⟨A, hA⟩ := Quotient.mk_out (s := st) _
    obtain ⟨c, h | h⟩ := h
    · exact ⟨c, Or.inl ((hconj _ _ c).2 h)⟩
    · exact ⟨c, Or.inr ((hconj' _ _ c).2 h)⟩

end SC

section PROP
variable {z : Γ} {δ D ρ n C : ℕ}

/-- **Apex stabilisers in the cone-off**: an element fixing the apex of the axis `g ⟨R⟩ x₀` lies in
`g ⟨R⟩ N⟨z⟩ g⁻¹`. -/
theorem cone_apex_stab {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}
    (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z) {Rel : Set Γ}
    {r₀ : ℕ} (g R : Γ) (hY : S.CVvalid x₀ Rel r₀ (.apex (S.act g '' S.axisOf x₀ R))) (h : Γ)
    (hh : S.CVactV h (⟨.apex (S.act g '' S.axisOf x₀ R), hY⟩ : {v // S.CVvalid x₀ Rel r₀ v}) =
      ⟨.apex (S.act g '' S.axisOf x₀ R), hY⟩) :
    ∃ a : ℤ, (g * R ^ a * g⁻¹)⁻¹ * h ∈ N ⊔ zpowers z := by
  have hNz := nz_normal hz hs.normal
  have e : S.act h '' (S.act g '' S.axisOf x₀ R) = S.act g '' S.axisOf x₀ R := by
    have := congrArg Subtype.val hh
    change GSpace.CVraw.apex (S.act h '' (S.act g '' S.axisOf x₀ R)) = _ at this
    exact GSpace.CVraw.apex.inj this
  have hmem : S.act h (S.act g x₀) ∈ S.act g '' S.axisOf x₀ R := by
    rw [← e]; exact ⟨_, ⟨x₀, ⟨0, by simp [S.act_one]⟩, rfl⟩, rfl⟩
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hmem
  refine ⟨a, ?_⟩
  have ha' : S.act g (S.act (R ^ a) x₀) = S.act h (S.act g x₀) := ha
  have hfix : S.d x₀ (S.act ((g * R ^ a)⁻¹ * h * g) x₀) = 0 := by
    have e2 : S.act ((g * R ^ a)⁻¹ * h * g) x₀ = x₀ := by
      simp only [S.act_mul]
      rw [← ha', ← S.act_mul g (R ^ a), S.act_inv_cancel]
    rw [e2, S.d_self]
  have h1 := (hs.zero_iff _).1 hfix
  have : (g * R ^ a * g⁻¹)⁻¹ * h = g * ((g * R ^ a)⁻¹ * h * g) * g⁻¹ := by group
  rw [this]
  exact hNz.conj_mem _ h1 g

/-- The elements of `⟨R⟩ N⟨z⟩` preserve the axis of `R`. -/
theorem axis_invariant {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}
    (hs : Stage z δ D ρ n C N S x₀) (R : Γ) (j : ℤ) (p : Γ)
    (hp : p ∈ N ⊔ zpowers z) : S.act (R ^ j * p) '' S.axisOf x₀ R = S.axisOf x₀ R := by
  ext v
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    have hpi : S.act p (S.act (R ^ i) x₀) = S.act (R ^ i) x₀ := hs.triv p hp _
    refine ⟨j + i, ?_⟩
    simp only
    rw [S.act_mul, hpi, ← S.act_mul, ← zpow_add]
  · rintro ⟨i, rfl⟩
    refine ⟨S.act (R ^ (i - j)) x₀, ⟨i - j, rfl⟩, ?_⟩
    rw [S.act_mul, hs.triv p hp, ← S.act_mul, ← zpow_add]
    congr 2; ring

/-- Two axes `g ⟨R⟩ x₀` and `g' ⟨R'⟩ x₀` of an admissible relator set coincide only if `R = R'` and
`g' ∈ g ⟨R⟩ N⟨z⟩`. -/
theorem axes_eq {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V} (hs : Stage z δ D ρ n C N S x₀)
    (hz : ∀ g, z * g = g * z) {T : ℕ} {Rel : Set Γ} (hRel : Admissible z n N S x₀ T Rel)
    {R R' : Γ} (hR : R ∈ Rel) (hR' : R' ∈ Rel) {g g' : Γ}
    (h : S.act g '' S.axisOf x₀ R = S.act g' '' S.axisOf x₀ R') :
    R = R' ∧ ∃ j : ℤ, (g * R ^ j)⁻¹ * g' ∈ N ⊔ zpowers z := by
  have hNz := nz_normal hz hs.normal
  set P := N ⊔ zpowers z
  have orb : ∀ h₁ h₂ : Γ, S.act h₁ x₀ = S.act h₂ x₀ → (h₁ : Γ ⧸ P) = h₂ := by
    intro h₁ h₂ e
    apply QuotientGroup.eq.2
    apply (hs.zero_iff _).1
    rw [S.act_mul, ← e, S.act_inv_cancel, S.d_self]
  have p1 : S.act g' (S.act (R' ^ (0 : ℤ)) x₀) ∈ S.act g '' S.axisOf x₀ R := by
    rw [h]; exact ⟨_, ⟨0, rfl⟩, rfl⟩
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := p1
  have p2 : S.act g' (S.act (R' ^ (1 : ℤ)) x₀) ∈ S.act g '' S.axisOf x₀ R := by
    rw [h]; exact ⟨_, ⟨1, rfl⟩, rfl⟩
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := p2
  have p3 : S.act g (S.act (R ^ (a + 1)) x₀) ∈ S.act g' '' S.axisOf x₀ R' := by
    rw [← h]; exact ⟨_, ⟨a + 1, rfl⟩, rfl⟩
  obtain ⟨_, ⟨d, rfl⟩, hd⟩ := p3
  have qa := orb (g * R ^ a) (g' * R' ^ (0 : ℤ)) (by rw [S.act_mul, S.act_mul]; exact ha)
  have qb := orb (g * R ^ b) (g' * R' ^ (1 : ℤ)) (by rw [S.act_mul, S.act_mul]; exact hb)
  have qd := orb (g' * R' ^ d) (g * R ^ (a + 1)) (by rw [S.act_mul, S.act_mul]; exact hd)
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_zpow, zpow_zero, mul_one, zpow_one] at qa qb qd
  -- in the quotient: `R' = R^(b-a)` and `R = R'^d`
  have hB : (R' : Γ ⧸ P) = (R : Γ ⧸ P) ^ (b - a) := by
    rw [← qa] at qb
    have := congrArg (fun t => ((g : Γ ⧸ P) * (R : Γ ⧸ P) ^ a)⁻¹ * t) qb
    simp only [inv_mul_cancel_left] at this
    rw [← this, zpow_sub]; group
  have hA : (R : Γ ⧸ P) = (R' : Γ ⧸ P) ^ d := by
    rw [← qa] at qd
    have := congrArg (fun t => ((g : Γ ⧸ P) * (R : Γ ⧸ P) ^ a)⁻¹ * t) qd
    simp only [inv_mul_cancel_left] at this
    rw [this, zpow_add, zpow_one]; group
  have hlox : ∀ m : ℤ, R ^ m ∈ P → m = 0 := fun m hm => lox_zpow hs (hRel.1 hR).1 hm
  have hed : (b - a) * d = 1 := by
    have h1 : ((R ^ ((b - a) * d - 1) : Γ) : Γ ⧸ P) = 1 := by
      rw [QuotientGroup.mk_zpow, zpow_sub, zpow_mul, ← hB, ← hA, zpow_one, mul_inv_cancel]
    have := hlox _ ((QuotientGroup.eq_one_iff _).1 h1)
    linarith
  have hRR : R = R' := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hed with he | he
    · apply hRel.2.1 R hR R' hR' 1
      rw [← QuotientGroup.eq]
      simp only [one_mul, inv_one, mul_one]
      rw [hB, he, zpow_one]
    · exfalso
      apply hRel.2.2.1 R hR R' hR' 1
      rw [← QuotientGroup.eq_one_iff]
      simp only [one_mul, inv_one, mul_one, QuotientGroup.mk_mul]
      rw [hB, he, zpow_neg, zpow_one, mul_inv_cancel]
  refine ⟨hRR, a, ?_⟩
  rw [← QuotientGroup.eq, QuotientGroup.mk_mul, QuotientGroup.mk_zpow]
  exact qa

/-- A conjugate of a relator element is a relator element at the threshold of its own displacement
of the base point. -/
theorem relSet_conj {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V} (hs : Stage z δ D ρ n C N S x₀)
    (hz : ∀ g, z * g = g * z) {T : ℕ} {A : Γ} (hA : A ∈ relSet z n N S x₀ T) (g : Γ) :
    g * A * g⁻¹ ∈ relSet z n N S x₀ (S.d x₀ (S.act (g * A * g⁻¹) x₀)) := by
  have hNz := nz_normal hz hs.normal
  refine ⟨?_, ?_, le_rfl⟩
  · intro hmem
    apply hA.1
    have e : A ^ n = g⁻¹ * (g * A * g⁻¹) ^ n * g⁻¹⁻¹ := by rw [conj_pow]; group
    rw [e]; exact hNz.conj_mem _ hmem g⁻¹
  · intro h hh
    obtain ⟨j, hj⟩ := hA.2.1 (g⁻¹ * h * g) (by
      have e : (A * (g⁻¹ * h * g))⁻¹ * ((g⁻¹ * h * g) * A) =
          g⁻¹ * ((g * A * g⁻¹ * h)⁻¹ * (h * (g * A * g⁻¹))) * g⁻¹⁻¹ := by group
      rw [e]; exact hNz.conj_mem _ hh g⁻¹)
    refine ⟨j, ?_⟩
    have e : h⁻¹ * (g * A * g⁻¹) ^ j = g * ((g⁻¹ * h * g)⁻¹ * A ^ j) * g⁻¹ := by
      rw [conj_zpow]; group
    rw [e]; exact hNz.conj_mem _ hj g

/-- For an admissible relator set, if `g A g⁻¹` and `h B h⁻¹` for `A, B ∈ Rel` agree up to inversion
modulo `N ⊔ ⟨z⟩`, the translated axes `g ⟨A⟩ x₀` and `h ⟨B⟩ x₀` coincide. -/
private theorem axes_eq_of_key {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}
    (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z) {T : ℕ}
    {Rel : Set Γ} (hRel : Admissible z n N S x₀ T Rel) {A B : Γ} (hA : A ∈ Rel) (hB : B ∈ Rel)
    (g h : Γ) (key : (g * A * g⁻¹)⁻¹ * (h * B * h⁻¹) ∈ N ⊔ zpowers z ∨
      (g * A * g⁻¹) * (h * B * h⁻¹) ∈ N ⊔ zpowers z) :
    S.act g '' S.axisOf x₀ A = S.act h '' S.axisOf x₀ B := by
  have hNz := nz_normal hz hs.normal
  set P := N ⊔ zpowers z
  rcases key with hk | hk
  · have hAB : A = B := by
      apply hRel.2.1 A hA B hB (h⁻¹ * g)
      have e : (h⁻¹ * g * A * (h⁻¹ * g)⁻¹)⁻¹ * B =
          h⁻¹ * ((g * A * g⁻¹)⁻¹ * (h * B * h⁻¹)) * h⁻¹⁻¹ := by group
      rw [e]; exact hNz.conj_mem _ hk h⁻¹
    subst hAB
    have hcomm : (A * (g⁻¹ * h))⁻¹ * ((g⁻¹ * h) * A) ∈ P := by
      rw [← QuotientGroup.eq]
      have e1 := QuotientGroup.eq.2 hk
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at e1 ⊢
      calc (A : Γ ⧸ P) * ((g : Γ ⧸ P)⁻¹ * h)
          = (g : Γ ⧸ P)⁻¹ * ((g : Γ ⧸ P) * A * (g : Γ ⧸ P)⁻¹) * h := by group
        _ = (g : Γ ⧸ P)⁻¹ * ((h : Γ ⧸ P) * A * (h : Γ ⧸ P)⁻¹) * h := by rw [e1]
        _ = (g : Γ ⧸ P)⁻¹ * h * A := by group
    obtain ⟨m, hm⟩ := (hRel.1 hA).2.1 (g⁻¹ * h) hcomm
    have hp : (A ^ m)⁻¹ * (g⁻¹ * h) ∈ P := by
      rw [show (A ^ m)⁻¹ * (g⁻¹ * h) = ((g⁻¹ * h)⁻¹ * A ^ m)⁻¹ by group]
      exact inv_mem hm
    have e : h = g * (A ^ m * ((A ^ m)⁻¹ * (g⁻¹ * h))) := by group
    rw [e, GSpace.image_act_mul, axis_invariant hs A m _ hp]
  · exact (hRel.2.2.1 A hA B hB (h⁻¹ * g) (by
      have e : h⁻¹ * g * A * (h⁻¹ * g)⁻¹ * B = h⁻¹ * ((g * A * g⁻¹) * (h * B * h⁻¹)) * h⁻¹⁻¹ := by
        group
      rw [e]; exact hNz.conj_mem _ hk h⁻¹)).elim

/-- **Bounded coarse intersection of distinct relator axes**: if two distinct axes of an admissible
relator set both pass within `ε` of `x` and of `y`, then `d(x, y) < D + 4 C (2 ε + T)`. -/
theorem axes_overlap {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}
    (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z) {T : ℕ} {Rel : Set Γ}
    (hRel : Admissible z n N S x₀ T Rel) {A B : Γ} (hA : A ∈ Rel) (hB : B ∈ Rel) (g h : Γ)
    (hne : S.act g '' S.axisOf x₀ A ≠ S.act h '' S.axisOf x₀ B) (ε : ℕ) (x y : S.V)
    (i i' j j' : ℤ) (hxa : S.d x (S.act g (S.act (A ^ i) x₀)) ≤ ε)
    (hya : S.d y (S.act g (S.act (A ^ i') x₀)) ≤ ε) (hxb : S.d x (S.act h (S.act (B ^ j) x₀)) ≤ ε)
    (hyb : S.d y (S.act h (S.act (B ^ j') x₀)) ≤ ε) : S.d x y < D + C * (4 * (2 * ε + T)) := by
  have hNz := nz_normal hz hs.normal
  set P := N ⊔ zpowers z
  by_contra hcon
  push Not at hcon
  have hAT := (hRel.1 hA).2.2
  have hBT := (hRel.1 hB).2.2
  set T' := max (S.d x₀ (S.act (g * A * g⁻¹) x₀)) (S.d x₀ (S.act (h * B * h⁻¹) x₀))
  have hA' : g * A * g⁻¹ ∈ relSet z n N S x₀ T' := by
    have := relSet_conj hs hz (hRel.1 hA) g
    exact ⟨this.1, this.2.1, le_max_left _ _⟩
  have hB' : h * B * h⁻¹ ∈ relSet z n N S x₀ T' := by
    have := relSet_conj hs hz (hRel.1 hB) h
    exact ⟨this.1, this.2.1, le_max_right _ _⟩
  have dispA : ∀ k : ℤ, S.d (S.act g (S.act (A ^ k) x₀))
      (S.act (g * A * g⁻¹) (S.act g (S.act (A ^ k) x₀))) ≤ T := by
    intro k
    have e : S.act (g * A * g⁻¹) (S.act g (S.act (A ^ k) x₀)) =
        S.act g (S.act (A ^ k) (S.act A x₀)) := by
      simp only [← S.act_mul]; congr 1; group
    rw [e, S.act_iso, S.act_iso]; exact hAT
  have dispB : ∀ k : ℤ, S.d (S.act h (S.act (B ^ k) x₀))
      (S.act (h * B * h⁻¹) (S.act h (S.act (B ^ k) x₀))) ≤ T := by
    intro k
    have e : S.act (h * B * h⁻¹) (S.act h (S.act (B ^ k) x₀)) =
        S.act h (S.act (B ^ k) (S.act B x₀)) := by
      simp only [← S.act_mul]; congr 1; group
    rw [e, S.act_iso, S.act_iso]; exact hBT
  have key := overlap_bound hs hz hA' hB' ε T x y _ _ _ _ hxa hya hxb hyb (dispA i) (dispA i')
    (dispB j) (dispB j') hcon
  exact hne (axes_eq_of_key hs hz hRel hA hB g h key)

end PROP

section StageAx
variable {z : Γ} {δ D ρ n C : ℕ} {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}

/-- If `2 T ≤ 2 ^ i`, every point of an axis of an admissible relator set at threshold `T` has
another point of this axis at distance between `2 ^ i / 2` and `2 ^ i`. -/
theorem axis_unb (hs : Stage z δ D ρ n C N S x₀) {T : ℕ} {Rel : Set Γ}
    (hRel : Admissible z n N S x₀ T Rel) {Y : Set S.V} (hY : Y ∈ S.axes x₀ Rel) (y : S.V)
    (hy : y ∈ Y) (i : ℕ) (hi : 2 * T ≤ 2 ^ i) :
    ∃ u ∈ Y, 2 ^ i ≤ 2 * S.d y u ∧ S.d y u ≤ 2 ^ i := by
  classical
  obtain ⟨g, R, hR, rfl⟩ := hY
  obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hy
  have hgap := (hs.gap R).resolve_left (hRel.1 hR).1
  have hT := (hRel.1 hR).2.2
  have hp : 0 < 2 ^ i := by positivity
  have hex : ∃ k : ℕ, 2 ^ i ≤ 2 * S.d x₀ (S.act (R ^ k) x₀) := by
    refine ⟨ρ * 2 ^ i + 1, ?_⟩
    have h1 := hgap (ρ * 2 ^ i + 1)
    by_contra hcon
    push Not at hcon
    have h2 : ρ * S.d x₀ (S.act (R ^ (ρ * 2 ^ i + 1)) x₀) ≤ ρ * 2 ^ i :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.find hex := ⟨_, rfl⟩
  have h1 : 2 ^ i ≤ 2 * S.d x₀ (S.act (R ^ k) x₀) := hk ▸ Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [pow_zero, S.act_one, S.d_self] at h1
    omega
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h2 := Nat.find_min hex (by omega : m < Nat.find hex)
  push Not at h2
  have e : S.d (S.act (R ^ m) x₀) (S.act (R ^ (m + 1)) x₀) = S.d x₀ (S.act R x₀) := by
    rw [pow_succ, S.act_mul, S.act_iso]
  have t := S.d_tri x₀ (S.act (R ^ m) x₀) (S.act (R ^ (m + 1)) x₀)
  have hd : S.d (S.act g (S.act (R ^ a) x₀)) (S.act g (S.act (R ^ (a + (m + 1 : ℕ))) x₀)) =
      S.d x₀ (S.act (R ^ (m + 1)) x₀) := by
    rw [S.act_iso, zpow_add, zpow_natCast, S.act_mul, S.act_iso]
  refine ⟨S.act g (S.act (R ^ (a + (m + 1 : ℕ))) x₀), ⟨_, ⟨_, rfl⟩, rfl⟩, ?_⟩
  beta_reduce
  rw [hd]
  omega

/-- For an admissible relator set, an element that commutes, modulo `N`, with a conjugate of a
relator has its `n`-th power in `N'⟨z⟩`, where `N'` is the next normal subgroup. -/
private theorem killed_of_comm (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z)
    {T : ℕ} {Rel : Set Γ} (hRel : Admissible z n N S x₀ T Rel) {R : Γ} (hR : R ∈ Rel) (c t : Γ)
    (h : t * (c * R * c⁻¹) * t⁻¹ * (c * R * c⁻¹)⁻¹ ∈ N) :
    t ^ n ∈ nextN z n N Rel ⊔ zpowers z := by
  have hP := nz_normal hz hs.normal
  have hNn := hs.normal
  have hN' := nextN_normal (z := z) (n := n) hs.normal Rel
  set A := c * R * c⁻¹ with hA
  have hAr := relSet_conj hs hz (hRel.1 hR) c
  have hcomm : (A * t)⁻¹ * (t * A) ∈ N ⊔ zpowers z := by
    have e : (A * t)⁻¹ * (t * A) = (A⁻¹ * t⁻¹) * (t * A * t⁻¹ * A⁻¹) * (A⁻¹ * t⁻¹)⁻¹ := by group
    rw [e]
    exact le_sup_left (a := N) (hNn.conj_mem _ h _)
  obtain ⟨j, hj⟩ := hAr.2.1 t hcomm
  have hM : (nextN z n N Rel ⊔ zpowers z).Normal := nz_normal hz hN'
  have hPle : N ⊔ zpowers z ≤ nextN z n N Rel ⊔ zpowers z := sup_le_sup_right le_sup_left _
  have hRn : R ^ n ∈ nextN z n N Rel ⊔ zpowers z := by
    have h1 : R ^ n * z⁻¹ ∈ nextN z n N Rel := mem_sup_right (subset_normalClosure ⟨R, hR, rfl⟩)
    have : R ^ n = (R ^ n * z⁻¹) * z := by group
    rw [this]
    exact mul_mem (mem_sup_left h1) (mem_sup_right (mem_zpowers z))
  rw [← QuotientGroup.eq_one_iff]
  have e1 : ((t : Γ) : Γ ⧸ (nextN z n N Rel ⊔ zpowers z)) = ((A ^ j : Γ) : Γ ⧸ _) :=
    QuotientGroup.eq.2 (hPle hj)
  have e2 : ((R ^ n : Γ) : Γ ⧸ (nextN z n N Rel ⊔ zpowers z)) = 1 :=
    (QuotientGroup.eq_one_iff _).2 hRn
  rw [QuotientGroup.mk_pow, e1, ← QuotientGroup.mk_pow, ← zpow_natCast, ← zpow_mul, mul_comm,
    zpow_mul, hA, conj_zpow, zpow_natCast, QuotientGroup.mk_zpow, QuotientGroup.mk_mul,
    QuotientGroup.mk_mul, e2]
  simp

/-- **Surviving elements overlap relator axes boundedly**: let `N'` be the next normal subgroup of
an admissible relator set, and let `tⁿ ∉ N'⟨z⟩`. Then
`d(p, q) < D + C (d(p, t p) + d(q, t q) + d(p, r p) + d(q, r q))` for every conjugate `r` of a
relator and all points `p`, `q`. -/
theorem survivor_overlap (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z)
    {T : ℕ} {Rel : Set Γ} (hRel : Admissible z n N S x₀ T Rel) {t : Γ}
    (ht : t ^ n ∉ nextN z n N Rel ⊔ zpowers z) {R : Γ} (hR : R ∈ Rel) (c : Γ) (p q : S.V) :
    S.d p q < D + C * (S.d p (S.act t p) + S.d q (S.act t q) +
      S.d p (S.act (c * R * c⁻¹) p) + S.d q (S.act (c * R * c⁻¹) q)) := by
  by_contra hle
  push Not at hle
  exact ht (killed_of_comm hs hz hRel hR c t (hs.comm p q t (c * R * c⁻¹) hle))

end StageAx

section KillT
variable {z : Γ} {δ D ρ n C : ℕ} {T : ℕ}

/-- If `T ≥ 2 D + 7 δ + 1`, every element that moves the base point by at most `T` has its `n`-th
power in `N'⟨z⟩`, where `N'` is the next normal subgroup of an admissible relator set at threshold
`T`. -/
theorem kill_T {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}
    (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z)
    (hT : 2 * D + 7 * δ + 1 ≤ T) {Rel : Set Γ} (hRel : Admissible z n N S x₀ T Rel) (g : Γ)
    (hg1 : S.d x₀ (S.act g x₀) ≤ T) : g ^ n ∈ nextN z n N Rel ⊔ zpowers z := by
  have hNz := nz_normal hz hs.normal
  have hle : N ⊔ zpowers z ≤ nextN z n N Rel ⊔ zpowers z :=
    sup_le_sup_right le_sup_left _
  by_cases hper : g ^ n ∈ N ⊔ zpowers z
  · exact hle hper
  obtain ⟨A, hgA, k, hk, hgk, hall⟩ := prim hs hz hper
  have hAlox : A ^ n ∉ N ⊔ zpowers z := by
    intro hA
    apply hper
    have e : (g : Γ ⧸ (N ⊔ zpowers z)) = (A : Γ ⧸ (N ⊔ zpowers z)) ^ k := by
      rw [← QuotientGroup.mk_pow]; exact QuotientGroup.eq.2 hgk
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, e, ← pow_mul, mul_comm, pow_mul,
      ← QuotientGroup.mk_pow, (QuotientGroup.eq_one_iff _).2 hA, one_pow]
  have hAprim : ∀ h : Γ, (A * h)⁻¹ * (h * A) ∈ N ⊔ zpowers z →
      ∃ j : ℤ, h⁻¹ * A ^ j ∈ N ⊔ zpowers z := by
    intro h hh
    apply hall h
    have q1 : Commute (A : Γ ⧸ (N ⊔ zpowers z)) h := by
      rw [Commute, SemiconjBy, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      exact hh
    have e : (g : Γ ⧸ (N ⊔ zpowers z)) = (A : Γ ⧸ (N ⊔ zpowers z)) ^ k := by
      rw [← QuotientGroup.mk_pow]; exact QuotientGroup.eq.2 hgk
    have q2 : Commute (g : Γ ⧸ (N ⊔ zpowers z)) h := by rw [e]; exact q1.pow_left k
    rw [Commute, SemiconjBy, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
      QuotientGroup.eq] at q2
    exact q2
  have hAk : S.d x₀ (S.act (A ^ k) x₀) ≤ T := by
    rw [act_eq_of_mem hs hgk]; exact hg1
  -- a conjugate of `A` moves `x₀` by at most `T`
  obtain ⟨c, hc⟩ : ∃ c : Γ, S.d x₀ (S.act (c⁻¹ * A * c) x₀) ≤ T := by
    rcases S.good_or_small A x₀ with hgood | ⟨y, -, hy⟩
    · refine ⟨1, ?_⟩
      have := S.good_mono A x₀ hgood k hk
      rw [pow_one] at this
      simp only [inv_one, one_mul, mul_one]
      omega
    · obtain ⟨c, hcy⟩ := hs.cocpt y
      refine ⟨c, ?_⟩
      have e1 : S.d x₀ (S.act (c⁻¹ * A * c) x₀) = S.d (S.act c x₀) (S.act A (S.act c x₀)) := by
        rw [← S.act_iso c x₀, S.act_mul, S.act_mul, S.act_cancel_inv]
      have t1 := S.d_tri (S.act c x₀) y (S.act A (S.act c x₀))
      have t2 := S.d_tri y (S.act A y) (S.act A (S.act c x₀))
      have e2 := S.act_iso A y (S.act c x₀)
      have c1 := S.d_comm (S.act c x₀) y
      omega
  have hA'rel : c⁻¹ * A * c ∈ relSet z n N S x₀ T := by
    refine ⟨?_, ?_, hc⟩
    · intro hmem
      apply hAlox
      have e : A ^ n = c * (c⁻¹ * A * c) ^ n * c⁻¹ := by
        have := conj_pow (i := n) (a := c⁻¹) (b := A)
        rw [inv_inv] at this
        rw [this]; group
      rw [e]
      exact hNz.conj_mem _ hmem c
    · intro h hh
      obtain ⟨j, hj⟩ := hAprim (c * h * c⁻¹) (by
        have e : (A * (c * h * c⁻¹))⁻¹ * ((c * h * c⁻¹) * A) =
            c * ((c⁻¹ * A * c * h)⁻¹ * (h * (c⁻¹ * A * c))) * c⁻¹ := by group
        rw [e]; exact hNz.conj_mem _ hh c)
      refine ⟨j, ?_⟩
      have hzj : (c⁻¹ * A * c) ^ j = c⁻¹ * A ^ j * c := by
        have := conj_zpow (i := j) (a := c⁻¹) (b := A)
        rwa [inv_inv] at this
      have e : h⁻¹ * (c⁻¹ * A * c) ^ j = c⁻¹ * ((c * h * c⁻¹)⁻¹ * A ^ j) * c⁻¹⁻¹ := by
        rw [hzj]; group
      rw [e]
      exact hNz.conj_mem _ hj c⁻¹
  obtain ⟨Rr, hRr, c', hc'⟩ := hRel.2.2.2 _ hA'rel
  have hN' := nextN_normal (z := z) (n := n) hs.normal Rel
  have hP' := nz_normal hz hN'
  set P' := nextN z n N Rel ⊔ zpowers z
  have hRn : (Rr : Γ ⧸ P') ^ n = 1 := by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    have hr : Rr ^ n * z⁻¹ ∈ nextN z n N Rel :=
      mem_sup_right (subset_normalClosure ⟨Rr, hRr, rfl⟩)
    have : Rr ^ n = (Rr ^ n * z⁻¹) * z := by group
    rw [this]
    exact mul_mem (mem_sup_left hr) (mem_sup_right (mem_zpowers z))
  have hA'n : ((c⁻¹ * A * c : Γ) : Γ ⧸ P') ^ n = 1 := by
    rcases hc' with h | h
    · have e : ((c⁻¹ * A * c : Γ) : Γ ⧸ P') = (c' : Γ ⧸ P') * Rr * (c' : Γ ⧸ P')⁻¹ := by
        have := QuotientGroup.eq.2 (hle h)
        simpa only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using this.symm
      rw [e, ← MulAut.conj_apply, ← map_pow, hRn, map_one]
    · have e : ((c⁻¹ * A * c : Γ) : Γ ⧸ P') = ((c' : Γ ⧸ P') * Rr * (c' : Γ ⧸ P')⁻¹)⁻¹ := by
        have := (QuotientGroup.eq_one_iff _).2 (hle h)
        simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at this
        exact eq_inv_of_mul_eq_one_right (by simpa only [QuotientGroup.mk_mul,
          QuotientGroup.mk_inv, mul_assoc] using this)
      rw [e, inv_pow, ← MulAut.conj_apply, ← map_pow, hRn, map_one, inv_one]
  have hAn : (A : Γ ⧸ P') ^ n = 1 := by
    have e : (A : Γ ⧸ P') = (c : Γ ⧸ P') * ((c⁻¹ * A * c : Γ) : Γ ⧸ P') * (c : Γ ⧸ P')⁻¹ := by
      simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]; group
    rw [e, ← MulAut.conj_apply, ← map_pow, hA'n, map_one]
  have hg : (g : Γ ⧸ P') = (A : Γ ⧸ P') ^ k := by
    rw [← QuotientGroup.mk_pow]; exact QuotientGroup.eq.2 (hle hgk)
  rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hg, ← pow_mul, mul_comm, pow_mul, hAn,
    one_pow]

/-- If `T ≥ 2 D + 7 δ + 1` and `tⁿ ∉ N'⟨z⟩`, where `N'` is the next normal subgroup of an admissible
relator set at threshold `T`, then `t` moves every point by more than `T - 2 D`. -/
theorem survivor_far {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}
    (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z)
    (hT : 2 * D + 7 * δ + 1 ≤ T) {Rel : Set Γ} (hRel : Admissible z n N S x₀ T Rel) {t : Γ}
    (ht : t ^ n ∉ nextN z n N Rel ⊔ zpowers z) (y : S.V) : T < S.d y (S.act t y) + 2 * D := by
  have hN' := nextN_normal (z := z) (n := n) hs.normal Rel
  have hM := nz_normal hz hN'
  obtain ⟨c, hc⟩ := hs.cocpt y
  by_contra hle
  push Not at hle
  have h1 : S.d x₀ (S.act (c⁻¹ * t * c) x₀) ≤ T := by
    have e1 : S.d x₀ (S.act (c⁻¹ * t * c) x₀) = S.d (S.act c x₀) (S.act t (S.act c x₀)) := by
      rw [← S.act_iso c x₀, S.act_mul, S.act_mul, S.act_cancel_inv]
    have t1 := S.d_tri (S.act c x₀) y (S.act t (S.act c x₀))
    have t2 := S.d_tri y (S.act t y) (S.act t (S.act c x₀))
    have e2 := S.act_iso t y (S.act c x₀)
    have c1 := S.d_comm (S.act c x₀) y
    omega
  have h2 := kill_T hs hz hT hRel _ h1
  apply ht
  have e : t ^ n = c * (c⁻¹ * t * c) ^ n * c⁻¹ := by
    have := conj_pow (i := n) (a := c⁻¹) (b := t)
    rw [inv_inv] at this
    rw [this]; group
  rw [e]
  exact hM.conj_mem _ h2 c

end KillT

section QuotRot
variable {z : Γ} {δ D ρ n C : ℕ} {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}

/-- For an admissible relator set, an element that fixes two different apices of the cone-off lies
in `N ⊔ ⟨z⟩`. -/
theorem two_apex (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z) {T : ℕ}
    {Rel : Set Γ} (hRel : Admissible z n N S x₀ T Rel) {r₀ : ℕ} (g : Γ)
    (v w : {v // S.CVvalid x₀ Rel r₀ v}) (hv : ∃ Y, v.1 = .apex Y) (hw : ∃ Y, w.1 = .apex Y)
    (hvw : v ≠ w) (h1 : S.CVactV g v = v) (h2 : S.CVactV g w = w) : g ∈ N ⊔ zpowers z := by
  have hNz := nz_normal hz hs.normal
  by_contra hg
  obtain ⟨Y, hY⟩ := hv
  obtain ⟨vr, hvv⟩ := v
  change vr = _ at hY
  subst hY
  obtain ⟨c, A, hA, rfl⟩ := hvv
  obtain ⟨Y', hY'⟩ := hw
  obtain ⟨wr, hwv⟩ := w
  change wr = _ at hY'
  subst hY'
  obtain ⟨c', B, hB, rfl⟩ := hwv
  obtain ⟨a, ha⟩ := cone_apex_stab hs hz (r₀ := r₀) c A ⟨c, A, hA, rfl⟩ g h1
  obtain ⟨b, hb⟩ := cone_apex_stab hs hz (r₀ := r₀) c' B ⟨c', B, hB, rfl⟩ g h2
  apply hvw
  apply Subtype.ext
  change GSpace.CVraw.apex _ = GSpace.CVraw.apex _
  congr 1
  apply axes_eq_of_key hs hz hRel hA hB
  set P := N ⊔ zpowers z
  have hAr := relSet_conj hs hz (hRel.1 hA) c
  have hBr := relSet_conj hs hz (hRel.1 hB) c'
  set A' := c * A * c⁻¹ with hA'
  set B' := c' * B * c'⁻¹ with hB'
  have ea : (g : Γ ⧸ P) = (A' : Γ ⧸ P) ^ a := by
    rw [← QuotientGroup.mk_zpow]
    refine (QuotientGroup.eq.2 ?_).symm
    rw [hA', conj_zpow]; exact ha
  have eb : (g : Γ ⧸ P) = (B' : Γ ⧸ P) ^ b := by
    rw [← QuotientGroup.mk_zpow]
    refine (QuotientGroup.eq.2 ?_).symm
    rw [hB', conj_zpow]; exact hb
  have hglox : g ^ n ∉ P := by
    intro hgn
    have h3 : A' ^ (a * n) ∈ P := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_zpow, zpow_mul, ← ea, zpow_natCast,
        ← QuotientGroup.mk_pow]
      exact (QuotientGroup.eq_one_iff _).2 hgn
    have h4 := lox_zpow hs hAr.1 h3
    have hn : (n : ℤ) ≠ 0 := by
      intro h0
      apply hAr.1
      have : n = 0 := by exact_mod_cast h0
      rw [this, pow_zero]; exact one_mem _
    have ha0 : a = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · exact h
      · exact absurd h hn
    apply hg
    rw [← QuotientGroup.eq_one_iff, ea, ha0, zpow_zero]
  have toMem : ∀ a b : Γ, Commute (a : Γ ⧸ P) (b : Γ ⧸ P) → (a * b)⁻¹ * (b * a) ∈ P := by
    intro a b h
    rw [← QuotientGroup.eq, QuotientGroup.mk_mul, QuotientGroup.mk_mul]; exact h.eq
  have hcAB := cent_comm hs hglox (h₁ := A') (h₂ := B')
    (toMem _ _ (by rw [ea]; exact (Commute.refl _).zpow_left a))
    (toMem _ _ (by rw [eb]; exact (Commute.refl _).zpow_left b))
  have hq : Commute (A' : Γ ⧸ P) (B' : Γ ⧸ P) := by
    have h3 : ((A' * B' * A'⁻¹ * B'⁻¹ : Γ) : Γ ⧸ P) = 1 :=
      (QuotientGroup.eq_one_iff _).2 (le_sup_left (a := N) hcAB)
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at h3
    rw [Commute, SemiconjBy]
    calc (A' : Γ ⧸ P) * B' = ((A' : Γ ⧸ P) * B' * (A' : Γ ⧸ P)⁻¹ * (B' : Γ ⧸ P)⁻¹) * (B' * A') := by
          group
      _ = B' * A' := by rw [h3, one_mul]
  obtain ⟨j, hj⟩ := hAr.2.1 B' (toMem _ _ hq)
  obtain ⟨i, hi⟩ := hBr.2.1 A' (toMem _ _ hq.symm)
  have ej : (B' : Γ ⧸ P) = (A' : Γ ⧸ P) ^ j := by
    rw [← QuotientGroup.mk_zpow]; exact QuotientGroup.eq.2 hj
  have ei : (A' : Γ ⧸ P) = (B' : Γ ⧸ P) ^ i := by
    rw [← QuotientGroup.mk_zpow]; exact QuotientGroup.eq.2 hi
  have hji : A' ^ (j * i - 1) ∈ P := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_zpow, zpow_sub, zpow_mul, ← ej, ← ei,
      zpow_one, mul_inv_cancel]
  have h0 := lox_zpow hs hAr.1 hji
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (show j * i = 1 by linarith) with h | h
  · left
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, ej, h, zpow_one,
      inv_mul_cancel]
  · right
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, ej, h, zpow_neg_one, mul_inv_cancel]

end QuotRot

end MathlibExt.GroupTheory.PeriodicCentralQuotient.Internal
