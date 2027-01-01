/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15.Internal.Relators

import Mathlib.Algebra.Group.Pointwise.Set.Finite
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import MathlibExt.GroupTheory.TorsionFreeUpperCentralQuotientKourovka2Problem15.Internal.PrimitiveRoots

/-!
# The quotient of the cone-off of a stage

This file defines the quotient of the cone-off of a stage, with cone height `r₀ ≥ 1`, by the next
normal subgroup `N'` (`stQ`). It proves that the action on it is proper modulo `N'⟨z⟩` if the
relator set is admissible (`stQ_proper`), that every point is within `D + r₀ + 2` of the orbit of
the base point (`stQ_cocpt`), and that `N'⟨z⟩` is the stabiliser of the base point, up to distance
`0` (`stQ_zero_iff`).
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.PeriodicCentralQuotient.Internal

open SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

section Quot
variable {z : Γ} {δ D ρ n C : ℕ} {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}

/-- **The quotient of the cone-off** of a stage by the next normal subgroup. -/
noncomputable def stQ (hs : Stage z δ D ρ n C N S x₀) (Rel : Set Γ) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) :
    PGSpace Γ :=
  (S.coneOff x₀ Rel r₀ hr₀).quot (nextN z n N Rel) (nextN_normal hs.normal Rel)

/-- The image of the base point of the stage in the quotient of the cone-off. -/
noncomputable def stPt (hs : Stage z δ D ρ n C N S x₀) (Rel : Set Γ) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) :
    (stQ hs Rel hr₀).V :=
  Quotient.mk _ (⟨GSpace.CVraw.base x₀, trivial⟩ : (S.coneOff x₀ Rel r₀ hr₀).V)

/-- The next normal subgroup and the central element act trivially on the quotient. -/
theorem stQ_triv (hs : Stage z δ D ρ n C N S x₀) {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) :
    ∀ g ∈ nextN z n N Rel ⊔ zpowers z, ∀ x, (stQ hs Rel hr₀).act g x = x := by
  intro g hg x
  have hK := nextN_normal (z := z) (n := n) hs.normal Rel
  obtain ⟨k, hk, w, hw, rfl⟩ := mem_sup_of_normal_left.1 hg
  rw [(stQ hs Rel hr₀).act_mul]
  have h1 : (stQ hs Rel hr₀).act w x = x := by
    induction x using Quotient.inductionOn with | h v =>
    change Quotient.mk _ ((S.coneOff x₀ Rel r₀ hr₀).act w v) = Quotient.mk _ v
    rw [coneOff_act_triv S hr₀ (hs.triv w (mem_sup_right hw)) v]
  rw [h1]
  exact PGSpace.quot_triv _ _ hK hk x

/-- An element fixes the base point of the quotient, up to distance `0`, exactly when it lies in the
next normal subgroup up to a power of `z`. -/
theorem stQ_zero_iff (hs : Stage z δ D ρ n C N S x₀) {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (g : Γ) : (stQ hs Rel hr₀).d (stPt hs Rel hr₀) ((stQ hs Rel hr₀).act g (stPt hs Rel hr₀)) = 0 ↔
      g ∈ nextN z n N Rel ⊔ zpowers z := by
  constructor
  · intro h
    change (S.coneOff x₀ Rel r₀ hr₀).dmin _ _ ((S.coneOff x₀ Rel r₀ hr₀).act g _) = 0 at h
    obtain ⟨k, hk, e⟩ := (S.coneOff x₀ Rel r₀ hr₀).dmin_spec (nextN z n N Rel)
      (⟨GSpace.CVraw.base x₀, trivial⟩ : (S.coneOff x₀ Rel r₀ hr₀).V)
      ((S.coneOff x₀ Rel r₀ hr₀).act g ⟨GSpace.CVraw.base x₀, trivial⟩)
    rw [h] at e
    have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
    have e' := (hc.preconnected _ _).dist_eq_zero_iff.1 e
    have e'' := congrArg Subtype.val e'
    change GSpace.CVraw.base x₀ = S.CVact k (S.CVact g (GSpace.CVraw.base x₀)) at e''
    simp only [GSpace.CVact, GSpace.CVraw.base.injEq] at e''
    have hz0 : S.d x₀ (S.act (k * g) x₀) = 0 := by rw [S.act_mul, ← e'', S.d_self]
    have hkg := (hs.zero_iff (k * g)).1 hz0
    rw [show g = k⁻¹ * (k * g) by group]
    exact mul_mem (mem_sup_left (inv_mem hk))
      (sup_le_sup_right (le_sup_left : N ≤ nextN z n N Rel) _ hkg)
  · intro hg
    rw [stQ_triv hs hr₀ g hg]
    exact (stQ hs Rel hr₀).d_self _

/-- Displacements of the base point do not increase in the quotient. -/
theorem stQ_le (hs : Stage z δ D ρ n C N S x₀) {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (g : Γ) :
    (stQ hs Rel hr₀).d (stPt hs Rel hr₀) ((stQ hs Rel hr₀).act g (stPt hs Rel hr₀)) ≤
      S.d x₀ (S.act g x₀) := by
  rcases Nat.eq_zero_or_pos (S.d x₀ (S.act g x₀)) with h0 | hpos
  · have hg := (hs.zero_iff g).1 h0
    rw [(stQ_zero_iff hs hr₀ g).2 (sup_le_sup_right (le_sup_left : N ≤ nextN z n N Rel) _ hg)]
    exact Nat.zero_le _
  · have h1 := PGSpace.quot_d_le (S.coneOff x₀ Rel r₀ hr₀) (nextN z n N Rel)
      (nextN_normal hs.normal Rel) (⟨GSpace.CVraw.base x₀, trivial⟩ : (S.coneOff x₀ Rel r₀ hr₀).V)
      ((S.coneOff x₀ Rel r₀ hr₀).act g ⟨GSpace.CVraw.base x₀, trivial⟩)
    exact h1.trans ((S.cd_base_max (x₀ := x₀) (Rel := Rel) hr₀ x₀ (S.act g x₀)).trans
      (max_le hpos le_rfl))

/-- Every point of the quotient is within `D + r₀ + 2` of the orbit of the base point. -/
theorem stQ_cocpt (hs : Stage z δ D ρ n C N S x₀) {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (v : (stQ hs Rel hr₀).V) :
    ∃ g : Γ, (stQ hs Rel hr₀).d v ((stQ hs Rel hr₀).act g (stPt hs Rel hr₀)) ≤ D + r₀ + 2 := by
  induction v using Quotient.inductionOn with | h w =>
  obtain ⟨y, hy⟩ := S.coneOff_near_base hr₀ w
  obtain ⟨g, hg⟩ := hs.cocpt y
  refine ⟨g, ?_⟩
  have h1 := PGSpace.quot_d_le (S.coneOff x₀ Rel r₀ hr₀) (nextN z n N Rel)
    (nextN_normal hs.normal Rel) w ⟨.base (S.act g x₀), trivial⟩
  have h2 := (S.coneOff x₀ Rel r₀ hr₀).d_tri w ⟨.base y, trivial⟩ ⟨.base (S.act g x₀), trivial⟩
  have h3 := S.cd_base (x₀ := x₀) (Rel := Rel) hr₀ y (S.act g x₀)
  change (S.coneOff x₀ Rel r₀ hr₀).d ⟨.base y, trivial⟩ ⟨.base (S.act g x₀), trivial⟩ ≤ _ at h3
  refine h1.trans ?_
  omega

end Quot

section PROP
variable {z : Γ} {δ D ρ n C : ℕ}

open Pointwise in
/-- **Properness** of the quotient of the cone-off, for an admissible relator set: the elements that
move the base point by at most `R` form finitely many classes modulo `N'⟨z⟩`, where `N'` is the next
normal subgroup. -/
theorem stQ_proper {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}
    (hs : Stage z δ D ρ n C N S x₀) (hz : ∀ g, z * g = g * z) {T : ℕ}
    {Rel : Set Γ} (hRel : Admissible z n N S x₀ T Rel) {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (R : ℕ) :
    Set.Finite ((fun g : Γ => (g : Γ ⧸ (nextN z n N Rel ⊔ zpowers z))) ''
      {g | (stQ hs Rel hr₀).d (stPt hs Rel hr₀)
        ((stQ hs Rel hr₀).act g (stPt hs Rel hr₀)) ≤ R}) := by
  classical
  set K := nextN z n N Rel with hKdef
  have hK : K.Normal := nextN_normal hs.normal Rel
  have hNz := nz_normal hz hs.normal
  have hKz := nz_normal hz hK
  let q : Γ → Γ ⧸ (K ⊔ zpowers z) := fun g => (g : Γ ⧸ (K ⊔ zpowers z))
  have qmul : ∀ a b, q (a * b) = q a * q b := fun a b => QuotientGroup.mk_mul _ a b
  have qinv : ∀ a, q a⁻¹ = (q a)⁻¹ := fun a => QuotientGroup.mk_inv _ a
  have qzpow : ∀ a (j : ℤ), q (a ^ j) = (q a) ^ j := fun a j => QuotientGroup.mk_zpow _ a j
  let φ : Γ ⧸ (N ⊔ zpowers z) →* Γ ⧸ (K ⊔ zpowers z) :=
    QuotientGroup.map _ _ (MonoidHom.id Γ) (sup_le_sup_right le_sup_left _)
  have hφ : ∀ g : Γ, φ (g : Γ ⧸ (N ⊔ zpowers z)) = q g := fun g => rfl
  obtain ⟨RS, hRS⟩ : ∃ RS, ∀ v : S.V, ∃ g : Γ, S.d v (S.act g x₀) ≤ RS := ⟨D, hs.cocpt⟩
  -- finitely many classes of bounded displacement
  let FinB : ℕ → Set (Γ ⧸ (K ⊔ zpowers z)) := fun B => q '' {h | S.d x₀ (S.act h x₀) ≤ B}
  have finB : ∀ B, (FinB B).Finite := by
    intro B
    have e : FinB B = φ '' ((fun g : Γ => (g : Γ ⧸ (N ⊔ zpowers z))) ''
        {h | S.d x₀ (S.act h x₀) ≤ B}) := by
      rw [Set.image_image]; rfl
    rw [e]; exact (hs.proper B).image φ
  have memFinB : ∀ {a b : Γ} {B : ℕ}, S.d (S.act a x₀) (S.act b x₀) ≤ B → q a⁻¹ * q b ∈ FinB B := by
    intro a b B h
    refine ⟨a⁻¹ * b, ?_, by rw [qmul, qinv]⟩
    change S.d x₀ (S.act (a⁻¹ * b) x₀) ≤ B
    calc S.d x₀ (S.act (a⁻¹ * b) x₀)
        = S.d (S.act a⁻¹ (S.act a x₀)) (S.act a⁻¹ (S.act b x₀)) := by
          rw [S.act_inv_cancel, ← S.act_mul]
      _ = S.d (S.act a x₀) (S.act b x₀) := S.act_iso _ _ _
      _ ≤ B := h
  -- finitely many powers of relator classes
  let RP : Set (Γ ⧸ (K ⊔ zpowers z)) := {x | ∃ Rr ∈ Rel, ∃ j : ℤ, x = q Rr ^ j} ∪ {1}
  have hn : ∀ Rr ∈ Rel, q Rr ^ (n : ℤ) = 1 := by
    intro Rr hRr
    rw [← qzpow, zpow_natCast]
    apply (QuotientGroup.eq_one_iff _).2
    have hr : Rr ^ n * z⁻¹ ∈ K := mem_sup_right (subset_normalClosure ⟨Rr, hRr, rfl⟩)
    have : Rr ^ n = (Rr ^ n * z⁻¹) * z := by group
    rw [this]; exact mul_mem (mem_sup_left hr) (mem_sup_right (mem_zpowers z))
  have npos : Rel.Nonempty → 0 < n := by
    rintro ⟨Rr, hRr⟩
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso; apply (hRel.1 hRr).1; rw [h0, pow_zero]; exact one_mem _
    · exact h0
  have finRP : RP.Finite := by
    refine Set.Finite.union ?_ (Set.finite_singleton 1)
    have hR1 : (q '' Rel).Finite := by
      refine ((relSet_finite hs T).image φ).subset ?_
      rintro _ ⟨Rr, hRr, rfl⟩
      exact ⟨_, ⟨Rr, hRel.1 hRr, rfl⟩, rfl⟩
    refine (hR1.biUnion (t := fun y => (fun i : ℕ => y ^ i) '' (Set.Iio n))
      (fun y _ => (Set.finite_Iio n).image _)).subset ?_
    rintro _ ⟨Rr, hRr, j, rfl⟩
    have hn' := npos ⟨Rr, hRr⟩
    refine Set.mem_biUnion (x := q Rr) ⟨Rr, hRr, rfl⟩ ?_
    refine ⟨(j % n).toNat, ?_, ?_⟩
    · have h1 := Int.emod_lt_of_pos j (by exact_mod_cast hn' : (0 : ℤ) < n)
      have h2 := Int.emod_nonneg j (by exact_mod_cast hn'.ne' : (n : ℤ) ≠ 0)
      change (j % n).toNat < n
      omega
    · change q Rr ^ (j % n).toNat = q Rr ^ j
      have h2 := Int.emod_nonneg j (by exact_mod_cast hn'.ne' : (n : ℤ) ≠ 0)
      rw [← zpow_natCast, Int.toNat_of_nonneg h2, ← zpow_eq_zpow_emod' j (by
        rw [← zpow_natCast]; exact hn Rr hRr)]
  -- anchors of the vertices of the cone-off
  have hc := S.coneGraph_connected (x₀ := x₀) (Rel := Rel) hr₀
  let Ft : S.CVraw → Set S.V := fun w => match w with
    | .base u => {u}
    | .cone _ y _ => {y}
    | .apex Y => Y
  let near : {v // S.CVvalid x₀ Rel r₀ v} → Γ → Prop := fun w h =>
    ∃ y ∈ Ft w.1, S.d y (S.act h x₀) ≤ RS
  set c := 2 * RS + 2 ^ r₀ with hcdef
  let W : Set (Γ ⧸ (K ⊔ zpowers z)) := FinB c * RP * FinB c
  have finW : W.Finite := ((finB c).mul finRP).mul (finB c)
  have one_FinB : ∀ B, (1 : Γ ⧸ (K ⊔ zpowers z)) ∈ FinB B := fun B =>
    ⟨1, by change S.d x₀ (S.act 1 x₀) ≤ B; rw [S.act_one, S.d_self]; exact Nat.zero_le _, rfl⟩
  have one_RP : (1 : Γ ⧸ (K ⊔ zpowers z)) ∈ RP := Or.inr rfl
  have FinB_mono : ∀ {B B'}, B ≤ B' → FinB B ⊆ FinB B' := by
    rintro B B' hBB' _ ⟨h, hh, rfl⟩; exact ⟨h, le_trans hh hBB', rfl⟩
  have toW : ∀ {h h' : Γ}, q h'⁻¹ * q h ∈ FinB c → ∃ f ∈ W, q h = q h' * f := by
    intro h h' hf
    refine ⟨q h'⁻¹ * q h, Set.mem_mul.2 ⟨_, Set.mem_mul.2 ⟨_, hf, 1, one_RP, mul_one _⟩, 1,
      one_FinB c, mul_one _⟩, ?_⟩
    rw [qinv]; group
  have close : ∀ {h h' : Γ} {y y' : S.V}, S.d y (S.act h x₀) ≤ RS → S.d y' (S.act h' x₀) ≤ RS →
      S.d y' y ≤ 2 ^ r₀ → q h'⁻¹ * q h ∈ FinB c := by
    intro h h' y y' hh hh' hyy
    apply memFinB
    have t1 := S.d_tri (S.act h' x₀) y' (S.act h x₀)
    have t2 := S.d_tri y' y (S.act h x₀)
    have c1 := S.d_comm (S.act h' x₀) y'
    omega
  -- one step along an edge
  have step : ∀ w' w : {v // S.CVvalid x₀ Rel r₀ v}, (S.coneGraph x₀ Rel r₀).Adj w' w →
      ∀ h, near w h → ∃ h', near w' h' ∧ ∃ f ∈ W, q h = q h' * f := by
    intro w' w hadj h hh
    obtain ⟨-, hadj⟩ := hadj
    obtain ⟨w', hw'⟩ := w'
    obtain ⟨w, hw⟩ := w
    have generic : ∀ y' y : S.V, y' ∈ Ft w' → Ft w = {y} → S.d y' y ≤ 2 ^ r₀ →
        ∃ h', near ⟨w', hw'⟩ h' ∧ ∃ f ∈ W, q h = q h' * f := by
      intro y' y hy' hFt hd
      obtain ⟨y0, hy0, hh0⟩ := hh
      change y0 ∈ Ft w at hy0
      rw [hFt] at hy0
      have : y0 = y := hy0
      subst this
      obtain ⟨h', hh'⟩ := hRS y'
      exact ⟨h', ⟨y', hy', hh'⟩, toW (close hh0 hh' hd)⟩
    have pow_le : ∀ i, i ≤ r₀ → 2 ^ i ≤ 2 ^ r₀ := fun i hi => Nat.pow_le_pow_right (by norm_num) hi
    have one_le : 1 ≤ 2 ^ r₀ := Nat.one_le_two_pow
    cases w' with
    | base u' =>
      cases w with
      | base u =>
        refine generic u' u rfl rfl ?_
        rcases hadj with h1 | h1
        · exact le_trans h1 one_le
        · change S.d u u' ≤ 1 at h1; rw [S.d_comm] at h1; exact le_trans h1 one_le
      | cone Y y i =>
        rcases hadj with h1 | h1
        · obtain ⟨rfl, -⟩ := h1
          exact generic u' u' rfl rfl (by rw [S.d_self]; exact Nat.zero_le _)
        · exact h1.elim
      | apex Y => rcases hadj with h1 | h1 <;> exact h1.elim
    | cone Y' y' i' =>
      cases w with
      | base u =>
        rcases hadj with h1 | h1
        · exact h1.elim
        · obtain ⟨rfl, -⟩ := h1
          exact generic u u rfl rfl (by rw [S.d_self]; exact Nat.zero_le _)
      | cone Y y i =>
        refine generic y' y rfl rfl ?_
        rcases hadj with ⟨-, ⟨rfl, -⟩ | ⟨-, -, hd⟩⟩ | ⟨-, ⟨rfl, -⟩ | ⟨-, -, hd⟩⟩
        · rw [S.d_self]; exact Nat.zero_le _
        · exact le_trans hd (pow_le i' hw'.2.2.2)
        · rw [S.d_self]; exact Nat.zero_le _
        · rw [S.d_comm]; exact le_trans hd (pow_le i hw.2.2.2)
      | apex Y =>
        rcases hadj with h1 | h1
        · -- through an apex: jump along the axis
          obtain ⟨rfl, -⟩ := h1
          obtain ⟨g, Rr, hRr, hY⟩ := hw
          obtain ⟨y'', hy'', hh''⟩ := hh
          have hy1 : y' ∈ S.act g '' S.axisOf x₀ Rr := by rw [← hY]; exact hw'.2.1
          have hy2 : y'' ∈ S.act g '' S.axisOf x₀ Rr := by rw [← hY]; exact hy''
          obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hy1
          obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := hy2
          obtain ⟨h', hh'⟩ := hRS (S.act g (S.act (Rr ^ a) x₀))
          refine ⟨h', ⟨_, rfl, hh'⟩, ?_⟩
          have f1 : q h'⁻¹ * q (g * Rr ^ a) ∈ FinB c := by
            apply FinB_mono (show RS ≤ c by omega)
            apply memFinB
            rw [S.act_mul, S.d_comm]; exact hh'
          have f3 : q (g * Rr ^ b)⁻¹ * q h ∈ FinB c := by
            apply FinB_mono (show RS ≤ c by omega)
            apply memFinB
            rw [S.act_mul]; exact hh''
          have f2 : q Rr ^ (b - a) ∈ RP := Or.inl ⟨Rr, hRr, b - a, rfl⟩
          refine ⟨(q h'⁻¹ * q (g * Rr ^ a)) * q Rr ^ (b - a) * (q (g * Rr ^ b)⁻¹ * q h),
            Set.mem_mul.2 ⟨_, Set.mem_mul.2 ⟨_, f1, _, f2, rfl⟩, _, f3, rfl⟩, ?_⟩
          simp only [qmul, qinv, qzpow]
          rw [zpow_sub]; group
        · exact h1.elim
    | apex Y' =>
      cases w with
      | base u => rcases hadj with h1 | h1 <;> exact h1.elim
      | cone Y y i =>
        rcases hadj with h1 | h1
        · exact h1.elim
        · obtain ⟨rfl, -⟩ := h1
          obtain ⟨y0, hy0, hh0⟩ := hh
          have : y0 = y := hy0
          subst this
          obtain ⟨h', hh'⟩ := hRS y0
          exact ⟨h', ⟨y0, hw.2.1, hh'⟩, toW (close hh0 hh' (by
            rw [S.d_self]; exact Nat.zero_le _))⟩
      | apex Y => rcases hadj with h1 | h1 <;> exact h1.elim
  -- induction on the distance to the base point
  have main : ∀ m : ℕ, ∃ F : Set (Γ ⧸ (K ⊔ zpowers z)), F.Finite ∧
      ∀ w : {v // S.CVvalid x₀ Rel r₀ v},
        (S.coneGraph x₀ Rel r₀).dist ⟨.base x₀, trivial⟩ w ≤ m → ∀ h, near w h → q h ∈ F := by
    intro m
    induction m with
    | zero =>
      refine ⟨FinB RS, finB RS, fun w hw h hh => ?_⟩
      have hw0 : (⟨.base x₀, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v}) = w :=
        (hc.dist_eq_zero_iff).1 (by omega)
      subst hw0
      obtain ⟨y, hy, hd⟩ := hh
      have hyx : y = x₀ := hy
      subst hyx
      refine ⟨h, hd, rfl⟩
    | succ m ih =>
      obtain ⟨F, hF, hFm⟩ := ih
      refine ⟨F ∪ F * W, hF.union (hF.mul finW), fun w hw h hh => ?_⟩
      rcases Nat.lt_or_ge ((S.coneGraph x₀ Rel r₀).dist ⟨.base x₀, trivial⟩ w) (m + 1) with
        hlt | hge
      · exact Or.inl (hFm w (by omega) h hh)
      · have hdist : (S.coneGraph x₀ Rel r₀).dist ⟨.base x₀, trivial⟩ w = m + 1 := by omega
        obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist ⟨.base x₀, trivial⟩ w
        have hlen : m < p.length := by omega
        have hadj0 := p.adj_getVert_succ hlen
        have hgv : p.getVert (m + 1) = w := by
          rw [show m + 1 = p.length by omega]; exact SimpleGraph.Walk.getVert_length p
        have hadj : (S.coneGraph x₀ Rel r₀).Adj (p.getVert m) w := by
          have h3 := hadj0; rwa [hgv] at h3
        have hd' : (S.coneGraph x₀ Rel r₀).dist ⟨.base x₀, trivial⟩ (p.getVert m) ≤ m := by
          have := SimpleGraph.dist_le (p.take m)
          rw [SimpleGraph.Walk.take_length] at this
          exact le_trans this (min_le_left _ _)
        obtain ⟨h', hh', f, hf, hq⟩ := step _ w hadj h hh
        exact Or.inr (Set.mem_mul.2 ⟨q h', hFm _ hd' h' hh', f, hf, hq.symm⟩)
  -- conclusion
  obtain ⟨F, hF, hFm⟩ := main R
  refine hF.subset ?_
  rintro _ ⟨g, hg, rfl⟩
  change (S.coneOff x₀ Rel r₀ hr₀).dmin K _ ((S.coneOff x₀ Rel r₀ hr₀).act g _) ≤ R at hg
  obtain ⟨k, hk, e⟩ := (S.coneOff x₀ Rel r₀ hr₀).dmin_spec K
    (⟨GSpace.CVraw.base x₀, trivial⟩ : {v // S.CVvalid x₀ Rel r₀ v})
    ((S.coneOff x₀ Rel r₀ hr₀).act g ⟨GSpace.CVraw.base x₀, trivial⟩)
  have e2 : (S.coneOff x₀ Rel r₀ hr₀).act k ((S.coneOff x₀ Rel r₀ hr₀).act g
      ⟨GSpace.CVraw.base x₀, trivial⟩) = ⟨.base (S.act (k * g) x₀), trivial⟩ := by
    apply Subtype.ext
    change S.CVact k (S.CVact g (.base x₀)) = .base (S.act (k * g) x₀)
    simp [GSpace.CVact, S.act_mul]
  have hd : (S.coneGraph x₀ Rel r₀).dist ⟨.base x₀, trivial⟩
      ⟨.base (S.act (k * g) x₀), trivial⟩ ≤ R := by
    have h1 : (S.coneOff x₀ Rel r₀ hr₀).d ⟨GSpace.CVraw.base x₀, trivial⟩
        ((S.coneOff x₀ Rel r₀ hr₀).act k ((S.coneOff x₀ Rel r₀ hr₀).act g
          ⟨GSpace.CVraw.base x₀, trivial⟩)) ≤ R := by rw [e]; exact hg
    rw [e2] at h1
    exact h1
  have hq := hFm _ hd (k * g) ⟨S.act (k * g) x₀, rfl, by rw [S.d_self]; exact Nat.zero_le _⟩
  have hk1 : q k = 1 := (QuotientGroup.eq_one_iff k).2 (mem_sup_left hk)
  have : q g = q (k * g) := by rw [qmul, hk1, one_mul]
  change q g ∈ F
  rw [this]; exact hq

end PROP

section QuotSmall
variable {z : Γ} {δ D ρ n C : ℕ} {N : Subgroup Γ} {S : GSpace Γ δ} {x₀ : S.V}

/-- If the orbits under `N'` of an apex `v` and of `g v` are at distance less than `2 (r₀ + 1)`,
then `k g` fixes `v` for some `k ∈ N'`. -/
theorem apex_lift {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (N' : Subgroup Γ) (g : Γ)
    (v : {v // S.CVvalid x₀ Rel r₀ v}) (hv : ∃ Y, v.1 = .apex Y)
    (hlt : (S.coneOff x₀ Rel r₀ hr₀).dmin N' v (S.CVactV g v) < 2 * (r₀ + 1)) :
    ∃ k ∈ N', S.CVactV (k * g) v = v := by
  obtain ⟨k, hk, hke⟩ := (S.coneOff x₀ Rel r₀ hr₀).dmin_spec N' v (S.CVactV g v)
  rw [← hke] at hlt
  refine ⟨k, hk, ?_⟩
  have e : (S.coneOff x₀ Rel r₀ hr₀).act k (S.CVactV g v) = S.CVactV (k * g) v :=
    Subtype.ext (S.CVact_mul k g v.1).symm
  rw [e] at hlt
  by_contra hne
  obtain ⟨Y, hY⟩ := hv
  obtain ⟨vr, hvv⟩ := v
  change vr = _ at hY
  subst hY
  have h1 : S.CVvalid x₀ Rel r₀ (.apex (S.act (k * g) '' Y)) := S.CVact_valid (k * g) _ hvv
  have := S.apex_sep hr₀ hvv h1 (fun h => hne (Subtype.ext (congrArg GSpace.CVraw.apex h.symm)))
  change (S.coneGraph x₀ Rel r₀).dist ⟨.apex Y, hvv⟩ ⟨.apex (S.act (k * g) '' Y), _⟩ < _ at hlt
  omega

/-- For some `k ∈ N'`, the element `k g` moves `x` by the distance between the orbits of `x` and
`g x` under `N'`. -/
theorem lift_start {Rel : Set Γ} {r₀ : ℕ} (hr₀ : 1 ≤ r₀) (N' : Subgroup Γ) (g : Γ)
    (x : {v // S.CVvalid x₀ Rel r₀ v}) :
    ∃ k ∈ N', (S.coneGraph x₀ Rel r₀).dist x (S.CVactV (k * g) x) =
      (S.coneOff x₀ Rel r₀ hr₀).dmin N' x (S.CVactV g x) := by
  obtain ⟨k, hk, hke⟩ := (S.coneOff x₀ Rel r₀ hr₀).dmin_spec N' x (S.CVactV g x)
  refine ⟨k, hk, ?_⟩
  rw [← hke]
  have e : (S.coneOff x₀ Rel r₀ hr₀).act k (S.CVactV g x) = S.CVactV (k * g) x :=
    Subtype.ext (S.CVact_mul k g x.1).symm
  rw [e]; rfl

end QuotSmall

end MathlibExt.GroupTheory.PeriodicCentralQuotient.Internal
