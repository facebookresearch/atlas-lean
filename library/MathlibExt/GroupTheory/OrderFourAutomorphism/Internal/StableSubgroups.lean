/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.Automorphisms
import Mathlib.Data.Finite.Perm
import Mathlib.Tactic.Group

/-!
# Subgroups built from a stable subgroup and its displacements

Let `σ` be an automorphism with `σ⁴ = 1` of a finite group, `H` a `σ`-stable subgroup whose
displacement subgroup `P = disp σ H` has odd order, and `B` the subgroup of the elements of `H`
fixed by `σ²`. Then `H = B P` (`exists_fixedSq_mul`). Let `B'` be a subgroup of `B` and `Q` a
`σ`-stable subgroup of `P` normalised by `B'`. The displacements of the subgroup `B' ⊔ Q` lie in `Q`
(`disp_sup_le`), and its index in `H` is at most `|B : B'| |P : Q|` (`relIndex_sup_le`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.StableSubgroups

open Subgroup Automorphisms
open scoped commutatorElement

variable {G : Type*} [Group G] [Finite G]

omit [Finite G] in
/-- An element `t` of a subgroup `P` of odd order with `σ²(t) = t⁻¹` has a square root `s ∈ P`
with `σ²(s) = s⁻¹`. -/
private theorem exists_sqrt (σ : MulAut G) {P : Subgroup G} (hP : Odd (Nat.card P)) {t : G}
    (ht : t ∈ P)
    (hσ : σ (σ t) = t⁻¹) : ∃ s ∈ P, s * s = t ∧ σ (σ s) = s⁻¹ := by
  obtain ⟨k, hk⟩ := hP
  have htn : t ^ Nat.card P = 1 := by
    have h1 : (⟨t, ht⟩ : P) ^ Nat.card P = 1 := pow_card_eq_one'
    exact congrArg Subtype.val h1
  refine ⟨t ^ (k + 1), pow_mem ht _, ?_, ?_⟩
  · rw [← pow_add, show k + 1 + (k + 1) = Nat.card P + 1 by omega, pow_succ, htn, one_mul]
  · rw [map_pow, map_pow, hσ, inv_pow]

omit [Finite G] in
/-- **`H = B P`.** Let `σ⁴ = 1`, and let `H` be a `σ`-stable subgroup such that `disp σ H` has odd
order. Then every element of `H` is the product of an element of `H` fixed by `σ²` and an element of
`disp σ H`. -/
theorem exists_fixedSq_mul (σ : MulAut G) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {H : Subgroup G}
    (hH : ∀ x ∈ H, σ x ∈ H) (hP : Odd (Nat.card (disp σ H))) {h : G} (hh : h ∈ H) :
    ∃ b ∈ H, σ (σ b) = b ∧ ∃ t ∈ disp σ H, h = b * t := by
  have ht : h⁻¹ * σ (σ h) ∈ disp σ H := mem_disp hh
  have hσt : σ (σ (h⁻¹ * σ (σ h))) = (h⁻¹ * σ (σ h))⁻¹ := by
    rw [map_mul, map_mul, map_inv, map_inv, hσ4, mul_inv_rev, inv_inv]
  obtain ⟨s, hs, hss, hσs⟩ := exists_sqrt σ hP ht hσt
  have hPH : disp σ H ≤ H := by
    refine (closure_le _).mpr ?_
    rintro _ ⟨x, hx, rfl⟩
    exact mul_mem (inv_mem hx) (hH _ (hH _ hx))
  refine ⟨h * s, mul_mem hh (hPH hs), ?_, s⁻¹, inv_mem hs, by rw [mul_inv_cancel_right]⟩
  rw [map_mul, map_mul, hσs]
  have h1 : σ (σ h) = h * (s * s) := by rw [hss, mul_inv_cancel_left]
  rw [h1]
  group

omit [Finite G] in
/-- If `B'` normalises `Q`, every element of `B' ⊔ Q` is a product `b * q` with `b ∈ B'` and
`q ∈ Q`. -/
private theorem exists_mul_of_mem_sup {B' Q : Subgroup G} (hn : ∀ b ∈ B', ∀ q ∈ Q, b * q * b⁻¹ ∈ Q)
    {x : G} (hx : x ∈ B' ⊔ Q) : ∃ b ∈ B', ∃ q ∈ Q, x = b * q := by
  have h1 : B' ≤ normalizer (Q : Set G) := fun b hb => by
    refine mem_normalizer_iff.mpr fun q => ⟨fun hq => hn b hb q hq, fun hq => ?_⟩
    have h2 := hn b⁻¹ (inv_mem hb) _ hq
    rwa [inv_inv, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] at h2
  obtain ⟨b, hb, q, hq, rfl⟩ := (coe_mul_of_left_le_normalizer_right B' Q h1).le hx
  exact ⟨b, hb, q, hq, rfl⟩

omit [Finite G] in
/-- **The displacements of `B' Q`.** If `σ²` is trivial on `B'`, and `Q` is `σ`-stable and
normalised by `B'`, then `disp σ (B' ⊔ Q) ≤ Q`. -/
theorem disp_sup_le (σ : MulAut G) {B' Q : Subgroup G} (hn : ∀ b ∈ B', ∀ q ∈ Q, b * q * b⁻¹ ∈ Q)
    (hB : ∀ b ∈ B', σ (σ b) = b) (hQ : ∀ x ∈ Q, σ x ∈ Q) : disp σ (B' ⊔ Q) ≤ Q := by
  refine (closure_le _).mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨b, hb, q, hq, rfl⟩ := exists_mul_of_mem_sup hn hx
  change (b * q)⁻¹ * σ (σ (b * q)) ∈ Q
  rw [map_mul, map_mul, hB b hb, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact mul_mem (inv_mem hq) (hQ _ (hQ _ hq))

/-- **The index of `B' Q`.** Let `B` and `P` be subgroups of a subgroup `H` of a finite group, such
that every element of `H` is a product of an element of `B` and an element of `P`. If `B' ≤ B`
normalises `P` and `Q ≤ P`, then `|H : B' ⊔ Q| ≤ |B : B'| |P : Q|`. -/
theorem relIndex_sup_le {H B P B' Q : Subgroup G} (hnP : ∀ b ∈ B', ∀ t ∈ P, b * t * b⁻¹ ∈ P)
    (hBH : B ≤ H) (hPH : P ≤ H) (hB' : B' ≤ B) (hQ : Q ≤ P)
    (hH : ∀ h ∈ H, ∃ b ∈ B, ∃ t ∈ P, h = b * t) :
    (B' ⊔ Q).relIndex H ≤ B'.relIndex B * Q.relIndex P := by
  have h12 : B' ⊔ Q ≤ B' ⊔ P := sup_le_sup_left hQ B'
  have h2H : B' ⊔ P ≤ H := sup_le (hB'.trans hBH) hPH
  rw [← relIndex_mul_relIndex (B' ⊔ Q) (B' ⊔ P) H h12 h2H, mul_comm]
  refine Nat.mul_le_mul ?_ ?_
  · -- `B ⧸ B'` maps onto `H ⧸ B' P`
    let φ : B → H ⧸ (B' ⊔ P).subgroupOf H := fun b =>
      ((⟨b, hBH b.2⟩ : H) : H ⧸ (B' ⊔ P).subgroupOf H)
    let g : B ⧸ B'.subgroupOf B → H ⧸ (B' ⊔ P).subgroupOf H := Quotient.lift φ (by
      intro a b hab
      have hab' : a⁻¹ * b ∈ B'.subgroupOf B := QuotientGroup.leftRel_apply.mp hab
      exact QuotientGroup.eq.mpr (mem_subgroupOf.mpr (mem_sup_left hab')))
    have hg : Function.Surjective g := by
      intro c
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective c
      obtain ⟨b, hb, t, ht, he⟩ := hH h h.2
      refine ⟨((⟨b, hb⟩ : B) : B ⧸ B'.subgroupOf B), QuotientGroup.eq.mpr ?_⟩
      change b⁻¹ * (h : G) ∈ B' ⊔ P
      rw [he, inv_mul_cancel_left]
      exact mem_sup_right ht
    exact Nat.card_le_card_of_surjective _ hg
  · -- `P ⧸ Q` maps onto `B' P ⧸ B' Q`
    let φ : P → ↥(B' ⊔ P) ⧸ (B' ⊔ Q).subgroupOf (B' ⊔ P) := fun t =>
      ((⟨t, mem_sup_right t.2⟩ : ↥(B' ⊔ P)) : ↥(B' ⊔ P) ⧸ (B' ⊔ Q).subgroupOf (B' ⊔ P))
    let g : P ⧸ Q.subgroupOf P → ↥(B' ⊔ P) ⧸ (B' ⊔ Q).subgroupOf (B' ⊔ P) := Quotient.lift φ (by
      intro a b hab
      have hab' : a⁻¹ * b ∈ Q.subgroupOf P := QuotientGroup.leftRel_apply.mp hab
      exact QuotientGroup.eq.mpr (mem_subgroupOf.mpr (mem_sup_right hab')))
    have hg : Function.Surjective g := by
      intro c
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
      obtain ⟨b, hb, t, ht, he⟩ := exists_mul_of_mem_sup hnP x.2
      refine ⟨((⟨b * t * b⁻¹, hnP b hb t ht⟩ : P) : P ⧸ Q.subgroupOf P),
        QuotientGroup.eq.mpr ?_⟩
      change (b * t * b⁻¹)⁻¹ * (x : G) ∈ B' ⊔ Q
      rw [he, show (b * t * b⁻¹)⁻¹ * (b * t) = b by group]
      exact mem_sup_left hb
    exact Nat.card_le_card_of_surjective _ hg

/-- The number of fixed points of `σ` in `γ_{i+1}(disp σ H)`, as a natural number. -/
noncomputable def fixLcs (σ : MulAut G) (i : ℕ) (H : Subgroup G) : ℕ :=
  Nat.card {x : G // x ∈ (disp σ H).lowerCentralSeries i ∧ σ x = x}

/-- In a finite group, `fixLcs` is monotone under subgroup inclusion. -/
theorem fixLcs_mono (σ : MulAut G) (i : ℕ) {H H' : Subgroup G} (h : H' ≤ H) :
    fixLcs σ i H' ≤ fixLcs σ i H :=
  Nat.card_le_card_of_injective (fun x => ⟨x.1, lowerCentralSeries_mono i (disp_mono σ h) x.2.1,
    x.2.2⟩) fun _ _ hab => Subtype.ext (congrArg
      (fun u : {x : G // x ∈ (disp σ H).lowerCentralSeries i ∧ σ x = x} => (u : G)) hab)

/-- **Descent.** Suppose that `ok x b` implies `ok x b'` for `b ≤ b'`, that `b ≤ F b` for every `b`,
and that every `x` with `ok x b` that is not good has some `y` with `ok y (F b)` and `μ y < μ x`. If
`ok x₀ b₀` and `μ x₀ ≤ n`, then some good `x` satisfies `ok x (F^[n] b₀)`. -/
theorem exists_good_of_descent {α : Type*} (ok : α → ℕ → Prop) (good : α → Prop) (μ : α → ℕ)
    (F : ℕ → ℕ) (hF : ∀ b, b ≤ F b) (hok : ∀ x b b', ok x b → b ≤ b' → ok x b')
    (step : ∀ x b, ok x b → ¬ good x → ∃ y, ok y (F b) ∧ μ y < μ x) :
    ∀ (n : ℕ) (x₀ : α) (b₀ : ℕ), μ x₀ ≤ n → ok x₀ b₀ → ∃ x, ok x (F^[n] b₀) ∧ good x := by
  have hit : ∀ n b, b ≤ F^[n] b := fun n => by
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => (ih b).trans (by
        rw [Function.iterate_succ_apply']
        exact hF _)
  intro n
  induction n with
  | zero =>
    intro x₀ b₀ hμ h₀
    by_cases hg : good x₀
    · exact ⟨x₀, h₀, hg⟩
    · obtain ⟨y, -, hy⟩ := step x₀ b₀ h₀ hg
      omega
  | succ n ih =>
    intro x₀ b₀ hμ h₀
    by_cases hg : good x₀
    · exact ⟨x₀, hok _ _ _ h₀ (hit _ _), hg⟩
    · obtain ⟨y, hy, hμy⟩ := step x₀ b₀ h₀ hg
      obtain ⟨x, hx, hgx⟩ := ih y (F b₀) (by omega) hy
      refine ⟨x, ?_, hgx⟩
      rwa [Function.iterate_succ_apply]

omit [Finite G] in
/-- If `H` is `σ`-stable, so are the terms of the lower central series of `disp σ H`. -/
theorem lcs_disp_stable (σ : MulAut G) {H : Subgroup G} (hH : ∀ x ∈ H, σ x ∈ H) (k : ℕ) :
    ∀ x ∈ (disp σ H).lowerCentralSeries k, σ x ∈ (disp σ H).lowerCentralSeries k := by
  intro x hx
  have h1 : ((disp σ H).lowerCentralSeries k).map (σ : G ≃* G).toMonoidHom ≤
      (disp σ H).lowerCentralSeries k := by
    rw [map_lowerCentralSeries]
    refine lowerCentralSeries_mono k ?_
    rintro _ ⟨y, hy, rfl⟩
    exact map_mem_disp hH hy
  exact h1 ⟨x, hx, rfl⟩

/-- For a `σ`-stable subgroup `H` of a finite group, the restriction of `σ` to `disp σ H`. -/
noncomputable def dispAut (σ : MulAut G) (H : Subgroup G) (hH : ∀ x ∈ H, σ x ∈ H) :
    MulAut (disp σ H) := restrictAut σ (disp σ H) fun _ hx => map_mem_disp hH hx

/-- **The square of `σ` on the displacements.** Let `σ` be an automorphism of a finite group with
`σ⁴ = 1`, and `H` a `σ`-stable subgroup. Then `σ²` inverts `disp σ H` modulo its commutator
subgroup. -/
theorem dispAut_sq_mul_mem (σ : MulAut G) (hσ4 : ∀ x, σ (σ (σ (σ x))) = x) {H : Subgroup G}
    (hH : ∀ x ∈ H, σ x ∈ H) (y : disp σ H) :
    dispAut σ H hH (dispAut σ H hH y) * y ∈ commutator (disp σ H) := by
  let s : MulAut (disp σ H) := dispAut σ H hH
  -- the elements with this property form a subgroup, as `D / D'` is abelian
  let N : Subgroup (disp σ H) := commutator (disp σ H)
  have hcomm : ∀ a b : disp σ H, (a : disp σ H ⧸ N) * b = b * a := fun a b => by
    rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
    refine QuotientGroup.eq.mpr ?_
    have h1 : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by
      rw [commutatorElement_def]
      group
    rw [h1]
    exact commutator_mem_commutator (mem_top _) (mem_top _)
  let S : Subgroup (disp σ H) :=
    { carrier := {z | ((s (s z) * z : disp σ H) : disp σ H ⧸ N) = 1}
      mul_mem' := fun {a b} ha hb => by
        change ((s (s a) * a : disp σ H) : disp σ H ⧸ N) = 1 at ha
        change ((s (s b) * b : disp σ H) : disp σ H ⧸ N) = 1 at hb
        change ((s (s (a * b)) * (a * b) : disp σ H) : disp σ H ⧸ N) = 1
        rw [QuotientGroup.mk_mul] at ha hb
        rw [map_mul, map_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_mul,
          mul_assoc, ← mul_assoc _ (a : disp σ H ⧸ N) (b : disp σ H ⧸ N), hcomm (s (s b)) a,
          mul_assoc, hb, mul_one, ha]
      one_mem' := by
        change ((s (s 1) * 1 : disp σ H) : disp σ H ⧸ N) = 1
        rw [map_one, map_one, mul_one, QuotientGroup.mk_one]
      inv_mem' := fun {a} ha => by
        change ((s (s a) * a : disp σ H) : disp σ H ⧸ N) = 1 at ha
        change ((s (s a⁻¹) * a⁻¹ : disp σ H) : disp σ H ⧸ N) = 1
        rw [map_inv, map_inv, ← mul_inv_rev, QuotientGroup.mk_inv, QuotientGroup.mk_mul, hcomm,
          ← QuotientGroup.mk_mul, ha, inv_one] }
  let k : Set G := {y | ∃ x ∈ H, y = x⁻¹ * σ (σ x)}
  have hS : closure ((fun z : disp σ H => (z : G)) ⁻¹' k) ≤ S := by
    refine (closure_le _).mpr ?_
    intro z hz₀
    obtain ⟨x, hx, hz⟩ : ∃ x ∈ H, (z : G) = x⁻¹ * σ (σ x) := hz₀
    have h1 : s (s z) * z = 1 := Subtype.ext (by
      change σ (σ (z : G)) * (z : G) = 1
      rw [hz, map_mul, map_mul, map_inv, map_inv, hσ4]
      group)
    change ((s (s z) * z : disp σ H) : disp σ H ⧸ N) = 1
    rw [h1, QuotientGroup.mk_one]
  have hS' : closure ((fun z : disp σ H => (z : G)) ⁻¹' k) = ⊤ := closure_closure_coe_preimage
  rw [hS'] at hS
  exact (QuotientGroup.eq_one_iff _).mp (hS (mem_top y))

/-- Let `H` be a `σ`-stable subgroup of a finite group. If `γ_{k+1}(disp σ H)` has at most `b`
elements, there exists a stable `H' ≤ H` of relative index at most `b!` such that `disp σ H'` has
class at most `k + 1`. The proof takes the centralizer of this term in `H`. -/
theorem exists_class_of_card_lcs_le (σ : MulAut G) {H : Subgroup G} (hH : ∀ x ∈ H, σ x ∈ H)
    (k : ℕ) {b : ℕ} (hb : Nat.card ((disp σ H).lowerCentralSeries k) ≤ b) :
    ∃ H' : Subgroup G, H' ≤ H ∧ (∀ x ∈ H', σ x ∈ H') ∧ H'.relIndex H ≤ b.factorial ∧
      (disp σ H').lowerCentralSeries (k + 1) = ⊥ := by
  classical
  set N := (disp σ H).lowerCentralSeries k
  have hNσ : ∀ x ∈ N, σ x ∈ N := lcs_disp_stable σ hH k
  have hNn : ∀ h ∈ H, ∀ x ∈ N, h * x * h⁻¹ ∈ N := by
    intro h hh x hx
    have h1 : N.map (MulAut.conj h).toMonoidHom ≤ N := by
      change ((disp σ H).lowerCentralSeries k).map _ ≤ _
      rw [map_lowerCentralSeries]
      refine lowerCentralSeries_mono k ?_
      rintro _ ⟨y, hy, rfl⟩
      exact conj_mem_disp σ hh hy
    exact h1 ⟨x, hx, rfl⟩
  let C : Subgroup G := H ⊓ centralizer (N : Set G)
  have hCσ : ∀ x ∈ C, σ x ∈ C := by
    intro x hx
    refine ⟨hH x hx.1, mem_centralizer_iff.mpr fun y hy => ?_⟩
    have h2 := mem_centralizer_iff.mp hx.2 (σ⁻¹ y) (inv_mem_of_stable σ hNσ hy)
    have h3 := congrArg σ h2
    simp only [map_mul, MulAut.apply_inv_self] at h3
    exact h3
  refine ⟨C, inf_le_left, hCσ, ?_, ?_⟩
  · -- the index: `H` acts on `N` by conjugation with kernel `C`
    let ρ : H →* Equiv.Perm N :=
      { toFun := fun h =>
          { toFun := fun x => ⟨h * x * (h : G)⁻¹, hNn h h.2 x x.2⟩
            invFun := fun x => ⟨(h : G)⁻¹ * x * (h : G), by
              have h1 := hNn _ (inv_mem h.2) x x.2
              rwa [inv_inv] at h1⟩
            left_inv := fun x => Subtype.ext (by group)
            right_inv := fun x => Subtype.ext (by group) }
        map_one' := Equiv.ext fun x => Subtype.ext (by
          change (1 : G) * x * (1 : G)⁻¹ = x
          group)
        map_mul' := fun a b => Equiv.ext fun x => Subtype.ext (by
          change ((a : G) * b) * x * ((a : G) * b)⁻¹ = a * (b * x * (b : G)⁻¹) * (a : G)⁻¹
          group) }
    have hker : ρ.ker = C.subgroupOf H := by
      ext h
      rw [MonoidHom.mem_ker, mem_subgroupOf]
      constructor
      · intro he
        refine ⟨h.2, mem_centralizer_iff.mpr fun y hy => ?_⟩
        have h1 : (h : G) * y * (h : G)⁻¹ = y :=
          congrArg (fun e : Equiv.Perm N => ((e ⟨y, hy⟩ : N) : G)) he
        calc y * h = h * y * (h : G)⁻¹ * h := by rw [h1]
          _ = h * y := by group
      · rintro ⟨-, hc⟩
        refine Equiv.ext fun x => Subtype.ext ?_
        change (h : G) * x * (h : G)⁻¹ = x
        rw [← (mem_centralizer_iff.mp hc) x x.2, mul_inv_cancel_right]
    change (C.subgroupOf H).index ≤ b.factorial
    rw [← hker, index_ker]
    refine (Nat.card_le_card_of_injective _ ρ.range.subtype_injective).trans ?_
    rw [Nat.card_perm]
    exact Nat.factorial_le hb
  · -- the next term of the lower central series of `disp σ C` is trivial
    have hDC : disp σ C ≤ disp σ H := disp_mono σ inf_le_left
    have hCC : disp σ C ≤ C := by
      refine (closure_le _).mpr ?_
      rintro _ ⟨x, hx, rfl⟩
      exact mul_mem (inv_mem hx) (hCσ _ (hCσ _ hx))
    rw [lowerCentralSeries_succ, eq_bot_iff, commutator_le]
    intro a ha c hc
    rw [mem_bot, commutatorElement_eq_one_iff_mul_comm]
    have haN : a ∈ N := lowerCentralSeries_mono k hDC ha
    exact mem_centralizer_iff.mp (hCC hc).2 a haN

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.StableSubgroups
