/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SchurZassenhaus
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Tactic.Group

/-!
# Local steps for a coprime automorphism fixing an involution centralizer

Let `α` be an automorphism of a finite group `G` with `α ^ r = 1` for a prime `r` not dividing the
order of `G`, and let `α` fix elementwise the centralizer of an involution `t`. This file collects
the steps used in `MathlibExt.GroupTheory.CoprimeAction.InvolutionDisplacements`: an element
conjugating `t` into the fixed subgroup is fixed, the fixed subgroup contains a Sylow
`2`-subgroup and meets each subgroup mapped to itself by `α` in a subgroup of odd index, the
quotient by an odd normal subgroup and by a central involution, the normal closure of `t`, and
the conjugators between involutions over the fixed subgroup.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.CoprimeAction.Internal

section OrderTwo

variable {G : Type} [Group G]

/- An element of order `2` squares to `1`. -/
private theorem mul_self_of_orderOf_two {x : G} (hx : orderOf x = 2) : x * x = 1 := by
  rw [← pow_two, ← hx, pow_orderOf_eq_one]

/- An element of order `2` is its own inverse. -/
private theorem inv_of_orderOf_two {x : G} (hx : orderOf x = 2) : x⁻¹ = x :=
  inv_eq_of_mul_eq_one_left (mul_self_of_orderOf_two hx)

/- Conjugate elements have the same order. -/
private theorem orderOf_conj_eq (g x : G) : orderOf (g * x * g⁻¹) = orderOf x :=
  (MulAut.conj g).orderOf_eq x

/- The size of an orbit of a subgroup divides the order of the group. -/
private theorem card_orbit_subgroup_dvd [Finite G] {X : Type} [MulAction G X] (U : Subgroup G)
    (x : X) :
    Nat.card (MulAction.orbit U x) ∣ Nat.card G := by
  rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer U x)]
  exact (Subgroup.card_quotient_dvd_card _).trans U.card_subgroup_dvd_card

/- If an automorphism fixes a normal subgroup elementwise, its displacements centralize it. -/
theorem displacement_mem_centralizer_of_fixes (U : Subgroup G) [U.Normal] (g : MulAut G)
    (hu : ∀ x ∈ U, g x = x) (x : G) : x⁻¹ * g x ∈ Subgroup.centralizer (U : Set G) := by
  rw [Subgroup.mem_centralizer_iff]
  intro y hy
  have ht := hu _ (Subgroup.Normal.conj_mem (H := U) y hy x)
  rw [map_mul, map_mul, map_inv, hu y hy] at ht
  have ht' := congrArg (fun z => x⁻¹ * z * g x) ht
  simpa [mul_assoc] using ht'.symm

end OrderTwo

section PrimeOrder

open Subgroup

variable {G : Type} [Group G] [Finite G]

/- An automorphism `α` with `α ^ r = 1`, for a prime `r` not dividing the order of the finite
group, fixes an element of every coset `g C` that it maps to itself, if it maps the subgroup `C` to
itself. -/
private lemma exists_fixed_mem_coset {r : ℕ} [Fact r.Prime] {α : MulAut G} (hα : α ^ r = 1)
    (hr : ¬ r ∣ Nat.card G) {C : Subgroup G} (hC : ∀ c ∈ C, α c ∈ C) {g : G}
    (hg : g⁻¹ * α g ∈ C) : ∃ c ∈ C, α (g * c) = g * c := by
  classical
  have := Fintype.ofFinite G
  -- `c ↦ (g⁻¹ * α g) * α c` describes the action of `α` on the coset
  let φ : C → C := fun c => ⟨g⁻¹ * α g * α c, C.mul_mem hg (hC c c.2)⟩
  have hφ : ∀ (i : ℕ) (c : C), g * (φ^[i] c : C) = (α ^ i) (g * c) := by
    intro i
    induction i with
    | zero => intro c; simp
    | succ i ih =>
      intro c
      rw [Function.iterate_succ_apply, ih, pow_succ, MulAut.mul_apply]
      congr 1
      change g * (g⁻¹ * α g * α c) = α (g * c)
      rw [map_mul]; group
  have hid : φ^[r ^ 1] = id := by
    funext c
    refine Subtype.ext (mul_left_cancel (a := g) ?_)
    rw [hφ, pow_one, hα, MulAut.one_apply, id]
  have hmod := Equiv.Perm.card_fixedPoints_modEq hid
  have hne : Fintype.card (Function.fixedPoints φ) ≠ 0 := by
    intro h0
    rw [h0, Nat.modEq_zero_iff_dvd, ← Nat.card_eq_fintype_card] at hmod
    exact hr (hmod.trans C.card_subgroup_dvd_card)
  obtain ⟨⟨c, hc⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)
  refine ⟨c, c.2, ?_⟩
  have h1 := hφ 1 c
  rw [Function.iterate_one, pow_one, show φ c = c from hc] at h1
  exact h1.symm

/- Let `α ^ r = 1` for a prime `r` not dividing the order of the finite group. If `g` conjugates
every element of a set `D` of fixed elements to a fixed element, then a fixed element conjugates
every element of `D` in the same way. -/
private theorem exists_fixed_conj_of_prime {r : ℕ} [Fact r.Prime] {α : MulAut G} (hα : α ^ r = 1)
    (hr : ¬ r ∣ Nat.card G) {D : Set G} (hD : ∀ x ∈ D, α x = x) {g : G}
    (hg : ∀ x ∈ D, α (g * x * g⁻¹) = g * x * g⁻¹) :
    ∃ m : G, α m = m ∧ ∀ x ∈ D, m * x * m⁻¹ = g * x * g⁻¹ := by
  obtain ⟨c, hc, hfix⟩ := exists_fixed_mem_coset hα hr (C := centralizer D) (g := g)
    (fun c hc => mem_centralizer_iff.mpr fun x hx => by
      have := congrArg α (mem_centralizer_iff.mp hc x hx)
      rwa [map_mul, map_mul, hD x hx] at this)
    (mem_centralizer_iff.mpr fun x hx => by
      have h := hg x hx
      rw [map_mul, map_mul, map_inv, hD x hx] at h
      calc x * (g⁻¹ * α g) = g⁻¹ * (g * x * g⁻¹) * α g := by group
        _ = g⁻¹ * α g * x := by rw [← h]; group)
  refine ⟨g * c, hfix, fun x hx => ?_⟩
  have hx' := mem_centralizer_iff.mp hc x hx
  calc g * c * x * (g * c)⁻¹ = g * (c * x) * c⁻¹ * g⁻¹ := by group
    _ = g * x * g⁻¹ := by rw [← hx']; group

/- Let `α ^ r = 1` for a prime `r` not dividing the order of the finite group. If the centraliser
of `x` consists of fixed elements, then a conjugate `g x g⁻¹` can only be fixed when `g` is
fixed. -/
private theorem apply_eq_self_of_conj_fixed {r : ℕ} [Fact r.Prime] {α : MulAut G} (hα : α ^ r = 1)
    (hr : ¬ r ∣ Nat.card G) {x : G} (hx : ∀ y ∈ centralizer {x}, α y = y) {g : G}
    (hg : α (g * x * g⁻¹) = g * x * g⁻¹) : α g = g := by
  obtain ⟨m, hm, h⟩ := exists_fixed_conj_of_prime hα hr (D := {x}) (g := g)
    (fun y hy => by rw [hy]; exact hx x (mem_centralizer_singleton_iff.mpr rfl))
    (fun y hy => by rw [hy]; exact hg)
  have h1 := h x rfl
  have h2 := hx (m⁻¹ * g) (mem_centralizer_singleton_iff.mpr (by
    calc m⁻¹ * g * x = m⁻¹ * (g * x * g⁻¹) * g := by group
      _ = x * (m⁻¹ * g) := by rw [← h1]; group))
  rwa [map_mul, map_inv, hm, mul_right_inj] at h2

end PrimeOrder

section CentralizerControl

open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G]

/- If a coprime automorphism `α` fixes `x⁻¹ * α x`, then it fixes `x`. -/
private lemma apply_eq_self_of_fixed_diff [Finite G] (α : MulAut G)
    (co : Nat.Coprime (orderOf α) (Nat.card G)) {x : G} (h : α (x⁻¹ * α x) = x⁻¹ * α x) :
    α x = x := by
  have hp : ∀ i : ℕ, (α ^ i) x = x * (x⁻¹ * α x) ^ i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, h, pow_succ', ← mul_assoc,
        mul_inv_cancel_left]
  have h1 : (x⁻¹ * α x) ^ orderOf α = 1 := by
    have := hp (orderOf α)
    rw [pow_orderOf_eq_one, MulAut.one_apply] at this
    exact mul_left_cancel (this.symm.trans (mul_one x).symm)
  have h2 : x⁻¹ * α x = 1 := by
    rw [← orderOf_eq_one_iff]
    exact Nat.eq_one_of_dvd_coprimes co (orderOf_dvd_of_pow_eq_one h1) (orderOf_dvd_natCard _)
  exact (inv_mul_eq_one.mp h2).symm

/- A nontrivial `p`-subgroup is not its own commutator with a `p`-subgroup normalising it. -/
private lemma commutator_ne_self [Finite G] {p : ℕ} [Fact p.Prime] {P R : Subgroup G}
    (hP : IsPGroup p P)
    (hR : IsPGroup p R) (hn : R ≤ normalizer (P : Set G)) (hb : P ≠ ⊥) : ⁅P, R⁆ ≠ P := by
  intro h
  set T : Subgroup G := P ⊔ R
  have hT : IsPGroup p T := by
    rw [show T = R ⊔ P from sup_comm _ _]
    exact hR.to_sup_of_normal_right' hP hn
  have := hT.isNilpotent
  obtain ⟨n, hn'⟩ := (isNilpotent_iff_lowerCentralSeries T).mp this
  have key : ∀ k : ℕ, P ≤ T.lowerCentralSeries k := by
    intro k
    induction k with
    | zero => rw [lowerCentralSeries_zero]; exact le_sup_left
    | succ k ih =>
      rw [lowerCentralSeries_succ]
      exact h.ge.trans (commutator_mono ih le_sup_right)
  exact hb (le_bot_iff.mp ((key n).trans hn'.le))

/- Thompson's lemma, for one coprime automorphism `α`: if `α` fixes a `p`-subgroup `R` normalizing
an `α`-invariant `p`-subgroup `P`, and fixes every element of `P` commuting with `R`, then `α`
fixes `P` elementwise. -/
private theorem fixes_of_fixes_centralizer [Finite G] {p : ℕ} [Fact p.Prime] (α : MulAut G)
    (co : Nat.Coprime (orderOf α) (Nat.card G)) {R : Subgroup G} (hR : IsPGroup p R)
    (hRα : ∀ r ∈ R, α r = r) (n : ℕ) : ∀ P : Subgroup G, Nat.card P = n → IsPGroup p P →
      (∀ x ∈ P, α x ∈ P) → R ≤ normalizer (P : Set G) →
      (∀ x ∈ P, (∀ r ∈ R, Commute r x) → α x = x) → ∀ x ∈ P, α x = x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro P rfl hP hPα hn hC x hx
  rcases eq_or_ne P ⊥ with rfl | hb
  · rw [mem_bot.mp hx, map_one]
  have hle : ⁅P, R⁆ ≤ P := by
    rw [commutator_le]
    intro y hy r hr
    rw [commutatorElement_def, show y * r * y⁻¹ * r⁻¹ = y * (r * y⁻¹ * r⁻¹) by group]
    exact P.mul_mem hy ((mem_normalizer_iff.mp (hn hr) _).mp (P.inv_mem hy))
  have hlt : Nat.card (⁅P, R⁆ : Subgroup G) < Nat.card P :=
    lt_of_le_of_ne (card_le_of_le hle) fun h =>
      commutator_ne_self hP hR hn hb (eq_of_le_of_card_ge hle h.ge)
  have hcomm : ∀ y ∈ ⁅P, R⁆, α y = y := by
    refine ih _ hlt _ rfl (hP.to_le hle) ?_ ?_ fun y hy => hC y (hle hy)
    · intro y hy
      have hmap : (⁅P, R⁆ : Subgroup G).map α.toMonoidHom ≤ ⁅P, R⁆ := by
        rw [map_commutator]
        refine commutator_mono ?_ ?_
        · rintro _ ⟨z, hz, rfl⟩; exact hPα z hz
        · rintro _ ⟨z, hz, rfl⟩; exact (hRα z hz).symm ▸ hz
      exact hmap ⟨y, hy, rfl⟩
    · have key : ∀ r ∈ R, ∀ y ∈ ⁅P, R⁆, r * y * r⁻¹ ∈ ⁅P, R⁆ := by
        intro r hr y hy
        have hmap : (⁅P, R⁆ : Subgroup G).map (MulAut.conj r).toMonoidHom ≤ ⁅P, R⁆ := by
          rw [map_commutator]
          refine commutator_mono ?_ ?_
          · rintro _ ⟨z, hz, rfl⟩
            exact (mem_normalizer_iff.mp (hn hr) z).mp hz
          · rintro _ ⟨z, hz, rfl⟩
            exact R.mul_mem (R.mul_mem hr hz) (R.inv_mem hr)
        exact hmap ⟨y, hy, rfl⟩
      intro r hr
      refine mem_normalizer_iff.mpr fun y => ⟨key r hr y, fun hy => ?_⟩
      have := key r⁻¹ (R.inv_mem hr) _ hy
      rwa [show r⁻¹ * (r * y * r⁻¹) * r⁻¹⁻¹ = y by group] at this
  refine apply_eq_self_of_fixed_diff α co (hC _ (P.mul_mem (P.inv_mem hx) (hPα x hx)) ?_)
  intro r hr
  have h1 := hcomm _ (commutator_mem_commutator hx hr)
  rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv, hRα r hr] at h1
  have h2 : α x * r * (α x)⁻¹ = x * r * x⁻¹ := mul_right_cancel h1
  change r * (x⁻¹ * α x) = x⁻¹ * α x * r
  calc r * (x⁻¹ * α x) = x⁻¹ * (x * r * x⁻¹) * α x := by group
    _ = x⁻¹ * α x * r := by rw [← h2]; group

/- Let `M` be the subgroup of the elements fixed by a set `B` of automorphisms, each of order
coprime to the order of the group. If a subgroup `U` of `M` has its centraliser in the whole
group contained in `M`, then its normaliser in the whole group is contained in `M`. -/
private theorem normalizer_le_of_centralizer_le [Finite G] {B : Set (MulAut G)}
    (co : ∀ α ∈ B, Nat.Coprime (orderOf α) (Nat.card G)) {M U : Subgroup G}
    (hM : ∀ x, x ∈ M ↔ ∀ α ∈ B, α x = x) (hU : U ≤ M) (hC : centralizer (U : Set G) ≤ M) :
    normalizer (U : Set G) ≤ M := by
  intro x hx
  refine (hM x).mpr fun α hα => ?_
  refine apply_eq_self_of_fixed_diff α (co α hα) ((hM _).mp (hC ?_) α hα)
  refine mem_centralizer_iff.mpr fun u hu => ?_
  have h1 : α (x * u * x⁻¹) = x * u * x⁻¹ :=
    (hM _).mp (hU ((mem_normalizer_iff.mp hx u).mp hu)) α hα
  rw [map_mul, map_mul, map_inv, (hM u).mp (hU hu) α hα] at h1
  calc u * (x⁻¹ * α x) = x⁻¹ * (x * u * x⁻¹) * α x := by group
    _ = x⁻¹ * α x * u := by rw [← h1]; group

/- With `M` as in `normalizer_le_of_centralizer_le`, if a `p`-subgroup `R` of `M` has its
centraliser in the whole group contained in `M`, then `M` contains a Sylow `p`-subgroup of the whole
group that contains `R`. -/
private theorem exists_sylow_le_of_centralizer_le [Finite G] {p : ℕ} [Fact p.Prime]
    {B : Set (MulAut G)}
    (co : ∀ α ∈ B, Nat.Coprime (orderOf α) (Nat.card G)) {M R : Subgroup G}
    (hM : ∀ x, x ∈ M ↔ ∀ α ∈ B, α x = x) (hR : IsPGroup p R) (hRM : R ≤ M)
    (hC : centralizer (R : Set G) ≤ M) : ∃ P : Sylow p G, R ≤ P ∧ (P : Subgroup G) ≤ M := by
  -- a maximal `p`-subgroup `Q` of `M` that contains `R`
  obtain ⟨Q, ⟨hQ, hRQ, hQM⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun Q : Subgroup G => IsPGroup p Q ∧ R ≤ Q ∧ Q ≤ M) ⟨R, hR, le_rfl, hRM⟩
  have hNQ : normalizer (Q : Set G) ≤ M :=
    normalizer_le_of_centralizer_le co hM hQM ((centralizer_le hRQ).trans hC)
  obtain ⟨P, hP⟩ := hQ.exists_le_sylow
  -- if `Q` were smaller than `P`, its normaliser in `P` would be larger than `Q`
  have hPQ : (P : Subgroup G) ≤ Q := by
    by_contra hne
    have hnil := P.isPGroup.isNilpotent
    have hlt : Q.subgroupOf P < ⊤ := lt_top_iff_ne_top.mpr fun h => hne (subgroupOf_eq_top.mp h)
    have h1 := Group.normalizerCondition_of_isNilpotent (Q.subgroupOf (P : Subgroup G)) hlt
    obtain ⟨x, hx, hxQ⟩ := IsConcreteLE.exists_of_lt h1
    have hxN : (x : G) ∈ normalizer (Q : Set G) := by
      refine mem_normalizer_iff.mpr fun y => ⟨fun hy => ?_, fun hy => ?_⟩
      · exact (mem_normalizer_iff.mp hx ⟨y, hP hy⟩).mp hy
      · have hyP : y ∈ (P : Subgroup G) := by
          have := mul_mem (mul_mem (inv_mem x.2) (hP hy)) x.2
          simpa [mul_assoc] using this
        exact (mem_normalizer_iff.mp hx ⟨y, hyP⟩).mpr hy
    have hle : normalizer (Q : Set G) ⊓ P ≤ Q :=
      hmax ⟨P.isPGroup.to_le inf_le_right, hRQ.trans (le_inf le_normalizer hP),
        inf_le_left.trans hNQ⟩ (le_inf le_normalizer hP)
    exact hxQ (hle ⟨hxN, x.2⟩)
  exact ⟨P, hRQ.trans hP, hPQ.trans hQM⟩

end CentralizerControl

section FixedCoset
variable {E : Type} [Group E]

private theorem exists_fixed_mem_coset_of_isPGroup {G : Type} [Group G] [Finite G] {r : ℕ}
    [Fact r.Prime]
    (f : E →* MulAut G) {L : Subgroup E} (hL : IsPGroup r L) {M : Subgroup G}
    (hM : ∀ l ∈ L, ∀ m ∈ M, f l m ∈ M) (hrM : ¬ r ∣ Nat.card M) {y : G}
    (hy : ∀ l ∈ L, y⁻¹ * f l y ∈ M) : ∃ m ∈ M, ∀ l ∈ L, f l (y * m) = y * m := by
  let act : MulAction L M :=
    { smul := fun l m => ⟨y⁻¹ * f l (y * m), by
        rw [map_mul, ← mul_assoc]
        exact M.mul_mem (hy l l.2) (hM l l.2 m m.2)⟩
      one_smul := fun m => by
        apply Subtype.ext
        change y⁻¹ * f ((1 : L) : E) (y * m) = m
        simp
      mul_smul := fun l₁ l₂ m => by
        apply Subtype.ext
        change y⁻¹ * f ((l₁ * l₂ : L) : E) (y * m) =
          y⁻¹ * f (l₁ : E) (y * (y⁻¹ * f (l₂ : E) (y * m)))
        rw [mul_inv_cancel_left, Subgroup.coe_mul, MonoidHom.map_mul f, MulAut.mul_apply] }
  obtain ⟨m, hm⟩ := hL.nonempty_fixed_point_of_prime_not_dvd_card M hrM
  refine ⟨m, m.2, fun l hl => ?_⟩
  have h : y⁻¹ * f l (y * m) = m := congrArg Subtype.val (hm ⟨l, hl⟩)
  calc f l (y * m) = y * (y⁻¹ * f l (y * m)) := by group
    _ = y * m := by rw [h]

end FixedCoset

section Setup

open Subgroup

variable {G : Type} [Group G]

/- The displacements `g⁻¹ * α g` all lie in one normal subgroup of odd order. -/
def OddDisplacements (α : MulAut G) : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : G, g⁻¹ * α g ∈ N

/- The odd displacement property for all groups of order less than `n` whose order `r` does not
divide, for automorphisms with `r`-th power `1` fixing an involution centralizer elementwise. -/
def SmallerInvolutionActions (n r : ℕ) : Prop :=
  ∀ (H : Type) [Group H] [Finite H], Nat.card H < n →
    ∀ (β : MulAut H) (u : H), β ^ r = 1 → ¬ r ∣ Nat.card H → orderOf u = 2 →
      (∀ y ∈ centralizer {u}, β y = y) → OddDisplacements β

/- The group has no nontrivial normal subgroup of odd order. -/
def NoOddNormal (G : Type) [Group G] : Prop :=
  ∀ N : Subgroup G, N.Normal → Odd (Nat.card N) → N = ⊥

/- No involution of the group is central. -/
def ProperInvolutionCentralizers (G : Type) [Group G] : Prop :=
  ∀ z : G, orderOf z = 2 → centralizer {z} ≠ ⊤

/- Every element conjugating `t` into `M` lies in `M`. -/
def InvolutionTransport (M : Subgroup G) (t : G) : Prop :=
  ∀ g : G, g * t * g⁻¹ ∈ M → g ∈ M

/- In every subgroup mapped to itself by `α`, each involution is conjugate into `M`. -/
def MoveInvolution (α : MulAut G) (M : Subgroup G) : Prop :=
  ∀ V : Subgroup G, (∀ y ∈ V, α y ∈ V) →
    ∀ w ∈ V, orderOf w = 2 → ∃ g ∈ V, g * w * g⁻¹ ∈ M

/- Each conjugate `w` of `t` normalizing a subgroup `L` of `M` is conjugate into `M` by an element
centralizing `L`. -/
def FibreConjugators (M : Subgroup G) (t : G) : Prop :=
  ∀ w : G, IsConj t w → ∀ L : Subgroup G, L ≤ M → w ∈ normalizer (L : Set G) →
    ∃ h ∈ centralizer (L : Set G), h * w * h⁻¹ ∈ M

/- The only normal subgroup containing `t` is the whole group. -/
def NormallyGenerates (t : G) : Prop :=
  ∀ K : Subgroup G, K.Normal → t ∈ K → K = ⊤

/- The subgroup generated by the products of two conjugates of `t` lying in `M`. -/
def involutionProducts (M : Subgroup G) (t : G) : Subgroup G :=
  closure {g : G | ∃ u ∈ M, IsConj t u ∧ ∃ v ∈ M, IsConj t v ∧ g = u * v}

end Setup

section Transport

open Subgroup
open scoped Pointwise

variable {G : Type} [Group G] [Finite G] {α : MulAut G} {M : Subgroup G} {t : G}
  {r : ℕ} [Fact r.Prime]

/- Let `α ^ r = 1` for a prime `r` not dividing the order of the group, and let `α` fix the
centralizer of `t` elementwise. An element conjugating `t` into the fixed subgroup `M` lies in `M`,
and the conjugates of `t` in `M` have their centralizers in `M`. -/
theorem involution_transport (hα : α ^ r = 1) (hr : ¬ r ∣ Nat.card G)
    (hM : ∀ y, y ∈ M ↔ α y = y) (hc : centralizer {t} ≤ M) :
    InvolutionTransport M t ∧ ∀ u ∈ M, IsConj t u → centralizer {u} ≤ M := by
  have htrans : InvolutionTransport M t := by
    intro g hg
    exact (hM g).mpr (apply_eq_self_of_conj_fixed hα hr (fun y hy => (hM y).mp (hc hy))
      ((hM _).mp hg))
  refine ⟨htrans, fun u hu hconj => ?_⟩
  obtain ⟨c, hcu⟩ := isConj_iff.mp hconj
  have hcM : c ∈ M := htrans c (by rw [hcu]; exact hu)
  intro y hy
  have h1 : c⁻¹ * y * c ∈ centralizer {t} := by
    rw [mem_centralizer_singleton_iff] at hy ⊢
    rw [← hcu] at hy
    calc c⁻¹ * y * c * t = c⁻¹ * (y * (c * t * c⁻¹)) * c := by group
      _ = c⁻¹ * ((c * t * c⁻¹) * y) * c := by rw [hy]
      _ = t * (c⁻¹ * y * c) := by group
  have h2 := hc h1
  have h3 : y = c * (c⁻¹ * y * c) * c⁻¹ := by group
  rw [h3]
  exact M.mul_mem (M.mul_mem hcM h2) (M.inv_mem hcM)

/- An automorphism `α` with `α ^ r = 1`, for a prime `r` not dividing the order of the finite
group, maps some Sylow `p`-subgroup to itself. -/
private theorem exists_sylow_forall_mem (hα : α ^ r = 1) (hr : ¬ r ∣ Nat.card G) (p : ℕ)
    [Fact p.Prime] :
    ∃ P : Sylow p G, ∀ x ∈ P, α x ∈ P := by
  have hpg : IsPGroup r (zpowers α) := by
    intro g
    refine ⟨1, Subtype.ext ?_⟩
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp g.2
    rw [pow_one, SubgroupClass.coe_pow, ← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
      zpow_natCast, hα, one_zpow]
    rfl
  have hcard : ¬ r ∣ Nat.card (Sylow p G) := fun h => by
    obtain ⟨P₀⟩ := (inferInstance : Nonempty (Sylow p G))
    exact hr (h.trans ((Sylow.card_dvd_index P₀).trans (index_dvd_card _)))
  obtain ⟨P, hP⟩ := hpg.nonempty_fixed_point_of_prime_not_dvd_card (Sylow p G) hcard
  refine ⟨P, fun x hx => ?_⟩
  have h1 : (α • P : Sylow p G) = P := hP ⟨α, mem_zpowers α⟩
  have h2 : α • x ∈ α • (P : Subgroup G) := smul_mem_pointwise_smul x α (P : Subgroup G) hx
  rw [← Sylow.pointwise_smul_def, h1] at h2
  exact h2

/- If conjugation by `c` maps a subgroup of a finite group into itself, then `c` normalizes it. -/
private theorem mem_normalizer_of_conj_mem {R : Subgroup G} {c : G} (h : ∀ y ∈ R, c * y * c⁻¹ ∈ R) :
    c ∈ normalizer (R : Set G) := by
  have hle : R.map (MulAut.conj c).toMonoidHom ≤ R := by
    rintro _ ⟨y, hy, rfl⟩
    exact h y hy
  have heq : R.map (MulAut.conj c).toMonoidHom = R :=
    eq_of_le_of_card_ge hle (by rw [card_map_of_injective (MulAut.conj c).injective])
  rw [mem_normalizer_iff]
  intro y
  refine ⟨h y, fun hy => ?_⟩
  rw [← heq] at hy
  obtain ⟨z, hz, hzy⟩ := hy
  have hzy' : c * z * c⁻¹ = c * y * c⁻¹ := hzy
  rwa [← mul_left_cancel (mul_right_cancel hzy')]

/- Let `α ^ r = 1` for a prime `r` not dividing the order of the group, let `M` be the subgroup
of the elements fixed by `α`, and suppose that `M` contains a Sylow `p`-subgroup. Every subgroup
mapped to itself by `α` then meets `M` in a subgroup of index prime to `p`. -/
private theorem not_dvd_relIndex_of_sylow_le (hα : α ^ r = 1) (hr : ¬ r ∣ Nat.card G)
    (hM : ∀ y, y ∈ M ↔ α y = y) {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hPM : (P : Subgroup G) ≤ M)
    {V : Subgroup G} (hV : ∀ y ∈ V, α y ∈ V) : ¬ p ∣ M.relIndex V := by
  -- the automorphism induced on `V`
  have hVeq : V.map α.toMonoidHom = V :=
    eq_of_le_of_card_ge (by rintro _ ⟨x, hx, rfl⟩; exact hV x hx)
      (by rw [card_map_of_injective α.injective])
  let β : MulAut V := (α.subgroupMap V).trans (MulEquiv.subgroupCongr hVeq)
  have hβ : ∀ y : V, (β y : G) = α y := fun y => rfl
  have hβn : ∀ n : ℕ, ∀ y : V, ((β ^ n) y : G) = (α ^ n) y := by
    intro n
    induction n with
    | zero => intro y; rfl
    | succ n ih =>
      intro y
      rw [pow_succ', MulAut.mul_apply, hβ, ih, pow_succ', MulAut.mul_apply]
  have hβr : β ^ r = 1 := MulEquiv.ext fun y => Subtype.ext (by rw [hβn r y, hα]; rfl)
  have hrV : ¬ r ∣ Nat.card V := fun h => hr (h.trans V.card_subgroup_dvd_card)
  obtain ⟨Q, hQ⟩ := exists_sylow_forall_mem hβr hrV p
  -- the image of `Q` in `G` is mapped to itself by `α`
  set Q' : Subgroup G := (Q : Subgroup V).map V.subtype with hQ'
  have hQ's : ∀ x ∈ Q', α x ∈ Q' := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨β y, hQ y hy, rfl⟩
  -- a conjugate of `Q'` lies in `P`
  obtain ⟨S, hS⟩ := (Q.isPGroup.map V.subtype).exists_le_sylow
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G P S
  set R : Subgroup G := Q'.map (MulAut.conj h⁻¹).toMonoidHom with hR
  have hRP : R ≤ M := by
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hS hx
    rw [Sylow.smul_def, Sylow.pointwise_smul_def] at hx'
    obtain ⟨y, hy, hyx⟩ := (mem_smul_pointwise_iff_exists _ _ _).mp hx'
    have hyx' : h * y * h⁻¹ = x := hyx
    have e1 : (MulAut.conj h⁻¹).toMonoidHom x = y := by
      change h⁻¹ * x * h⁻¹⁻¹ = y
      rw [← hyx']
      group
    rw [e1]
    exact hPM hy
  have hRfix : ∀ y ∈ R, α y = y := fun y hy => (hM y).mp (hRP hy)
  -- `α` fixes an element `m` of the coset `h N(R)`
  have hC : ∀ c ∈ normalizer (R : Set G), α c ∈ normalizer (R : Set G) := by
    intro c hc
    apply mem_normalizer_of_conj_mem
    intro y hy
    have h1 : c * y * c⁻¹ ∈ R := (mem_normalizer_iff.mp hc y).mp hy
    have h2 := hRfix _ h1
    rw [map_mul, map_mul, map_inv, hRfix y hy] at h2
    rw [h2]
    exact h1
  have hg : h⁻¹ * α h ∈ normalizer (R : Set G) := by
    apply mem_normalizer_of_conj_mem
    rintro _ ⟨x, hx, rfl⟩
    have hy : (MulAut.conj h⁻¹).toMonoidHom x ∈ R := ⟨x, hx, rfl⟩
    have hαy := hRfix _ hy
    change α (h⁻¹ * x * h⁻¹⁻¹) = h⁻¹ * x * h⁻¹⁻¹ at hαy
    refine ⟨α x, hQ's x hx, ?_⟩
    change h⁻¹ * α x * h⁻¹⁻¹ = h⁻¹ * α h * (h⁻¹ * x * h⁻¹⁻¹) * (h⁻¹ * α h)⁻¹
    have e1 : α x = α h * α (h⁻¹ * x * h⁻¹⁻¹) * (α h)⁻¹ := by
      simp only [map_mul, map_inv, inv_inv]
      group
    rw [e1, hαy]
    group
  obtain ⟨c, hc, hfix⟩ := exists_fixed_mem_coset hα hr hC hg
  have hmM : h * c ∈ M := (hM _).mpr hfix
  have hQ'M : Q' ≤ M := by
    intro x hx
    have hy : h⁻¹ * x * h⁻¹⁻¹ ∈ R := ⟨x, hx, rfl⟩
    have h1 : c⁻¹ * (h⁻¹ * x * h⁻¹⁻¹) * c⁻¹⁻¹ ∈ R :=
      (mem_normalizer_iff.mp (inv_mem hc) _).mp hy
    have e1 : x = (h * c) * (c⁻¹ * (h⁻¹ * x * h⁻¹⁻¹) * c⁻¹⁻¹) * (h * c)⁻¹ := by group
    rw [e1]
    exact M.mul_mem (M.mul_mem hmM (hRP h1)) (M.inv_mem hmM)
  -- so `M ⊓ V` contains a Sylow `p`-subgroup of `V`
  have hle : (Q : Subgroup V) ≤ M.subgroupOf V := fun y hy => hQ'M ⟨y, hy, rfl⟩
  exact fun hd => Q.not_dvd_index (hd.trans (index_dvd_of_le hle))

/- Let `α ^ r = 1` for a prime `r` not dividing the order of the group, and let `α` fix the
centralizer of the involution `t` elementwise. In every subgroup mapped to itself by `α`, each
involution is conjugate into the fixed subgroup `M`. -/
theorem move_involution (hα : α ^ r = 1) (hr : ¬ r ∣ Nat.card G)
    (hM : ∀ y, y ∈ M ↔ α y = y) (ht : orderOf t = 2) (hc : centralizer {t} ≤ M) :
    MoveInvolution α M := by
  intro V hV w hw hw2
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hrp : r.Prime := Fact.out
  have hco : Nat.Coprime (orderOf α) (Nat.card G) :=
    ((Nat.Prime.coprime_iff_not_dvd hrp).mpr hr).coprime_dvd_left (orderOf_dvd_of_pow_eq_one hα)
  -- the fixed subgroup contains a Sylow `2`-subgroup
  obtain ⟨P, -, hPM⟩ := exists_sylow_le_of_centralizer_le (p := 2) (B := {α})
    (fun β hβ => by rw [Set.mem_singleton_iff.mp hβ]; exact hco) (M := M) (R := zpowers t)
    (fun x => by
      rw [hM x]
      constructor
      · intro h β hβ
        rw [Set.mem_singleton_iff.mp hβ]
        exact h
      · intro h
        exact h α (Set.mem_singleton α))
    (IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ht, pow_one]))
    (zpowers_le.mpr (hc (mem_centralizer_singleton_iff.mpr rfl)))
    ((centralizer_le (Set.singleton_subset_iff.mpr (mem_zpowers t))).trans hc)
  have hoc : ¬ 2 ∣ M.relIndex V := not_dvd_relIndex_of_sylow_le hα hr hM P hPM hV
  -- the involution fixes a coset of `M ⊓ V` in `V`
  let w' : V := ⟨w, hw⟩
  have hp : IsPGroup 2 (zpowers w') :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, Subgroup.orderOf_mk, hw2, pow_one])
  have hcard : ¬ 2 ∣ Nat.card (V ⧸ M.subgroupOf V) := hoc
  obtain ⟨q, hq⟩ := hp.nonempty_fixed_point_of_prime_not_dvd_card (V ⧸ M.subgroupOf V) hcard
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  have h1 : ((w' * g : V) : V ⧸ M.subgroupOf V) = (g : V ⧸ M.subgroupOf V) := by
    have := hq ⟨w', mem_zpowers w'⟩
    rwa [Subgroup.smul_def, MulAction.Quotient.smul_mk] at this
  rw [QuotientGroup.eq, mem_subgroupOf] at h1
  refine ⟨(g : G)⁻¹, V.inv_mem g.2, ?_⟩
  have h4 : (g : G)⁻¹ * w * ((g : G)⁻¹)⁻¹ = (((w' * g)⁻¹ * g : V) : G)⁻¹ := by
    change (g : G)⁻¹ * w * ((g : G)⁻¹)⁻¹ = ((w * g)⁻¹ * g)⁻¹
    group
  rw [h4]
  exact M.inv_mem h1

end Transport

section Quotients

open Subgroup

private lemma odd_card_sup {G : Type} [Group G] [Finite G] {H K : Subgroup G} [H.Normal]
    (h1 : Odd (Nat.card H)) (h2 : Odd (Nat.card K)) : Odd (Nat.card (K ⊔ H : Subgroup G)) := by
  have h := relIndex_mul_card H (K ⊔ H)
  rw [relIndex_sup_right K H, inf_of_le_left le_sup_right] at h
  rw [← h]
  exact (h2.of_dvd_nat (relIndex_dvd_card H K)).mul h1

/- A finite group has a characteristic subgroup of odd order containing every normal subgroup of
odd order. -/
theorem characteristic_odd_core (G : Type) [Group G] [Finite G] :
    ∃ N : Subgroup G, N.Characteristic ∧ Odd (Nat.card N) ∧
      ∀ K : Subgroup G, K.Normal → Odd (Nat.card K) → K ≤ N := by
  obtain ⟨N, ⟨hN, hNo⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun K : Subgroup G => K.Normal ∧ Odd (Nat.card K)) ⟨⊥, normal_bot, by simp⟩
  have hle : ∀ K : Subgroup G, K.Normal → Odd (Nat.card K) → K ≤ N := by
    intro K hK hKo
    have hsup : (K ⊔ N).Normal := by
      have := hK
      have := hN
      infer_instance
    have hoc : Odd (Nat.card (K ⊔ N : Subgroup G)) := odd_card_sup hNo hKo
    exact le_sup_left.trans (hmax ⟨hsup, hoc⟩ le_sup_right)
  refine ⟨N, ?_, hNo, hle⟩
  rw [characteristic_iff_map_le]
  intro φ
  exact hle _ (hN.map φ.toMonoidHom φ.surjective)
    (by rwa [card_map_of_injective φ.injective])

variable {G : Type} [Group G] [Finite G] {α : MulAut G} {t : G} {r : ℕ} [Fact r.Prime]

set_option linter.unusedSectionVars false in
/- The induction step through the quotient by a nontrivial normal subgroup of odd order mapped to
itself by `α`. -/
theorem involution_odd_quotient (ih : SmallerInvolutionActions (Nat.card G) r)
    (hα : α ^ r = 1) (hr : ¬ r ∣ Nat.card G) (ht : orderOf t = 2)
    (hc : ∀ y ∈ centralizer {t}, α y = y)
    (N : Subgroup G) [N.Normal] (hne : N ≠ ⊥) (hoc : Odd (Nat.card N))
    (hs : ∀ y ∈ N, α y ∈ N) : OddDisplacements α := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmap : N.map α.toMonoidHom = N :=
    eq_of_le_of_card_ge (by rintro _ ⟨x, hx, rfl⟩; exact hs x hx)
      (by rw [card_map_of_injective α.injective])
  let β : MulAut (G ⧸ N) := QuotientGroup.congr N N α hmap
  have hβ : ∀ g : G, β (g : G ⧸ N) = (α g : G ⧸ N) := fun g => rfl
  have hβpow : ∀ k : ℕ, ∀ g : G, (β ^ k) (g : G ⧸ N) = ((α ^ k) g : G ⧸ N) := by
    intro k
    induction k with
    | zero => intro g; rfl
    | succ k ihk =>
      intro g
      rw [pow_succ, pow_succ, MulAut.mul_apply, MulAut.mul_apply, hβ, ihk]
  have hβr : β ^ r = 1 := by
    apply MulEquiv.ext
    intro q
    induction q using QuotientGroup.induction_on with | H g =>
    rw [hβpow, hα]
    rfl
  have hcardQ : Nat.card (G ⧸ N) < Nat.card G := by
    have h1 := N.card_eq_card_quotient_mul_card_subgroup
    have h3 : 1 < Nat.card N := by
      have : Nontrivial N := (nontrivial_iff_ne_bot N).mpr hne
      exact Finite.one_lt_card
    have h4 : 0 < Nat.card (G ⧸ N) := Nat.card_pos
    rw [h1]
    nlinarith
  have hrQ : ¬ r ∣ Nat.card (G ⧸ N) := fun h => hr (h.trans N.card_quotient_dvd_card)
  have hrN : ¬ 2 ∣ Nat.card N := fun h => (Nat.not_even_iff_odd.mpr hoc) (even_iff_two_dvd.mpr h)
  have htN : t ∉ N := by
    intro h
    apply hrN
    have := orderOf_dvd_natCard (⟨t, h⟩ : N)
    rwa [Subgroup.orderOf_mk, ht] at this
  have hti : t⁻¹ = t := inv_of_orderOf_two ht
  have hu : orderOf (t : G ⧸ N) = 2 := by
    apply orderOf_eq_prime
    · rw [← QuotientGroup.mk_pow, ← ht, pow_orderOf_eq_one, QuotientGroup.mk_one]
    · exact fun h => htN ((QuotientGroup.eq_one_iff t).mp h)
  have hfix : ∀ y ∈ centralizer {(t : G ⧸ N)}, β y = y := by
    intro y hy
    induction y using QuotientGroup.induction_on with | H g =>
    have hcomm := mem_centralizer_singleton_iff.mp hy
    have h1 : (t * g)⁻¹ * (g * t) ∈ N := QuotientGroup.eq.mp (by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul]
      exact hcomm.symm)
    have hgN : g⁻¹ * (t * g * t⁻¹) ∈ N := by
      have hx : g⁻¹ * (t * g * t⁻¹) = (t * g)⁻¹ * (g * t) := by
        rw [mul_inv_rev, hti]
        group
      rw [hx]
      exact h1
    have hL : IsPGroup 2 (zpowers t) :=
      IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ht, pow_one])
    have hMN : ∀ l ∈ zpowers t, ∀ m ∈ N, MulAut.conj l m ∈ N := fun l _ m hm => by
      rw [MulAut.conj_apply]
      exact (inferInstance : N.Normal).conj_mem m hm l
    have hy2 : ∀ l ∈ zpowers t, g⁻¹ * MulAut.conj l g ∈ N := by
      intro l hl
      obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hl
      have h2' : (orderOf t : ℤ) = 2 := by rw [ht]; rfl
      rw [← zpow_mod_orderOf, h2']
      rcases Int.emod_two_eq_zero_or_one k with h | h
      · rw [h, zpow_zero, map_one, MulAut.one_apply, inv_mul_cancel]
        exact N.one_mem
      · rw [h, zpow_one, MulAut.conj_apply]
        exact hgN
    obtain ⟨m, hm, hfixm⟩ := exists_fixed_mem_coset_of_isPGroup MulAut.conj hL hMN hrN hy2
    have hgm : g * m ∈ centralizer {t} := by
      rw [mem_centralizer_singleton_iff]
      have h := hfixm t (mem_zpowers t)
      rw [MulAut.conj_apply] at h
      exact (mul_inv_eq_iff_eq_mul.mp h).symm
    have hmk : ((g * m : G) : G ⧸ N) = (g : G ⧸ N) := by
      rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff m).mpr hm, mul_one]
    rw [← hmk, hβ, hc _ hgm]
  obtain ⟨N', hN', hN'o, hdisp⟩ := ih (G ⧸ N) hcardQ β (t : G ⧸ N) hβr hrQ hu hfix
  have hNP : N ≤ N'.comap (QuotientGroup.mk' N) := fun x hx => by
    rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
    exact N'.one_mem
  refine ⟨N'.comap (QuotientGroup.mk' N), hN'.comap _, ?_, ?_⟩
  · have h1 := relIndex_mul_card N (N'.comap (QuotientGroup.mk' N))
    rw [inf_of_le_left hNP] at h1
    have h5 : N.relIndex (N'.comap (QuotientGroup.mk' N)) = Nat.card N' := by
      have h6 := relIndex_comap (H := (⊥ : Subgroup (G ⧸ N))) (QuotientGroup.mk' N)
        (N'.comap (QuotientGroup.mk' N))
      rw [MonoidHom.comap_bot, QuotientGroup.ker_mk', relIndex_bot_left,
        map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective N)] at h6
      exact h6
    rw [← h1, h5]
    exact hN'o.mul hoc
  · intro g
    rw [mem_comap, QuotientGroup.mk'_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    exact hdisp (g : G ⧸ N)

end Quotients

section CentralQuotient

open Subgroup

variable {G : Type} [Group G] [Finite G] {α : MulAut G} {M : Subgroup G} {t : G}
  {r : ℕ} [Fact r.Prime]

omit [Finite G] in
private lemma fixed_of_displacement_fixed (hα : α ^ r = 1) (hr : ¬ r ∣ Nat.card G) {g : G}
    (h : α (g⁻¹ * α g) = g⁻¹ * α g) : α g = g := by
  have hpow : ∀ k : ℕ, (α ^ k) g = g * (g⁻¹ * α g) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', MulAut.mul_apply, ih, map_mul, map_pow, h, pow_succ', ← mul_assoc,
        mul_inv_cancel_left]
  have h1 := hpow r
  rw [hα, MulAut.one_apply] at h1
  have h2 : (g⁻¹ * α g) ^ r = 1 := by
    have := congrArg (g⁻¹ * ·) h1
    simpa using this.symm
  have h3 : orderOf (g⁻¹ * α g) ∣ r := orderOf_dvd_of_pow_eq_one h2
  rcases (Nat.dvd_prime (Fact.out : r.Prime)).mp h3 with h4 | h4
  · have h5 := orderOf_eq_one_iff.mp h4
    rw [inv_mul_eq_one] at h5
    exact h5.symm
  · exact absurd (h4 ▸ orderOf_dvd_natCard (g⁻¹ * α g)) hr

omit [Finite G] [Fact r.Prime] in
private lemma central_complement_trivial (hfree : NoOddNormal G) {z : G}
    (hzc : ∀ g : G, g * z = z * g) (W : Subgroup G) [hW : W.Normal] (hzW : z ∈ W) {m : ℕ}
    (hz2 : orderOf z = 2) (hcard : Nat.card W = 2 * m) (hm : Odd m) : m = 1 := by
  have hZW : zpowers z ≤ W := zpowers_le.mpr hzW
  have hZn : (zpowers z).Normal := ⟨fun n hn g => by
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hn
    have hcomm : Commute g (z ^ k) := (Commute.zpow_right (hzc g) k)
    rw [hcomm.eq, mul_inv_cancel_right]
    exact zpow_mem (mem_zpowers z) k⟩
  have hZ'n : ((zpowers z).subgroupOf W).Normal := hZn.subgroupOf W
  have hZ'card : Nat.card ((zpowers z).subgroupOf W) = 2 := by
    rw [Nat.card_congr (subgroupOfEquivOfLe hZW).toEquiv, Nat.card_zpowers, hz2]
  have hidx : ((zpowers z).subgroupOf W).index = m := by
    have h1 := ((zpowers z).subgroupOf W).card_mul_index
    rw [hZ'card, hcard] at h1
    omega
  obtain ⟨H, hH⟩ := exists_right_complement'_of_coprime (N := (zpowers z).subgroupOf W)
    (by rw [hZ'card, hidx]; exact Nat.coprime_two_left.mpr hm)
  have hHcard : Nat.card H = m := by
    have h1 := hH.card_mul_card
    rw [hZ'card, hcard] at h1
    omega
  have hHpow : ∀ k : W, k ∈ H → (k : G) ^ m = 1 := fun k hk => by
    have h1 := pow_card_eq_one' (G := H) (x := ⟨k, hk⟩)
    rw [hHcard] at h1
    have h2 := congrArg (fun x : H => ((x : W) : G)) h1
    simpa using h2
  have hLn : (H.map W.subtype).Normal := by
    constructor
    rintro _ ⟨k, hk, rfl⟩ g
    have hw : g * (k : G) * g⁻¹ ∈ W := hW.conj_mem k k.2 g
    obtain ⟨⟨n, k'⟩, hnk, -⟩ := hH.existsUnique ⟨g * k * g⁻¹, hw⟩
    have hnk' : ((n.1 : W) : G) * ((k'.1 : W) : G) = g * k * g⁻¹ :=
      congrArg Subtype.val hnk
    have hnz : ((n.1 : W) : G) ∈ zpowers z := mem_subgroupOf.mp n.2
    obtain ⟨j, hj⟩ := mem_zpowers_iff.mp hnz
    have hcomm : Commute ((n.1 : W) : G) ((k'.1 : W) : G) := by
      rw [← hj]
      exact Commute.zpow_left (hzc _).symm j
    have hk'm : ((k'.1 : W) : G) ^ m = 1 := hHpow k'.1 k'.2
    have hkm : (k : G) ^ m = 1 := hHpow k hk
    have hnm : ((n.1 : W) : G) ^ m = 1 := by
      have h1 : (g * k * g⁻¹) ^ m = 1 := by rw [conj_pow, hkm]; group
      rw [← hnk', hcomm.mul_pow, hk'm, mul_one] at h1
      exact h1
    have hn2 : ((n.1 : W) : G) ^ 2 = 1 := by
      rw [← hj, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hz2,
        pow_orderOf_eq_one, one_zpow]
    have hn1 : ((n.1 : W) : G) = 1 := by
      have h1 : orderOf ((n.1 : W) : G) ∣ Nat.gcd 2 m :=
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hn2) (orderOf_dvd_of_pow_eq_one hnm)
      rw [Nat.coprime_two_left.mpr hm, Nat.dvd_one, orderOf_eq_one_iff] at h1
      exact h1
    rw [hn1, one_mul] at hnk'
    exact ⟨k'.1, k'.2, hnk'⟩
  have hLodd : Odd (Nat.card (H.map W.subtype)) := by
    rw [card_map_of_injective W.subtype_injective, hHcard]
    exact hm
  have hL := hfree _ hLn hLodd
  have h1 : Nat.card (H.map W.subtype) = 1 := by rw [hL, card_bot]
  rw [card_map_of_injective W.subtype_injective, hHcard] at h1
  exact h1

set_option linter.unusedSectionVars false in
/- The induction step through the quotient by a central involution, when the group has no
nontrivial normal subgroup of odd order. -/
theorem involution_central_quotient (ih : SmallerInvolutionActions (Nat.card G) r)
    (hα : α ^ r = 1) (hr : ¬ r ∣ Nat.card G) (ht : orderOf t = 2)
    (hM : ∀ y, y ∈ M ↔ α y = y) (hc : centralizer {t} ≤ M)
    (htrans : InvolutionTransport M t) (hfree : NoOddNormal G)
    (z : G) (hz : orderOf z = 2) (hcen : centralizer {z} = ⊤) : OddDisplacements α := by
  have hzc : ∀ g : G, g * z = z * g := fun g =>
    mem_centralizer_singleton_iff.mp (hcen ▸ mem_top g)
  -- every displacement fixed by `α` is trivial; it suffices to show all displacements are fixed
  suffices hall : ∀ g : G, α g = g by
    refine ⟨⊥, normal_bot, by rw [card_bot]; exact odd_one, fun g => ?_⟩
    rw [hall g, inv_mul_cancel]
    exact (⊥ : Subgroup G).one_mem
  have htM : t ∈ M := hc (mem_centralizer_singleton_iff.mpr rfl)
  have hzM : z ∈ M := hc (mem_centralizer_singleton_iff.mpr (hzc t).symm)
  by_cases htz : t = z
  · intro g
    apply (hM g).mp
    apply hc
    rw [htz]
    exact hcen ▸ mem_top g
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hZn : (zpowers z).Normal := ⟨fun n hn g => by
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hn
    have hcomm : Commute g (z ^ k) := (Commute.zpow_right (hzc g) k)
    rw [hcomm.eq, mul_inv_cancel_right]
    exact zpow_mem (mem_zpowers z) k⟩
  have hZM : zpowers z ≤ M := zpowers_le.mpr hzM
  have hαz : α z = z := (hM z).mp hzM
  have hmap : (zpowers z).map α.toMonoidHom = zpowers z := by
    rw [MonoidHom.map_zpowers]
    exact congrArg zpowers hαz
  let Q := G ⧸ zpowers z
  let β : MulAut Q := QuotientGroup.congr (zpowers z) (zpowers z) α hmap
  have hβ : ∀ g : G, β (g : Q) = (α g : Q) := fun g => rfl
  have hβpow : ∀ k : ℕ, ∀ g : G, (β ^ k) (g : Q) = ((α ^ k) g : Q) := by
    intro k
    induction k with
    | zero => intro g; rfl
    | succ k ihk =>
      intro g
      rw [pow_succ, pow_succ, MulAut.mul_apply, MulAut.mul_apply, hβ, ihk]
  have hβr : β ^ r = 1 := by
    apply MulEquiv.ext
    intro q
    induction q using QuotientGroup.induction_on with | H g =>
    rw [hβpow, hα]
    rfl
  have hZcard : Nat.card (zpowers z) = 2 := by rw [Nat.card_zpowers, hz]
  have hcardQ : Nat.card Q < Nat.card G := by
    have h1 := (zpowers z).card_eq_card_quotient_mul_card_subgroup
    have h4 : 0 < Nat.card Q := Nat.card_pos
    rw [h1, hZcard]
    change Nat.card Q < Nat.card Q * 2
    omega
  have hrQ : ¬ r ∣ Nat.card Q := fun h => hr (h.trans (zpowers z).card_quotient_dvd_card)
  have htZ : t ∉ zpowers z := by
    intro h
    obtain ⟨k, hk⟩ := mem_zpowers_iff.mp h
    have h2' : (orderOf z : ℤ) = 2 := by rw [hz]; rfl
    rw [← zpow_mod_orderOf, h2'] at hk
    rcases Int.emod_two_eq_zero_or_one k with h | h
    · rw [h, zpow_zero] at hk
      rw [← hk, orderOf_one] at ht
      omega
    · rw [h, zpow_one] at hk
      exact htz hk.symm
  have hu : orderOf (t : Q) = 2 := by
    apply orderOf_eq_prime
    · rw [← QuotientGroup.mk_pow, ← ht, pow_orderOf_eq_one, QuotientGroup.mk_one]
    · exact fun h => htZ ((QuotientGroup.eq_one_iff t).mp h)
  have hfix : ∀ y ∈ centralizer {(t : Q)}, β y = y := by
    intro y hy
    induction y using QuotientGroup.induction_on with | H g =>
    have hcomm := mem_centralizer_singleton_iff.mp hy
    have h1 : (t * g)⁻¹ * (g * t) ∈ zpowers z := QuotientGroup.eq.mp (by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul]
      exact hcomm.symm)
    have h3 : t⁻¹ * (g * t * g⁻¹) ∈ zpowers z := by
      have h4 := hZn.conj_mem _ h1 g
      have h5 : g * ((t * g)⁻¹ * (g * t)) * g⁻¹ = t⁻¹ * (g * t * g⁻¹) := by group
      rw [h5] at h4
      exact h4
    have hgt : g * t * g⁻¹ ∈ M := by
      have h6 : g * t * g⁻¹ = t * (t⁻¹ * (g * t * g⁻¹)) := by group
      rw [h6]
      exact M.mul_mem htM (hZM h3)
    rw [hβ, (hM g).mp (htrans g hgt)]
  obtain ⟨N', hN', hN'o, hdisp⟩ := ih Q hcardQ β (t : Q) hβr hrQ hu hfix
  -- the preimage of `N'` has twice its order
  have hNP : zpowers z ≤ N'.comap (QuotientGroup.mk' (zpowers z)) := fun x hx => by
    rw [mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
    exact N'.one_mem
  have hWcard : Nat.card (N'.comap (QuotientGroup.mk' (zpowers z))) = 2 * Nat.card N' := by
    have h1 := relIndex_mul_card (zpowers z) (N'.comap (QuotientGroup.mk' (zpowers z)))
    rw [inf_of_le_left hNP, hZcard] at h1
    have h5 : (zpowers z).relIndex (N'.comap (QuotientGroup.mk' (zpowers z))) = Nat.card N' := by
      have h6 := relIndex_comap (H := (⊥ : Subgroup Q)) (QuotientGroup.mk' (zpowers z))
        (N'.comap (QuotientGroup.mk' (zpowers z)))
      rw [MonoidHom.comap_bot, QuotientGroup.ker_mk', relIndex_bot_left,
        map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective (zpowers z))] at h6
      exact h6
    rw [← h1, h5, mul_comm]
  have hWn : (N'.comap (QuotientGroup.mk' (zpowers z))).Normal := hN'.comap _
  have hN'1 : Nat.card N' = 1 :=
    central_complement_trivial hfree hzc _ (hNP (mem_zpowers z)) hz hWcard hN'o
  have hN'bot : N' = ⊥ := card_eq_one.mp hN'1
  intro g
  apply fixed_of_displacement_fixed hα hr
  apply (hM _).mp
  apply hZM
  have h1 := hdisp (g : Q)
  rw [hN'bot, mem_bot, hβ, ← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul,
    QuotientGroup.eq_one_iff] at h1
  exact h1

end CentralQuotient

section NormalGeneration

open Subgroup

variable {G : Type} [Group G] [Finite G] {α : MulAut G} {M : Subgroup G} {t : G}
  {r : ℕ} [Fact r.Prime]

omit [Finite G] in
private lemma map_eq_self_of_le {K : Subgroup G} [Finite G] (φ : MulAut G)
    (h : ∀ y ∈ K, φ y ∈ K) : K.map φ.toMonoidHom = K :=
  eq_of_le_of_card_ge (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)
    (by rw [card_map_of_injective φ.injective])

omit [Fact r.Prime] in
private lemma map_subtype_normal_of_characteristic {K : Subgroup G} [hK : K.Normal]
    {O : Subgroup K} (hO : O.Characteristic) : (O.map K.subtype).Normal := by
  constructor
  rintro _ ⟨k, hk, rfl⟩ g
  have hmapc : K.map (MulAut.conj g).toMonoidHom = K :=
    map_eq_self_of_le (MulAut.conj g) (fun y hy => by
      rw [MulAut.conj_apply]
      exact hK.conj_mem y hy g)
  let c : MulAut K := ((MulAut.conj g).subgroupMap K).trans (MulEquiv.subgroupCongr hmapc)
  have hc : ∀ y : K, (c y : G) = g * y * g⁻¹ := fun y => rfl
  have hk' : c k ∈ O := by
    have h1 := characteristic_iff_map_le.mp hO c
    exact h1 ⟨k, hk, rfl⟩
  exact ⟨c k, hk', hc k⟩

set_option linter.unusedSectionVars false in
/- Either `t` lies in no proper normal subgroup, or the induction settles `α` through a proper
normal subgroup containing `t`. -/
theorem involution_normal_generation (ih : SmallerInvolutionActions (Nat.card G) r)
    (hα : α ^ r = 1) (hr : ¬ r ∣ Nat.card G) (ht : orderOf t = 2)
    (hM : ∀ y, y ∈ M ↔ α y = y) (hc : centralizer {t} ≤ M)
    (htrans : InvolutionTransport M t) (hfree : NoOddNormal G) :
    NormallyGenerates t ∨ OddDisplacements α := by
  let K : Subgroup G := normalClosure {t}
  have htK : t ∈ K := subset_normalClosure (Set.mem_singleton t)
  by_cases hKtop : K = ⊤
  · left
    intro K' hK' htK'
    have : K'.Normal := hK'
    have hle : K ≤ K' := normalClosure_le_normal (Set.singleton_subset_iff.mpr htK')
    exact top_le_iff.mp (hKtop ▸ hle)
  right
  have htM : t ∈ M := hc (mem_centralizer_singleton_iff.mpr rfl)
  have hαt : α t = t := (hM t).mp htM
  have hKn : K.Normal := normalClosure_normal
  have hKs : ∀ y ∈ K, α y ∈ K := by
    have hcomap : K ≤ K.comap α.toMonoidHom := by
      have : (K.comap α.toMonoidHom).Normal := hKn.comap _
      apply normalClosure_le_normal
      rw [Set.singleton_subset_iff, SetLike.mem_coe, mem_comap]
      change α t ∈ K
      rw [hαt]
      exact htK
    exact fun y hy => hcomap hy
  have hmap : K.map α.toMonoidHom = K := map_eq_self_of_le α hKs
  let β : MulAut K := (α.subgroupMap K).trans (MulEquiv.subgroupCongr hmap)
  have hβ : ∀ y : K, (β y : G) = α y := fun y => rfl
  have hβpow : ∀ k : ℕ, ∀ y : K, ((β ^ k) y : G) = (α ^ k) y := by
    intro k
    induction k with
    | zero => intro y; rfl
    | succ k ihk =>
      intro y
      rw [pow_succ, pow_succ, MulAut.mul_apply, MulAut.mul_apply, ihk, hβ]
  have hβr : β ^ r = 1 := by
    apply MulEquiv.ext
    intro y
    apply Subtype.ext
    rw [hβpow, hα]
    rfl
  have hcardK : Nat.card K < Nat.card G := by
    simpa only [card_top] using card_lt_of_lt (lt_top_iff_ne_top.mpr hKtop)
  have hrK : ¬ r ∣ Nat.card K := fun h => hr (h.trans K.card_subgroup_dvd_card)
  have hu : orderOf (⟨t, htK⟩ : K) = 2 := by rw [Subgroup.orderOf_mk, ht]
  have hfix : ∀ y ∈ centralizer {(⟨t, htK⟩ : K)}, β y = y := by
    intro y hy
    apply Subtype.ext
    rw [hβ]
    apply (hM _).mp
    apply hc
    rw [mem_centralizer_singleton_iff]
    have h1 := congrArg Subtype.val (mem_centralizer_singleton_iff.mp hy)
    simp only [coe_mul] at h1
    exact h1
  obtain ⟨N, hN, hNo, hdisp⟩ := ih K hcardK β ⟨t, htK⟩ hβr hrK hu hfix
  obtain ⟨O, hO, hOo, hOmax⟩ := characteristic_odd_core K
  have hNO : N ≤ O := hOmax N hN hNo
  have hOn : (O.map K.subtype).Normal := map_subtype_normal_of_characteristic hO
  have hOG := hfree _ hOn (by rwa [card_map_of_injective K.subtype_injective])
  have hObot : O = ⊥ := (map_eq_bot_iff_of_injective (H := O) K.subtype_injective).mp hOG
  have hfixK : ∀ y ∈ K, α y = y := by
    intro y hy
    have h1 := hNO (hdisp ⟨y, hy⟩)
    rw [hObot, mem_bot, inv_mul_eq_one] at h1
    have h2 := congrArg Subtype.val h1
    rw [hβ] at h2
    exact h2.symm
  have hall : ∀ g : G, α g = g := by
    intro g
    apply (hM g).mp
    apply htrans g
    apply (hM _).mpr
    exact hfixK _ (hKn.conj_mem t htK g)
  refine ⟨⊥, normal_bot, by rw [card_bot]; exact odd_one, fun g => ?_⟩
  rw [hall g, inv_mul_cancel]
  exact (⊥ : Subgroup G).one_mem

end NormalGeneration

section Fibres

open Subgroup MulAction

variable {G : Type} [Group G] [Finite G] {α : MulAut G} {M : Subgroup G} {t : G}
  {r : ℕ} [Fact r.Prime]

omit [Finite G] in
private lemma stable_centralizer_fixed {S : Set G} (hs : ∀ y ∈ S, α y = y) :
    ∀ u ∈ centralizer S, α u ∈ centralizer S := by
  intro u hu
  apply mem_centralizer_iff.mpr
  intro y hy
  simpa only [map_mul, hs y hy] using congrArg α (mem_centralizer_iff.mp hu y hy)

omit [Finite G] in
private lemma product_mem_centralizer {L : Subgroup G} (hL : ∀ y ∈ L, α y = y)
    {w : G} (hw : orderOf w = 2) (hn : w ∈ normalizer (L : Set G)) :
    w * α w ∈ centralizer (L : Set G) := by
  have he : w⁻¹ * α w ∈ centralizer (L : Set G) := by
    apply mem_centralizer_iff.mpr
    intro y hy
    have h := hL _ ((mem_normalizer_iff.mp hn y).mp hy)
    rw [map_mul, map_mul, map_inv, hL y hy] at h
    calc
      _ = w⁻¹ * (w * y * w⁻¹) * α w := by group
      _ = _ := by rw [← h]; group
  rwa [inv_of_orderOf_two hw] at he

omit [Finite G] in
private lemma inverts_product {v w : G} (hv : orderOf v = 2) (hw : orderOf w = 2) :
    v * (v * w) * v⁻¹ = (v * w)⁻¹ := by
  rw [mul_inv_rev, inv_of_orderOf_two hw, ← mul_assoc, mul_self_of_orderOf_two hv, one_mul]

omit [Finite G] in
private lemma conjugate_of_odd_product {v w : G} (hv : orderOf v = 2) (hw : orderOf w = 2)
    (ho : Odd (orderOf (v * w))) {C : Subgroup G} (hc : v * w ∈ C) :
    ∃ c ∈ C, c * v * c⁻¹ = w := by
  obtain ⟨k, hk⟩ := ho
  have ha : (v * w) ^ (2 * k) = (v * w)⁻¹ := by
    have h := pow_orderOf_eq_one (v * w)
    rw [hk, pow_succ] at h
    exact eq_inv_of_mul_eq_one_left h
  have hi : v * ((v * w) ^ k)⁻¹ * v⁻¹ = (v * w) ^ k := by
    rw [← conj_inv, ← conj_pow, inverts_product hv hw, inv_pow, inv_inv]
  refine ⟨_, C.pow_mem hc k, ?_⟩
  calc
    _ = (v * w) ^ k * (v * ((v * w) ^ k)⁻¹ * v⁻¹) * v := by group
    _ = (v * w) ^ (2 * k) * v := by rw [hi, two_mul, pow_add]
    _ = w := by rw [ha, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one, inv_of_orderOf_two hw]

private lemma fixed_conjugate (hα : α ^ r = 1) (hr : ¬ r ∣ Nat.card G)
    {C : Subgroup G} (hs : ∀ y ∈ C, α y ∈ C) {v : G} (hv : orderOf v = 2)
    (hc : v * α v ∈ C) (ho : Odd (orderOf (v * α v))) :
    ∃ h ∈ C, α (h * v * h⁻¹) = h * v * h⁻¹ := by
  classical
  obtain ⟨c, hcC, he⟩ := conjugate_of_odd_product hv ((α.orderOf_eq v).trans hv) ho hc
  let _ : MulAction G G := MulAction.compHom G (MulAut.conj : G →* MulAut G)
  let S := orbit C v
  have hstable (x : G) (hx : x ∈ S) : α x ∈ S := by
    obtain ⟨⟨u, hu⟩, rfl⟩ := mem_orbit_iff.mp hx
    refine mem_orbit_iff.mpr ⟨⟨α u * c, C.mul_mem (hs u hu) hcC⟩, ?_⟩
    change α u * c * v * (α u * c)⁻¹ = α (u * v * u⁻¹)
    rw [map_mul, map_mul, map_inv, ← he]
    group
  let _ := Fintype.ofFinite S
  let φ : S → S := fun y => ⟨α y, hstable y y.2⟩
  have hpow (k : ℕ) (y : S) : (φ^[k] y : S).val = (α ^ k) y.val := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', MulAut.mul_apply]
      exact congrArg α ih
  have hid : φ^[r ^ 1] = id := by
    funext y
    apply Subtype.ext
    rw [pow_one]
    simpa only [hα, MulAut.one_apply, id_eq] using hpow r y
  have hmod := Equiv.Perm.card_fixedPoints_modEq hid
  have hne : Fintype.card (Function.fixedPoints φ) ≠ 0 := by
    intro h0
    rw [h0, Nat.modEq_zero_iff_dvd, ← Nat.card_eq_fintype_card] at hmod
    exact hr (hmod.trans (card_orbit_subgroup_dvd C v))
  obtain ⟨⟨y, hy⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)
  have hf : α y.val = y.val := congrArg Subtype.val (show φ y = y from hy)
  obtain ⟨⟨h, hh⟩, hval⟩ := mem_orbit_iff.mp y.2
  exact ⟨h, hh, by change h * v * h⁻¹ = y.val at hval; rwa [hval]⟩

private lemma even_product_involution {v w : G} (hv : orderOf v = 2) (hw : orderOf w = 2)
    (he : Even (orderOf (v * w))) {C : Subgroup G} (hc : v * w ∈ C) :
    ∃ z ∈ C, orderOf z = 2 ∧ Commute v z := by
  let k := orderOf (v * w) / 2
  have hz : orderOf ((v * w) ^ k) = 2 :=
    orderOf_pow_orderOf_div (orderOf_pos _).ne' he.two_dvd
  refine ⟨_, C.pow_mem hc k, hz, ?_⟩
  have hi : v * (v * w) ^ k * v⁻¹ = (v * w) ^ k := by
    rw [← conj_pow, inverts_product hv hw, inv_pow, inv_of_orderOf_two hz]
  exact mul_inv_eq_iff_eq_mul.mp hi

omit [Fact r.Prime] in
private lemma odd_product_in_subgroup (ih : SmallerInvolutionActions (Nat.card G) r)
    (hα : α ^ r = 1) (hr : ¬ r ∣ Nat.card G) (ht : orderOf t = 2)
    (hM : ∀ y, y ∈ M ↔ α y = y) (hclass : ∀ u ∈ M, IsConj t u → centralizer {u} ≤ M)
    (hmove : MoveInvolution α M) (Y : Subgroup G) (hne : Y ≠ ⊤)
    (hs : ∀ y ∈ Y, α y ∈ Y) {v : G} (hv : IsConj t v) (hvY : v ∈ Y) :
    Odd (orderOf (v * α v)) := by
  have hv2 : orderOf v = 2 := by
    obtain ⟨g, rfl⟩ := isConj_iff.mp hv
    exact (orderOf_conj_eq g t).trans ht
  obtain ⟨k, hk, hu⟩ := hmove Y hs v hvY hv2
  let u : Y := ⟨k * v * k⁻¹, Y.mul_mem (Y.mul_mem hk hvY) (Y.inv_mem hk)⟩
  have htu : IsConj t u.val := hv.trans (isConj_iff.mpr ⟨k, rfl⟩)
  have hu2 : orderOf u = 2 :=
    (Subgroup.orderOf_coe u).symm.trans ((orderOf_conj_eq k v).trans hv2)
  -- Restrict the automorphism to the smaller stable group.
  let b := (α.toMonoidHom.comp Y.subtype).codRestrict Y (fun y => hs _ y.2)
  have hb : Function.Injective b := fun _ _ h => Subtype.ext (α.injective (congrArg Subtype.val h))
  let β : MulAut Y := MulEquiv.ofBijective b (Finite.injective_iff_bijective.mp hb)
  have hpow (n : ℕ) (y : Y) : ((β ^ n) y : G) = (α ^ n) y.val := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ' α, MulAut.mul_apply, MulAut.mul_apply]
      exact congrArg α ih
  have hβ : β ^ r = 1 := by
    apply MulEquiv.ext
    intro y
    apply Subtype.ext
    simpa only [hα, MulAut.one_apply] using hpow r y
  have hfix (y : Y) (hy : y ∈ centralizer {u}) : β y = y := by
    have hym : y.val ∈ centralizer {u.val} := mem_centralizer_singleton_iff.mpr
      (congrArg Subtype.val (mem_centralizer_singleton_iff.mp hy).eq)
    exact Subtype.ext ((hM _).mp (hclass _ hu htu hym))
  have hlt : Nat.card Y < Nat.card G := by
    simpa only [card_top] using card_lt_of_lt (lt_top_iff_ne_top.mpr hne)
  obtain ⟨N, _, ho, hd⟩ := ih Y hlt β u hβ
    (fun h => hr (h.trans Y.card_subgroup_dvd_card)) hu2 hfix
  have hoc := ho.of_dvd_nat (N.orderOf_dvd_natCard (hd ⟨v, hvY⟩))
  rw [← Subgroup.orderOf_coe] at hoc
  change Odd (orderOf (v⁻¹ * α v)) at hoc
  rwa [inv_of_orderOf_two hv2] at hoc

/- The induction step for the conjugators: under the induction hypothesis for smaller groups, the
conjugates of `t` normalizing a subgroup `L` of the fixed subgroup are conjugate into the fixed
subgroup by elements centralizing `L`. -/
theorem involution_fibre_conjugators (ih : SmallerInvolutionActions (Nat.card G) r)
    (hα : α ^ r = 1) (hr : ¬ r ∣ Nat.card G) (ht : orderOf t = 2)
    (hM : ∀ y, y ∈ M ↔ α y = y) (hproper : ProperInvolutionCentralizers G)
    (hclass : ∀ u ∈ M, IsConj t u → centralizer {u} ≤ M)
    (hmove : MoveInvolution α M) : FibreConjugators M t := by
  intro w hw L hL hn
  let C := centralizer (L : Set G)
  have hfix (y : G) (hy : y ∈ L) : α y = y := (hM y).mp (hL hy)
  have hs : ∀ y ∈ C, α y ∈ C := stable_centralizer_fixed hfix
  have hw2 : orderOf w = 2 := by
    obtain ⟨g, rfl⟩ := isConj_iff.mp hw
    exact (orderOf_conj_eq g t).trans ht
  have hd : w * α w ∈ C := product_mem_centralizer hfix hw2 hn
  by_cases ho : Odd (orderOf (w * α w))
  · obtain ⟨h, hh, he⟩ := fixed_conjugate hα hr hs hw2 hd ho
    exact ⟨h, hh, (hM _).mpr he⟩
  -- Move the central involution of the dihedral group into M without disturbing L.
  obtain ⟨z, hzC, hz2, hwz⟩ := even_product_involution hw2 ((α.orderOf_eq w).trans hw2)
    (Nat.not_odd_iff_even.mp ho) hd
  obtain ⟨a, ha, haM⟩ := hmove C hs z hzC hz2
  let v := a * w * a⁻¹
  let u := a * z * a⁻¹
  have hv2 : orderOf v = 2 := (orderOf_conj_eq a w).trans hw2
  have hu2 : orderOf u = 2 := (orderOf_conj_eq a z).trans hz2
  have hv : IsConj t v := hw.trans (isConj_iff.mpr ⟨a, rfl⟩)
  have hvc : v ∈ centralizer {u} :=
    mem_centralizer_singleton_iff.mpr (hwz.map (MulAut.conj a).toMonoidHom)
  have hsu : ∀ y ∈ centralizer {u}, α y ∈ centralizer {u} := by
    apply stable_centralizer_fixed
    rintro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact (hM u).mp haM
  have hvo := odd_product_in_subgroup ih hα hr ht hM hclass hmove _ (hproper u hu2) hsu hv hvc
  have haN : a ∈ normalizer (L : Set G) := centralizer_le_normalizer _ ha
  have hvN : v ∈ normalizer (L : Set G) :=
    mul_mem (mul_mem haN hn) (inv_mem haN)
  obtain ⟨b, hb, hfixed⟩ := fixed_conjugate hα hr hs hv2
    (product_mem_centralizer hfix hv2 hvN) hvo
  refine ⟨b * a, C.mul_mem hb ha, ?_⟩
  simpa only [v, mul_inv_rev, mul_assoc] using (hM _).mpr hfixed

end Fibres

end MathlibExt.GroupTheory.CoprimeAction.Internal
