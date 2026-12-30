/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.Automorphisms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Class four, when the square of the automorphism inverts the abelianization

Let `φ` be an automorphism of a finite group `G` with `φ⁴ = 1`, such that `φ²` inverts `G / G'` and
the fixed points of `φ` in every invariant quotient of `G` have order dividing `k`. If `G` has class
at most four, the elements of the last term `γ₄(G)` have order dividing `4 k⁴`
(`class_four_power`).
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.ClassFour

open Subgroup Automorphisms
open scoped IsMulCommutative commutatorElement

universe u

variable {G : Type u} [Group G]

section Conjugation

variable (A : Subgroup G) [A.Normal] [IsMulCommutative A]

local notation "V" => Additive A

/-- Conjugation by `g` on the normal subgroup `A`, written additively. -/
private def act (g : G) : V →+ V := MonoidHom.toAdditive (MulAut.conjNormal g).toMonoidHom

omit [IsMulCommutative A] in
private theorem act_mul (g k : G) (a : V) : act A (g * k) a = act A g (act A k a) := by
  change Additive.ofMul (MulAut.conjNormal (g * k) a.toMul) = _
  rw [map_mul]
  rfl

omit [IsMulCommutative A] in
private theorem act_comm (hle : _root_.commutator G ≤ centralizer (A : Set G)) (g k : G) (a : V) :
    act A g (act A k a) = act A k (act A g a) := by
  let f : G →* MulAut A := MulAut.conjNormal
  have hc : Commute (f g) (f k) := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    have hm : ⁅g, k⁆ ∈ centralizer (A : Set G) :=
      hle (commutator_mem_commutator (mem_top g) (mem_top k))
    ext x
    change ⁅g, k⁆ * x.val * ⁅g, k⁆⁻¹ = x.val
    rw [← mem_centralizer_iff.mp hm x.val x.property, mul_inv_cancel_right]
  exact congrArg (fun e : MulAut A => Additive.ofMul (e a.toMul)) hc.eq

end Conjugation

local notation "A" => (_root_.commutator G)
local notation "B" => (⁅(_root_.commutator G), (⊤ : Subgroup G)⁆)
local notation "C" => (⁅⁅(_root_.commutator G), (⊤ : Subgroup G)⁆, (⊤ : Subgroup G)⁆)

section Pairs

variable (hz : (⊤ : Subgroup G).lowerCentralSeries 3 ≤ Subgroup.center G)

private theorem comm_inv_pair {x y : G} (hx : Commute x ⁅x, y⁆) (hy : Commute y ⁅x, y⁆) :
    ⁅x⁻¹, y⁻¹⁆ = ⁅x, y⁆ := by
  calc
    _ = (y * x)⁻¹ * ⁅x, y⁆ * (y * x) :=
      by rw [commutatorElement_def x y, commutatorElement_def]; group
    _ = _ := by rw [(hy.mul_left hx).inv_left.eq, mul_assoc, inv_mul_cancel, mul_one]

private theorem replace_pair {x y u v : G} (hx : Commute (x⁻¹ * u) v) (hy : Commute (y⁻¹ * v) x) :
    ⁅u, v⁆ = ⁅x, y⁆ := by
  have hh (s t a : G) (h : Commute (s⁻¹ * t) a) : ⁅t, a⁆ = ⁅s, a⁆ := by
    calc
      _ = ⁅s * (s⁻¹ * t), a⁆ := by simp
      _ = _ := by rw [commutatorElement_mul_left_eq_conj_mul,
        commutatorElement_eq_one_iff_commute.mpr h]; simp
  rw [hh x u v hx, ← commutatorElement_inv v x, hh y v x hy, commutatorElement_inv]

include hz in
private theorem commute_BA : B ≤ centralizer (A : Set G) := by
  rw [← commutator_eq_bot_iff_le_centralizer, commutator_comm]
  have he : ⁅C, (⊤ : Subgroup G)⁆ = ⊥ := commutator_top_right_eq_bot_iff_le_center.mpr hz
  refine commutator_commutator_eq_bot_of_rotate ?_ he
  rw [commutator_comm (⊤ : Subgroup G) B]
  exact he

end Pairs

section Calculus

variable (φ : MulAut G) (ht : ∀ x, x * φ (φ x) ∈ _root_.commutator G)
  (hz : (⊤ : Subgroup G).lowerCentralSeries 3 ≤ Subgroup.center G)

variable [IsMulCommutative (_root_.commutator G)]

local notation "V'" => Additive (_root_.commutator G)

/-- For a group `G` with abelian commutator subgroup, the map `a ↦ a - x a x⁻¹` on the commutator
subgroup, written additively. -/
private def delta (x : G) : V' →+ V' := AddMonoidHom.id _ - act A x

/-- The commutator of `x` and `y`, as an element of the commutator subgroup written additively. -/
private def c (x y : G) : V' :=
  Additive.ofMul ⟨⁅x, y⁆, commutator_mem_commutator (mem_top _) (mem_top _)⟩

private theorem val_delta (x : G) (a : V') : (delta x a).toMul.val = ⁅a.toMul.val, x⁆ := by
  change a.toMul.val / (x * a.toMul.val * x⁻¹) = ⁅a.toMul.val, x⁆
  rw [div_eq_mul_inv, commutatorElement_def]
  group

omit [IsMulCommutative (_root_.commutator G)] in
private theorem val_inj {a b : V'} (h : a.toMul.val = b.toMul.val) : a = b :=
  Additive.toMul.injective (Subtype.ext h)

omit [IsMulCommutative (_root_.commutator G)] in
private theorem c_swap (x y : G) : c x y = -c y x :=
  val_inj (commutatorElement_inv y x).symm

private theorem c_mul (x y z : G) : c (x * y) z = c x z + c y z - delta x (c y z) := by
  have he : c (x * y) z = act A x (c y z) + c x z :=
    val_inj (commutatorElement_mul_left_eq_conj_mul x y z)
  rw [he]
  change _ = c x z + c y z - (c y z - act A x (c y z))
  abel

private theorem delta_mul (x y : G) (a : V') : delta (x * y) a = delta x a + delta y a - delta x
    (delta y a) := by
  have hs (g : G) (v : V') : delta g v = v - act A g v := rfl
  simp only [hs, act_mul, map_sub]
  abel

private theorem delta_comm (x y : G) (a : V') : delta x (delta y a) = delta y (delta x a) := by
  have hs (g : G) (v : V') : delta g v = v - act A g v := rfl
  simp only [hs, map_sub]
  rw [act_comm A (le_centralizer_iff_isMulCommutative.mpr inferInstance) x y]
  abel

private theorem jacobi (x y z : G) : delta x (c y z) + delta z (c x y) + delta y (c z x) = 0 := by
  have he : c (x * y) z + c (z * x) y + c (y * z) x = 0 :=
    val_inj (commutatorElement_mul_left_mul x y z)
  rw [c_mul, c_mul, c_mul, c_swap x z, c_swap z y, c_swap y x] at he
  -- Collect the three differences without rewriting the other variables.
  have h : 0 = -(delta x (c y z) + delta z (c x y) + delta y (c z x)) := by
    rw [← he]
    abel
  exact neg_eq_zero.mp h.symm

private def q (x y z t : G) := delta t (delta z (c x y))

private theorem q_jacobi (x y z t : G) : q x y z t + q y z x t + q z x y t = 0 := by
  unfold q
  rw [add_comm (delta t (delta z (c x y))), ← map_add, ← map_add, jacobi, map_zero]

private theorem q_swap (x y z t : G) : q x y z t = -q y x z t := by
  unfold q
  rw [c_swap, map_neg, map_neg]

private theorem q_symm (x y z t : G) : q x y z t = q x y t z := delta_comm _ _ _

include hz in
private theorem delta2_zero {a : V'} (ha : a.toMul.val ∈ B) (x y : G) : delta x
    (delta y a) = 0 := by
  apply val_inj
  rw [val_delta, val_delta]
  have hcen : ⁅a.toMul.val, y⁆ ∈ Subgroup.center G := hz (commutator_mem_commutator ha (mem_top _))
  exact commutatorElement_eq_one_iff_commute.mpr (Subgroup.mem_center_iff.mp hcen x).symm

include hz in
private theorem delta3_zero (a : V') (x y z : G) : delta x (delta y (delta z a)) = 0 := by
  apply delta2_zero hz
  rw [val_delta]
  exact commutator_mem_commutator a.toMul.property (mem_top _)

include hz in
private theorem q_mul (x y w z t : G) : q (x * y) w z t = q x w z t + q y w z t := by
  unfold q
  rw [c_mul, map_sub, map_add, map_sub, map_add, delta3_zero hz, sub_zero]

include hz in
private theorem q_mul3 (x y z w t : G) : q x y (z * w) t = q x y z t + q x y w t := by
  unfold q
  rw [delta_mul, map_sub, map_add, delta3_zero hz, sub_zero]

include hz ht in
private theorem q_square (x y z t : G) : q (φ (φ x)) y z t = -q x y z t := by
  have he : q (x * φ (φ x)) y z t = 0 := by
    unfold q
    exact delta2_zero hz (a := c _ _) (commutator_mem_commutator (ht x) (mem_top y)) _ _
  rw [q_mul hz] at he
  exact eq_neg_of_add_eq_zero_right he

include hz ht in
private theorem q_square3 (x y z t : G) : q x y (φ (φ z)) t = -q x y z t := by
  have he : q x y (z * φ (φ z)) t = 0 := by
    have hc : delta (z * φ (φ z)) (c x y) = 0 := by
      apply val_inj
      rw [val_delta]
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (setLike_mul_comm (c x y).toMul.property (ht z))
    unfold q
    rw [hc, map_zero]
  rw [q_mul3 hz] at he
  exact eq_neg_of_add_eq_zero_right he

end Calculus

section Signs

variable {S : Type*}

/-- For surjective `j` and an abelian-group-valued function satisfying the sign identities `h1`,
`h3`, `h12` and the cyclic identity `hj`, twice `f (j x) y z t` equals twice `f x y (j z) t`. -/
private theorem sign_shift {E : Type*} [AddCommGroup E] (f : S → S → S → S → E)
    (j : S → S) (sur : Function.Surjective j)
    (h1 : ∀ x y z t, f (j (j x)) y z t = -f x y z t)
    (h3 : ∀ x y z t, f x y (j (j z)) t = -f x y z t)
    (h12 : ∀ x y z t, f (j x) (j y) z t = -f x y z t)
    (hj : ∀ x y z t, f x y z t + f y z x t + f z x y t = 0) (x y z t : S) :
    (2 : ℕ) • f (j x) y z t = (2 : ℕ) • f x y (j z) t := by
  have hs1 (a b u : S) : f (j a) b u t = f a (j b) u t := by
    have h := h12 (j a) b u t
    rw [h1, neg_inj] at h
    exact h.symm
  let d (a b u : S) := f (j a) b u t - f a b (j u) t
  have hcyc (a b u : S) : d a b u = d b u a := by
    have he (a b u : S) : d a b u = f (j a) b u t + f (j b) u a t + f (j u) a b t := by
      have h := hj a b (j u) t
      rw [← hs1 b] at h
      change _ - _ = _
      calc
        _ = f (j a) b u t - f a b (j u) t + 0 := by rw [add_zero]
        _ = _ := by rw [← h]; abel
    rw [he, he b u a]; abel
  have hd (a b u : S) : d (j a) b u = d a (j b) u := by
    unfold d
    rw [h1, h12, hs1]
  have ht (a b u : S) : (2 : ℕ) • f (j a) b u t = (2 : ℕ) • f a b (j u) t := by
    obtain ⟨u, rfl⟩ := sur u
    have he : d (j a) b u = d a b (j u) := by
      rw [hd, hcyc, hd, ← hcyc a]
    have hneg : d (j a) b u = - d a b (j u) := by unfold d; rw [h1, h3]; abel
    rw [he] at hneg
    rw [← sub_eq_zero, ← smul_sub, two_nsmul]
    exact eq_neg_iff_add_eq_zero.mp hneg
  exact ht x y z

private theorem sign_calculus {E : Type*} [AddCommGroup E] (f : S → S → S → S → E)
    (j : S → S) (sur : Function.Surjective j)
    (h1 : ∀ x y z t, f (j (j x)) y z t = -f x y z t)
    (h3 : ∀ x y z t, f x y (j (j z)) t = -f x y z t)
    (h12 : ∀ x y z t, f (j x) (j y) z t = -f x y z t)
    (h34 : ∀ x y z t, f x y (j z) (j t) = f x y z t)
    (hj : ∀ x y z t, f x y z t + f y z x t + f z x y t = 0)
    (hs : ∀ x y z t, f x y z t = f x y t z) (x y z t : S) :
    (4 : ℕ) • f x y z t = 0 := by
  have eq13 := sign_shift f j sur h1 h3 h12 hj x y
  obtain ⟨z, rfl⟩ := sur z
  have hneg : (2 : ℕ) • f x y (j z) t = -((2 : ℕ) • f x y (j z) t) := by
    have h := h34 x y z (j t)
    rw [hs x y (j z), h3, hs x y t] at h
    calc
      _ = (2 : ℕ) • f (j x) y z t := (eq13 z t).symm
      _ = (2 : ℕ) • f (j x) y t z := by rw [hs]
      _ = (2 : ℕ) • f x y (j t) z := eq13 t z
      _ = _ := by rw [hs x y (j t), ← h, smul_neg]
  rw [show (4 : ℕ) = 2 * 2 by rfl, mul_smul, two_nsmul]
  exact eq_neg_iff_add_eq_zero.mp hneg

end Signs

variable [Finite G]

/-- An automorphism `φ` of a finite group with `φ⁴ = 1` induces an automorphism with fourth power
one and no more fixed points on the quotient by an invariant normal subgroup. -/
theorem quotient_action (φ : MulAut G) (h4 : ∀ x, φ (φ (φ (φ x))) = x)
    (N : Subgroup G) [N.Normal] (hs : ∀ x ∈ N, φ x ∈ N) :
    ∃ ψ : MulAut (G ⧸ N), (∀ x, ψ (QuotientGroup.mk' N x) = QuotientGroup.mk' N (φ x)) ∧
      (∀ x, ψ (ψ (ψ (ψ x))) = x) ∧
      Nat.card {z : G ⧸ N // ψ z = z} ≤ Nat.card {x : G // φ x = x} := by
  refine ⟨quotientAut φ N hs, fun _ => rfl, fun z => ?_, card_fixed_quotient_le φ N hs⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
  simp only [quotientAut_mk, h4]

/-- For every finite group `P` with an automorphism `β` and a surjective homomorphism `f : G → P`
such that `β (f x) = f (φ x)`, every fixed point `y` of `β` satisfies `y ^ k = 1`. -/
def Killed (φ : MulAut G) (k : ℕ) :=
  ∀ (P : Type u) [Group P] [Finite P] (β : MulAut P) (f : G →* P),
    Function.Surjective f → (∀ x, β (f x) = f (φ x)) → ∀ y, β y = y → y ^ k = 1

omit [Finite G] in
/-- If `Killed φ k` holds, so does `Killed β k`, for an automorphism `β` of a group `P` with a
surjective homomorphism `f : G → P` such that `β (f x) = f (φ x)`. -/
theorem killed_image {P : Type u} [Group P] {φ : MulAut G} {k : ℕ} (hk : Killed φ k)
    (β : MulAut P) (f : G →* P) (hf : Function.Surjective f)
    (he : ∀ x, β (f x) = f (φ x)) : Killed β k := by
  intro L _ _ ψ g hg h x hx
  exact hk L ψ (g.comp f) (hg.comp hf) (fun a => by simp only [MonoidHom.comp_apply, h, he]) x hx

private theorem killed_fixed {φ : MulAut G} {k : ℕ} (hk : Killed φ k) {a : G} (ha : φ a = a) :
    a ^ k = 1 :=
  hk G φ (MonoidHom.id _) Function.surjective_id (fun _ => rfl) a ha

/-- An automorphism of a finite group has at most as many fixed points on a finite equivariant
surjective image as on the group. -/
theorem fixed_image_le {P : Type u} [Group P] [Finite P] (φ : MulAut G) (β : MulAut P)
    (f : G →* P) (hf : Function.Surjective f) (he : ∀ x, β (f x) = f (φ x)) :
    Nat.card {x : P // β x = x} ≤ Nat.card {x : G // φ x = x} := by
  have hs : ∀ x ∈ f.ker, φ x ∈ f.ker := fun x hx => by
    rw [MonoidHom.mem_ker, ← he, show f x = 1 from hx, map_one]
  let e := QuotientGroup.quotientKerEquivOfSurjective f hf
  have hee : ∀ z, e (quotientAut φ f.ker hs z) = β (e z) := fun z => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective z
    exact (he x).symm
  refine le_trans ?_ (card_fixed_quotient_le φ f.ker hs)
  refine Nat.card_le_card_of_injective (fun x : {x : P // β x = x} =>
    (⟨e.symm x.1, e.injective (by rw [hee, e.apply_symm_apply, x.2])⟩ :
      {z : G ⧸ f.ker // quotientAut φ f.ker hs z = z})) fun x y h => ?_
  exact Subtype.ext (e.symm.injective (congrArg
    (fun u : {z : G ⧸ f.ker // quotientAut φ f.ker hs z = z} => u.1) h))

variable (φ : MulAut G) {k : ℕ} (hk : Killed φ k)
  (h4 : ∀ x, φ (φ (φ (φ x))) = x) (ht : ∀ x, x * φ (φ x) ∈ _root_.commutator G)
  (hz : (⊤ : Subgroup G).lowerCentralSeries 3 ≤ Subgroup.center G)

include ht h4 hk in
private theorem weak_inverse {a : G} (ha : a ∈ A) : a ^ k * (φ a) ^ k ∈ B := by
  let π := QuotientGroup.mk' B
  have hs : ∀ x ∈ B, φ x ∈ B :=
    characteristic_iff_le_comap.mp (inferInstance : (B).Characteristic) φ
  obtain ⟨ψ, he, _, _⟩ := quotient_action φ h4 B hs
  have hcent (x : G) (hx : x ∈ A) (y : G) : Commute (π x) (π y) := by
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (commutator_mem_commutator hx (mem_top y))
  have hta (x : G) (hx : x ∈ A) : π (φ (φ x)) = π x := by
    induction hx using Subgroup.closure_induction with
    | mem t ht' =>
      obtain ⟨u, _, v, _, rfl⟩ := ht'
      rw [map_commutatorElement, map_commutatorElement, map_commutatorElement,
        map_commutatorElement]
      have hc : ∀ w : G, Commute ⁅π u, π v⁆ (π w) := by
        rw [← map_commutatorElement]
        exact hcent _ (commutator_mem_commutator (mem_top _) (mem_top _))
      refine (replace_pair (x := (π u)⁻¹) (y := (π v)⁻¹) ?_ ?_).trans
        (comm_inv_pair (hc u).symm (hc v).symm)
      · rw [inv_inv, ← map_mul]
        exact hcent _ (ht u) _
      · rw [inv_inv, ← map_mul]
        exact (hcent _ (ht v) _).inv_right
    | one => simp
    | mul x y _ _ hi hj => rw [map_mul, map_mul, map_mul, hi, hj, map_mul]
    | inv x _ hi => rw [map_inv, map_inv, map_inv, hi, map_inv]
  have hfix : ψ (π a * π (φ a)) = π a * π (φ a) := by
    rw [map_mul, he, he, hta _ ha, (hcent _ ha _).eq]
  apply (QuotientGroup.eq_one_iff _).mp
  change π _ = 1
  rw [map_mul, map_pow, map_pow, ← (hcent _ ha _).mul_pow]
  exact hk _ ψ π (QuotientGroup.mk'_surjective _) he _ hfix

include ht h4 hk hz in
private theorem double_derived {z : G} (hz' : z ∈ ⁅A, A⁆) : z ^ (k * k * k) = 1 := by
  have hbc := commute_BA hz
  have hc (u : G) (hu : u ∈ B) (v : G) (hv : v ∈ A) : Commute u v :=
    (mem_centralizer_iff.mp (hbc hu) _ hv).symm
  have hdd : ⁅A, A⁆ ≤ B := commutator_mono le_rfl le_top
  induction hz' using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨x, hx, y, hy, rfl⟩ := ha
    have hxy : ⁅x, y⁆ ∈ B := commutator_mem_commutator hx (mem_top _)
    have hxyk : ⁅x ^ k, y⁆ ∈ B := commutator_mem_commutator ((A).pow_mem hx k) (mem_top _)
    have hpow : ⁅x, y⁆ ^ (k * k) = ⁅x ^ k, y ^ k⁆ := by
      rw [pow_mul, (hc _ hxy _ hx).symm.commutatorElement_pow_left,
        (hc _ hxyk _ hy).symm.commutatorElement_pow_right]
    rw [pow_mul _ (k * k), hpow]
    apply killed_fixed hk
    have hbk : ⁅x ^ k, y ^ k⁆ ∈ B := commutator_mem_commutator ((A).pow_mem hx k) (mem_top _)
    have hfy : φ y ∈ A := characteristic_iff_le_comap.mp (inferInstance : (A).Characteristic) φ hy
    rw [map_commutatorElement, map_pow, map_pow]
    refine (replace_pair (x := (x ^ k)⁻¹) (y := (y ^ k)⁻¹) ?_ ?_).trans
      (comm_inv_pair (hc _ hbk _ ((A).pow_mem hx k)).symm (hc _ hbk _ ((A).pow_mem hy k)).symm)
    · rw [inv_inv]
      exact hc _ (weak_inverse φ hk h4 ht hx) _ ((A).pow_mem hfy k)
    · rw [inv_inv]
      exact hc _ (weak_inverse φ hk h4 ht hy) _ ((A).inv_mem ((A).pow_mem hx k))
  | one => simp
  | mul x y hx hy h1 h2 =>
    have hcom : Commute x y := hc x (hdd hx) y (Subgroup.commutator_le_left _ _ hy)
    rw [hcom.mul_pow, h1, h2, one_mul]
  | inv x _ h => rw [inv_pow, h, inv_one]

section
variable [IsMulCommutative (_root_.commutator G)]

local notation "V'" => Additive (_root_.commutator G)

include ht h4 hk hz in
private theorem scaled_pair (x y z t : G) : k • q (φ x) (φ y) z t = -(k • q x y z t) := by
  have hm : (k • (c x y + c (φ x) (φ y))).toMul.val ∈ B := by
    rw [smul_add]
    change ⁅x, y⁆ ^ k * ⁅φ x, φ y⁆ ^ k ∈ B
    rw [← map_commutatorElement]
    exact weak_inverse φ hk h4 ht (commutator_mem_commutator (mem_top x) (mem_top y))
  have he := delta2_zero hz hm t z
  rw [map_nsmul, map_nsmul, map_add, map_add, smul_add] at he
  exact eq_neg_of_add_eq_zero_right he

include ht h4 hk hz in
private theorem scaled_second_pair (x y z t : G) : k • q x y (φ z) (φ t) = k • q x y z t := by
  have hmap (a b u v : G) : φ (q a b u v).toMul.val = (q (φ a) (φ b) (φ u) (φ v)).toMul.val := by
    unfold q
    simp only [val_delta, map_commutatorElement]
    change ⁅⁅φ ⁅a, b⁆, φ u⁆, φ v⁆ = ⁅⁅⁅φ a, φ b⁆, φ u⁆, φ v⁆
    rw [map_commutatorElement]
  have hsq : φ (φ (q x y z t).toMul.val) = (q x y z t).toMul.val := by
    rw [hmap, hmap, q_square φ ht hz, q_swap x (φ (φ y)), q_square φ ht hz,
      q_swap y x, q_square3 φ ht hz, q_symm x y z, q_square3 φ ht hz, q_symm]
    simp only [neg_neg]
  have hf : φ ((q x y z t).toMul.val * φ (q x y z t).toMul.val) =
      (q x y z t).toMul.val * φ (q x y z t).toMul.val := by
    rw [map_mul, hsq, hmap]
    exact setLike_mul_comm (q (φ x) (φ y) (φ z) (φ t)).toMul.property (q x y z t).toMul.property
  have hzero : k • (q x y z t + q (φ x) (φ y) (φ z) (φ t)) = 0 := by
    apply val_inj
    change ((q x y z t).toMul.val * (q (φ x) (φ y) (φ z) (φ t)).toMul.val) ^ k = 1
    rw [← hmap]
    exact killed_fixed hk hf
  rw [smul_add, scaled_pair φ hk h4 ht hz, ← sub_eq_add_neg, sub_eq_zero] at hzero
  exact hzero.symm

include ht h4 hk hz in
private theorem metabelian_power {a : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries 3) : a ^
    (4 * k) = 1 := by
  have hq (x y z t : G) : (4 * k) • q x y z t = 0 := by
    rw [mul_smul]
    refine sign_calculus (fun p b u v => k • q p b u v) φ φ.surjective
      ?_ ?_ (scaled_pair φ hk h4 ht hz) (scaled_second_pair φ hk h4 ht hz) ?_ ?_ x y z t
    · intro p b u v
      rw [q_square φ ht hz, smul_neg]
    · intro p b u v
      rw [q_square3 φ ht hz, smul_neg]
    · intro p b u v
      rw [← smul_add, ← smul_add, q_jacobi, smul_zero]
    · intro p b u v
      rw [q_symm]
  let L := AddSubgroup.toSubgroup' (((4 * k) • AddMonoidHom.id V').ker)
  let E := L.map (A).subtype
  have hle : (⊤ : Subgroup G).lowerCentralSeries 3 ≤ E := by
    change ⁅B, (⊤ : Subgroup G)⁆ ≤ E
    rw [commutator_le]
    intro b hb t _
    let P := ((4 * k) • delta t).ker
    have hB : B ≤ (AddSubgroup.toSubgroup' P).map (A).subtype := by
      rw [commutator_le]
      intro u hu z _
      let F := ((4 * k) • ((delta t).comp (delta z))).ker
      have hA : A ≤ (AddSubgroup.toSubgroup' F).map (A).subtype := by
        apply Subgroup.commutator_le.mpr
        intro x _ y _
        exact ⟨(c x y).toMul, hq x y z t, rfl⟩
      obtain ⟨w, hw, rfl⟩ := hA hu
      exact ⟨(delta z (Additive.ofMul w)).toMul, hw, val_delta _ _⟩
    obtain ⟨v, hv, rfl⟩ := hB hb
    exact ⟨(delta t (Additive.ofMul v)).toMul, hv, val_delta _ _⟩
  obtain ⟨u, hu, rfl⟩ := hle ha
  exact congrArg (fun z : V' => z.toMul.val) (show (4 * k) • Additive.ofMul u = 0 from hu)

end

include ht h4 hk hz in
/-- **Class four.** Let `G` be finite of class at most four. Suppose `φ⁴ = 1`, `φ²` inverts `G /
[G,G]` and every fixed point in every finite equivariant surjective image of `G` has order
dividing `k` (`Killed φ k`). Then every element of `γ₄(G)` has order dividing `4 * k ^ 4`. -/
theorem class_four_power {a : G} (ha : a ∈ (⊤ : Subgroup G).lowerCentralSeries 3) :
    a ^ ((4 * k) * (k * k * k)) = 1 := by
  let N := Subgroup.derivedSeries G 2
  let π := QuotientGroup.mk' N
  have hs : ∀ x ∈ N, φ x ∈ N := characteristic_iff_le_comap.mp (inferInstance : N.Characteristic) φ
  obtain ⟨ψ, he, hψ, _⟩ := quotient_action φ h4 N hs
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have hx (j : ℕ) : ((⊤ : Subgroup G).lowerCentralSeries j).map π =
      (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries j := by
    rw [map_lowerCentralSeries, map_top_of_surjective _ hπ]
  have ht' (y : G ⧸ N) : y * ψ (ψ y) ∈ _root_.commutator (G ⧸ N) := by
    obtain ⟨x, rfl⟩ := hπ y
    rw [he, he, ← map_mul, ← top_lowerCentralSeries_one, ← hx]
    exact ⟨_, ht x, rfl⟩
  have hz' : (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries 3 ≤ center (G ⧸ N) := by
    rw [← commutator_top_right_eq_bot_iff_le_center, ← lowerCentralSeries_succ, ← hx,
      Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk', lowerCentralSeries_succ,
      commutator_top_right_eq_bot_iff_le_center.mpr hz]
    exact bot_le
  have hcomm : IsMulCommutative (_root_.commutator (G ⧸ N)) := by
    rw [← Subgroup.commutator_self_eq_bot_iff]
    change Subgroup.derivedSeries (G ⧸ N) 2 = ⊥
    rw [← Subgroup.map_derivedSeries_eq hπ 2, Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
  have hm : a ^ (4 * k) ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change π _ = 1
    rw [map_pow]
    apply metabelian_power ψ (killed_image hk ψ π hπ he) hψ ht' hz'
    rw [← hx]
    exact ⟨_, ha, rfl⟩
  rw [pow_mul]
  exact double_derived φ hk h4 ht hz hm

end MathlibExt.GroupTheory.OrderFourAutomorphism.Internal.ClassFour
