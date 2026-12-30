/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.HNNExtension
public import MathlibExt.GroupTheory.TwoGeneratorLaws
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic

/-!
# A group with a relation on generating pairs but no law

Count stable letters in an HNN extension. Left multiplication by a step of length one
adds one entry to the list of a normal word or removes its first entry, so the count
is a tree length. Apply `HNNExtension.commutator_sq` to the extension of the Klein four
group identifying its coordinate subgroups. To prove `KleinHNN.exists_group`, let the
extension act by switches on integer slices. Translating a switch to different slices
realizes the free generators on one copy of the countably generated free group.
-/

open scoped commutatorElement

namespace HNNExtension
open NormalWord

variable {G : Type*} [Group G] {A B : Subgroup G} (φ : A ≃* B)
    (d : TransversalPair G A B)

local notation "K" => HNNExtension G A B φ

private noncomputable def entries (x : K) := (x • (empty : NormalWord d)).toList

private theorem entries_left (g : G) (x : K) : entries φ d (of g * x) = entries φ d x := by
  simp [entries, mul_smul, of_smul_eq_smul]

private theorem same_entries {x y : K} (he : entries φ d x = entries φ d y) :
    ∃ g : G, x = of g * y := by
  let wx := x • (empty : NormalWord d)
  let wy := y • (empty : NormalWord d)
  refine ⟨wx.head * wy.head⁻¹, ?_⟩
  have h : wx = (wx.head * wy.head⁻¹) • wy := by
    apply NormalWord.ext
    · simp
    · exact he
  simpa [wx, wy] using congrArg (fun w : NormalWord d => w.prod φ) h

private theorem entries_nil {x : K} : entries φ d x = [] ↔ ∃ g : G, x = of g := by
  constructor
  · intro h
    have he : entries φ d x = entries φ d 1 := by rw [h]; simp [entries]
    simpa using same_entries φ d he
  · rintro ⟨g, rfl⟩
    simp [entries, of_smul_eq_smul]

-- Keep the new list itself in the cancellation case: this identifies any two descents.
private theorem units_entries (u : ℤˣ) (w : NormalWord d) :
    (unitsSMul φ u w).toList.length = w.toList.length + 1 ∨
      ∃ a, w.toList = a :: (unitsSMul φ u w).toList := by
  unfold unitsSMul
  split_ifs with h
  · right
    cases w using consRecOn with
    | ofGroup => simp [Cancels] at h
    | cons => simp [unitsSMulWithCancel]
  · left; simp

private theorem step_entries (g h : G) (u : ℤˣ) (x : K) :
    let y := of g * ((t : K) ^ (u : ℤ) * of h) * x
    (entries φ d y).length = (entries φ d x).length + 1 ∨
      ∃ a, entries φ d x = a :: entries φ d y := by
  simpa only [entries, mul_smul, of_smul_eq_smul, t_pow_smul_eq_unitsSMul, group_smul_toList]
    using units_entries φ d u (h • (x • (empty : NormalWord d)))

private theorem unit_form {e : K} (he : (entries φ d e).length = 1) :
    ∃ (g h : G) (u : ℤˣ), e = of g * (t ^ (u : ℤ) * of h) := by
  let w := e • (empty : NormalWord d)
  have hw : w.prod φ = e := by simp [w]
  change w.toList.length = 1 at he
  obtain ⟨⟨u, h⟩, hl⟩ := List.length_eq_one_iff.mp he
  refine ⟨w.head, h, u, hw.symm.trans ?_⟩
  simp [ReducedWord.prod, hl]

private theorem descend_entries {x : K} (hx : 0 < (entries φ d x).length) :
    ∃ e : K, (entries φ d e).length = 1 ∧ (entries φ d (e * x)).length + 1 =
      (entries φ d x).length := by
  suffices ∀ w : NormalWord d, 0 < w.toList.length → ∃ e : K, (entries φ d e).length = 1 ∧
      (entries φ d (e * w.prod φ)).length + 1 = w.toList.length by
    simpa [entries] using this (x • (empty : NormalWord d)) hx
  intro w
  cases w using consRecOn with
  | ofGroup => simp
  | cons g u w h1 h2 =>
    intro _
    refine ⟨t ^ ((-u : ℤˣ) : ℤ) * of g⁻¹, ?_, ?_⟩
    · have hs := step_entries φ d 1 g⁻¹ (-u) 1
      simpa [entries] using hs
    · rw [prod_cons, Units.val_neg, zpow_neg, map_inv]
      simp [mul_assoc, entries]

private noncomputable def tree : TreeLength K where
  len x := (entries φ d x).length
  one := by simp [entries]
  left := by
    intro a ha x
    obtain ⟨g, rfl⟩ := (entries_nil φ d).mp (List.length_eq_zero_iff.mp ha)
    rw [entries_left]
  step := by
    intro e he x
    obtain ⟨g, h, u, rfl⟩ := unit_form φ d he
    rcases step_entries φ d g h u x with hs | ⟨a, ha⟩
    · exact .inr hs
    · exact .inl (by simpa using (congrArg List.length ha).symm)
  descend := descend_entries φ d
  unique := by
    intro x e f he hf hex hfx
    have tail (s : K) (hs : (entries φ d s).length = 1)
        (hlt : (entries φ d (s * x)).length < (entries φ d x).length) :
        entries φ d (s * x) = (entries φ d x).tail := by
      obtain ⟨g, h, u, rfl⟩ := unit_form φ d hs
      rcases step_entries φ d g h u x with hs | ⟨a, ha⟩
      · omega
      · exact (congrArg List.tail ha).symm
    obtain ⟨g, hg⟩ := same_entries φ d ((tail e he hex).trans (tail f hf hfx).symm)
    apply List.length_eq_zero_iff.mpr
    apply (entries_nil φ d).mpr
    refine ⟨g, ?_⟩
    rw [← mul_assoc] at hg
    rw [mul_right_cancel hg, mul_inv_cancel_right]

private def height : K →* Multiplicative ℤ := lift 1 (Multiplicative.ofAdd 1) (by simp)

/-- In an HNN extension of a group of exponent two with more than two elements,
the commutator of any pair generating the extension has square one. -/
public theorem commutator_sq (hsq : ∀ g : G, g ^ 2 = 1)
    (hm : ∀ a : G, ∃ z : G, z ≠ 1 ∧ z ≠ a) {x y : K}
    (hgen : Subgroup.closure {x, y} = ⊤) : ⁅x, y⁆ ^ 2 = 1 := by
  obtain ⟨d⟩ := TransversalPair.nonempty G A B
  have hzero (x : K) : (tree φ d).len x = 0 ↔ ∃ g : G, x = of g :=
    List.length_eq_zero_iff.trans (entries_nil φ d)
  apply (tree φ d).commutator_sq (height φ) _ _ _ _ hgen
  · intro z hz
    obtain ⟨g, rfl⟩ := (hzero z).mp hz
    simp [height]
  · intro z hz
    obtain ⟨g, h, u, rfl⟩ := unit_form φ d hz
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [height]
  · intro z hz
    obtain ⟨g, rfl⟩ := (hzero z).mp hz
    rw [← map_pow, hsq, map_one]
  · intro a ha
    obtain ⟨g, rfl⟩ := (hzero a).mp ha
    obtain ⟨z, hz, hzg⟩ := hm g
    exact ⟨of z, (hzero _).mpr ⟨_, rfl⟩, by simpa using (of_injective φ).ne hz,
      (of_injective φ).ne hzg⟩

end HNNExtension

namespace KleinHNN

open HNNExtension Equiv

private abbrev Bit := Multiplicative (ZMod 2)
private abbrev V := Bit × Bit
private abbrev A : Subgroup V := (⊤ : Subgroup Bit).prod ⊥
private abbrev B : Subgroup V := (⊥ : Subgroup Bit).prod ⊤

private def swapAxes : A ≃* B where
  toFun x := ⟨x.val.swap, And.symm x.property⟩
  invFun x := ⟨x.val.swap, And.symm x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private abbrev K := HNNExtension V A B swapAxes
private def u : V := (Multiplicative.ofAdd 1, 1)

private theorem generate : Subgroup.closure {(of u : K), t} = ⊤ := by
  let H := Subgroup.closure {(of u : K), t}
  have hu : (of u : K) ∈ H := Subgroup.subset_closure (by simp)
  have ht : (t : K) ∈ H := Subgroup.subset_closure (by simp)
  have hv : (of u.swap : K) ∈ H := by
    have h : (of u.swap : K) = t * of u * t⁻¹ :=
      equiv_eq_conj (φ := swapAxes) ⟨u, ⟨Subgroup.mem_top _, rfl⟩⟩
    rw [h]
    exact H.mul_mem (H.mul_mem ht hu) (H.inv_mem ht)
  have hV : ∀ x : V, x = 1 ∨ x = u ∨ x = u.swap ∨ x = u * u.swap := by decide
  apply (Subgroup.eq_top_iff' H).2
  intro x
  induction x using HNNExtension.induction_on with
  | of g =>
    rcases hV g with rfl | rfl | rfl | rfl
    · rw [map_one]; exact H.one_mem
    · exact hu
    · exact hv
    · rw [map_mul]; exact H.mul_mem hu hv
  | t => exact ht
  | mul _ _ hx hy => exact H.mul_mem hx hy
  | inv _ hx => exact H.inv_mem hx

private abbrev F := FreeGroup ℕ
private abbrev State := ℤ × Bool × F

-- The bit records which of the two inverse multipliers to use on the next flip.
private def key : ℕ → F
  | 0 => 1
  | i + 1 => FreeGroup.of i

private def toggle (k : F) (c : Bit) (q : Bool × F) : Bool × F :=
  if c = 1 then q else (!q.1, (if q.1 then k else k⁻¹) * q.2)

private theorem toggle_mul (k : F) (c d : Bit) (q : Bool × F) :
    toggle k (c * d) q = toggle k c (toggle k d q) := by
  by_cases hc : c = 1
  · simp [hc, toggle]
  by_cases hd : d = 1
  · simp [hd, toggle]
  have h : ∀ c d : Bit, c ≠ 1 → d ≠ 1 → c * d = 1 := by decide
  rcases q with ⟨_ | _, g⟩ <;> simp [toggle, hc, hd, h c d hc hd]

-- The first coordinate of V acts on even slices; its translate acts on odd ones.
private def act (v : V) (q : State) : State :=
  (q.1, toggle (key (q.1 / 2).toNat) (if q.1 % 2 = 0 then v.1 else v.2) q.2)

private theorem act_one (q : State) : act 1 q = q := by simp [act, toggle]

private theorem act_mul (v w : V) (q : State) : act (v * w) q = act v (act w q) := by
  by_cases h : q.1 % 2 = 0 <;> simp [act, h, toggle_mul]

private def switches : V →* Perm State where
  toFun v :=
    { toFun := act v
      invFun := act v⁻¹
      left_inv q := by rw [← act_mul, inv_mul_cancel, act_one]
      right_inv q := by rw [← act_mul, mul_inv_cancel, act_one] }
  map_one' := Perm.ext act_one
  map_mul' v w := Perm.ext (act_mul v w)

private def shift : Perm State where
  toFun q := (q.1 + 1, q.2)
  invFun q := (q.1 - 1, q.2)
  left_inv q := by simp
  right_inv q := by simp

private def action : K →* Perm State := lift switches shift (by
  intro v
  have hv : v.val.2 = 1 := v.property.2
  apply Perm.ext
  rintro ⟨z, q⟩
  change (z + 1, (act v.val (z, q)).2) = act v.val.swap (z + 1, q)
  by_cases h : z % 2 = 0
  · have ho : (z + 1) % 2 ≠ 0 := by omega
    have he : (z + 1) / 2 = z / 2 := by omega
    simp [act, h, ho, he]
  · have he : (z + 1) % 2 = 0 := by omega
    simp [act, h, he, hv, toggle])

private theorem shift_pow (n : ℕ) (z : ℤ) (q : Bool × F) :
    (shift ^ n) (z, q) = (z + n, q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, ih]
    simp [shift, add_assoc]

private def letter (i : ℕ) : K :=
  let s := (t : K) ^ (2 * (i + 1))
  s⁻¹ * of u * s * of u

private theorem letter_apply (i : ℕ) (g : F) :
    action (letter i) (0, false, g) = (0, false, FreeGroup.of i * g) := by
  let n := 2 * (i + 1)
  have h0 : switches u (0, false, g) = (0, true, g) := by
    change act u _ = _
    simp [act, u, toggle, key, show (Multiplicative.ofAdd 1 : Bit) ≠ 1 by decide]
  have hn : switches u (0 + (n : ℤ), true, g) =
      (0 + (n : ℤ), false, FreeGroup.of i * g) := by
    change act u _ = _
    have h : (0 + (n : ℤ)) % 2 = 0 := by dsimp [n]; omega
    have hk : ((0 + (n : ℤ)) / 2).toNat = i + 1 := by dsimp [n]; omega
    simp only [act, h, ite_true, hk, key, u, toggle, show (Multiplicative.ofAdd 1 : Bit) ≠ 1 by
      decide, ite_false, Bool.not_true]
  simp only [letter, action, map_mul, map_inv, map_pow, lift_t, lift_of, Perm.mul_apply]
  rw [h0, shift_pow, hn, ← shift_pow]
  exact (shift ^ n).symm_apply_apply _

private theorem word_apply (w g : F) :
    action (FreeGroup.lift letter w) (0, false, g) = (0, false, w * g) := by
  induction w using FreeGroup.induction_on generalizing g with
  | one => simp
  | of i => rw [FreeGroup.lift_apply_of, letter_apply]
  | inv_of i ih =>
    rw [map_inv, map_inv]
    apply (action (FreeGroup.lift letter (FreeGroup.of i))).injective
    rw [ih]
    simp
  | mul x y hx hy => rw [map_mul, map_mul, Perm.mul_apply, hy, hx, mul_assoc]

/-- There is a two-generated group containing a copy of the free group on countably many
letters in which the commutator of every generating pair has square one. -/
public theorem exists_group : ∃ (G : Type) (_ : Group G),
    (∃ a b : G, Subgroup.closure {a, b} = ⊤) ∧
    (∃ f : FreeGroup ℕ →* G, Function.Injective f) ∧
    ∀ x y : G, Subgroup.closure {x, y} = ⊤ → ⁅x, y⁆ ^ 2 = 1 := by
  refine ⟨K, inferInstance, ⟨_, _, generate⟩, ⟨FreeGroup.lift letter, ?_⟩, ?_⟩
  · intro x y h
    have hw := word_apply x 1
    rw [h, word_apply] at hw
    simpa using hw.symm
  · exact fun _ _ => HNNExtension.commutator_sq swapAxes (by decide) (by decide)

end KleinHNN
