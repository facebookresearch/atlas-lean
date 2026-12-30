/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.FreeGroup.Center
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic

/-!
# Laws from iterated commutators of powers

Start with all `m`th powers and at each step take the commutators of
pairs of values from the preceding step. For `m > 0` every step gives
a nonidentity value in the free group on countably many generators.
Indeed, copies of a nontrivial word on disjoint sets of generators
cannot commute, since otherwise they would be powers of one word.
-/

open scoped commutatorElement

namespace MathlibExt.GroupTheory.LinearGroupFreePair

variable {G H M : Type*} [Group G] [Group H] [Monoid M] {m d : ℕ} {x : G}

/-- Values at depth `d` of a balanced tree of commutators with `m`th
powers at its leaves. -/
@[expose] public def Values (G : Type*) [Group G] (m : ℕ) : ℕ → Set G
  | 0 => Set.range fun g : G ↦ g ^ m
  | d + 1 => {z | ∃ x ∈ Values G m d, ∃ y ∈ Values G m d, ⁅x, y⁆ = z}

/-- Group homomorphisms preserve commutator values of each depth and exponent. -/
public theorem Values.map (hx : x ∈ Values G m d) (φ : G →* H) :
    φ x ∈ Values H m d := by
  induction d generalizing x with
  | zero =>
    obtain ⟨y, rfl⟩ := hx
    exact ⟨φ y, (map_pow φ y m).symm⟩
  | succ d ih =>
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    exact ⟨φ y, ih hy, φ z, ih hz, (map_commutatorElement φ _ _).symm⟩

private theorem lift_values (φ : H →* G) {a b : ℕ}
    (h : ∀ x : G, ∃ y : H, φ (y ^ b) = x ^ a)
    (hx : x ∈ Values G a d) : ∃ y ∈ Values H b d, φ y = x := by
  induction d generalizing x with
  | zero =>
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨z, hz⟩ := h y
    exact ⟨_, ⟨z, rfl⟩, hz⟩
  | succ d ih =>
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨u, hu, rfl⟩ := ih hy
    obtain ⟨v, hv, rfl⟩ := ih hz
    exact ⟨_, ⟨u, hu, v, hv, rfl⟩, map_commutatorElement φ _ _⟩

/-- The representation kills all commutator values of the given exponent and depth. -/
@[expose] public def Kills (ρ : G →* M) (m d : ℕ) : Prop :=
  ∀ x ∈ Values G m d, ρ x = 1

variable {ρ : G →* M}

/-- If two images commute, the image of their commutator is one, even
when the target is merely a monoid. -/
public theorem map_commutator_eq_one {y : G} (h : Commute (ρ x) (ρ y)) :
    ρ ⁅x, y⁆ = 1 := by
  rw [commutatorElement_def, map_mul, map_mul, map_mul, h.eq, ← map_mul, ← map_mul,
    mul_inv_cancel_right, ← map_mul, mul_inv_cancel, map_one]

/-- If a representation kills all values at one depth, it kills them at
any greater or equal depth and any multiple of the exponent. -/
public theorem Kills.mono (h : Kills ρ m d) {a e : ℕ} (ha : m ∣ a) (he : d ≤ e) :
    Kills ρ a e := by
  induction he with
  | refl =>
    intro x hx
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := lift_values (MonoidHom.id G)
      (b := m) (fun g ↦ ⟨g ^ c, by rw [mul_comm, pow_mul]; rfl⟩) hx
    exact h _ hy
  | step _ ih =>
    intro x hx
    obtain ⟨y, hy, z, _, rfl⟩ := hx
    apply map_commutator_eq_one
    rw [ih y hy]
    exact Commute.one_left _

/-- If a representation kills all values on a subgroup,
it kills all values on the whole group at the same depth after
multiplying the exponent by the index of the normal core. -/
public theorem Kills.of_subgroup {S : Subgroup G}
    (h : Kills (ρ.comp S.subtype) m d) :
    Kills ρ (S.normalCore.index * m) d := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := lift_values S.subtype (b := m)
    (fun g ↦ ⟨⟨_, S.normalCore_le (S.normalCore.pow_index_mem g)⟩,
      by rw [pow_mul]; rfl⟩) hx
  exact h _ hy

open FreeGroup

private theorem copies (x : FreeGroup ℕ) (hx : x ≠ 1) :
    ∃ p q : FreeGroup ℕ →* FreeGroup ℕ, ⁅p x, q x⁆ ≠ 1 := by
  let p := lift fun i : ℕ ↦ of (2 * i)
  let q := lift fun i : ℕ ↦ of (2 * i + 1)
  let r := lift fun i : ℕ ↦ if i % 2 = 0 then of (i / 2) else 1
  let s := lift fun i : ℕ ↦ of (i / 2)
  have hp : r.comp p = MonoidHom.id _ := by
    apply ext_hom
    intro i
    simp [r, p]
  have hq : r.comp q = 1 := by
    apply ext_hom
    intro i
    simp [r, q]
  have hs : s.comp q = MonoidHom.id _ := by
    apply ext_hom
    intro i
    simp [s, q, Nat.add_comm, Nat.add_mul_div_left]
  have hpx : r (p x) ≠ 1 := by simpa [← MonoidHom.comp_apply, hp]
  have hqx : r (q x) = 1 := by rw [← MonoidHom.comp_apply, hq]; rfl
  have hqx' : q x ≠ 1 := fun h ↦ hx (by
    change MonoidHom.id _ x = _
    rw [← hs, MonoidHom.comp_apply, h, _root_.map_one])
  refine ⟨p, q, fun h ↦ ?_⟩
  obtain ⟨z, i, j, hi, hj⟩ := IsFreeGroup.commute_iff_exists_zpow.mp
    (commutatorElement_eq_one_iff_commute.mp h)
  rw [hj, map_zpow] at hqx
  rcases IsMulTorsionFree.zpow_eq_one_iff.mp hqx with hz | rfl
  · exact hpx (by rw [hi, map_zpow, hz, one_zpow])
  · exact hqx' (hj.trans (zpow_zero _))

/-- For positive exponent there is a nontrivial value at every depth
in the free group on countably many generators. -/
public theorem Values.exists_ne_one (hm : 0 < m) (d : ℕ) :
    ∃ w ∈ Values (FreeGroup ℕ) m d, w ≠ 1 := by
  induction d with
  | zero =>
    exact ⟨_, ⟨of 0, rfl⟩, fun he ↦ of_ne_one _ ((pow_eq_one_iff_left hm.ne').mp he)⟩
  | succ d ih =>
    obtain ⟨x, hx, hne⟩ := ih
    obtain ⟨p, q, h⟩ := copies x hne
    exact ⟨_, ⟨p x, Values.map hx p, q x, Values.map hx q, rfl⟩, h⟩

/-- A faithful representation killing all values at positive exponent
yields a nontrivial group identity in countably many variables. -/
public theorem Kills.law (h : Kills ρ m d) (hm : 0 < m) (hi : Function.Injective ρ) :
    ∃ w : FreeGroup ℕ, w ≠ 1 ∧ ∀ f : ℕ → G, lift f w = 1 := by
  obtain ⟨w, hw, hn⟩ := Values.exists_ne_one hm d
  exact ⟨w, hn, fun f ↦ hi ((h _ (Values.map hw (lift f))).trans (_root_.map_one ρ).symm)⟩

end MathlibExt.GroupTheory.LinearGroupFreePair
