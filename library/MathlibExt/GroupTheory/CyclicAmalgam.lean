/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.PushoutI
import Mathlib.Data.Int.Cast.Lemmas

/-!
# A cyclic amalgam with one defining relation

Agreement on the generator of the amalgamating group is exactly the equation between the two
powers. We use the two universal properties to construct inverse maps and check them on the
factor generators.
-/

open Multiplicative Monoid

namespace Monoid.PushoutI

/-- **A presentation of an amalgam of two infinite cyclic groups.**
Let $m,n$ be positive integers. In two copies of the infinite cyclic group, identify the $m$-th
power of the first generator with the $n$-th power of the second. The two maps from the common
infinite cyclic group are injective, and the amalgam has presentation
$\langle a,b\mid a^m=b^n\rangle$ with these factor generators. Here `false` labels $a$ and
`true` labels $b$, and the generator of each copy of the integers is `ofAdd 1`.

See also A. Hatcher, Algebraic Topology, Cambridge University Press (2002) (not read; unverified).
This formalization makes no claim of independence or priority. -/
public theorem exists_mulEquiv_presentedGroup_of_cyclic {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    let φ : Bool → Multiplicative ℤ →* Multiplicative ℤ :=
      fun i => powMonoidHom (if i then n else m)
    let R : Set (FreeGroup Bool) := {FreeGroup.of false ^ m * (FreeGroup.of true ^ n)⁻¹}
    (∀ i, Function.Injective (φ i)) ∧
      ∃ e : PushoutI φ ≃* PresentedGroup R,
        ∀ i : Bool, e (of i (ofAdd 1)) = PresentedGroup.of i := by
  intro φ R
  refine ⟨fun i => ?_, ?_⟩
  · cases i
    · exact pow_left_injective hm.ne'
    · exact pow_left_injective hn.ne'
  let x : Bool → PresentedGroup R := PresentedGroup.of
  let y : Bool → PushoutI φ := fun i => of i (ofAdd 1)
  have hx : x false ^ m = x true ^ n := by
    have h := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := R)
      (x := FreeGroup.of false ^ m) (y := FreeGroup.of true ^ n) (Set.mem_singleton _)
    rwa [map_pow, map_pow] at h
  have hy : y false ^ m = y true ^ n := by
    dsimp only [y]
    rw [← map_pow (of (φ := φ) false), ← map_pow (of (φ := φ) true)]
    exact (of_apply_eq_base φ false (ofAdd 1)).trans (of_apply_eq_base φ true (ofAdd 1)).symm
  let f (i : Bool) := zpowersHom _ (x i)
  have hf (i : Bool) : (f i).comp (φ i) = (f false).comp (φ false) := by
    cases i
    · rfl
    · apply MonoidHom.ext_mint
      change f true (ofAdd 1 ^ n) = f false (ofAdd 1 ^ m)
      simpa only [map_pow, f, zpowersHom_apply, toAdd_ofAdd, zpow_one] using hx.symm
  let p : PushoutI φ →* PresentedGroup R := lift f _ hf
  have hp (i : Bool) : p (y i) = x i := by
    simp only [p, y, lift_of, f, zpowersHom_apply, toAdd_ofAdd, zpow_one]
  have hr : ∀ r ∈ R, FreeGroup.lift y r = 1 := by
    rintro _ rfl
    rw [map_mul, map_inv, map_pow, map_pow, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of,
      hy, mul_inv_cancel]
  let q : PresentedGroup R →* PushoutI φ := PresentedGroup.toGroup hr
  have hq (i : Bool) : q (x i) = y i := PresentedGroup.toGroup.of hr
  have hqp : q.comp p = MonoidHom.id _ := by
    apply hom_ext_nonempty
    intro i
    apply MonoidHom.ext_mint
    exact (congrArg q (hp i)).trans (hq i)
  have hpq : p.comp q = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    exact (congrArg p (hq i)).trans (hp i)
  exact ⟨p.toMulEquiv q hqp hpq, hp⟩

end Monoid.PushoutI
