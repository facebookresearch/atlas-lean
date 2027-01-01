/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Alternating signs on left-right translation orbits

For $h$ of odd order and $g$ of even order, left-right translation by $(h,g)$
has only even cycles. Ordering the two parity classes in each orbit selects an alternating sign.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

private theorem alternating_colour {X : Type*} [Finite X] (T : Equiv.Perm X)
    (hp : ∀ (x : X) (n : ℕ), (T ^ n) x = x → Even n) :
    ∃ c : X → Bool, ∀ x, c (T x) = !(c x) := by
  classical
  let s := Equiv.Perm.SameCycle.setoid (T ^ 2)
  let enum : Fintype (Quotient s) := Fintype.ofFinite _
  let f := (Fintype.equivFin (Quotient s)).toEmbedding
  let q (x : X) := f (Quotient.mk s x)
  have ht (x : X) : q (T (T x)) = q x := by
    apply congrArg f
    apply Quotient.sound
    exact (((Equiv.Perm.SameCycle.refl (T ^ 2) x).apply_left) :
      (T ^ 2).SameCycle ((T ^ 2) x) x)
  have hn (x : X) : q x ≠ q (T x) := by
    intro h
    have hr : (T ^ 2).SameCycle (T x) x := (Quotient.exact (f.injective h)).symm
    obtain ⟨k, hk⟩ := hr.exists_nat_pow_eq
    have hperiod : (T ^ (2 * k + 1)) x = x := by
      simpa only [pow_succ, pow_mul, Equiv.Perm.mul_apply] using hk
    obtain ⟨m, hm⟩ := hp x _ hperiod
    omega
  refine ⟨fun x ↦ decide (q x < q (T x)), fun x ↦ ?_⟩
  change decide (q (T x) < q (T (T x))) = !decide (q x < q (T x))
  rw [ht]
  by_cases h : q x < q (T x)
  · simp [h, h.not_gt]
  · simp [h, lt_of_le_of_ne (le_of_not_gt h) (hn x).symm]

/-- **Alternating signs for left-right translation.** Let $h,g$ belong to a finite group $G$, with
$h$ of odd order and $g$ of even order. There is a two-colouring of $G$ such that $x$ and $hxg$
have opposite colours for every $x$. The identity is allowed for $h$. The construction is derived
here for the comparison of odd and even columns of ordinary characters.

Source: [T. Breuer, *Blocks of Character Tables* (§3.2, modular setup)][breuerCTBlocks]. -/
public theorem alternating_colour_of_odd_even {G : Type*} [Group G] [Finite G] {h g : G}
    (hh : Odd (orderOf h)) (hg : Even (orderOf g)) :
    ∃ c : G → Bool, ∀ x, c (h * x * g) = !(c x) := by
  let T := (Equiv.mulLeft h).trans (Equiv.mulRight g)
  apply alternating_colour T
  intro x n hn
  have hpow (m : ℕ) : (T ^ m) x = h ^ m * x * g ^ m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ' T, Equiv.Perm.mul_apply, ih]
      change h * (h ^ m * x * g ^ m) * g = _
      rw [pow_succ' h, pow_succ g]
      simp only [mul_assoc]
  have hfix : (T ^ (n * orderOf h)) x = x := by
    rw [pow_mul]
    exact Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hn _
  have hkill : g ^ (n * orderOf h) = 1 := by
    rw [hpow, Nat.mul_comm n, pow_mul, pow_orderOf_eq_one, one_pow, one_mul] at hfix
    simpa only [mul_eq_left, Nat.mul_comm (orderOf h)] using hfix
  have hd := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hg).trans (orderOf_dvd_of_pow_eq_one hkill))
  exact (Nat.even_mul.mp hd).resolve_right (Nat.not_even_iff_odd.mpr hh)

/-- **Alternating signs off an invariant set.** Let a permutation $T$ of a finite set $X$ preserve
$S\subseteq X$ in both directions. If every return time outside $S$ is even, there is a
two-colouring changing at every step outside $S$. It is unconstrained on $S$, which may be
empty or all of $X$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§13, relative trace in the proof of Theorem 13.11)][dade1971simple]. -/
public theorem alternating_colour_off {X : Type*} [Finite X] (T : Equiv.Perm X) (S : Set X)
    (hs : ∀ x, T x ∈ S ↔ x ∈ S) (hp : ∀ x ∉ S, ∀ n : ℕ, (T ^ n) x = x → Even n) :
    ∃ c : X → Bool, ∀ x ∉ S, c (T x) = !(c x) := by
  classical
  let U := T.subtypePerm (p := fun x ↦ x ∉ S) (fun x ↦ (hs x).not)
  obtain ⟨c, hc⟩ := alternating_colour U (fun x n hn ↦ hp x x.property n (by
    simpa only [U, Equiv.Perm.subtypePerm_pow, Equiv.Perm.subtypePerm_apply] using
      congrArg Subtype.val hn))
  refine ⟨fun x ↦ if hx : x ∈ S then false else c ⟨x, hx⟩, fun x hx ↦ ?_⟩
  simp only [dite_eq_right hx, dite_eq_right (fun h ↦ hx ((hs _).mp h))]
  simpa only [U, Equiv.Perm.subtypePerm_apply] using hc ⟨x, hx⟩

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
