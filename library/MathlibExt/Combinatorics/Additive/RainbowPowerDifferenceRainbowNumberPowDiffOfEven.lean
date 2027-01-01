/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.SetTheory.Cardinal.Finite
import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceNegation
import MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceComponents
import MathlibExt.Combinatorics.Additive.RainbowPowerDifference

/-!
# Rainbow number of `x - y = z ^ k` modulo a prime for even `k`

For a prime `p` and even `k`, the least `r ≥ 3` such that every exact `r`-coloring of `ZMod p`
has a rainbow solution of `x - y = z ^ k` is `3` when every prime factor of `p - 1` divides
`k`, and `4` otherwise (`MetaMathlibExt.rainbowNumber_powDiff_of_even`).

When the divisibility condition holds and `k > 0`, `card_powMap_components_eq_two_iff_of_even`
gives exactly two power components, so by `component_monochromatic_of_rainbowFree` every unit
has the color of `1` and an exact rainbow-free `3`-coloring would take only two values; for
`k = 0` a consecutive pair with distinct colors gives a rainbow solution directly. Otherwise the
same lemma, in the reverse direction, gives a unit outside the orbit of `1`, which yields an
exact rainbow-free `3`-coloring constant on power orbits, and merging two colors of an exact
`4`-coloring gives a rainbow solution from the zero color class. The sufficiency direction of
the rainbow-free characterization follows the proof of Theorem 5.

## References

* Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free Colorings and
  Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Theorem 7
  (`integers-2024-A105-thm-7`).
* Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free Colorings and
  Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Theorem 5
  (`integers-2024-A105-thm-5`).
* The quotient, color-merging and third-color arguments adapt the proof of
  `rainbowNumber_powDiff_of_odd` in
  `MathlibExt.Combinatorics.Additive.RainbowPowerDifferenceComponents`.
-/

namespace MetaMathlibExt

/-- For a prime `p` and a positive exponent `k`, if `a ^ k ^ m = b ^ k ^ n` for some `m` and `n`,
then `a` is zero exactly when `b` is. -/
private theorem eq_zero_iff_of_orbit {p k : ℕ} [Fact p.Prime] (hk0 : 0 < k) {a b : ZMod p}
    (h : ∃ m n : ℕ, a ^ k ^ m = b ^ k ^ n) : a = 0 ↔ b = 0 := by
  obtain ⟨m, n, h⟩ := h
  rw [← pow_eq_zero_iff (pow_ne_zero m hk0.ne'), h, pow_eq_zero_iff (pow_ne_zero n hk0.ne')]

/-- Every exact four-coloring has a rainbow solution. -/
private theorem mem_four_rainbow (p k : ℕ) [Fact p.Prime] :
    4 ∈ {r : ℕ | 3 ≤ r ∧ ∀ c : ZMod p → Fin r, Function.Surjective c →
      ∃ x y z : ZMod p, x - y = z ^ k ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z} := by
  refine ⟨by decide, fun c hc => ?_⟩
  by_contra hbad
  -- `Fin.predAbove t` merges the color of zero with the color of some other element `a`.
  obtain ⟨t, e, he, hte⟩ := (by decide : ∀ i : Fin 4, ∃ (t : Fin 3) (e : Fin 4),
    e ≠ i ∧ t.predAbove e = t.predAbove i) (c 0)
  obtain ⟨a, rfl⟩ := hc e
  refine he (congrArg c (eq_zero_of_color_eq_color_zero_of_rainbowFree_powDiff p k
    (t.predAbove ∘ c) ((Fin.predAbove_surjective t).comp hc) ?_ a hte))
  rintro x y z hsol ⟨hxy, hyz, hxz⟩
  exact hbad ⟨x, y, z, hsol, mt (congrArg _) hxy, mt (congrArg _) hyz, mt (congrArg _) hxz⟩

/-- Exact three-colorings have a rainbow solution when the exponent is zero. -/
private theorem exists_rainbow_powDiff_zero_exp (p : ℕ) (c : ZMod p → Fin 3)
    (hc : Function.Surjective c) :
    ∃ x y z : ZMod p, x - y = z ^ (0 : ℕ) ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z := by
  have hthird : ∀ a b : Fin 3, ∃ e : Fin 3, e ≠ a ∧ e ≠ b := by decide
  by_contra hbad
  have hper : Function.Periodic c 1 := fun x => by
    by_contra hx
    obtain ⟨e, he1, he0⟩ := hthird (c (x + 1)) (c x)
    obtain ⟨z, rfl⟩ := hc e
    exact hbad ⟨x + 1, x, z, by rw [add_sub_cancel_left, pow_zero], hx, he0.symm, he1.symm⟩
  obtain ⟨e, he, -⟩ := hthird (c 0) (c 0)
  obtain ⟨a, rfl⟩ := hc e
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
  exact he (by simpa using hper.int_mul_eq n)

/-- **Rainbow number of the power-difference equation modulo a prime, even exponent.** Let $p$ be
a prime and $k$ an even natural number. A coloring of $\mathbb{Z}/p\mathbb{Z}$ with $r$ colors is
exact if it uses every color, and a solution of $x - y = z^k$ in $\mathbb{Z}/p\mathbb{Z}$ is
rainbow if $x$, $y$ and $z$ receive pairwise distinct colors. Then the least $r \ge 3$ such that
every exact coloring of $\mathbb{Z}/p\mathbb{Z}$ with $r$ colors has a rainbow solution of
$x - y = z^k$ is $3$ if every prime factor of $p - 1$ divides $k$, and $4$ otherwise.

The bound $r \ge 3$ is part of the definition: a rainbow solution needs three colors, and for
$r = 0$ the condition would hold vacuously, as $\mathbb{Z}/p\mathbb{Z}$ has no coloring with no
colors.

Source: Katie Ansaldi, Gabriel Cowley, Eric Green, Kihyun Kim and JT Rapp, *Rainbow-Free
Colorings and Rainbow Numbers for x-y=z^k*, INTEGERS 24 (2024), Article A105, Theorem 7
(`integers-2024-A105-thm-7`). -/
public theorem rainbowNumber_powDiff_of_even (p k : ℕ) [Fact p.Prime] (hk : Even k) :
    ((∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∣ k) →
      sInf {r : ℕ | 3 ≤ r ∧ ∀ c : ZMod p → Fin r, Function.Surjective c →
        ∃ x y z : ZMod p, x - y = z ^ k ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z} = 3) ∧
    (¬ (∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∣ k) →
      sInf {r : ℕ | 3 ≤ r ∧ ∀ c : ZMod p → Fin r, Function.Surjective c →
        ∃ x y z : ZMod p, x - y = z ^ k ∧ c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z} = 4)
    := by
  classical
  obtain rfl | hk0 := k.eq_zero_or_pos
  · exact ⟨fun _ => IsLeast.csInf_eq
      ⟨⟨le_rfl, exists_rainbow_powDiff_zero_exp p⟩, fun r hr => hr.1⟩,
      fun h => absurd (fun q _ _ => q.dvd_zero) h⟩
  let cls : ZMod p → Quot (fun a b : ZMod p => ∃ m n : ℕ, a ^ k ^ m = b ^ k ^ n) := Quot.mk _
  -- Being zero is constant on components, so it descends to the quotient.
  have hzero {a : ZMod p} (ha : a ≠ 0) : cls a ≠ cls 0 := fun h => ha <| (congrArg
    (Quot.lift (· = 0) fun _ _ hab => propext (eq_zero_iff_of_orbit hk0 hab)) h).mpr rfl
  have hcriterion : (∀ a : ZMod p, a ≠ 0 → cls a = cls 1) ↔
      ∀ q : ℕ, q.Prime → q ∣ p - 1 → q ∣ k := by
    rw [← card_powMap_components_eq_two_iff_of_even p k hk0, Nat.card_eq_two_iff' (cls 0)]
    refine ⟨fun h => ⟨cls 1, hzero one_ne_zero, fun C hC => ?_⟩, fun ⟨C, _, hC⟩ a ha =>
      (hC _ (hzero ha)).trans (hC _ (hzero one_ne_zero)).symm⟩
    obtain ⟨a, rfl⟩ := Quot.exists_rep C
    exact h a fun ha => hC (congrArg cls ha)
  constructor
  · intro h
    refine IsLeast.csInf_eq ⟨⟨le_rfl, fun c hc => ?_⟩, fun r hr => hr.1⟩
    by_contra hbad
    have hrf (x y z : ZMod p) (hsol : x - y = z ^ k) :
        ¬ (c x ≠ c y ∧ c y ≠ c z ∧ c x ≠ c z) := fun hne => hbad ⟨x, y, z, hsol, hne⟩
    have hmono (a b : ZMod p) (hab : ∃ m n : ℕ, a ^ k ^ m = b ^ k ^ n) : c a = c b := by
      by_cases hb : b = 0
      · rw [(eq_zero_iff_of_orbit hk0 hab).mpr hb, hb]
      refine component_monochromatic_of_rainbowFree p 3 (· ^ k) c hrf b ?_ a b
        (by simpa only [pow_iterate] using hab) ⟨0, 0, rfl⟩
      intro u hu hcu
      simp only [pow_iterate] at hu
      exact hb ((eq_zero_iff_of_orbit hk0 hu).mp
        (eq_zero_of_color_eq_color_zero_of_rainbowFree_powDiff p k c hc hrf u hcu))
    have hthird : ∀ a b : Fin 3, ∃ e : Fin 3, e ≠ a ∧ e ≠ b := by decide
    obtain ⟨e, he0, he1⟩ := hthird (c 0) (c 1)
    obtain ⟨a, rfl⟩ := hc e
    exact he1 (congrArg (Quot.lift c hmono) (hcriterion.mpr h a fun ha => he0 (congrArg c ha)))
  · intro h
    refine IsLeast.csInf_eq ⟨mem_four_rainbow p k, fun r hr => hr.1.lt_of_ne ?_⟩
    rintro rfl
    -- Zero, the units in the class of one and the remaining units are the three color classes.
    obtain ⟨a, ha⟩ := not_forall.mp (mt hcriterion.mp h)
    obtain ⟨ha0, ha1⟩ := Classical.not_imp.mp ha
    let c (x : ZMod p) : Fin 3 := if x = 0 then 0 else if cls x = cls 1 then 1 else 2
    have hc : Function.Surjective c
      | 0 => ⟨0, by simp [c]⟩
      | 1 => ⟨1, by simp [c]⟩
      | 2 => ⟨a, by simp [c, ha0, ha1]⟩
    have hc0 (x : ZMod p) (hx : c x = 0) : x = 0 := by
      by_contra h0
      by_cases h1 : cls x = cls 1 <;> simp [c, h0, h1] at hx
    have hpow (x : ZMod p) : c (x ^ k) = c x := by
      have hx : cls (x ^ k) = cls x := Quot.sound ⟨0, 1, by simp⟩
      simp only [c, hx, pow_eq_zero_iff hk0.ne']
    have hneg (x : ZMod p) : c (-x) = c x := by rw [← hpow, hk.neg_pow, hpow]
    obtain ⟨x, y, z, hsol, hxy, hyz, hxz⟩ := hr.2 c hc
    have hcolor : ∀ i j l : Fin 3, i ≠ j → j ≠ l → i ≠ l → i = 0 ∨ j = 0 ∨ l = 0 := by decide
    rcases hcolor _ _ _ hxy hyz hxz with hx | hy | hz
    · rw [hc0 x hx, zero_sub] at hsol
      exact hyz (by rw [← hneg, hsol, hpow])
    · rw [hc0 y hy, sub_zero] at hsol
      exact hxz (by rw [hsol, hpow])
    · rw [hc0 z hz, zero_pow hk0.ne'] at hsol
      exact hxy (congrArg c (sub_eq_zero.mp hsol))

end MetaMathlibExt
