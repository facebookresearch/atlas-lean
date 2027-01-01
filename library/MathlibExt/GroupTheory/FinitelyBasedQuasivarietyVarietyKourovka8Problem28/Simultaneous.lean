/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FinitelyBasedQuasivarietyVarietyKourovka8Problem28.Affine
public import MathlibExt.GroupTheory.FinitelyBasedQuasivarietyVarietyKourovka8Problem28.Rigidity

/-!
# Simultaneous tests of a substituted implication

Suppose the original comparison passes every class test for every projected
assignment. Replacing `t` by `t s²` preserves this property. If the modified
comparison fails on a prime cycle of length greater than three, the surviving
label and nonzero folded translation persist on a coset of shifts. The modified
comparison passes every sufficiently large prime cycle test, with one bound
for all assignments.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.QuasivarietyTests

open LaurentPolynomial

attribute [local instance] cycleChar

/-- A projected comparison. If some label represented by a lamp survives in
the vector of `u`, the two displacements of the translation of `a` must give
equal test values. -/
def Pass (f : Test) (ρ : Assignment) (u a s t : Word) : Prop :=
  (∃ i : Lamp, labels (ρ u).v (fold 3 i) ≠ 0) →
    f.val (diff (ρ s).g.d (ρ a).g.c) = f.val (diff (ρ t).g.d (ρ a).g.c)

private theorem diff_zero (p : ℕ) (d : ℤ) (x : Lamp) :
    fold p (diff d x) = 0 ↔ fold p (T d) * fold p x = fold p x := by
  rw [diff, map_mul, map_add, map_one, add_mul, one_mul,
    add_eq_zero_iff_neg_eq, CharTwo.neg_eq, eq_comm]

-- A nonzero residue generates every shift on the prime cycle.
private theorem fixed_all {p : ℕ} (hp : p.Prime) {d : ℤ} (hd : ¬ (p : ℤ) ∣ d)
    {x : Cycle p} (hx : fold p (T d) * x = x) (e : ℤ) : fold p (T e) * x = x := by
  let : Fact p.Prime := ⟨hp⟩
  have hn : (d : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd
  let n := ((e : ZMod p) / d).val
  have he : fold p (T d) ^ n = fold p (T e) := by
    rw [← map_pow, T_pow, fold_T, fold_T, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_zmod_val, div_mul_cancel₀ _ hn]
  rw [← he]
  suffices ∀ m : ℕ, fold p (T d) ^ m * x = x from this n
  intro m
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_assoc, hx, ih]

private theorem cycle_eq {p : ℕ} (hp : p.Prime) (x : Lamp) {d e : ℤ}
    (h : (p : ℤ) ∣ d ↔ (p : ℤ) ∣ e) :
    (cycleTest p).val (diff d x) = (cycleTest p).val (diff e x) := by
  have he : fold p (T d) * fold p x = fold p x ↔ fold p (T e) * fold p x = fold p x := by
    by_cases hd : (p : ℤ) ∣ d
    · rw [(fold_T_eq_one _ _).mpr hd, (fold_T_eq_one _ _).mpr (h.mp hd)]
    exact ⟨fun hx => fixed_all hp hd hx e, fun hx => fixed_all hp (mt h.mpr hd) hx d⟩
  simp only [cycleTest, diff_zero, he]

private theorem cycle_eq_of_zero {p : ℕ} {x : Lamp} (hx : fold p x = 0) (d e : ℤ) :
    (cycleTest p).val (diff d x) = (cycleTest p).val (diff e x) := by
  simp [cycleTest, diff_zero, hx]

/-- If all class tests pass the same comparison for every projected assignment,
replacing `t` by `t s²` preserves this property. For the modified comparison,
all assignments also pass every sufficiently large prime cycle test. -/
theorem propagate (u a s t : Word) (h : ∀ ρ r, Pass (classTest r) ρ u a s t) :
    (∀ ρ r, Pass (classTest r) ρ u a s (t * s^2)) ∧
    ∃ n : ℕ, ∀ q : ℕ, q.Prime → n < q → ∀ ρ, Pass (cycleTest q) ρ u a s (t * s^2) := by
  let b := t * s^2
  have step (ρ : Assignment) (hu : ∃ i : Lamp, labels (ρ u).v (fold 3 i) ≠ 0) :
      Match (diff (ρ s).g.d (ρ a).g.c) (diff (ρ b).g.d (ρ a).g.c) := by
    have he : (ρ b).g.d = (ρ t).g.d + 2 * (ρ s).g.d := by simp [b, sq, two_mul]
    rw [he]
    exact ((classTest_eq_iff _ _).mp fun r => h ρ r hu).step
  refine ⟨fun ρ r hu => (classTest_eq_iff _ _).mpr (step ρ hu) r, ?_⟩
  by_cases hall : ∀ p : ℕ, p.Prime → 3 < p → ∀ ρ, Pass (cycleTest p) ρ u a s b
  · exact ⟨3, hall⟩
  push Not at hall
  obtain ⟨p, hp, hp₃, ρ, hf⟩ := hall
  unfold Pass at hf
  push Not at hf
  obtain ⟨hu, hne⟩ := hf
  have ha : fold p (ρ a).g.c ≠ 0 := fun he => hne (cycle_eq_of_zero he _ _)
  have hx : form s (shifts ρ) ≠ form b (shifts ρ) := by
    rw [form_shifts, form_shifts]
    intro he
    exact hne (by rw [he])
  have hc : IsCoprime (3 * (p : ℤ)) 2 := by
    have hodd : Odd (3 * p) := (by decide : Odd 3).mul (hp.odd_of_ne_two (by omega))
    exact_mod_cast (Nat.coprime_two_right.mpr hodd).isCoprime
  have he (y : ℕ → ℤ) (k : ℕ) :
      (2 : ℤ)^k ∣ form s (shifts ρ + (3 * (p : ℤ)) • y) ↔
      (2 : ℤ)^k ∣ form b (shifts ρ + (3 * (p : ℤ)) • y) := by
    rw [← shifts_alter, form_shifts, form_shifts]
    have hm := step (alter ρ p y) (by rw [alter_labels]; exact hu)
    apply hm.dvd_iff _ k
    intro hz
    exact ha (by rw [← alter_fold ρ p y a, hz, map_zero])
  obtain ⟨n, hn⟩ := transfer _ _ _ _ hc he hx
  refine ⟨n, fun q hq hqn σ _ => cycle_eq hq _ ?_⟩
  simpa only [form_shifts] using hn q hq hqn (shifts σ)

/-- Given a section of each test group's projection to the common quotient,
lift any one assignment to a single homomorphism to the product. Every word
in every coordinate projects to its value in that assignment. -/
theorem liftTogether (G : Test → Type) [∀ f, Group (G f)] (π : ∀ f, G f →* Point)
    (σ : ∀ f, Point → G f) (hs : ∀ f x, π f (σ f x) = x) (ρ : Assignment) :
    ∃ ψ : Word →* (∀ f, G f), ∀ f, (π f).comp ((Pi.evalMonoidHom G f).comp ψ) = ρ := by
  refine ⟨FreeGroup.lift (fun i f => σ f (ρ (FreeGroup.of i))), fun f => ?_⟩
  apply FreeGroup.ext_hom
  intro i
  simp [hs]

end MathlibExt.GroupTheory.QuasivarietyTests
