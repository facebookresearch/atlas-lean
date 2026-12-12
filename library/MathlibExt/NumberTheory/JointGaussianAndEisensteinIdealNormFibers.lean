/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Norm.RelNorm
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.Tactic

/-!
# Simultaneous Gaussian and Eisenstein ideal norms at conductor twelve
-/

namespace JointIdealNorm
open NumberField Ideal Finset Module
private abbrev V :=
  Fin 4 → ℕ

private def shape (t e : ℕ) (u : V) : Prop :=
  if t = 1 then u 0 + u 1 + u 2 + u 3 = e
  else
    if t = 5 ∨ t = 7 ∨ t = 11 then u 2 = 0 ∧ u 3 = 0 ∧ 2 * (u 0 + u 1) = e
    else u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ 2 * u 0 = e

private def first (t : ℕ) (u : V) : ℕ :=
  if t = 1 then u 0 + u 1 else if t = 5 then 2 * u 0 else 0

private def second (t : ℕ) (u : V) : ℕ :=
  if t = 1 then u 0 + u 2 else if t = 7 then 2 * u 0 else 0

private def localFiber (t e a b : ℕ) :=
  { u : V // shape t e u ∧ first t u = a ∧ second t u = b }

private def cnt (t e a b : ℕ) : ℕ :=
  if t = 1 then min a b - (a + b - e) + 1
  else
    if t = 5 then if Even a ∧ Even (e - a) then 1 else 0
    else
      if t = 7 then if Even b ∧ Even (e - b) then 1 else 0
      else if t = 11 then e / 2 + 1 else 1

private def valid (t e a b : ℕ) : Prop :=
  a ≤ e ∧ b ≤ e ∧ ((t ≠ 1 ∧ t ≠ 5) → a = 0) ∧ ((t ≠ 1 ∧ t ≠ 7) → b = 0) ∧ (t ≠ 1 → Even e)

private lemma table (e a b : ℕ) (ae : a ≤ e) (be : b ≤ e) :
    Nat.card (localFiber 1 e a b) = min a b - (a + b - e) + 1 := by
  let lo := a + b - e; let hi := min a b; have lh : lo ≤ hi := by dsimp [lo, hi]; omega
  let out (u : localFiber 1 e a b) : Fin (hi - lo + 1) :=
    ⟨u.val 0 - lo, by
      obtain ⟨h, r, c⟩ := u.prop
      change u.val 0 + u.val 1 + u.val 2 + u.val 3 = e at h
      change u.val 0 + u.val 1 = a at r; change u.val 0 + u.val 2 = b at c
      dsimp [hi, lo]; omega⟩
  let inp (i : Fin (hi - lo + 1)) : localFiber 1 e a b :=
    ⟨![lo + i.val, a - (lo + i.val), b - (lo + i.val), e + (lo + i.val) - (a + b)], by
      have h := i.isLt; dsimp [lo, hi] at *; simp [shape, first, second]; omega⟩
  have left (u : localFiber 1 e a b) : inp (out u) = u := by
    obtain ⟨s, r, c⟩ := u.prop
    change u.val 0 + u.val 1 + u.val 2 + u.val 3 = e at s
    change u.val 0 + u.val 1 = a at r; change u.val 0 + u.val 2 = b at c
    apply Subtype.ext; funext i; fin_cases i <;> simp [inp, out, lo] <;> omega
  have right (i : Fin (hi - lo + 1)) : out (inp i) = i := by
    apply Fin.ext
    change lo + i.val - lo = i.val; omega
  exact
    (Nat.card_congr
          (⟨out, inp, left, right⟩ : localFiber 1 e a b ≃ Fin (hi - lo + 1))).trans
      (Nat.card_fin _)

private lemma countLocal (t e a b : ℕ) (ok : valid t e a b) :
    Nat.card (localFiber t e a b) = cnt t e a b := by
  obtain ⟨ae, be, az, bz, ev⟩ := ok; by_cases t₁ : t = 1
  · subst t; exact table e a b ae be
  have ee := ev t₁; obtain ⟨h, eh⟩ := ee
  have uniquePair (P : V → Prop) (s : V) (key : ∀ u, P u ↔ u = s) :
    Nat.card { u // P u } = 1 :=
    Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun x y => Subtype.ext (((key _).mp x.prop).trans ((key _).mp y.prop).symm)⟩,
        ⟨⟨s, (key _).mpr rfl⟩⟩⟩
  have none (P : V → Prop) (key : ∀ u, ¬P u) : Nat.card { u // P u } = 0 := by
    let _jointNormEmpty : IsEmpty { u // P u } := ⟨fun u => key u.val u.prop⟩
    exact Nat.card_of_isEmpty
  by_cases t₅ : t = 5
  · subst t; have z := bz ⟨by decide, by decide⟩; subst b
    by_cases parity : Even a ∧ Even (e - a)
    · rw [cnt, ite_eq_right (by decide : 5 ≠ 1), ite_eq_left rfl, ite_eq_left parity]
      obtain ⟨k, hk⟩ := parity.1; apply uniquePair _ ![k, h - k, 0, 0]; intro u
      simp only [shape, OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceEqDiff,
        or_self, or_false, Fin.isValue, first, second, and_true]; constructor
      · rintro ⟨⟨_, _, _⟩, _⟩; funext i; fin_cases i <;> simp <;> omega
      · rintro rfl; simp; omega
    · rw [cnt, ite_eq_right (by decide : 5 ≠ 1), ite_eq_left rfl, ite_eq_right parity]
      apply none; intro u
      simp only [shape, OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceEqDiff,
        or_self, or_false, Fin.isValue, first, second, and_true, not_and, and_imp]
      intro z₁ z₂ z₃ ha; apply parity
      exact ⟨⟨u 0, by omega⟩, ⟨u 1, by omega⟩⟩
  by_cases t₇ : t = 7
  · subst t; have z := az ⟨by decide, by decide⟩; subst a
    by_cases parity : Even b ∧ Even (e - b)
    · simp only [cnt, show ¬7 = 1 by decide, show ¬7 = 5 by decide, ite_false, ite_true,
        parity]; obtain ⟨k, hk⟩ := parity.1; apply uniquePair _ ![k, h - k, 0, 0]
      intro u
      simp only [shape, OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceEqDiff,
        or_false, or_true, Fin.isValue, first, second, true_and]; constructor
      · rintro ⟨⟨_, _, _⟩, _⟩; funext i; fin_cases i <;> simp <;> omega
      · rintro rfl; simp; omega
    · simp only [cnt, show ¬7 = 1 by decide, show ¬7 = 5 by decide, ite_false, ite_true,
        parity]
      apply none; intro u
      simp only [shape, OfNat.ofNat_ne_one, ↓reduceIte, Nat.reduceEqDiff,
        or_false, or_true, Fin.isValue, first, second, true_and, not_and, and_imp]
      intro z₁ z₂ z₃ hb; apply parity
      exact ⟨⟨u 0, by omega⟩, ⟨u 1, by omega⟩⟩
  have az' := az ⟨t₁, t₅⟩; have bz' := bz ⟨t₁, t₇⟩; subst a b; by_cases t' : t = 11
  · subst t; let H := localFiber 11 e 0 0
    let out (u : H) : Fin (e / 2 + 1) :=
      ⟨u.val 0, by
        have q := u.prop.1
        change u.val 2 = 0 ∧ u.val 3 = 0 ∧ 2 * (u.val 0 + u.val 1) = e at q; omega⟩
    let inp (i : Fin (e / 2 + 1)) : H :=
      ⟨![i.val, e / 2 - i.val, 0, 0], by
        have hi := i.isLt; simp [shape, first, second]
        omega⟩
    have l (u : H) : inp (out u) = u := by
      have q := u.prop.1
      change u.val 2 = 0 ∧ u.val 3 = 0 ∧ 2 * (u.val 0 + u.val 1) = e at q
      apply Subtype.ext; funext i; fin_cases i <;> simp [inp, out] <;> omega
    exact
      (Nat.card_congr (⟨out, inp, l, fun i => rfl⟩ : H ≃ Fin (e / 2 + 1))).trans
        (Nat.card_fin _)
  · simp only [cnt, t₁, t₅, t₇, t', ite_false]; apply uniquePair _ ![h, 0, 0, 0]; intro u
    simp only [shape, t₁, ↓reduceIte, t₅, t₇, t', or_self, Fin.isValue, first, second,
      and_self, and_true]; constructor
    · rintro ⟨_, _, _, _⟩; funext i; fin_cases i <;> simp <;> omega
    · rintro rfl; simp; omega

private lemma transport {J A B T : Type*} [Fintype T] (norm : J → ℕ) (ng : A → ℕ)
    (ne : B → ℕ) (g : J → A) (z : J → B) (gn : ∀ x, ng (g x) = norm x)
    (en : ∀ x, ne (z x) = norm x) (a : A) (b : B) (n : ℕ) (ag : ng a = n) (be : ne b = n)
    (t e : T → ℕ)
    (v : { j : J // norm j = n } ≃ ((p : T) → { u : V // shape (t p) (e p) u }))
    (cg : A → T → ℕ) (ce : B → T → ℕ) (ig : Set.InjOn cg {x | ng x = n})
    (ie : Set.InjOn ce {x | ne x = n})
    (push :
      ∀ x p,
        cg (g x.val) p = first (t p) (v x p).val ∧
          ce (z x.val) p = second (t p) (v x p).val)
    (ok : ∀ p, valid (t p) (e p) (cg a p) (ce b p)) :
    Nat.card { j : J // g j = a ∧ z j = b } = ∏ p, cnt (t p) (e p) (cg a p) (ce b p) := by
  let X := { j : J // g j = a ∧ z j = b }
  let Y := (p : T) → localFiber (t p) (e p) (cg a p) (ce b p)
  have shell (x : X) : norm x.val = n :=
    (gn x.val).symm.trans ((congrArg ng x.prop.1).trans ag)
  let out (x : X) (p : T) : localFiber (t p) (e p) (cg a p) (ce b p) :=
    ⟨(v ⟨x.val, shell x⟩ p).val, (v ⟨x.val, shell x⟩ p).prop,
      (push _ p).1.symm.trans (congrArg (fun j => cg j p) x.prop.1),
      (push _ p).2.symm.trans (congrArg (fun j => ce j p) x.prop.2)⟩
  let lift (y : Y) : { j : J // norm j = n } :=
    v.symm (fun p => ⟨(y p).val, (y p).prop.1⟩)
  have rep (y : Y) (p : T) : (v (lift y) p).val = (y p).val := by simp [lift]
  have exacts (y : Y) : g (lift y).val = a ∧ z (lift y).val = b := by
    refine
      ⟨ig ((gn _).trans (lift y).prop) ag (funext fun p => ?_),
        ie ((en _).trans (lift y).prop) be (funext fun p => ?_)⟩
    · rw [(push _ p).1, rep]; exact (y p).prop.2.1
    · rw [(push _ p).2, rep]; exact (y p).prop.2.2
  let f : X ≃ Y :=
    { toFun := out
      invFun := fun y => ⟨(lift y).val, exacts y⟩
      left_inv := by
        intro x; apply Subtype.ext; change (lift (out x)).val = x.val
        have h : lift (out x) = ⟨x.val, shell x⟩ := by
          apply v.injective; funext p
          apply Subtype.ext; exact rep (out x) p
        exact congrArg Subtype.val h
      right_inv := by intro y; funext p; apply Subtype.ext; exact rep y p }
  rw [show Nat.card { j : J // g j = a ∧ z j = b } = Nat.card Y from Nat.card_congr f,
    Nat.card_pi]
  exact prod_congr rfl (fun p _ => countLocal _ _ _ _ (ok p))

private abbrev O (K : Type*) [Field K] :=
  NumberField.RingOfIntegers K

/-- **Counting simultaneous Gaussian and Eisenstein ideal-norm lifts.**
Take the integral ideals of the twelfth cyclotomic field and their relative
norms to the Gaussian and Eisenstein integer rings. Unequal absolute norms
of the prescribed ideals give no lifts. For equal positive norm $n$, use
unique ideal factorization and the following prime decomposition and norm
coordinates. At a prime $p$ let $e$ be its exponent in $n$. In each split
quadratic subfield record the exponent at a chosen first prime; a nonsplit
component requires no exponent in addition to its absolute norm.

At $p=1$ modulo twelve, upstairs exponents form a two-by-two table of total
$e$; its two first marginal sums are the prescribed $a,b$. At $p=5,7$ modulo
twelve there are two exponents of total $e/2$; twice the first gives the
chosen split-side exponent, Gaussian for five and Eisenstein for seven.
At $p=11$ modulo twelve both subfields are inert and the two exponents have
total $e/2$. At two and three a single upstairs exponent has weight two.
Use the resulting correspondence for the full norm shell, and the
injectivity of the split-side coordinates on each downstairs norm shell.

Under these comparisons the number of lifts is the product of local counts.
In the completely split case it is $1+\min(a,b)-\max(0,a+b-e)$. On just one
split side both exponents there must be even, giving one lift if so and none
otherwise. At eleven modulo twelve there are $e/2+1$ choices, and at the two
ramified primes there is one. For $n=13^4\,5^2\,11^2$, fix the marginals at
thirteen to be $(2,2)$ and $(1,3)$. Changing the Gaussian exponents at five
from $(2,0)$ to $(1,1)$ changes the count from four to zero.

Source: Abhinav Kumar, MIT 18.781, [problem set 8](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/e8b0d6f4aed6a4ac4a765e5570a9a0a6_MIT18_781S12_pset8.pdf#page=2),
problems 4–6, p. 2, pose separate questions about sums of two squares and
Eisenstein norms. The simultaneous ideal-norm comparison is derived here. -/
public theorem joint_gaussian_and_eisenstein_ideal_norm_fibers (K G E : Type*) [Field K]
    [Field G] [Field E] [NumberField K] [NumberField G] [NumberField E]
    [IsCyclotomicExtension { 12 } ℚ K] [IsCyclotomicExtension { 4 } ℚ G]
    [IsCyclotomicExtension { 3 } ℚ E] [Algebra (𝓞 G) (𝓞 K)] [Module.Finite (𝓞 G) (𝓞 K)]
    [IsTorsionFree (𝓞 G) (𝓞 K)] [Algebra (𝓞 E) (𝓞 K)] [Module.Finite (𝓞 E) (𝓞 K)]
    [IsTorsionFree (𝓞 E) (𝓞 K)] (I : Ideal (𝓞 G)) (J : Ideal (𝓞 E)) :
    let lifts :=
      { L : Ideal (𝓞 K) // Ideal.relNorm (𝓞 G) L = I ∧ Ideal.relNorm (𝓞 E) L = J }
    let factor (t e a b : ℕ) : ℕ :=
      if t = 1 then min a b - (a + b - e) + 1
      else
        if t = 5 then if Even a ∧ Even (e - a) then 1 else 0
        else
          if t = 7 then if Even b ∧ Even (e - b) then 1 else 0
          else if t = 11 then e / 2 + 1 else 1
    (I.absNorm ≠ J.absNorm → Nat.card lifts = 0) ∧
      (∀ (n : ℕ),
          0 < n →
            I.absNorm = n →
              J.absNorm = n →
                let P := { p : ℕ // p ∈ n.primeFactors }
                let t (p : P) := p.val % 12
                let e (p : P) := n.factorization p.val
                let shape (p : P) (u : Fin 4 → ℕ) :=
                  if t p = 1 then u 0 + u 1 + u 2 + u 3 = e p
                  else
                    if t p = 5 ∨ t p = 7 ∨ t p = 11 then
                      u 2 = 0 ∧ u 3 = 0 ∧ 2 * (u 0 + u 1) = e p
                    else u 1 = 0 ∧ u 2 = 0 ∧ u 3 = 0 ∧ 2 * u 0 = e p
                ∀
                  (v :
                    { L : Ideal (𝓞 K) // L.absNorm = n } ≃
                      ((p : P) → { u : Fin 4 → ℕ // shape p u }))
                  (cg : Ideal (𝓞 G) → P → ℕ) (ce : Ideal (𝓞 E) → P → ℕ),
                  Set.InjOn cg {x | x.absNorm = n} →
                    Set.InjOn ce {x | x.absNorm = n} →
                      (∀ L p,
                          cg (Ideal.relNorm (𝓞 G) L.val) p =
                              (if t p = 1 then (v L p).val 0 + (v L p).val 1
                              else if t p = 5 then 2 * (v L p).val 0 else 0) ∧
                            ce (Ideal.relNorm (𝓞 E) L.val) p =
                              (if t p = 1 then (v L p).val 0 + (v L p).val 2
                              else if t p = 7 then 2 * (v L p).val 0 else 0)) →
                        (∀ p,
                            cg I p ≤ e p ∧
                              ce J p ≤ e p ∧
                                ((t p ≠ 1 ∧ t p ≠ 5) → cg I p = 0) ∧
                                  ((t p ≠ 1 ∧ t p ≠ 7) → ce J p = 0) ∧
                                    (t p ≠ 1 → Even (e p))) →
                          Nat.card lifts =
                            ∏ p : P, factor (t p) (e p) (cg I p) (ce J p)) ∧
        13 ^ 4 * 5 ^ 2 * 11 ^ 2 = (86397025 : ℕ) ∧
          factor 1 4 2 1 * factor 5 2 2 0 * factor 11 2 0 0 = 4 ∧
            factor 1 4 2 1 * factor 5 2 1 0 * factor 11 2 0 0 = 0 := by
  intro lifts factor; refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · intro h
    let _emptyJointNorm : IsEmpty lifts :=
      ⟨fun x =>
        h
          (((congrArg Ideal.absNorm x.prop.1).symm.trans
                (Ideal.absNorm_relNorm (𝓞 G) (𝓞 K) x.val)).trans
            (((Ideal.absNorm_relNorm (𝓞 E) (𝓞 K) x.val).symm).trans
              (congrArg Ideal.absNorm x.prop.2)))⟩
    exact Nat.card_of_isEmpty
  · intro n _ i j P t e _ v g z ig ie push ok
    exact
      transport Ideal.absNorm Ideal.absNorm Ideal.absNorm (Ideal.relNorm (𝓞 G))
        (Ideal.relNorm (𝓞 E)) (Ideal.absNorm_relNorm (𝓞 G) (𝓞 K))
        (Ideal.absNorm_relNorm (𝓞 E) (𝓞 K)) I J n i j t e v g z ig ie push ok


end JointIdealNorm
