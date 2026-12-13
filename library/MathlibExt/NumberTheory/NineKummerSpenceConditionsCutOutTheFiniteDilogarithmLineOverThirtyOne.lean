/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Nine evaluations determine the finite dilogarithm line over 31 -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private instance pp : Fact (Nat.Prime 31) :=
  ⟨by decide⟩

private def D (x : ZMod 31) : ZMod 31 :=
  ∑ i : Fin 30, x ^ (i.val + 1) * ((↑(i.val + 1) : ZMod 31)⁻¹) ^ 2

private def K (f : ZMod 31 → ZMod 31) (x y : ZMod 31) : ZMod 31 :=
  let r := (x - 1) / (1 - y);
  f (x * y) + y * f (x / y) - (1 + y) * f x - (1 + x) * f y - (1 - y) * (f (y * r) - f (-r)) -
    x * (1 - y) * (f (-y * r / x) - f (r / x))

private def testX : Fin 9 → ZMod 31 :=
  ![2, 3, 4, 5, 6, 7, 10, 11, 12]

private def stage (s : Fin 11) (f : ZMod 31 → ZMod 31) : Prop :=
  f 0 = 0 ∧
    f 1 = 0 ∧
      (∀ x : ZMod 31, x ≠ 0 → f x = x * f x⁻¹) ∧
        (0 < s.val → ∀ x : ZMod 31, x ≠ 0 → f (1 - x) - f x + x * f (1 - x⁻¹) = 0) ∧
          ∀ j : Fin 9, j.val + 1 < s.val → K f (testX j) 3 = 0

private def cod (s : Fin 11) : ℕ :=
  if s = 0 then 17 else 20 + s.val

private abbrev F :=
  ZMod 31

private def termK (x y : F) : List (F × F) :=
  let r := (x - 1) / (1 - y);
  [(1, x * y), (y, x / y), (-(1 + y), x), (-(1 + x), y), (y - 1, y * r), (1 - y, -r),
    (x * (y - 1), -y * r / x), (x * (1 - y), r / x)]

private def lin (l : List (F × F)) (f : F → F) :=
  (l.map (fun p ↦ p.1 * f p.2)).sum

private def rule (i : Fin 72) : List (F × F) :=
  if i.val = 0 then [(1, 0)]
  else
    if i.val = 1 then [(1, 1)]
    else
      if i.val < 32 then
        let x : F := i.val - 1;
        [(1, x), (-x, x⁻¹)]
      else
        if i.val < 62 then
          let x : F := i.val - 31;
          [(1, 1 - x), (-1, x), (x, 1 - x⁻¹)]
        else if i.val < 71 then termK (testX (Fin.ofNat 9 (i.val - 62))) 3 else [(1, 2)]

private def stop (s : Fin 11) :=
  if s = 0 then 32 else 61 + s.val

private theorem termOK (f : F → F) (x y : F) : lin (termK x y) f = K f x y := by
  simp [lin, termK, K]; ring

private def sol (s : Fin 11) (f : F → F) : Prop :=
  ∀ i : Fin 72, i.val < stop s → lin (rule i) f = 0

private theorem same (s : Fin 11) (f : F → F) : sol s f ↔ stage s f := by
  have ends : 32 ≤ stop s ∧ stop s ≤ 71 :=
    (by decide +kernel : ∀ s : Fin 11, 32 ≤ stop s ∧ stop s ≤ 71) s
  have third : 0 < s.val ↔ 62 ≤ stop s :=
    (by decide +kernel : ∀ s : Fin 11, 0 < s.val ↔ 62 ≤ stop s) s
  have invR (x : Fin 30) :
    lin (rule ⟨x.val + 2, by omega⟩) f =
      f ((x.val + 1 : ℕ) : F) - ((x.val + 1 : ℕ) : F) * f ((x.val + 1 : ℕ) : F)⁻¹ :=
    by simp [rule, lin, show x.val + 2 ≠ 1 by omega, show x.val + 2 < 32 by omega]; ring
  have triR (x : Fin 30) :
    lin (rule ⟨x.val + 32, by omega⟩) f =
      f (1 - ((x.val + 1 : ℕ) : F)) - f ((x.val + 1 : ℕ) : F) +
        ((x.val + 1 : ℕ) : F) * f (1 - ((x.val + 1 : ℕ) : F)⁻¹) := by
    simp [rule, lin, show x.val + 32 ≠ 1 by omega, show ¬x.val + 32 < 32 by omega,
      show x.val + 32 < 62 by omega];
    ring
  have sl (j : Fin 9) : lin (rule ⟨j.val + 62, by omega⟩) f = K f (testX j) 3 := by
    simp [rule, show j.val + 62 ≠ 1 by omega, show ¬j.val + 62 < 32 by omega,
      show ¬j.val + 62 < 62 by omega, show j.val + 62 < 71 by omega, termOK]
  have si (j : Fin 9) : j.val + 62 < stop s ↔ j.val + 1 < s.val :=
    (by decide +kernel : ∀ s : Fin 11, ∀ j : Fin 9, j.val + 62 < stop s ↔ j.val + 1 < s.val) s
      j
  have all : ∀ x : F, x ≠ 0 → ∃ t : Fin 30, ((t.val + 1 : ℕ) : F) = x := by decide +kernel
  constructor
  · intro h; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [rule, lin] using h 0 (by change 0 < stop s; omega)
    · simpa [rule, lin] using h 1 (by change 1 < stop s; omega)
    · intro x hx; obtain ⟨t, rfl⟩ := all x hx; apply sub_eq_zero.mp; rw [← invR];
      exact h _ (by change t.val + 2 < stop s; omega)
    · intro ss x hx; obtain ⟨t, rfl⟩ := all x hx; rw [← triR];
      exact h _ (by change t.val + 32 < stop s; have q := third.mp ss; omega)
    · intro j hj; rw [← sl]; exact h _ ((si j).mpr hj)
  · rintro ⟨a, b, v, t, k⟩ i hi; by_cases h0 : i.val = 0
    · have e : i = 0 := Fin.ext h0; subst i; simpa [rule, lin] using a
    by_cases h1 : i.val = 1
    · have e : i = 1 := Fin.ext h1; subst i; simpa [rule, lin] using b
    by_cases h2 : i.val < 32
    · let j : Fin 30 := ⟨i.val - 2, by omega⟩;
      have e : i = ⟨j.val + 2, by omega⟩ := by apply Fin.ext; dsimp [j]; omega
      rw [e, invR, sub_eq_zero]; apply v;
      exact (by decide +kernel : ∀ j : Fin 30, ((j.val + 1 : ℕ) : F) ≠ 0) j
    by_cases h3 : i.val < 62
    · let j : Fin 30 := ⟨i.val - 32, by omega⟩;
      have e : i = ⟨j.val + 32, by omega⟩ := by apply Fin.ext; dsimp [j]; omega
      rw [e, triR]; apply t (third.mpr (by unfold stop at hi; split_ifs at hi <;> omega));
      exact (by decide +kernel : ∀ j : Fin 30, ((j.val + 1 : ℕ) : F) ≠ 0) j
    · let j : Fin 9 := ⟨i.val - 62, by omega⟩;
      have e : i = ⟨j.val + 62, by omega⟩ := by apply Fin.ext; dsimp [j]; omega
      rw [e, sl]; apply k; apply (si j).mp; rw [e] at hi; exact hi

private def pick (j : F) : Fin 72 :=
  (![0, 1, 3, 4, 5, 6, 7, 8, 11, 12, 13, 15, 16, 19, 23, 24, 31, 34, 35, 36, 43, 62, 63, 64,
        65, 66, 67, 68, 69, 70, 71] :
      Fin 31 → Fin 72)
    (Fin.ofNat 31 j.val)

private def col (j : F) (t : F) : F :=
  let pack : Fin 31 → ℕ :=
    ![1, 284894152629276015966210569093831206307889184,
      379197379704512063820641034644001324194430976,
      134649605110230965630989646153546124333481984,
      1138993846296893004626782774344879368824848384,
      208823055753064854796507331418544140306972672,
      1218431697812008635697418802646001700850237440,
      154431220592496901893823883629846060612845568,
      1240920371559028443640830338046374541501661184,
      1168009576930054961534091486156540749707739136,
      1147495364234101826912757824575366677422473216,
      328101786654923044155524097676683688105738240,
      972704073455002883766129406537337458046337024,
      642093244948701861653577350674291846734741504,
      923714752698736357780205654460316876093980672,
      1001073711426008139334659714289084403740082176,
      23958591050429427425634806456467468117775220736,
      1150828110852500424532075969708594208074432512,
      849294679149396642045015122796079146255515648,
      463082831073685031335432331804000920403673088,
      482330334962696104642802308155991590194806784,
      19367021734310491205149974657223338679631872,
      379817100524861206342197061808867872822624256,
      575664353356940634954638570463777021272752128,
      454543619250956997254717641435967131082194944,
      642093244948701860415637311388911571835617280,
      166051345593443553183340297057948429771112448,
      844348094244100536943884432892584242594349056,
      398522163930309319418335137751492288378699776,
      1287349771666176178091774154374790774249652224,
      872812706126434231566436096735604945405510656];
  (((pack (Fin.ofNat 31 j.val) >>> (5 * t.val)) % 32 : ℕ) : F)

private def phi (g : F → F) (t : F) : F :=
  ∑ j : F, g j * col j t

private theorem interchange (l : List (F × F)) (g : F → F) :
    lin l (phi g) = ∑ j : F, g j * lin l (col j) := by
  induction l with
  | nil => simp [lin]
  | cons a l ih =>
    change a.1 * phi g a.2 + lin l (phi g) = _; rw [ih]; unfold phi
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]; apply sum_congr rfl; intro j _;
    change _ = g j * (a.1 * col j a.2 + lin l (col j)); ring

private theorem pivot (j k : F) : lin (rule (pick j)) (col k) = if j = k then 1 else 0 := by
  revert j k; decide +kernel

private theorem coordinate (g : F → F) (j : F) : lin (rule (pick j)) (phi g) = g j := by
  rw [interchange]; simp_rw [pivot]; simp [mul_ite]

private theorem bij : Function.Bijective phi := by
  have inj : Function.Injective phi := by
    intro a b h; funext j
    rw [← coordinate a j, h, coordinate]
  exact ⟨inj, Finite.injective_iff_surjective.mp inj⟩

private def prev (s : Fin 11) (g : F → F) : Prop :=
  ∀ j : F, j.val < cod s → g j = 0

private theorem ok (s : Fin 11) (g : F → F) : sol s (phi g) ↔ prev s g := by
  have order : ∀ s : Fin 11, ∀ j : F, j.val < cod s → (pick j).val < stop s := by
    decide +kernel
  have vanish :
    ∀ s : Fin 11,
      ∀ j : F, ∀ i : Fin 72, i.val < stop s → cod s ≤ j.val → lin (rule i) (col j) = 0 :=
    by decide +kernel
  constructor
  · intro h j hj; rw [← coordinate g j]; exact h _ (order _ _ hj)
  · intro h i hi; rw [interchange]; apply sum_eq_zero; intro j _; by_cases k : j.val < cod s
    · rw [h j k, zero_mul]
    · rw [vanish s j i hi (by omega), mul_zero]

private theorem count (s : Fin 11) :
    Nat.card { f : F → F // stage s f } = 31 ^ (31 - cod s) := by
  let e : { g : F → F // prev s g } ≃ { f : F → F // stage s f } :=
    Equiv.subtypeEquiv (Equiv.ofBijective phi bij) (fun g ↦ (ok _ _).symm.trans (same _ _))
  let pi : { g : F → F // prev s g } ≃ ((j : F) → { t : F // j.val < cod s → t = 0 }) :=
    Equiv.subtypePiEquivPi (p := fun (j : F) (t : F) ↦ j.val < cod s → t = 0)
  rw [← Nat.card_congr e, Nat.card_congr pi, Nat.card_pi];
  have cnt (j : F) :
    Nat.card { t : F // j.val < cod s → t = 0 } = if j.val < cod s then 1 else 31 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype];
    by_cases h : j.val < cod s
    · simpa [h] using (by decide +kernel : (univ.filter (fun x : F ↦ x = 0)).card = 1)
    · simp [h, ZMod.card]
  simp_rw [cnt]; fin_cases s <;> decide +kernel

private def dv : F → F :=
  ![0, 0, 26, 19, 5, 3, 25, 19, 9, 16, 30, 7, 8, 11, 7, 1, 13, 26, 19, 20, 16, 27, 11, 23, 16,
    13, 30, 1, 3, 29, 0]

private theorem dvD (t : F) : D t = dv t := by revert t; decide +kernel

private theorem certD :
    stage 10 dv ∧ (∀ x y : F, x ≠ 0 → y ≠ 0 → y ≠ 1 → K dv x y = 0) ∧ dv 2 = 26 := by
  unfold stage; decide +kernel

private theorem last (f : F → F) : stage 10 f ↔ ∃ a : F, ∀ x, f x = a * D x := by
  have lc : ∀ t : F, col 30 t = D t / 26 := by intro t; rw [dvD]; revert t; decide +kernel
  constructor
  · intro h; obtain ⟨g, rfl⟩ := bij.2 f; have small := (ok _ _).mp ((same _ _).mpr h);
    refine ⟨g 30 / 26, ?_⟩; intro t; unfold phi; rw [sum_eq_single (30 : F), lc]
    · ring
    · intro j _ ne;
      rw [small j
          (by
            change j.val < 30; have q : j.val ≠ 30 := fun e ↦ ne (ZMod.val_injective 31 e)
            have h := j.val_lt; omega),
        zero_mul]
    · simp
  · rintro ⟨a, eq⟩; have h := certD.1; rw [← same] at h ⊢; intro i hi;
    have s : ∀ l : List (F × F), lin l f = a * lin l dv := by
      intro l
      induction l with
      | nil => simp [lin]
      | cons u l ih =>
        change u.1 * f u.2 + lin l f = a * (u.1 * dv u.2 + lin l dv)
        rw [eq, dvD, ih]; ring
    rw [s, h i hi, mul_zero]

/-- **Nine evaluations determine the finite dilogarithm line over 31**

In $F=\mathbb F_{31}$ set $D(x)=\sum_{n=1}^{30}x^n/n^2$. For $x,y\ne0$, $y\ne1$,
write $r=(x-1)/(1-y)$ and define
$K_f(x,y)=f(xy)+yf(x/y)-(1+y)f(x)-(1+x)f(y)-(1-y)(f(yr)-f(-r))$
$\ -x(1-y)(f(-yr/x)-f(r/x))$. Then $K_D(x,y)=0$ and $D(2)=26$.

The conditions $f(0)=f(1)=0$ and $f(x)=xf(1/x)$ for nonzero $x$ leave dimension $14$.
Adding $f(1-x)-f(x)+xf(1-1/x)=0$ leaves dimension $10$. Imposing $K_f(x,3)=0$
successively for $x=2,3,4,5,6,7,10,11,12$ reduces the dimension by one each time.
The final space consists exactly of the scalar multiples of $D$. Nine independent
linear conditions are necessary to obtain a line from the ten-dimensional space.

Source: Don Zagier, [The dilogarithm function](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-30308-4_1/fulltext.pdf#page=30),
chapter II, §1.E, pp. 31–33, equation (15) and the functional equations. The ranks
and nine determining evaluations at the prime 31 are derived here. -/
public theorem
  nine_kummer_spence_conditions_cut_out_the_finite_dilogarithm_line_over_thirty_one :
    letI : Fact (Nat.Prime 31) := ⟨by decide⟩
    let D (x : ZMod 31) : ZMod 31 :=
      ∑ i : Fin 30, x ^ (i.val + 1) * ((↑(i.val + 1) : ZMod 31)⁻¹) ^ 2
    let K (f : ZMod 31 → ZMod 31) (x y : ZMod 31) : ZMod 31 :=
      let r := (x - 1) / (1 - y);
      f (x * y) + y * f (x / y) - (1 + y) * f x - (1 + x) * f y -
          (1 - y) * (f (y * r) - f (-r)) -
        x * (1 - y) * (f (-y * r / x) - f (r / x))
    let testX : Fin 9 → ZMod 31 := ![2, 3, 4, 5, 6, 7, 10, 11, 12]
    let stage (s : Fin 11) (f : ZMod 31 → ZMod 31) : Prop :=
      f 0 = 0 ∧
        f 1 = 0 ∧
          (∀ x : ZMod 31, x ≠ 0 → f x = x * f x⁻¹) ∧
            (0 < s.val → ∀ x : ZMod 31, x ≠ 0 → f (1 - x) - f x + x * f (1 - x⁻¹) = 0) ∧
              ∀ j : Fin 9, j.val + 1 < s.val → K f (testX j) 3 = 0
    let cod (s : Fin 11) : ℕ := if s = 0 then 17 else 20 + s.val
    (∀ s : Fin 11, Nat.card { f : ZMod 31 → ZMod 31 // stage s f } = 31 ^ (31 - cod s)) ∧
      (∀ f : ZMod 31 → ZMod 31, stage 10 f ↔ ∃ a : ZMod 31, ∀ x, f x = a * D x) ∧
        D 2 = 26 ∧ ∀ x y : ZMod 31, x ≠ 0 → y ≠ 0 → y ≠ 1 → K D x y = 0 := by
  intro D K testX stage cod
  refine ⟨count, last, ?_, ?_⟩
  · exact (dvD 2).trans certD.2.2
  · have e : MetaMathlibExt.D = dv := funext dvD;
    change ∀ x y : F, x ≠ 0 → y ≠ 0 → y ≠ 1 → MetaMathlibExt.K MetaMathlibExt.D x y = 0;
    rw [e]; exact certD.2.1

end MetaMathlibExt
