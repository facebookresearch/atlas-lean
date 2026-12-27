/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic

/-! # Symbol palettes in circular words with two twisted reflections -/

@[expose] public section
namespace MirrorPalette
open Equiv

private theorem allInt {P : ℤ → Prop} (zero : P 0) (step : ∀ t, P t ↔ P (t + 1)) (t : ℤ) : P t := by
  cases t with
  | ofNat n => induction n with
               | zero => exact zero
               | succ n ih => exact (step (n : ℤ)).mp ih
  | negSucc n => induction n with
                 | zero => exact (step (-1)).mpr (by simpa using zero)
                 | succ n ih =>
                   apply (step _).mpr
                   rw [show Int.negSucc (n + 1) + 1 = Int.negSucc n by omega]; exact ih

private theorem tick {A : Type*} (K : Perm A) (t : ℤ) (x : A) :
    (K ^ (t + 1)) x = K ((K ^ t) x) := by rw [add_comm,zpow_add,zpow_one,Perm.mul_apply]

private theorem orbit {A : Type*} (K : Perm A) (u : ℤ → A)
    (step : ∀ t, u (t + 1) = K (u t)) (t : ℤ) :
    u t = (K ^ t) (u 0) := by
  apply allInt (P:=fun t => u t = (K ^ t) (u 0)) (by simp) _ t
  intro i; simp only [step i,tick,K.injective.eq_iff]

private theorem reverse {A : Type*} (a b : Perm A) (ha : Function.Involutive a)
    (hb : Function.Involutive b) (t : ℤ) (x : A) :
    a (((b * a) ^ t) x) = ((b * a) ^ (-t)) (a x) := by
  let K:=b * a; let u:=fun j : ℤ => a ((K ^ (-j)) x)
  have step j : u (j + 1) = K (u j) := by
    have h:=tick K (-(j + 1)) x; rw [show -(j + 1) + 1=-j by ring] at h
    dsimp only [u]; rw [h]; simp only [K,Perm.mul_apply]; rw [ha _,hb _]
  simpa only [u,neg_neg,neg_zero,zpow_zero,Perm.one_apply] using orbit K u step (-t)

/-- **Mirroring a stride-cycle seed fixes the seed required on its partner.**
The two reflections act on symbols by permutations $a,b$, with their product
acting as one forward stride. The first mirror takes the initial site to
integer offset $c$ on the partner cycle. The returned symbol is the partner's
value at offset zero, not its value at the mirrored site.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed strings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed strings. The reflected symbol transport is local. Defined here. -/
def mate {A : Type*} (a b : Perm A) (c : ℤ) (x : A) := ((b * a) ^ (-c)) (a x)

private theorem twice {A : Type*} (a b : Perm A) (ha : Function.Involutive a)
    (hb : Function.Involutive b) (c : ℤ) (x : A) : mate a b c (mate a b c x) = x := by
  unfold mate; rw [reverse a b ha hb,neg_neg,ha]; rw [←Perm.mul_apply,←zpow_add]; simp

/-- **A word obeys two symbol-changing mirrors and a palette at every site.**
Index the stride cycles by $J$ and use integer offsets repeated with period
$n$. On cycle $j$, the first and second mirrors reach cycle $r(j)$ at offsets
$c_j-t$ and $c_j-t+1$, respectively. They apply alphabet permutations $a,b$.
The word must use a permitted symbol at each position. The definition itself
does not require the cycle pairing or the permutations to be involutions.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed strings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The mirrored palette system is local. Defined here. -/
def fits {J A : Type*} (n : ℕ) (r : J → J) (c : J → ℤ) (a b : Perm A)
    (pal : J → ℤ → A → Prop) (w : J → ℤ → A) :=
  (∀ i t, w i (t + n) = w i t) ∧ (∀ i t, pal i t (w i t)) ∧
  (∀ i t, w (r i) (c i - t) = a (w i t)) ∧ (∀ i t, w (r i) (c i - t + 1) = b (w i t))

private def localFit {J A : Type*} (n : ℕ) (K : Perm A) (pal : J → ℤ → A → Prop) (i : J) (x : A) :=
  (K ^ n) x = x ∧ ∀ t, pal i t ((K ^ t) x)

/-- **A proposed seed must pass the palette sweep, lap closure and the self-mirror test.**
A site at offset zero is proposed on cycle $i$. Its stride translates
must obey the palettes and close after $n$ steps. The transported seed must
pass the same tests on the partner cycle. When the partner is $i$ itself,
the transported seed must also equal the proposal. No independence of the
two alphabet permutations, or commutation between them, is assumed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed strings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed strings. The admissible seed menu is local. Defined here. -/
def menu {J A : Type*} (n : ℕ) (r : J → J) (c : J → ℤ) (a b : Perm A)
    (pal : J → ℤ → A → Prop) (i : J) (x : A) :=
  ((b * a) ^ n) x = x ∧ (∀ t : ℤ, pal i t (((b * a) ^ t) x)) ∧
    ((b * a) ^ n) (mate a b (c i) x) = mate a b (c i) x ∧
    (∀ t : ℤ, pal (r i) t (((b * a) ^ t) (mate a b (c i) x))) ∧
    (r i = i → mate a b (c i) x = x)

private theorem decode {J A : Type*} (n : ℕ) (r : J → J) (rr : Function.Involutive r)
    (c : J → ℤ) (cr : ∀ i, c (r i) = c i) (a b : Perm A) (ha : Function.Involutive a)
    (hb : Function.Involutive b) (pal : J → ℤ → A → Prop) (w : J → ℤ → A) :
    fits n r c a b pal w ↔
    (∀ i t, w i t = ((b * a) ^ t) (w i 0)) ∧ (∀ i, localFit n (b * a) pal i (w i 0)) ∧
    (∀ i, w (r i) 0 = mate a b (c i) (w i 0)) := by
  constructor
  · rintro ⟨period,palette,left,right⟩
    have line (i t) : w i t = ((b * a) ^ t) (w i 0) := by
      apply orbit; intro j
      have h:=right (r i) (c i - j); rw [rr,cr,show c i - (c i - j) + 1 = j + 1 by ring,left] at h
      exact h
    refine ⟨line,fun i => ⟨?_,?_⟩,?_⟩
    · have p:=period i 0; rw [zero_add,line i (n : ℤ),zpow_natCast] at p; exact p
    · intro t; rw [←line]; exact palette i t
    · intro i; have p:=left i 0; rw [sub_zero,line (r i) (c i)] at p
      unfold mate; rw [←p,←Perm.mul_apply,←zpow_add]; simp
  · rintro ⟨line,localOK,paired⟩
    have left i t : w (r i) (c i - t) = a (w i t) := by
      rw [line (r i),paired,line i t,reverse a b ha hb]; unfold mate
      rw [←Perm.mul_apply,←zpow_add,show c i - t+ -c i= -t by ring]
    refine ⟨?_,?_,left,?_⟩
    · intro i t; rw [line i (t + n),line i t,zpow_add,Perm.mul_apply,zpow_natCast,(localOK i).1]
    · intro i t; rw [line i t]; exact (localOK i).2 t
    · intro i t; have h:=line (r i) (c i - t + 1); rw [tick,←line,left] at h
      simpa only [Perm.mul_apply,ha (w i t)] using h

/-- **A prescribed seed extends exactly when its orbit permits it and every menu is nonempty.**
Let the stride cycles have natural period $n$, with integer offsets and a
linearly ordered index set. The cycle pairing and both alphabet permutations
are involutions, and paired cycles have the same mirror offset. Site palettes
can vary arbitrarily. A word with prescribed symbol $x$ at offset zero on
cycle $j$ exists exactly when $x$ is in its menu and each cycle has a nonempty
menu. Thus the remaining cycles impose no further condition on that symbol.
On a self-paired cycle the reflected seed constraint is additional to ordinary
lap closure. This includes the formal zero-period case.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indexed strings, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed words. The independent seed combination and forced-site criterion are local.
Proved here. -/
theorem prescribed {J A : Type*} [LinearOrder J] (n : ℕ) (r : J → J) (rr : Function.Involutive r)
    (c : J → ℤ) (cr : ∀ i, c (r i) = c i) (a b : Perm A) (ha : Function.Involutive a)
    (hb : Function.Involutive b) (pal : J → ℤ → A → Prop) (j : J) (x : A) :
    (∃ w, fits n r c a b pal w ∧ w j 0 = x) ↔
      menu n r c a b pal j x ∧ ∀ i, ∃ y, menu n r c a b pal i y := by
  classical
  constructor
  · rintro ⟨w,fit,rfl⟩
    obtain ⟨_,ok,paired⟩ := (decode n r rr c cr a b ha hb pal w).mp fit
    have all i : menu n r c a b pal i (w i 0) := by
      refine ⟨(ok i).1,(ok i).2,?_,?_,?_⟩
      · rw [←paired]; exact (ok _).1
      · rw [←paired]; exact (ok _).2
      · intro eq; rw [←paired,eq]
    exact ⟨all _,fun i => ⟨_,all _⟩⟩
  · rintro ⟨atJ,all⟩; choose y hy using all
    let M := fun i => mate a b (c i)
    have back i z : M (r i) (M i z) = z := by dsimp [M]; rw [cr,twice a b ha hb]
    let seed := fun i => if i = j then x else if i = r j then M j x else
      if i ≤ r i then y i else M (r i) (y (r i))
    have gj : seed j = x := by simp [seed]
    have sel i : localFit n (b * a) pal i (seed i) := by
      by_cases eq : i = j
      · subst i; rw [gj]; exact ⟨atJ.1,atJ.2.1⟩
      by_cases z : i = r j
      · subst i; simp only [seed,ite_eq_right eq]; exact ⟨atJ.2.2.1,atJ.2.2.2.1⟩
      by_cases l : i ≤ r i
      · simp only [seed,ite_eq_right eq,ite_eq_right z,ite_eq_left l]; exact ⟨(hy i).1,(hy i).2.1⟩
      · simp only [seed,ite_eq_right eq,ite_eq_right z,ite_eq_right l]
        simpa only [rr i] using (show localFit n (b * a) pal (r (r i)) (M (r i) (y (r i))) from
          ⟨(hy (r i)).2.2.1,(hy (r i)).2.2.2.1⟩)
    have partner i : seed (r i) = M i (seed i) := by
      by_cases e : i = j
      · subst i; rw [gj]; by_cases z : r j = j
        · rw [z,gj]; exact (atJ.2.2.2.2 z).symm
        · simp [seed,z]
      by_cases z : i = r j
      · subst i; rw [rr j,gj]
        have h : seed (r j) = M j x := by simp [seed,e]
        rw [h,back]
      have n1 : r i≠j := fun a => z (rr i ▸ congrArg r a)
      have n2 : r i≠r j := fun a => e (rr.injective a)
      by_cases fixed : r i = i
      · rw [fixed]; simpa [seed,e,z,le_of_eq fixed.symm] using ((hy i).2.2.2.2 fixed).symm
      · by_cases less : i < r i
        · simp [seed,n1,n2,e,z,rr i,less.le,not_le_of_gt less]
        · have lt : r i < i := lt_of_le_of_ne (le_of_not_gt less) fixed
          simp only [seed,ite_eq_right e,ite_eq_right z,ite_eq_right n1,ite_eq_right n2,
            rr i,ite_eq_left lt.le,ite_eq_right (not_le_of_gt lt)]
          simpa only [rr i] using (back (r i) (y (r i))).symm
    let w := fun i (t : ℤ) => ((b * a) ^ t) (seed i)
    have at0 i : w i 0 = seed i := by simp [w]
    refine ⟨w,(decode n r rr c cr a b ha hb pal w).mpr ⟨?_,?_,?_⟩,(at0 _).trans gj⟩
    · intro i t; rw [at0]
    · intro i; rw [at0]; exact sel i
    · intro i; rw [at0,at0]; exact partner i

end MirrorPalette
