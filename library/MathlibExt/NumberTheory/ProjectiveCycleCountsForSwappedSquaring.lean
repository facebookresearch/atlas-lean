/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Determine the projective cycle counts for swapped squaring -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def p (i : Fin 3) : ℕ :=
  ![19, 37, 73] i

private def total (i : Fin 3) : ℕ :=
  p i * p i + p i + 1

private def normal (i : Fin 3) (x y z : ZMod (p i)) : ℕ :=
  let q := p i;
  if z ≠ 0 then (x * z⁻¹).val + q * (y * z⁻¹).val
  else if y ≠ 0 then q * q + (x * y⁻¹).val else q * q + q

private def repr (i : Fin 3) (n : ℕ) : ZMod (p i) × ZMod (p i) × ZMod (p i) :=
  let q := p i;
  if n < q * q then (↑(n % q), ↑(n / q), 1)
  else if n < q * q + q then (↑(n - q * q), 1, 0) else (1, 0, 0)

private def step (i : Fin 3) (n : ℕ) : ℕ :=
  let q := p i;
  if n < q * q then (n / q) ^ 2 % q + q * ((n % q) ^ 2 % q)
  else
    if n = q * q then q * q + q
    else if n = q * q + q then q * q else q * q + (((n - q * q : ℕ) : ZMod q)⁻¹ ^ 2).val

private def orbit (i : Fin 3) (n x : ℕ) : ℕ :=
  (step i)^[n] x

private def firstC (i : Fin 3) (x e r : ℕ) : Prop :=
  Function.minimalPeriod (step i) (orbit i e x) = r ∧
    0 < r ∧ ∀ n : Fin e, Function.minimalPeriod (step i) (orbit i n x) = 0

private noncomputable def countC (i : Fin 3) (e r : ℕ) : ℕ :=
  (List.range (total i)).countP
    (fun x ↦
      decide
        (Function.minimalPeriod (step i) (orbit i e x) = r ∧
          0 < r ∧ ∀ n : Fin e, Function.minimalPeriod (step i) (orbit i n x) = 0))

private def rvals (j : Fin 4) : ℕ :=
  ![1, 2, 3, 6] j

private def nums (e j : Fin 4) : ℕ :=
  ![(![7, 14, 12, 78] : Fin 4 → ℕ), (![12, 24, 24, 210] : Fin 4 → ℕ),
      (![42, 84, 84, 816] : Fin 4 → ℕ), (![156, 312, 312, 3216] : Fin 4 → ℕ)]
    e j

private theorem cycleC {α : Type*} (f : α → α) (x : α) (r : ℕ) (hp : 0 < r) (h : f^[r] x = x)
    (hn : ∀ m : ℕ, 0 < m → m < r → f^[m] x ≠ x) : Function.minimalPeriod f x = r := by
  have ht : Function.IsPeriodicPt f r x := h; have pos := ht.minimalPeriod_pos hp;
  have le := ht.minimalPeriod_le hp; by_contra ne;
  exact hn _ pos (by omega) (Function.iterate_minimalPeriod)

private theorem uniqueC {α : Type*} (f : α → α) (x : α) (e r : ℕ) (hp : 0 < r)
    (h : f^[e + r] x = f^[e] x) (minR : ∀ n : ℕ, 0 < n → n < r → f^[e + n] x ≠ f^[e] x)
    (minE : ∀ n : ℕ, n < e → f^[n + r] x ≠ f^[n] x) :
    Function.minimalPeriod f (f^[e] x) = r ∧
      0 < r ∧ ∀ n : ℕ, n < e → Function.minimalPeriod f (f^[n] x) = 0 := by
  have add (n t : ℕ) : f^[n + t] x = f^[t] (f^[n] x) := by
    rw [Nat.add_comm, Function.iterate_add_apply]
  have h' : Function.IsPeriodicPt f r (f^[e] x) := (add e r).symm.trans h
  refine ⟨cycleC f _ r hp h' (fun n a b ↦ by rw [← add]; exact minR n a b), hp, ?_⟩
  intro n hn; apply Function.minimalPeriod_eq_zero_of_notMem_periodicPts; intro hper
  have sub : e = n + (e - n) := by omega
  have hh : Function.IsPeriodicPt f r (f^[e - n] (f^[n] x)) := by rw [← add, ← sub]; exact h'
  have small := Function.isPeriodicPt_of_mem_periodicPts_of_isPeriodicPt_iterate hper hh;
  exact minE n hn ((add n r).trans small)

private theorem primeC (i : Fin 3) : Nat.Prime (p i) := by fin_cases i <;> decide

private theorem scal (i : Fin 3) (x y z t : ZMod (p i)) (h : t ≠ 0) :
    normal i (t * x) (t * y) (t * z) = normal i x y z := by
  let pp : Fact (p i).Prime := ⟨primeC i⟩
  have cancel (a b : ZMod (p i)) : t * a * (b⁻¹ * t⁻¹) = a * b⁻¹ := by
    calc
      _ = (t * t⁻¹) * (a * b⁻¹) := by ring
      _ = _ := by simp [h]
  unfold normal; by_cases hz : z = 0 <;> by_cases hy : y = 0 <;> simp [cancel, hz, hy, h]

private theorem reprNormal (i : Fin 3) (x y z : ZMod (p i)) (nz : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    ∃ t : ZMod (p i), t ≠ 0 ∧ repr i (normal i x y z) = (t * x, t * y, t * z) := by
  let pp : Fact (p i).Prime := ⟨primeC i⟩; have pn : 0 < p i := (primeC i).pos
  have zpos : NeZero (p i) := ⟨pn.ne'⟩
  by_cases hz : z = 0
  · subst z; by_cases hy : y = 0
    · subst y; have hx : x ≠ 0 := by simpa using nz
      refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩; have notlt : ¬p i * p i + p i < p i * p i := by omega
      simp [normal, repr, hx, notlt]
    · refine ⟨y⁻¹, inv_ne_zero hy, ?_⟩; have lt := (x * y⁻¹).val_lt;
      have lo : ¬p i * p i + (x * y⁻¹).val < p i * p i := by omega
      have hi : p i * p i + (x * y⁻¹).val < p i * p i + p i := by omega
      simp [normal, repr, hy, lo, hi, mul_comm]
  · refine ⟨z⁻¹, inv_ne_zero hz, ?_⟩; let a := (x * z⁻¹).val; let b := (y * z⁻¹).val;
    have ha : a < p i := (x * z⁻¹).val_lt; have hb : b < p i := (y * z⁻¹).val_lt
    have hh : a + p i * b < p i * p i := by
      nlinarith [Nat.mul_le_mul_left (p i) (show b + 1 ≤ p i by omega)]
    have h1 : (a + p i * b) % p i = a := by simp [Nat.add_mod, Nat.mod_eq_of_lt ha]
    have h2 : (a + p i * b) / p i = b := by
      rw [Nat.add_mul_div_left _ _ pn, Nat.div_eq_of_lt ha, Nat.zero_add]
    unfold normal; dsimp only; rw [ite_eq_left hz]; change repr i (a + p i * b) = _;
    unfold repr; dsimp only; rw [ite_eq_left hh, h1, h2]; dsimp [a, b]; simp [mul_comm, hz]

private def profileP0 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 75370018881 else 496549050570)
      else (if x < 3 then 221661702342 else 346221250758))
    else
      (if x < 6 then (if x < 5 then 496377215438 else 393474423246)
      else (if x < 7 then 496553638347 else 393474423246)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 493332412878 else 496276814286)
      else (if x < 11 then 221407025254 else 221398904270))
    else
      (if x < 14 then (if x < 13 then 487686519238 else 218454497734)
      else (if x < 15 then 212984863174 else 496284940486))))

private def profileP1 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 483265809870 else 487783078094)
      else (if x < 3 then 350256314689 else 324754946378))
    else
      (if x < 6 then (if x < 5 then 496548264394 else 221566413262)
      else (if x < 7 then 487955306694 else 496541841870)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 496553638347 else 393474423246)
      else (if x < 11 then 212817348686 else 496373274945))
    else
      (if x < 14 then (if x < 13 then 496415086798 else 324749572558)
      else (if x < 15 then 492258671050 else 496553635278))))

private def profileP2 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 393474423246 else 493332412878)
      else (if x < 3 then 496553638350 else 496553638254))
    else
      (if x < 6 then (if x < 5 then 496553635278 else 496553540046)
      else (if x < 7 then 209587747014 else 496452712654)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 221667080390 else 487851497670)
      else (if x < 11 then 320451328462 else 492124453326))
    else
      (if x < 14 then (if x < 13 then 496553634126 else 106412999753)
      else (if x < 15 then 390071684385 else 758097677419))))

private def profileP3 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 75772811726 else 779761572042)
      else (if x < 3 then 84509670102 else 213358430666))
    else
      (if x < 6 then (if x < 5 then 771439495510 else 762694551761)
      else (if x < 7 then 505420651218 else 633845799510)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 766322629166 else 780298571478)
      else (if x < 11 then 780298574550 else 780298571382))
    else
      (if x < 14 then (if x < 13 then 780298574550 else 501922617974)
      else (if x < 15 then 496562035406 else 780290185931))))

private def profileP4 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 496461634006 else 668360981198)
      else (if x < 3 then 780021742030 else 780021477070))
    else
      (if x < 6 then (if x < 5 then 771607973334 else 505042909910)
      else (if x < 7 then 780029868758 else 780298574550)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 776976685782 else 780295330518)
      else (if x < 11 then 780298574550 else 780293200598))
    else
      (if x < 14 then (if x < 13 then 775869258294 else 780298574422)
      else (if x < 15 then 775869385430 else 608499877586))))

private def profileP5 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 230534109382 else 677202303190)
      else (if x < 3 then 776708250307 else 771699972566))
    else
      (if x < 6 then (if x < 5 then 775860984022 else 608365533910)
      else (if x < 7 then 780298410706 else 642854378198)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 780294376145 else 768218438230)
      else (if x < 11 then 659753752790 else 505420651222))
    else
      (if x < 14 then (if x < 13 then 771423162070 else 84496472782)
      else (if x < 15 then 591185525442 else 230408004678))))

private def profileP6 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 775995218646 else 775729653806)
      else (if x < 3 then 505005037766 else 353750174414))
    else
      (if x < 6 then (if x < 5 then 780290180814 else 320468474326)
      else (if x < 7 then 771440065102 else 780018587850)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 779752774342 else 771705395414)
      else (if x < 11 then 505143311062 else 780029500118))
    else
      (if x < 14 then (if x < 13 then 677219359446 else 677219359446)
      else (if x < 15 then 780298571478 else 780298571478))))

private def profileP7 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 780294249174 else 774795483734)
      else (if x < 3 then 780298574422 else 775835830998))
    else
      (if x < 6 then (if x < 5 then 642859616977 else 677118696150)
      else (if x < 7 then 780298574550 else 780298574550)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 777077349078 else 762581834451)
      else (if x < 11 then 213342965198 else 779761703118))
    else
      (if x < 14 then (if x < 13 then 221952817878 else 213261867470)
      else (if x < 15 then 777077348822 else 677219359446))))

private def profileP8 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 780298574550 else 780298571478)
      else (if x < 3 then 780298476246 else 780298574454))
    else
      (if x < 6 then (if x < 5 then 780298476246 else 780298574550)
      else (if x < 7 then 780298574547 else 777077346006)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 780298574550 else 780298574547)
      else (if x < 11 then 780197911254 else 677219359446))
    else
      (if x < 14 then (if x < 13 then 780197911254 else 777077349078)
      else (if x < 15 then 780298574550 else 780298574454))))

private def profileP9 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 496830729942 else 505051462102)
      else (if x < 3 then 771708631502 else 505420405462))
    else
      (if x < 6 then (if x < 5 then 502187899342 else 780298566350)
      else (if x < 7 then 780298571475 else 780298574550)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 780298574550 else 780298476150)
      else (if x < 11 then 776003607122 else 776003439313))
    else
      (if x < 14 then (if x < 13 then 642859621078 else 642691712726)
      else (if x < 15 then 780294380246 else 777077349078))))

private def profileP10 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 777077349078 else 780298574454)
      else (if x < 3 then 780298574454 else 771339270870))
    else
      (if x < 6 then (if x < 5 then 771431553494 else 505316850390)
      else (if x < 7 then 771431553750 else 84502076110)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 625545263810 else 230374451238)
      else (if x < 11 then 774921476822 else 775730701390))
    else
      (if x < 14 then (if x < 13 then 505005037766 else 320463129294)
      else (if x < 15 then 780290181838 else 353754503638))))

private def profileP11 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 771440065070 else 779921078730)
      else (if x < 3 then 776800254670 else 771708639702))
    else
      (if x < 6 then (if x < 5 then 505143573110 else 638295944918)
      else (if x < 7 then 775999412950 else 780293331537)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 780130802390 else 780164225586)
      else (if x < 11 then 496822078166 else 496553900758))
    else
      (if x < 14 then (if x < 13 then 780298211030 else 496553908843)
      else (if x < 15 then 505143843286 else 774929865266))))

private def profileP12 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 776003472082 else 642859621078)
      else (if x < 3 then 608365529814 else 780293331670))
    else
      (if x < 6 then (if x < 5 then 780298574550 else 780194765526)
      else (if x < 7 then 780298473174 else 780298574550)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 771439663830 else 762832869590)
      else (if x < 11 then 502199327446 else 768201939670))
    else
      (if x < 14 then (if x < 13 then 221935524558 else 763118434918)
      else (if x < 15 then 230542129350 else 780290185942))))

private def profileP13 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 780029868235 else 677219093702)
      else (if x < 3 then 780298574550 else 673998133974))
    else
      (if x < 6 then (if x < 5 then 780298574550 else 777077349078)
      else (if x < 7 then 608223044950 else 642578201166)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 771708639702 else 500844280530)
      else (if x < 11 then 36832754385 else 121451949427))
    else
      (if x < 14 then (if x < 13 then 656712240417 else 398948945523)
      else (if x < 15 then 124062838049 else 624985974371))))

private def profileP14 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1059047955398 else 771826351062)
      else (if x < 3 then 651445365598 else 789140433886))
    else
      (if x < 6 then (if x < 5 then 926067677390 else 917603568606)
      else (if x < 7 then 1063501650906 else 784170056414)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 207310244318 else 869826001106)
      else (if x < 11 then 509187422942 else 1055042366422))
    else
      (if x < 14 then (if x < 13 then 1063238073297 else 1046863354326)
      else (if x < 15 then 776011840474 else 1046703995737))))

private def profileP15 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 904184945630 else 212918156246)
      else (if x < 3 then 488509381318 else 1038273698686))
    else
      (if x < 6 then (if x < 5 then 780206570190 else 1038273706718)
      else (if x < 7 then 514278403806 else 780567280606)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 513474001875 else 488514485214)
      else (if x < 11 then 634000994014 else 647162972882))
    else
      (if x < 14 then (if x < 13 then 789165341521 else 608637508313)
      else (if x < 15 then 789031373782 else 1063766416350))))

private def profileP16 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 788762946518 else 883386280657)
      else (if x < 3 then 613063556054 else 642725665618))
    else
      (if x < 6 then (if x < 5 then 1055428122822 else 1064035121606)
      else (if x < 7 then 789165322182 else 960964033142)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 951552012230 else 1055453572574)
      else (if x < 11 then 127740631763 else 1063775074782))
    else
      (if x < 14 then (if x < 13 then 505160628678 else 1064043412430)
      else (if x < 15 then 1064043510750 else 1063939701726))))

private def profileP17 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1060822285278 else 1064043510750)
      else (if x < 3 then 1063942847454 else 957743070174))
    else
      (if x < 6 then (if x < 5 then 1064043510750 else 1064043510750)
      else (if x < 7 then 1055176481755 else 1052232080342)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1063766678494 else 1060550433502)
      else (if x < 11 then 780307222494 else 960963935190))
    else
      (if x < 14 then (if x < 13 then 1064034851702 else 686086126294)
      else (if x < 15 then 788896898014 else 1059744209622))))

private def profileP18 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1063903914974 else 1064038267870)
      else (if x < 3 then 1059748379481 else 1064043510622))
    else
      (if x < 6 then (if x < 5 then 1059748543454 else 887944608606)
      else (if x < 7 then 1064043346910 else 1063904930782)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 624987831134 else 1059014400966)
      else (if x < 11 then 771792796630 else 651444316990))
    else
      (if x < 14 then (if x < 13 then 789140433886 else 926067677390)
      else (if x < 15 then 917570014174 else 1063500602329))))

private def profileP19 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 784169007838 else 492120263134)
      else (if x < 3 then 904419572177 else 509455858398))
    else
      (if x < 6 then (if x < 5 then 1055042399190 else 1063506475986)
      else (if x < 7 then 1046863362518 else 776011873241)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1046712384346 else 869020949470)
      else (if x < 11 then 887261543382 else 922175372126))
    else
      (if x < 14 then (if x < 13 then 926604557273 else 1059743169502)
      else (if x < 15 then 1064039316286 else 1064043510750))))

private def profileP20 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 926599314270 else 1059748539198)
      else (if x < 3 then 922141817822 else 1058670607322))
    else
      (if x < 6 then (if x < 5 then 1064043510654 else 1064043510750)
      else (if x < 7 then 1064043409374 else 1064040365022)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1064043510750 else 1064043412446)
      else (if x < 11 then 1063939701726 else 1064043510750))
    else
      (if x < 14 then (if x < 13 then 1060822285278 else 1052223691478)
      else (if x < 15 then 1060713233110 else 789165333459))))

private def profileP21 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1064043248342 else 1055176489942)
      else (if x < 3 then 1055453575902 else 780575660758))
    else
      (if x < 6 then (if x < 5 then 1063771830910 else 780306873046)
      else (if x < 7 then 1064043510742 else 1063942847454)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1064043510750 else 1063942749150)
      else (if x < 11 then 1064043510654 else 1060822282206))
    else
      (if x < 14 then (if x < 13 then 1064043510747 else 1060822285278)
      else (if x < 15 then 1064043510750 else 1064043510750))))

private def profileP22 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1060822285278 else 1064043510750)
      else (if x < 3 then 1060819139550 else 1064043507678))
    else
      (if x < 6 then (if x < 5 then 960964197342 else 1064043510654)
      else (if x < 7 then 960964295646 else 1064043510750)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1064043510750 else 1064043510750)
      else (if x < 11 then 1063942847454 else 1064040365022))
    else
      (if x < 14 then (if x < 13 then 1063942844382 else 1063942844382)
      else (if x < 15 then 1064043412446 else 1064043507678))))

private def profileP23 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1064043510750 else 762565327838)
      else (if x < 3 then 1063481465798 else 771960568787))
    else
      (if x < 6 then (if x < 5 then 785667292126 else 789137292251)
      else (if x < 7 then 1063405967566 else 1055176645502)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1063505845214 else 788603566718)
      else (if x < 11 then 1059597015518 else 922136574937))
    else
      (if x < 14 then (if x < 13 then 1059748543454 else 1063909157854)
      else (if x < 15 then 1064043346906 else 1064043510750))))

private def profileP24 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1059748412377 else 1063909292890)
      else (if x < 3 then 886737697758 else 496973446110))
    else
      (if x < 6 then (if x < 5 then 497099419342 else 1046762970078)
      else (if x < 7 then 780307233486 else 943784426206)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 511054396030 else 780567280606)
      else (if x < 11 then 513742437334 else 497107565531))
    else
      (if x < 14 then (if x < 13 then 771439852254 else 788893752022)
      else (if x < 15 then 789165338582 else 777354435294))))

private def profileP25 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 789165595606 else 1063763172318)
      else (if x < 3 then 788897168342 else 1055185140342))
    else
      (if x < 6 then (if x < 5 then 789056551894 else 780298738646)
      else (if x < 7 then 1063942847454 else 1064043412446)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 960964295646 else 1064043510750)
      else (if x < 11 then 1063939701726 else 1064043510750))
    else
      (if x < 14 then (if x < 13 then 1064043507678 else 1060822285278)
      else (if x < 15 then 1064040365022 else 1064038263646))))

private def profileP26 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1064043375417 else 922309585886)
      else (if x < 3 then 892240624478 else 1064043510750))
    else
      (if x < 6 then (if x < 5 then 926599314398 else 1063905094622)
      else (if x < 7 then 1064043510622 else 892244649818)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1063909124958 else 1064038132574)
      else (if x < 11 then 926604426206 else 1063875734489))
    else
      (if x < 14 then (if x < 13 then 1064043510746 else 1063909293022)
      else (if x < 15 then 1059580640217 else 1064043506654))))

private def profileP27 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1064039181118 else 780197914586)
      else (if x < 3 then 789156952798 else 948884437982))
    else
      (if x < 6 then (if x < 5 then 1055444917214 else 780575407067)
      else (if x < 7 then 960955906774 else 1063766424286)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1064035113595 else 1055444925398)
      else (if x < 11 then 608361467606 else 1059332086742))
    else
      (if x < 14 then (if x < 13 then 780433062870 else 651445365598)
      else (if x < 15 then 789157210078 else 891976374998))))

private def profileP28 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 917603568606 else 1063770610650)
      else (if x < 3 then 783347972830 else 780294375134))
    else
      (if x < 6 then (if x < 5 then 1055184878198 else 788894022366)
      else (if x < 7 then 1055176752086 else 1060553849814)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1055352543955 else 780306971614)
      else (if x < 11 then 952365710302 else 1055185132510))
    else
      (if x < 14 then (if x < 13 then 1063766413270 else 1064040365022)
      else (if x < 15 then 1060819041246 else 1064043510750))))

private def profileP29 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1064043510750 else 1064043510750)
      else (if x < 3 then 1064043510750 else 960964295646))
    else
      (if x < 6 then (if x < 5 then 1064043507582 else 651726650238)
      else (if x < 7 then 647162972881 else 789165341490)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 642964740826 else 789031372758)
      else (if x < 11 then 1063766416350 else 788729392086))
    else
      (if x < 14 then (if x < 13 then 917746050770 else 646349552598)
      else (if x < 15 then 608365927250 else 1060822285278))))

private def profileP30 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1060721621982 else 1064043510747)
      else (if x < 3 then 1064043510750 else 1064043510750))
    else
      (if x < 6 then (if x < 5 then 1064043510750 else 1064043510750)
      else (if x < 7 then 1064040266622 else 1064043412446)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1060822285278 else 1064040365022)
      else (if x < 11 then 1064043510750 else 1064043510747))
    else
      (if x < 14 then (if x < 13 then 1060721621982 else 1064043510750)
      else (if x < 15 then 1064043412446 else 960964295646))))

private def profileP31 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1063942847454 else 1063909157854)
      else (if x < 3 then 1064039148382 else 892244655070))
    else
      (if x < 6 then (if x < 5 then 1063909287898 else 1064043510746)
      else (if x < 7 then 1063909293022 else 1058540420058)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1064043505630 else 1064039180126)
      else (if x < 11 then 960964291546 else 1064043510750))
    else
      (if x < 14 then (if x < 13 then 1064043507678 else 1064043510750)
      else (if x < 15 then 1060819139550 else 1064043412350))))

private def profileP32 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1064043510750 else 1063942847454)
      else (if x < 3 then 1064043510750 else 762565327835))
    else
      (if x < 6 then (if x < 5 then 1063481462726 else 771957419894)
      else (if x < 7 then 788888517598 else 789140437982)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1063506630862 else 1055176743902)
      else (if x < 11 then 960325966814 else 685524351707))
    else
      (if x < 14 then (if x < 13 then 1064026200542 else 1064043510750)
      else (if x < 15 then 960964295646 else 1060822285278))))

private def profileP33 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 960961149918 else 960961149918)
      else (if x < 3 then 1063942847454 else 1064040365022))
    else
      (if x < 6 then (if x < 5 then 1064043510750 else 1064043510750)
      else (if x < 7 then 1064043507678 else 1063942847454)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1064043510750 else 960964295646)
      else (if x < 11 then 1060819139454 else 1064043510750))
    else
      (if x < 14 then (if x < 13 then 1064043510750 else 1064043510747)
      else (if x < 15 then 789165505502 else 788896897750))))

private def profileP34 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 789165341654 else 780575660670)
      else (if x < 3 then 785944370131 else 1060545190782))
    else
      (if x < 6 then (if x < 5 then 685817953142 else 1051963914966)
      else (if x < 7 then 789157215190 else 780298836950)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1055436516814 else 1064035121614)
      else (if x < 11 then 789162081230 else 1063942585046))
    else
      (if x < 14 then (if x < 13 then 1054899665870 else 1055450429918)
      else (if x < 15 then 502375865046 else 1063775074782))))

private def profileP35 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 402081413582 else 788350998734)
      else (if x < 3 then 1063775058142 else 1063930788062))
    else
      (if x < 6 then (if x < 5 then 1060813888214 else 762850539742)
      else (if x < 7 then 789064924126 else 682864892638)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1055453559750 else 771977328862)
      else (if x < 11 then 1055176481227 else 1055453305814))
    else
      (if x < 14 then (if x < 13 then 1063763532766 else 1063774706398)
      else (if x < 15 then 780304079742 else 1064040102774))))

private def profileP36 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1064034848726 else 789165341302)
      else (if x < 3 then 788896898014 else 960964287190))
    else
      (if x < 6 then (if x < 5 then 1064043510750 else 1064043507678)
      else (if x < 7 then 1064043510750 else 1060819139550)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1064043412350 else 1064043510750)
      else (if x < 11 then 1063942847454 else 1064043510750))
    else
      (if x < 14 then (if x < 13 then 1064043510747 else 1064043510750)
      else (if x < 15 then 1060822285278 else 1063942847454))))

private def profileP37 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1060822186974 else 1060822186974)
      else (if x < 3 then 1064040365022 else 1064043412446))
    else
      (if x < 6 then (if x < 5 then 1064043510750 else 496570956766)
      else (if x < 7 then 1046326409686 else 513650061022)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1055176752086 else 1063506639830)
      else (if x < 11 then 1046863362518 else 780306971614))
    else
      (if x < 14 then (if x < 13 then 1043625376734 else 1046326762363)
      else (if x < 15 then 1063489584083 else 1064043507678))))

private def profileP38 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1063942847454 else 1064043510750)
      else (if x < 3 then 960964295646 else 1060819139454))
    else
      (if x < 6 then (if x < 5 then 1064043510750 else 1064043510750)
      else (if x < 7 then 1064043510747 else 926604458974)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 922309585882 else 1064043510617)
      else (if x < 11 then 892105358297 else 1063909288926))
    else
      (if x < 14 then (if x < 13 then 1064043510750 else 1063909288926)
      else (if x < 15 then 892244650969 else 887949851614))))

private def profileP39 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 926470339418 else 1063942847454)
      else (if x < 3 then 1064043412446 else 960964295646))
    else
      (if x < 6 then (if x < 5 then 1064043510750 else 1063939701726)
      else (if x < 7 then 1064043510750 else 1064043507678)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1060822285278 else 1064040365022)
      else (if x < 11 then 960964295646 else 957743070174))
    else
      (if x < 14 then (if x < 13 then 1064043510654 else 1064043510750)
      else (if x < 15 then 1064043510750 else 1064043510750))))

private def profileP40 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1064043510750 else 1063939698654)
      else (if x < 3 then 1064040365022 else 1055042096094))
    else
      (if x < 6 then (if x < 5 then 1055447927638 else 926327593950)
      else (if x < 7 then 1063607028441 else 780307225562)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1063909030870 else 1059571981265)
      else (if x < 11 then 789165337302 else 788892568382))
    else
      (if x < 14 then (if x < 13 then 1064043497170 else 1064043510654)
      else (if x < 15 then 1064043412347 else 1064043510750))))

private def profileP41 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1064043510750 else 1064043510750)
      else (if x < 3 then 1064043510750 else 957739924446))
    else
      (if x < 6 then (if x < 5 then 1060822285278 else 780298845150)
      else (if x < 7 then 1063766678483 else 780567182294)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 788888517598 else 685977336798)
      else (if x < 11 then 1063771918038 else 1055176743902))
    else
      (if x < 14 then (if x < 13 then 1060553579486 else 788888779486)
      else (if x < 15 then 775869389438 else 913277942481))))

private def profileP42 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 784602200798 else 1055042399190)
      else (if x < 3 then 1063774911442 else 1055453305558))
    else
      (if x < 6 then (if x < 5 then 776011873241 else 1055310707546)
      else (if x < 7 then 877879319518 else 780164193238)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 780567272147 else 1055453567966)
      else (if x < 11 then 780307230326 else 1055453477598))
    else
      (if x < 14 then (if x < 13 then 789156944606 else 780567277534)
      else (if x < 15 then 788885535702 else 780575407070))))

private def profileP43 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 917636872926 else 922309585881)
      else (if x < 3 then 1064043510586 else 926432590810))
    else
      (if x < 6 then (if x < 5 then 1063909287902 else 1064043510750)
      else (if x < 7 then 1063875734494 else 926604421082)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 921235848158 else 892110601050)
      else (if x < 11 then 892244654938 else 1064043506521))
    else
      (if x < 14 then (if x < 13 then 1059614325598 else 1058674670554)
      else (if x < 15 then 1064043510750 else 1059748379614))))

private def profileP44 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1064039185246 else 926604557274)
      else (if x < 3 then 1058674796346 else 1060822285274))
    else
      (if x < 6 then (if x < 5 then 1064040365022 else 1064043510750)
      else (if x < 7 then 1064043510747 else 1060721621982)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1064043510750 else 1064043412446)
      else (if x < 11 then 960964295646 else 1063942847454))
    else
      (if x < 14 then (if x < 13 then 952097266654 else 1055352642518)
      else (if x < 15 then 1063766678494 else 1063774804606))))

private def profileP45 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 674006784990 else 1064043248598)
      else (if x < 3 then 1064031706070 else 789165341398))
    else
      (if x < 6 then (if x < 5 then 785675672539 else 126909373142)
      else (if x < 7 then 789148039902 else 1054915915742)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1055444917214 else 502472604638)
      else (if x < 11 then 1064026634854 else 1063766424286))
    else
      (if x < 14 then (if x < 13 then 1063926045406 else 1055436012502)
      else (if x < 15 then 892105865931 else 1059608919006))))

private def profileP46 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1063909293022 else 926600358750)
      else (if x < 3 then 1064043505630 else 892244818910))
    else
      (if x < 6 then (if x < 5 then 926470335454 else 1064039316442)
      else (if x < 7 then 1058502704094 else 496566757342)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1046326507990 else 513750825598)
      else (if x < 11 then 952097536982 else 1063405976438))
    else
      (if x < 14 then (if x < 13 then 1043642137046 else 780303822814)
      else (if x < 15 then 1046846602206 else 1046326759390))))

private def profileP47 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1063489584086 else 1064043510750)
      else (if x < 3 then 1064043510750 else 960964295643))
    else
      (if x < 6 then (if x < 5 then 1063942847454 else 1063942847451)
      else (if x < 7 then 1060822285275 else 1063942847454)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1064043510750 else 1064043510750)
      else (if x < 11 then 1064043510750 else 1064043412446))
    else
      (if x < 14 then (if x < 13 then 1064043510750 else 960964197246)
      else (if x < 15 then 1064043510750 else 1060819139547))))

private def profileP48 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1064043510750 else 1064040365022)
      else (if x < 3 then 1064043510750 else 1064043510750))
    else
      (if x < 6 then (if x < 5 then 1064040365022 else 1064043510750)
      else (if x < 7 then 1064040361950 else 1064043510747)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 960863632254 else 1064043510750)
      else (if x < 11 then 1063942847454 else 1064043510750))
    else
      (if x < 14 then (if x < 13 then 685809294046 else 957474626270)
      else (if x < 15 then 1064034859646 else 1064035113686))))

private def profileP49 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 780298844894 else 789165595614)
      else (if x < 3 then 789165333214 else 1055349755862))
    else
      (if x < 6 then (if x < 5 then 780564126430 else 1064040364758)
      else (if x < 7 then 1064043510750 else 1060721621982)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 960964295646 else 1064043510750)
      else (if x < 11 then 1060822285278 else 960964295646))
    else
      (if x < 14 then (if x < 13 then 1064043510747 else 1064043510750)
      else (if x < 15 then 1059743169406 else 1063871409118))))

private def profileP50 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1064039316446 else 1058674670394)
      else (if x < 3 then 1064043510622 else 1059748543454))
    else
      (if x < 6 then (if x < 5 then 921231653694 else 1064043379678)
      else (if x < 7 then 1063904962526 else 590628059998)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1059046874054 else 771826351062)
      else (if x < 11 then 651445365598 else 789140432862))
    else
      (if x < 14 then (if x < 13 then 891707939022 else 917603568606)
      else (if x < 15 then 1063501650906 else 783062760158))))

private def profileP51 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 492120262110 else 903380433362)
      else (if x < 3 then 508382116574 else 1055008843734))
    else
      (if x < 6 then (if x < 5 then 1063506508754 else 1046863362518)
      else (if x < 7 then 774938131418 else 1046678829882)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 904420875230 else 921621314518)
      else (if x < 11 then 887815633758 else 892244818906))
    else
      (if x < 14 then (if x < 13 then 1058670443486 else 1064039316318)
      else (if x < 15 then 1064043510750 else 892240624478))))

private def profileP52 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1058674796382 else 921101630430)
      else (if x < 3 then 784866442202 else 788896897750))
    else
      (if x < 6 then (if x < 5 then 789165243350 else 780575660766)
      else (if x < 7 then 686086282102 else 1063766416350)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 785672797139 else 1055185140438)
      else (if x < 11 then 789154069462 else 780298836950))
    else
      (if x < 14 then (if x < 13 then 1064043507678 else 1064043510750)
      else (if x < 15 then 1064040266718 else 1063942847454))))

private def profileP53 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 1064043510750 else 1064040365022)
      else (if x < 3 then 1060721621982 else 1064043510750))
    else
      (if x < 6 then (if x < 5 then 960964295646 else 788619803102)
      else (if x < 7 then 1063775058398 else 1064034499038)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 1064035110614 else 771440376283)
      else (if x < 11 then 789165489115 else 789165333118))
    else
      (if x < 14 then (if x < 13 then 1055453559755 else 771977329118)
      else (if x < 15 then 1055042128334 else 1055448943446))))

private def profileP54 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 891967822814 else 1063640581850)
      else (if x < 3 then 780307225562 else 1063909030870))
    else
      (if x < 6 then (if x < 5 then 1058531761106 else 789165336278)
      else (if x < 7 then 788892567390 else 505143577298)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 785927076571 else 1054916180958)
      else (if x < 11 then 1055444914142 else 402618022878))
    else
      (if x < 14 then (if x < 13 then 1064026733259 else 1063665760990)
      else (if x < 15 then 1064026716894 else 952357059446))))

private def profileP55 (x : ℕ) : ℕ :=
  (if x < 8 then
    (if x < 4 then
      (if x < 2 then (if x < 1 then 633820625614 else 1057982602190)
      else (if x < 3 then 771834739670 else 617085626206))
    else
      (if x < 6 then (if x < 5 then 789148822494 else 926067677646)
      else (if x < 7 then 883243829214 else 1063501913050)))
  else
    (if x < 12 then
      (if x < 10 then (if x < 9 then 784178412254 else 104229980638)
      else (if x < 11 then 868717554801 else 404930555515))
    else
      (if x < 14 then (if x < 13 then 948705224563 else 956833787761)
      else (if x < 15 then 940459003251 else 671755071353))))

private def profileP56 (x : ℕ) : ℕ :=
  (if x < 1 then 940366753593 else (if x < 2 then 868717809531 else 2461577075))

private def profile (n : ℕ) : ℕ :=
  let j := n / 8 % 16;
  let s := n / 128;
  let v :=
    (if s < 28 then
      (if s < 14 then
        (if s < 7 then
          (if s < 3 then
            (if s < 1 then profileP0 j else (if s < 2 then profileP1 j else profileP2 j))
          else
            (if s < 5 then (if s < 4 then profileP3 j else profileP4 j)
            else (if s < 6 then profileP5 j else profileP6 j)))
        else
          (if s < 10 then
            (if s < 8 then profileP7 j else (if s < 9 then profileP8 j else profileP9 j))
          else
            (if s < 12 then (if s < 11 then profileP10 j else profileP11 j)
            else (if s < 13 then profileP12 j else profileP13 j))))
      else
        (if s < 21 then
          (if s < 17 then
            (if s < 15 then profileP14 j else (if s < 16 then profileP15 j else profileP16 j))
          else
            (if s < 19 then (if s < 18 then profileP17 j else profileP18 j)
            else (if s < 20 then profileP19 j else profileP20 j)))
        else
          (if s < 24 then
            (if s < 22 then profileP21 j else (if s < 23 then profileP22 j else profileP23 j))
          else
            (if s < 26 then (if s < 25 then profileP24 j else profileP25 j)
            else (if s < 27 then profileP26 j else profileP27 j)))))
    else
      (if s < 42 then
        (if s < 35 then
          (if s < 31 then
            (if s < 29 then profileP28 j else (if s < 30 then profileP29 j else profileP30 j))
          else
            (if s < 33 then (if s < 32 then profileP31 j else profileP32 j)
            else (if s < 34 then profileP33 j else profileP34 j)))
        else
          (if s < 38 then
            (if s < 36 then profileP35 j else (if s < 37 then profileP36 j else profileP37 j))
          else
            (if s < 40 then (if s < 39 then profileP38 j else profileP39 j)
            else (if s < 41 then profileP40 j else profileP41 j))))
      else
        (if s < 49 then
          (if s < 45 then
            (if s < 43 then profileP42 j else (if s < 44 then profileP43 j else profileP44 j))
          else
            (if s < 47 then (if s < 46 then profileP45 j else profileP46 j)
            else (if s < 48 then profileP47 j else profileP48 j)))
        else
          (if s < 53 then
            (if s < 51 then (if s < 50 then profileP49 j else profileP50 j)
            else (if s < 52 then profileP51 j else profileP52 j))
          else
            (if s < 55 then (if s < 54 then profileP53 j else profileP54 j)
            else (if s < 56 then profileP55 j else profileP56 j))))));
  (v >>> (5 * (n % 8))) % 32

private def off (i : Fin 3) : ℕ :=
  ![0, 381, 1788] i

private def vC (i : Fin 3) (x : ℕ) : Prop :=
  (let v := repr i x;
    normal i v.1 v.2.1 v.2.2 = x ∧ step i x = normal i (v.2.1 ^ 2) (v.1 ^ 2) (v.2.2 ^ 2)) ∧
    (let v := profile (off i + x);
    let e := v / 8;
    let r := v % 8;
    0 < r ∧
      e ≤ i.val + 1 ∧
        r ∈ ([1, 2, 3, 6] : List ℕ) ∧
          orbit i (e + r) x = orbit i e x ∧
            (List.range (r - 1)).all
                  (fun t ↦ decide (orbit i (e + (t + 1)) x ≠ orbit i e x)) =
                true ∧
              (List.range e).all (fun n ↦ decide (orbit i (n + r) x ≠ orbit i n x)) = true)

private def v0 (x : ℕ) : Prop :=
  vC 0 x

private theorem co0C0 : ∀ t : Fin 32, v0 (0 + t.val) := by unfold v0 vC; decide +kernel

private theorem co0C1 : ∀ t : Fin 32, v0 (32 + t.val) := by unfold v0 vC; decide +kernel

private theorem co0C2 : ∀ t : Fin 32, v0 (64 + t.val) := by unfold v0 vC; decide +kernel

private theorem co0C3 : ∀ t : Fin 32, v0 (96 + t.val) := by unfold v0 vC; decide +kernel

private theorem co0C4 : ∀ t : Fin 32, v0 (128 + t.val) := by unfold v0 vC; decide +kernel

private theorem co0C5 : ∀ t : Fin 32, v0 (160 + t.val) := by unfold v0 vC; decide +kernel

private theorem co0C6 : ∀ t : Fin 32, v0 (192 + t.val) := by unfold v0 vC; decide +kernel

private theorem co0C7 : ∀ t : Fin 32, v0 (224 + t.val) := by unfold v0 vC; decide +kernel

private theorem co0C8 : ∀ t : Fin 32, v0 (256 + t.val) := by unfold v0 vC; decide +kernel

private theorem co0C9 : ∀ t : Fin 32, v0 (288 + t.val) := by unfold v0 vC; decide +kernel

private theorem co0C10 : ∀ t : Fin 32, v0 (320 + t.val) := by unfold v0 vC; decide +kernel

private theorem co0C11 : ∀ t : Fin 29, v0 (352 + t.val) := by unfold v0 vC; decide +kernel

private theorem co0 (n : ℕ) (hn : n ≤ 380) : v0 n := by
  by_cases high : 352 ≤ n
  · let t : Fin 29 := ⟨n - 352, by omega⟩; have e : 352 + t.val = n := by dsimp [t]; omega
    exact e ▸ co0C11 t
  let b : Fin 11 := ⟨n / 32, by omega⟩; let t : Fin 32 := Fin.ofNat 32 n;
  have h : ∀ b : Fin 11, v0 (32 * b.val + t.val) := by
    intro b; fin_cases b
    · exact co0C0 t
    · exact co0C1 t
    · exact co0C2 t
    · exact co0C3 t
    · exact co0C4 t
    · exact co0C5 t
    · exact co0C6 t
    · exact co0C7 t
    · exact co0C8 t
    · exact co0C9 t
    · exact co0C10 t
  have e : 32 * b.val + t.val = n := by change 32 * (n / 32) + n % 32 = n; omega
  exact e ▸ h b

private def v1 (x : ℕ) : Prop :=
  vC 1 x

private theorem co1C0 : ∀ t : Fin 32, v1 (0 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C1 : ∀ t : Fin 32, v1 (32 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C2 : ∀ t : Fin 32, v1 (64 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C3 : ∀ t : Fin 32, v1 (96 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C4 : ∀ t : Fin 32, v1 (128 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C5 : ∀ t : Fin 32, v1 (160 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C6 : ∀ t : Fin 32, v1 (192 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C7 : ∀ t : Fin 32, v1 (224 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C8 : ∀ t : Fin 32, v1 (256 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C9 : ∀ t : Fin 32, v1 (288 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C10 : ∀ t : Fin 32, v1 (320 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C11 : ∀ t : Fin 32, v1 (352 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C12 : ∀ t : Fin 32, v1 (384 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C13 : ∀ t : Fin 32, v1 (416 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C14 : ∀ t : Fin 32, v1 (448 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C15 : ∀ t : Fin 32, v1 (480 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C16 : ∀ t : Fin 32, v1 (512 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C17 : ∀ t : Fin 32, v1 (544 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C18 : ∀ t : Fin 32, v1 (576 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C19 : ∀ t : Fin 32, v1 (608 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C20 : ∀ t : Fin 32, v1 (640 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C21 : ∀ t : Fin 32, v1 (672 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C22 : ∀ t : Fin 32, v1 (704 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C23 : ∀ t : Fin 32, v1 (736 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C24 : ∀ t : Fin 32, v1 (768 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C25 : ∀ t : Fin 32, v1 (800 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C26 : ∀ t : Fin 32, v1 (832 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C27 : ∀ t : Fin 32, v1 (864 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C28 : ∀ t : Fin 32, v1 (896 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C29 : ∀ t : Fin 32, v1 (928 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C30 : ∀ t : Fin 32, v1 (960 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C31 : ∀ t : Fin 32, v1 (992 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C32 : ∀ t : Fin 32, v1 (1024 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C33 : ∀ t : Fin 32, v1 (1056 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C34 : ∀ t : Fin 32, v1 (1088 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C35 : ∀ t : Fin 32, v1 (1120 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C36 : ∀ t : Fin 32, v1 (1152 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C37 : ∀ t : Fin 32, v1 (1184 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C38 : ∀ t : Fin 32, v1 (1216 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C39 : ∀ t : Fin 32, v1 (1248 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C40 : ∀ t : Fin 32, v1 (1280 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C41 : ∀ t : Fin 32, v1 (1312 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C42 : ∀ t : Fin 32, v1 (1344 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1C43 : ∀ t : Fin 31, v1 (1376 + t.val) := by unfold v1 vC; decide +kernel

private theorem co1 (n : ℕ) (hn : n ≤ 1406) : v1 n := by
  by_cases high : 1376 ≤ n
  · let t : Fin 31 := ⟨n - 1376, by omega⟩; have e : 1376 + t.val = n := by dsimp [t]; omega
    exact e ▸ co1C43 t
  let b : Fin 43 := ⟨n / 32, by omega⟩; let t : Fin 32 := Fin.ofNat 32 n;
  have h : ∀ b : Fin 43, v1 (32 * b.val + t.val) := by
    intro b; fin_cases b
    · exact co1C0 t
    · exact co1C1 t
    · exact co1C2 t
    · exact co1C3 t
    · exact co1C4 t
    · exact co1C5 t
    · exact co1C6 t
    · exact co1C7 t
    · exact co1C8 t
    · exact co1C9 t
    · exact co1C10 t
    · exact co1C11 t
    · exact co1C12 t
    · exact co1C13 t
    · exact co1C14 t
    · exact co1C15 t
    · exact co1C16 t
    · exact co1C17 t
    · exact co1C18 t
    · exact co1C19 t
    · exact co1C20 t
    · exact co1C21 t
    · exact co1C22 t
    · exact co1C23 t
    · exact co1C24 t
    · exact co1C25 t
    · exact co1C26 t
    · exact co1C27 t
    · exact co1C28 t
    · exact co1C29 t
    · exact co1C30 t
    · exact co1C31 t
    · exact co1C32 t
    · exact co1C33 t
    · exact co1C34 t
    · exact co1C35 t
    · exact co1C36 t
    · exact co1C37 t
    · exact co1C38 t
    · exact co1C39 t
    · exact co1C40 t
    · exact co1C41 t
    · exact co1C42 t
  have e : 32 * b.val + t.val = n := by change 32 * (n / 32) + n % 32 = n; omega
  exact e ▸ h b

private def v2 (x : ℕ) : Prop :=
  vC 2 x

private theorem co2C0 : ∀ t : Fin 32, v2 (0 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C1 : ∀ t : Fin 32, v2 (32 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C2 : ∀ t : Fin 32, v2 (64 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C3 : ∀ t : Fin 32, v2 (96 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C4 : ∀ t : Fin 32, v2 (128 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C5 : ∀ t : Fin 32, v2 (160 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C6 : ∀ t : Fin 32, v2 (192 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C7 : ∀ t : Fin 32, v2 (224 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C8 : ∀ t : Fin 32, v2 (256 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C9 : ∀ t : Fin 32, v2 (288 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C10 : ∀ t : Fin 32, v2 (320 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C11 : ∀ t : Fin 32, v2 (352 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C12 : ∀ t : Fin 32, v2 (384 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C13 : ∀ t : Fin 32, v2 (416 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C14 : ∀ t : Fin 32, v2 (448 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C15 : ∀ t : Fin 32, v2 (480 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C16 : ∀ t : Fin 32, v2 (512 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C17 : ∀ t : Fin 32, v2 (544 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C18 : ∀ t : Fin 32, v2 (576 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C19 : ∀ t : Fin 32, v2 (608 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C20 : ∀ t : Fin 32, v2 (640 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C21 : ∀ t : Fin 32, v2 (672 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C22 : ∀ t : Fin 32, v2 (704 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C23 : ∀ t : Fin 32, v2 (736 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C24 : ∀ t : Fin 32, v2 (768 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C25 : ∀ t : Fin 32, v2 (800 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C26 : ∀ t : Fin 32, v2 (832 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C27 : ∀ t : Fin 32, v2 (864 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C28 : ∀ t : Fin 32, v2 (896 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C29 : ∀ t : Fin 32, v2 (928 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C30 : ∀ t : Fin 32, v2 (960 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C31 : ∀ t : Fin 32, v2 (992 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C32 : ∀ t : Fin 32, v2 (1024 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C33 : ∀ t : Fin 32, v2 (1056 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C34 : ∀ t : Fin 32, v2 (1088 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C35 : ∀ t : Fin 32, v2 (1120 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C36 : ∀ t : Fin 32, v2 (1152 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C37 : ∀ t : Fin 32, v2 (1184 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C38 : ∀ t : Fin 32, v2 (1216 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C39 : ∀ t : Fin 32, v2 (1248 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C40 : ∀ t : Fin 32, v2 (1280 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C41 : ∀ t : Fin 32, v2 (1312 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C42 : ∀ t : Fin 32, v2 (1344 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C43 : ∀ t : Fin 32, v2 (1376 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C44 : ∀ t : Fin 32, v2 (1408 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C45 : ∀ t : Fin 32, v2 (1440 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C46 : ∀ t : Fin 32, v2 (1472 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C47 : ∀ t : Fin 32, v2 (1504 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C48 : ∀ t : Fin 32, v2 (1536 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C49 : ∀ t : Fin 32, v2 (1568 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C50 : ∀ t : Fin 32, v2 (1600 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C51 : ∀ t : Fin 32, v2 (1632 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C52 : ∀ t : Fin 32, v2 (1664 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C53 : ∀ t : Fin 32, v2 (1696 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C54 : ∀ t : Fin 32, v2 (1728 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C55 : ∀ t : Fin 32, v2 (1760 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C56 : ∀ t : Fin 32, v2 (1792 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C57 : ∀ t : Fin 32, v2 (1824 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C58 : ∀ t : Fin 32, v2 (1856 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C59 : ∀ t : Fin 32, v2 (1888 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C60 : ∀ t : Fin 32, v2 (1920 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C61 : ∀ t : Fin 32, v2 (1952 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C62 : ∀ t : Fin 32, v2 (1984 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C63 : ∀ t : Fin 32, v2 (2016 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C64 : ∀ t : Fin 32, v2 (2048 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C65 : ∀ t : Fin 32, v2 (2080 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C66 : ∀ t : Fin 32, v2 (2112 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C67 : ∀ t : Fin 32, v2 (2144 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C68 : ∀ t : Fin 32, v2 (2176 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C69 : ∀ t : Fin 32, v2 (2208 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C70 : ∀ t : Fin 32, v2 (2240 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C71 : ∀ t : Fin 32, v2 (2272 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C72 : ∀ t : Fin 32, v2 (2304 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C73 : ∀ t : Fin 32, v2 (2336 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C74 : ∀ t : Fin 32, v2 (2368 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C75 : ∀ t : Fin 32, v2 (2400 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C76 : ∀ t : Fin 32, v2 (2432 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C77 : ∀ t : Fin 32, v2 (2464 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C78 : ∀ t : Fin 32, v2 (2496 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C79 : ∀ t : Fin 32, v2 (2528 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C80 : ∀ t : Fin 32, v2 (2560 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C81 : ∀ t : Fin 32, v2 (2592 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C82 : ∀ t : Fin 32, v2 (2624 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C83 : ∀ t : Fin 32, v2 (2656 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C84 : ∀ t : Fin 32, v2 (2688 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C85 : ∀ t : Fin 32, v2 (2720 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C86 : ∀ t : Fin 32, v2 (2752 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C87 : ∀ t : Fin 32, v2 (2784 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C88 : ∀ t : Fin 32, v2 (2816 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C89 : ∀ t : Fin 32, v2 (2848 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C90 : ∀ t : Fin 32, v2 (2880 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C91 : ∀ t : Fin 32, v2 (2912 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C92 : ∀ t : Fin 32, v2 (2944 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C93 : ∀ t : Fin 32, v2 (2976 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C94 : ∀ t : Fin 32, v2 (3008 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C95 : ∀ t : Fin 32, v2 (3040 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C96 : ∀ t : Fin 32, v2 (3072 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C97 : ∀ t : Fin 32, v2 (3104 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C98 : ∀ t : Fin 32, v2 (3136 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C99 : ∀ t : Fin 32, v2 (3168 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C100 : ∀ t : Fin 32, v2 (3200 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C101 : ∀ t : Fin 32, v2 (3232 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C102 : ∀ t : Fin 32, v2 (3264 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C103 : ∀ t : Fin 32, v2 (3296 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C104 : ∀ t : Fin 32, v2 (3328 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C105 : ∀ t : Fin 32, v2 (3360 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C106 : ∀ t : Fin 32, v2 (3392 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C107 : ∀ t : Fin 32, v2 (3424 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C108 : ∀ t : Fin 32, v2 (3456 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C109 : ∀ t : Fin 32, v2 (3488 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C110 : ∀ t : Fin 32, v2 (3520 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C111 : ∀ t : Fin 32, v2 (3552 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C112 : ∀ t : Fin 32, v2 (3584 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C113 : ∀ t : Fin 32, v2 (3616 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C114 : ∀ t : Fin 32, v2 (3648 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C115 : ∀ t : Fin 32, v2 (3680 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C116 : ∀ t : Fin 32, v2 (3712 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C117 : ∀ t : Fin 32, v2 (3744 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C118 : ∀ t : Fin 32, v2 (3776 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C119 : ∀ t : Fin 32, v2 (3808 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C120 : ∀ t : Fin 32, v2 (3840 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C121 : ∀ t : Fin 32, v2 (3872 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C122 : ∀ t : Fin 32, v2 (3904 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C123 : ∀ t : Fin 32, v2 (3936 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C124 : ∀ t : Fin 32, v2 (3968 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C125 : ∀ t : Fin 32, v2 (4000 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C126 : ∀ t : Fin 32, v2 (4032 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C127 : ∀ t : Fin 32, v2 (4064 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C128 : ∀ t : Fin 32, v2 (4096 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C129 : ∀ t : Fin 32, v2 (4128 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C130 : ∀ t : Fin 32, v2 (4160 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C131 : ∀ t : Fin 32, v2 (4192 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C132 : ∀ t : Fin 32, v2 (4224 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C133 : ∀ t : Fin 32, v2 (4256 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C134 : ∀ t : Fin 32, v2 (4288 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C135 : ∀ t : Fin 32, v2 (4320 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C136 : ∀ t : Fin 32, v2 (4352 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C137 : ∀ t : Fin 32, v2 (4384 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C138 : ∀ t : Fin 32, v2 (4416 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C139 : ∀ t : Fin 32, v2 (4448 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C140 : ∀ t : Fin 32, v2 (4480 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C141 : ∀ t : Fin 32, v2 (4512 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C142 : ∀ t : Fin 32, v2 (4544 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C143 : ∀ t : Fin 32, v2 (4576 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C144 : ∀ t : Fin 32, v2 (4608 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C145 : ∀ t : Fin 32, v2 (4640 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C146 : ∀ t : Fin 32, v2 (4672 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C147 : ∀ t : Fin 32, v2 (4704 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C148 : ∀ t : Fin 32, v2 (4736 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C149 : ∀ t : Fin 32, v2 (4768 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C150 : ∀ t : Fin 32, v2 (4800 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C151 : ∀ t : Fin 32, v2 (4832 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C152 : ∀ t : Fin 32, v2 (4864 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C153 : ∀ t : Fin 32, v2 (4896 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C154 : ∀ t : Fin 32, v2 (4928 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C155 : ∀ t : Fin 32, v2 (4960 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C156 : ∀ t : Fin 32, v2 (4992 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C157 : ∀ t : Fin 32, v2 (5024 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C158 : ∀ t : Fin 32, v2 (5056 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C159 : ∀ t : Fin 32, v2 (5088 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C160 : ∀ t : Fin 32, v2 (5120 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C161 : ∀ t : Fin 32, v2 (5152 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C162 : ∀ t : Fin 32, v2 (5184 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C163 : ∀ t : Fin 32, v2 (5216 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C164 : ∀ t : Fin 32, v2 (5248 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C165 : ∀ t : Fin 32, v2 (5280 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C166 : ∀ t : Fin 32, v2 (5312 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C167 : ∀ t : Fin 32, v2 (5344 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2C168 : ∀ t : Fin 27, v2 (5376 + t.val) := by unfold v2 vC; decide +kernel

private theorem co2 (n : ℕ) (hn : n ≤ 5402) : v2 n := by
  by_cases high : 5376 ≤ n
  · let t : Fin 27 := ⟨n - 5376, by omega⟩; have e : 5376 + t.val = n := by dsimp [t]; omega
    exact e ▸ co2C168 t
  let b : Fin 168 := ⟨n / 32, by omega⟩; let t : Fin 32 := Fin.ofNat 32 n;
  have h : ∀ b : Fin 168, v2 (32 * b.val + t.val) := by
    intro b; fin_cases b
    · exact co2C0 t
    · exact co2C1 t
    · exact co2C2 t
    · exact co2C3 t
    · exact co2C4 t
    · exact co2C5 t
    · exact co2C6 t
    · exact co2C7 t
    · exact co2C8 t
    · exact co2C9 t
    · exact co2C10 t
    · exact co2C11 t
    · exact co2C12 t
    · exact co2C13 t
    · exact co2C14 t
    · exact co2C15 t
    · exact co2C16 t
    · exact co2C17 t
    · exact co2C18 t
    · exact co2C19 t
    · exact co2C20 t
    · exact co2C21 t
    · exact co2C22 t
    · exact co2C23 t
    · exact co2C24 t
    · exact co2C25 t
    · exact co2C26 t
    · exact co2C27 t
    · exact co2C28 t
    · exact co2C29 t
    · exact co2C30 t
    · exact co2C31 t
    · exact co2C32 t
    · exact co2C33 t
    · exact co2C34 t
    · exact co2C35 t
    · exact co2C36 t
    · exact co2C37 t
    · exact co2C38 t
    · exact co2C39 t
    · exact co2C40 t
    · exact co2C41 t
    · exact co2C42 t
    · exact co2C43 t
    · exact co2C44 t
    · exact co2C45 t
    · exact co2C46 t
    · exact co2C47 t
    · exact co2C48 t
    · exact co2C49 t
    · exact co2C50 t
    · exact co2C51 t
    · exact co2C52 t
    · exact co2C53 t
    · exact co2C54 t
    · exact co2C55 t
    · exact co2C56 t
    · exact co2C57 t
    · exact co2C58 t
    · exact co2C59 t
    · exact co2C60 t
    · exact co2C61 t
    · exact co2C62 t
    · exact co2C63 t
    · exact co2C64 t
    · exact co2C65 t
    · exact co2C66 t
    · exact co2C67 t
    · exact co2C68 t
    · exact co2C69 t
    · exact co2C70 t
    · exact co2C71 t
    · exact co2C72 t
    · exact co2C73 t
    · exact co2C74 t
    · exact co2C75 t
    · exact co2C76 t
    · exact co2C77 t
    · exact co2C78 t
    · exact co2C79 t
    · exact co2C80 t
    · exact co2C81 t
    · exact co2C82 t
    · exact co2C83 t
    · exact co2C84 t
    · exact co2C85 t
    · exact co2C86 t
    · exact co2C87 t
    · exact co2C88 t
    · exact co2C89 t
    · exact co2C90 t
    · exact co2C91 t
    · exact co2C92 t
    · exact co2C93 t
    · exact co2C94 t
    · exact co2C95 t
    · exact co2C96 t
    · exact co2C97 t
    · exact co2C98 t
    · exact co2C99 t
    · exact co2C100 t
    · exact co2C101 t
    · exact co2C102 t
    · exact co2C103 t
    · exact co2C104 t
    · exact co2C105 t
    · exact co2C106 t
    · exact co2C107 t
    · exact co2C108 t
    · exact co2C109 t
    · exact co2C110 t
    · exact co2C111 t
    · exact co2C112 t
    · exact co2C113 t
    · exact co2C114 t
    · exact co2C115 t
    · exact co2C116 t
    · exact co2C117 t
    · exact co2C118 t
    · exact co2C119 t
    · exact co2C120 t
    · exact co2C121 t
    · exact co2C122 t
    · exact co2C123 t
    · exact co2C124 t
    · exact co2C125 t
    · exact co2C126 t
    · exact co2C127 t
    · exact co2C128 t
    · exact co2C129 t
    · exact co2C130 t
    · exact co2C131 t
    · exact co2C132 t
    · exact co2C133 t
    · exact co2C134 t
    · exact co2C135 t
    · exact co2C136 t
    · exact co2C137 t
    · exact co2C138 t
    · exact co2C139 t
    · exact co2C140 t
    · exact co2C141 t
    · exact co2C142 t
    · exact co2C143 t
    · exact co2C144 t
    · exact co2C145 t
    · exact co2C146 t
    · exact co2C147 t
    · exact co2C148 t
    · exact co2C149 t
    · exact co2C150 t
    · exact co2C151 t
    · exact co2C152 t
    · exact co2C153 t
    · exact co2C154 t
    · exact co2C155 t
    · exact co2C156 t
    · exact co2C157 t
    · exact co2C158 t
    · exact co2C159 t
    · exact co2C160 t
    · exact co2C161 t
    · exact co2C162 t
    · exact co2C163 t
    · exact co2C164 t
    · exact co2C165 t
    · exact co2C166 t
    · exact co2C167 t
  have e : 32 * b.val + t.val = n := by change 32 * (n / 32) + n % 32 = n; omega
  exact e ▸ h b

private theorem locC (i : Fin 3) (x : ℕ) (hx : x < total i) : vC i x := by
  fin_cases i
  · exact co0 x (by change x < 381 at hx; omega)
  · exact co1 x (by change x < 1407 at hx; omega)
  · exact co2 x (by change x < 5403 at hx; omega)

private theorem portrait (i : Fin 3) (x : ℕ) (hx : x < total i) :
    let v := profile (off i + x);
    firstC i x (v / 8) (v % 8) := by
  have a := (locC i x hx).2; dsimp only at a ⊢;
  have v := uniqueC (step i) x _ _ a.1 a.2.2.2.1 ?_ ?_
  · exact ⟨v.1, v.2.1, fun n ↦ v.2.2 n n.isLt⟩
  · intro n hp hn;
    have h := List.all_eq_true.mp a.2.2.2.2.1 (n - 1) (List.mem_range.mpr (by
    omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h; exact of_decide_eq_true h
  · intro n hn;
    exact of_decide_eq_true (List.all_eq_true.mp a.2.2.2.2.2 n (List.mem_range.mpr hn))

private theorem same {i : Fin 3} {x a b r s : ℕ} (h : firstC i x a r) (k : firstC i x b s) :
    a = b ∧ r = s := by
  have apos := h.2.1; have bpos := k.2.1; have he := h.1; have ke := k.1
  have hab : a = b := by
    by_contra ne; rcases lt_or_gt_of_ne ne with lt | gt
    · have z := k.2.2 ⟨a, lt⟩; change Function.minimalPeriod (step i) (orbit i a x) = 0 at z;
      omega
    · have z := h.2.2 ⟨b, gt⟩; change Function.minimalPeriod (step i) (orbit i b x) = 0 at z;
      omega
  subst b; exact ⟨rfl, h.1.symm.trans k.1⟩

private theorem checkEq (i : Fin 3) (x e r : ℕ) (hx : x < total i) :
    firstC i x e r ↔ profile (off i + x) / 8 = e ∧ profile (off i + x) % 8 = r := by
  have v := portrait i x hx; constructor
  · exact same v
  · rintro ⟨rfl, rfl⟩; exact v

private def cc (i : Fin 3) (e r : ℕ) : ℕ :=
  (List.range (total i)).countP
    (fun x ↦ decide (profile (off i + x) / 8 = e ∧ profile (off i + x) % 8 = r))

private theorem cnt (i : Fin 3) (e r : ℕ) : countC i e r = cc i e r := by
  unfold countC cc
  apply List.countP_congr; intro x hx; simp only [decide_eq_true_eq];
  exact checkEq i x e r (List.mem_range.mp hx)

private theorem ccT :
    ∀ i : Fin 3,
      ∀ e j : Fin 4, cc i e.val (rvals j) = (if e.val ≤ i.val + 1 then nums e j else 0) :=
  by decide +kernel

private theorem cyclesT :
    ∀ i : Fin 3, ∀ j : Fin 4, cc i 0 (rvals j) / rvals j = ![7, 7, 4, 13] j := by
  intro i j
  rw [show cc i 0 (rvals j) = nums 0 j from ccT i 0 j]; fin_cases j <;> decide +kernel

/-- **Determine the projective cycle counts for swapped squaring**

On the whole projective plane over the fields with $19$, $37$ and $73$ elements, consider
$T[X:Y:Z]=[Y^2:X^2:Z^2]$. The tail of a point is the least time at which its orbit becomes
periodic; its eventual period is the least positive return time there. Coordinate lines and
points at infinity are included.

In each field the eventual periods are $1,2,3,6$. In this order the periodic point counts are
$7,14,12,78$; divided by their periods they give $7,7,4,13$. The counts of points with tail one are
$12,24,24,210$. At both 37 and 73 the counts at tail two are $42,84,84,816$. Only at 73 is
there a further tail, of length three, with counts $156,312,312,3216$. These exhaust the
$381,1407,5403$ projective points, respectively.

Source: Joseph H. Silverman, [*Moduli Spaces for Dynamical Systems*](https://www.math.brown.edu/johsilve/Presentations/2016CalgaryCNTAPlenaryTalk.pdf#page=20)
CNTA Calgary, 21 June 2016, printed slide 19, “Maps in $M^2_2$ with Large Automorphism Group,”
on joint work with Michelle Manes. The explicit polynomial map as printed is the starting
point; the finite projective dynamical classifications are derived here. -/
public theorem projective_cycle_counts_for_swapped_squaring :
    let p (i : Fin 3) : ℕ := ![19, 37, 73] i
    let total (i : Fin 3) : ℕ := p i * p i + p i + 1
    let normal (i : Fin 3) (x y z : ZMod (p i)) : ℕ :=
      let q := p i;
      if z ≠ 0 then (x * z⁻¹).val + q * (y * z⁻¹).val
      else if y ≠ 0 then q * q + (x * y⁻¹).val else q * q + q
    let repr (i : Fin 3) (n : ℕ) : ZMod (p i) × ZMod (p i) × ZMod (p i) :=
      let q := p i;
      if n < q * q then (↑(n % q), ↑(n / q), 1)
      else if n < q * q + q then (↑(n - q * q), 1, 0) else (1, 0, 0)
    let step (i : Fin 3) (n : ℕ) : ℕ :=
      let q := p i;
      if n < q * q then (n / q) ^ 2 % q + q * ((n % q) ^ 2 % q)
      else
        if n = q * q then q * q + q
        else if n = q * q + q then q * q else q * q + (((n - q * q : ℕ) : ZMod q)⁻¹ ^ 2).val
    let orbit (i : Fin 3) (n x : ℕ) : ℕ := (step i)^[n] x
    let firstC (i : Fin 3) (x e r : ℕ) : Prop :=
      Function.minimalPeriod (step i) (orbit i e x) = r ∧
        0 < r ∧ ∀ n : Fin e, Function.minimalPeriod (step i) (orbit i n x) = 0
    let countC (i : Fin 3) (e r : ℕ) : ℕ :=
      (List.range (total i)).countP
        (fun x ↦
          decide
            (Function.minimalPeriod (step i) (orbit i e x) = r ∧
              0 < r ∧ ∀ n : Fin e, Function.minimalPeriod (step i) (orbit i n x) = 0))
    let rvals (j : Fin 4) : ℕ := ![1, 2, 3, 6] j
    let nums (e j : Fin 4) : ℕ :=
      ![(![7, 14, 12, 78] : Fin 4 → ℕ), (![12, 24, 24, 210] : Fin 4 → ℕ),
          (![42, 84, 84, 816] : Fin 4 → ℕ), (![156, 312, 312, 3216] : Fin 4 → ℕ)]
        e j
    (∀ i : Fin 3,
        ∀ x y z t : ZMod (p i), t ≠ 0 → normal i (t * x) (t * y) (t * z) = normal i x y z) ∧
      (∀ i : Fin 3,
          ∀ x y z : ZMod (p i),
            x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 →
              ∃ u : ZMod (p i), u ≠ 0 ∧ repr i (normal i x y z) = (u * x, u * y, u * z)) ∧
        (∀ i : Fin 3,
            ∀ x : ℕ,
              x < total i →
                let v := repr i x;
                normal i v.1 v.2.1 v.2.2 = x ∧
                  step i x = normal i (v.2.1 ^ 2) (v.1 ^ 2) (v.2.2 ^ 2)) ∧
          (∀ i : Fin 3,
              ∀ x : ℕ,
                x < total i →
                  ∃ e r : ℕ, e ≤ i.val + 1 ∧ r ∈ ([1, 2, 3, 6] : List ℕ) ∧ firstC i x e r) ∧
            (∀ i : Fin 3,
                ∀ e j : Fin 4,
                  countC i e.val (rvals j) = (if e.val ≤ i.val + 1 then nums e j else 0)) ∧
              (∀ i : Fin 3, ∀ j : Fin 4, countC i 0 (rvals j) / rvals j = ![7, 7, 4, 13] j) ∧
                ∀ i : Fin 3, total i = ![381, 1407, 5403] i := by
  intro p total normal repr step orbit firstC countC rvals nums
  refine ⟨scal, reprNormal, fun i x hx ↦ (locC i x hx).1, ?_, ?_, ?_, by decide +kernel⟩
  · intro i x hx; have v := (locC i x hx).2; exact ⟨_, _, v.2.1, v.2.2.1, portrait i x hx⟩
  · intro i e j; change MetaMathlibExt.countC i e.val (MetaMathlibExt.rvals j) = _; rw [cnt];
    exact ccT i e j
  · intro i j; change MetaMathlibExt.countC i 0 (MetaMathlibExt.rvals j) / _ = _; rw [cnt];
    exact cyclesT i j

end MetaMathlibExt
