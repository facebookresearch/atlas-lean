/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic

/-!
# The two branches at 73 of a curve over the Eisenstein integers
-/
namespace SplitPrimeLiftCounts
open Finset
private def F {R : Type*} [CommRing R] (w x y : R) : R :=
  y ^ 2 + x * y - x ^ 3 - (1 + w) * x ^ 2 - w * x

private def dx {R : Type*} [CommRing R] (w x y : R) : R :=
  y - 3 * x ^ 2 - 2 * (1 + w) * x - w

private def dy {R : Type*} [CommRing R] (x y : R) : R :=
  2 * y + x

private instance instPrime : Fact (Nat.Prime 73) :=
  ⟨by decide⟩

private abbrev K :=
  ZMod 73

private def smooth (w x y : ℕ) : Prop :=
  dx (w : K) x y ≠ 0 ∨ dy (x : K) y ≠ 0

private instance instSmooth (w x y : ℕ) : Decidable (smooth w x y) := by
  unfold smooth
  infer_instance

private def affine (q w : ℕ) (good : Bool) : Finset (ℕ × ℕ) :=
  ((range q) ×ˢ (range q)).filter fun z =>
    (q : ℤ) ∣ F (w : ℤ) z.1 z.2 ∧ (good = false ∨ smooth w z.1 z.2)

private lemma mem (q w x y : ℕ) (good : Bool) :
    (x, y) ∈ affine q w good ↔
      x < q ∧ y < q ∧ (q : ℤ) ∣ F (w : ℤ) x y ∧ (good = false ∨ smooth w x y) :=
  by simp [affine, and_assoc]

private lemma equation (q w x y : ℕ) :
    ((q : ℤ) ∣ F (w : ℤ) x y) ↔ F (w : ZMod q) x y = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp [F]

private lemma red (q : ℕ) (hq : 73 ∣ q) (w x y : ℕ) :
    smooth w (x % q) (y % q) ↔ smooth w x y := by
  have h (x : ℕ) : ((x % q : ℕ) : K) = (x : K) := by
    rw [← ZMod.natCast_mod (x % q) 73, Nat.mod_mod_of_dvd _ hq, ZMod.natCast_mod]
  unfold smooth; rw [h, h]

private lemma inc {R : Type*} [CommRing R] (w x y q a b : R) :
    F w (x + q * a) (y + q * b) =
      F w x y + q * (dx w x y * a + dy x y * b) +
        q ^ 2 * (b ^ 2 + a * b - 3 * x * a ^ 2 - q * a ^ 3 - (1 + w) * a ^ 2) :=
  by unfold F dx dy; ring

private lemma condition (w x y q : ℕ) (hq : 73 ∣ q) (qpos : 0 < q) (c : ℤ)
    (hc : F (w : ℤ) x y = q * c) (a b : ℕ) :
    (((q * 73 : ℕ) : ℤ) ∣ F (w : ℤ) (x + q * a : ℕ) (y + q * b : ℕ)) ↔
      (c : K) + dx (w : K) x y * (a : K) + dy (x : K) y * (b : K) = 0 := by
  push_cast; rw [inc, hc]; let u := dx (w : ℤ) x y * a + dy (x : ℤ) y * b
  let v : ℤ :=
    (b : ℤ) ^ 2 + a * b - 3 * x * (a : ℤ) ^ 2 - q * (a : ℤ) ^ 3 - (1 + w) * (a : ℤ) ^ 2
  change ((q : ℤ) * 73 ∣ q * c + q * u + (q : ℤ) ^ 2 * v) ↔ _
  rw [show (q : ℤ) * c + q * u + (q : ℤ) ^ 2 * v = q * (c + u + q * v) by ring,
    Int.mul_dvd_mul_iff_left (by exact_mod_cast qpos.ne')]
  apply Iff.trans (ZMod.intCast_zmod_eq_zero_iff_dvd (c + u + q * v) 73).symm
  have e : (q : K) = 0 := (ZMod.natCast_eq_zero_iff ..).2 hq
  simp [u, dx, dy, e, add_assoc]

private def children (w x y q : ℕ) : Finset (ℕ × ℕ) :=
  ((range 73) ×ˢ (range 73)).filter fun v =>
    ((q * 73 : ℕ) : ℤ) ∣ F (w : ℤ) (x + q * v.1 : ℕ) (y + q * v.2 : ℕ)

set_option maxRecDepth 8192 in
private lemma line (c a b : K) (h : a ≠ 0 ∨ b ≠ 0) :
    (((range 73) ×ˢ (range 73)).filter fun z =>
          c + a * (z.1 : K) + b * (z.2 : K) = 0).card =
      73 := by
  let t :=
    ((range 73) ×ˢ (range 73)).filter fun z => c + a * (z.1 : K) + b * (z.2 : K) = 0
  have bound {z : ℕ × ℕ} (hz : z ∈ t) : z.1 < 73 ∧ z.2 < 73 := by
    simpa only [mem_product, mem_range] using (mem_filter.mp hz).1
  have uniq {x y : ℕ} (hx : x < 73) (hy : y < 73) (e : (x : K) = (y : K)) : x = y := by
    simpa only [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] using
      congrArg ZMod.val e
  change t.card = _; apply Eq.trans _ (card_range 73); rcases h with ha | hb
  · apply card_bij (fun z _ => z.2)
    · intro z h; exact mem_range.mpr (bound h).2
    · rintro ⟨x, y⟩ hx ⟨v, r⟩ hv eq; change y = r at eq; subst r; refine Prod.ext ?_ rfl
      apply uniq (bound hx).1 (bound hv).1; apply mul_left_cancel₀ ha
      linear_combination (mem_filter.mp hx).2 - (mem_filter.mp hv).2
    · intro z hz; let u : K := -(c + b * (z : K)) / a
      refine
        ⟨(u.val, z), mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr u.val_lt, hz⟩, ?_⟩,
          rfl⟩
      change c + a * (u.val : K) + b * (z : K) = 0; rw [ZMod.natCast_zmod_val]; unfold u
      field_simp; ring
  · apply card_bij (fun z _ => z.1)
    · intro z h; exact mem_range.mpr (bound h).1
    · rintro ⟨x, y⟩ hx ⟨v, r⟩ hv eq; change x = v at eq; subst v; refine Prod.ext rfl ?_
      apply uniq (bound hx).2 (bound hv).2; apply mul_left_cancel₀ hb
      linear_combination (mem_filter.mp hx).2 - (mem_filter.mp hv).2
    · intro z hz; let u : K := -(c + a * (z : K)) / b
      refine
        ⟨(z, u.val), mem_filter.mpr ⟨mem_product.mpr ⟨hz, mem_range.mpr u.val_lt⟩, ?_⟩,
          rfl⟩
      change c + a * (z : K) + b * (u.val : K) = 0; rw [ZMod.natCast_zmod_val]; unfold u
      field_simp; ring

set_option maxRecDepth 8192 in
private lemma fiber (w x y q : ℕ) (hq : 73 ∣ q) (qp : 0 < q)
    (hz : (x, y) ∈ affine q w true) :
    ((affine (q * 73) w true).filter fun z => (z.1 % q, z.2 % q) = (x, y)).card = 73 := by
  obtain ⟨hx, hy, ⟨c, hc⟩, h⟩ := (mem ..).1 hz
  have sm : smooth w x y := h.resolve_left (by decide)
  have eq :
    children w x y q =
      ((range 73) ×ˢ (range 73)).filter
        (fun z : ℕ × ℕ =>
          (c : K) + dx (w : K) x y * (z.1 : K) + dy (x : K) y * (z.2 : K) = 0) := by
    ext ⟨a, b⟩; unfold children
    rw [mem_filter, mem_filter, condition w x y q hq qp c hc a b]
  have e : (children w x y q).card = 73 := by rw [eq]; exact line _ _ _ sm
  apply Eq.trans _ e; symm; apply card_bij (fun u _ => (x + q * u.1, y + q * u.2))
  · rintro ⟨a, b⟩ h; obtain ⟨t, d⟩ := mem_filter.mp h
    obtain ⟨al, bl⟩ := mem_product.mp t; rw [mem_range] at al bl
    have aa : (x + q * a) % q = x := by
      simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    have bb : (y + q * b) % q = y := by
      simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
    apply mem_filter.mpr
    refine
        ⟨(mem ..).2
            ⟨?_, ?_, d,
              Or.inr ((red q hq w (x + q * a) (y + q * b)).mp (by rwa [aa, bb]))⟩,
          Prod.ext aa bb⟩ <;>
      nlinarith [Nat.mul_le_mul_left q (show a + 1 ≤ 73 by omega),
        Nat.mul_le_mul_left q (show b + 1 ≤ 73 by omega)]
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h
    exact
      Prod.ext (Nat.eq_of_mul_eq_mul_left qp (Nat.add_left_cancel (Prod.mk.inj h).1))
        (Nat.eq_of_mul_eq_mul_left qp (Nat.add_left_cancel (Prod.mk.inj h).2))
  · rintro ⟨a, b⟩ h; obtain ⟨m, z⟩ := mem_filter.mp h
    obtain ⟨ha, hb, vd, _⟩ := (mem ..).1 m; obtain ⟨rfl, rfl⟩ := Prod.mk.inj z
    refine ⟨(a / q, b / q), ?_, ?_⟩
    · apply mem_filter.mpr
      refine
        ⟨mem_product.mpr
            ⟨mem_range.mpr
                ((Nat.div_lt_iff_lt_mul qp).2 (by simpa only [Nat.mul_comm] using ha)),
              mem_range.mpr
                ((Nat.div_lt_iff_lt_mul qp).2 (by simpa only [Nat.mul_comm] using hb))⟩,
          ?_⟩
      simpa only [Nat.mod_add_div] using vd
    · exact Prod.ext (Nat.mod_add_div ..) (Nat.mod_add_div ..)

private lemma reduced (q w x y : ℕ) :
    ((q : ℤ) ∣ F (w : ℤ) (x % q : ℕ) (y % q : ℕ)) ↔ (q : ℤ) ∣ F (w : ℤ) x y := by
  rw [equation, equation]; simp only [ZMod.natCast_mod]

private lemma grow (w q : ℕ) (hq : 73 ∣ q) (qp : 0 < q) :
    (affine (q * 73) w true).card = (affine q w true).card * 73 := by
  let low (u : ℕ × ℕ) : ℕ × ℕ := (u.1 % q, u.2 % q)
  have maps : ∀ u ∈ affine (q * 73) w true, low u ∈ affine q w true := by
    rintro ⟨x, y⟩ hz; obtain ⟨_, _, hd, h⟩ := (mem ..).1 hz; apply (mem ..).2
    refine
      ⟨Nat.mod_lt _ qp, Nat.mod_lt _ qp, (reduced ..).2 ?_,
        Or.inr ((red q hq w x y).2 (h.resolve_left (by decide)))⟩
    exact dvd_trans (by exact_mod_cast (dvd_mul_right q 73)) hd
  rw [card_eq_sum_card_fiberwise (s := affine (q * 73) w true) (t := affine q w true)
      (f := low) maps]
  apply sum_const_nat; intro u hu; exact fiber w u.1 u.2 q hq qp hu

private lemma sameLevel (q w W : ℕ) (h : (w : ZMod q) = (W : ZMod q))
    (h73 : (w : K) = (W : K)) (good : Bool) : affine q w good = affine q W good := by
  ext ⟨x, y⟩; simp only [mem, equation, smooth, h, h73]

private def phi {R : Type*} [CommRing R] (w : R) : R :=
  w ^ 2 - w + 1

private abbrev K2 :=
  ZMod 5329

set_option maxRecDepth 20000 in
private lemma roots :
    (∀ w : K, phi w = 0 ↔ w = 9 ∨ w = 65) ∧ (∀ w : K2, phi w = 0 ↔ w = 2199 ∨ w = 3131) :=
  by decide +kernel

private lemma baseCounts :
    (affine 73 9 false).card = 71 ∧
      (affine 73 65 false).card = 72 ∧
        (affine 73 9 true).card = 71 ∧ (affine 73 65 true).card = 71 :=
  by decide +kernel

private lemma baseSing :
    ∀ w x y : K,
      phi w = 0 → F w x y = 0 → (dx w x y = 0 ∧ dy x y = 0 ↔ w = 65 ∧ x = 49 ∧ y = 12) := by
  intro w x y h
  rcases (roots.1 w).1 h with e | e <;> subst w <;> revert x y <;> decide +kernel

private lemma tangents : ∀ a : K, a ^ 2 + a + 6 = 0 ↔ a = 29 ∨ a = 43 := by decide +kernel

private lemma obstruction (x y : ℕ) (hx : x % 73 = 49) (hy : y % 73 = 12) :
    F (3131 : K2) x y = 730 := by
  have ex : (x : K2) = 49 + 73 * ((x / 73 : ℕ) : K2) := by
    have h := Nat.mod_add_div x 73
    rw [hx] at h
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun z : ℕ => (z : K2)) h.symm
  have ey : (y : K2) = 12 + 73 * ((y / 73 : ℕ) : K2) := by
    have h := Nat.mod_add_div y 73
    rw [hy] at h
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using
      congrArg (fun z : ℕ => (z : K2)) h.symm
  rw [ex, ey, inc]
  have h :
    ((73 : K2) ^ 2 = 0) ∧
      F (3131 : K2) 49 12 = 730 ∧
        73 * dx (3131 : K2) 49 12 = 0 ∧ 73 * dy (49 : K2) 12 = 0 :=
    by decide +kernel
  rw [h.1, h.2.1, mul_add, ← mul_assoc, ← mul_assoc, h.2.2.1, h.2.2.2]; ring

private lemma allSmooth (w q : ℕ) (hq : 5329 ∣ q) (hr : phi (w : ZMod q) = 0) :
    affine q w false = affine q w true := by
  have hw : phi (w : K2) = 0 := by
    have he := congrArg (ZMod.castHom hq K2) hr
    simpa only [phi, map_add, map_sub, map_pow, map_one, map_zero, map_natCast] using he
  have red73 (n : ℕ) : (ZMod.castHom (by decide : 73 ∣ 5329) K (n : K2)) = (n : K) :=
    map_natCast _ _
  have hp : phi (w : K) = 0 := by
    have he := congrArg (ZMod.castHom (by decide : 73 ∣ 5329) K) hw
    simpa only [phi, map_add, map_sub, map_pow, map_one, map_zero, map_natCast] using he
  ext ⟨x, y⟩; simp only [mem]; constructor
  · rintro ⟨hx, hy, hd, _⟩; refine ⟨hx, hy, hd, Or.inr ?_⟩; by_contra ns
    unfold smooth at ns; push Not at ns
    have hd2 : F (w : K2) x y = 0 :=
      (equation ..).1 (dvd_trans (by exact_mod_cast hq) hd)
    have hd1 : F (w : K) x y = 0 := by
      have he := congrArg (ZMod.castHom (by decide : 73 ∣ 5329) K) hd2
      simpa only [F, map_add, map_sub, map_pow, map_mul, map_one, map_zero,
        map_natCast] using he
    obtain ⟨hv, ax, ay⟩ := ((baseSing _ _ _ hp hd1).1 ns)
    rcases (roots.2 _).1 hw with hl | hl
    · have z := red73 w; rw [hl, hv] at z
      exact
        (by decide +kernel : ¬(ZMod.castHom (by decide : 73 ∣ 5329) K (2199 : K2) = 65)) z
    · have ox : x % 73 = 49 := congrArg ZMod.val ax
      have oy : y % 73 = 12 := congrArg ZMod.val ay
      rw [hl, obstruction x y ox oy] at hd2; exact (by decide : (730 : K2) ≠ 0) hd2
  · rintro ⟨hx, hy, hd, _⟩; exact ⟨hx, hy, hd, Or.inl trivial⟩

private lemma smoothCount (w n : ℕ) (h : phi (w : K) = 0) :
    (affine (73 ^ (n + 1)) w true).card = 71 * 73 ^ n := by
  induction n with
  | zero =>
    change (affine 73 w true).card = 71; rcases (roots.1 _).1 h with e | e
    · rw [sameLevel 73 w 9 e e]; exact baseCounts.2.2.1
    · rw [sameLevel 73 w 65 e e]; exact baseCounts.2.2.2
  | succ n ih =>
    rw [pow_succ 73 (n + 1), grow _ _ (dvd_pow_self _ (by omega)) (by positivity), ih]
    ring

private def modulus (k : Fin 12) : ℕ :=
  73 ^ (k.val + 1)

private instance instMod (k : Fin 12) : NeZero (modulus k) :=
  ⟨pow_ne_zero _ (by decide)⟩

private def rootAt (k : Fin 12) (b : Bool) : ℕ :=
  (if b then
        #[65, 3131, 99053, 5934308, 659093851, 33828239339, 487830918206, 110961816109176,
          42853346686495469, 1279156667560121642, 27064911645781467536,
          15713399190063766886386]
      else
        #[9, 2199, 289965, 22463934, 1413977743, 117505986951, 10559567600892,
          695498275784906, 16018240021772445, 3018469162143436008, 286661773922578240842,
          7188648856426491825136]).getD
    k.val 0

private lemma rootsOK :
    ∀ k : Fin 12,
      ∀ b : Bool,
        phi (rootAt k b : ZMod (modulus k)) = 0 ∧
          (rootAt k b : K) = (if b then 65 else 9) :=
  by decide +kernel

private lemma classify (k : Fin 12) (w : ℕ) (hw : phi (w : ZMod (modulus k)) = 0)
    (b : Bool) (hb : (w : K) = (if b then 65 else 9)) :
    (w : ZMod (modulus k)) = rootAt k b := by
  let q := modulus k; let R := ZMod q; let v := rootAt k b; let t : R := (w : R) + v - 1
  let g := ZMod.castHom (show 73 ∣ q from dvd_pow_self _ (by omega)) K
  have e : g t ≠ 0 := by
    change g ((w : R) + v - 1) ≠ 0
    rw [map_sub, map_add, map_natCast, map_natCast, map_one, hb, (rootsOK k b).2]
    cases b <;> decide
  have h : ¬73 ∣ t.val := by
    intro hd; apply e
    have z : (t.val : K) = 0 := (ZMod.natCast_eq_zero_iff ..).2 hd
    rw [← ZMod.natCast_zmod_val t, map_natCast, z]
  have u : IsUnit t := by
    rw [← ZMod.natCast_zmod_val t]
    exact
      (ZMod.isUnit_natCast_iff_not_dvd_pow (by decide : Nat.Prime 73)
            (show 0 < k.val + 1 by omega)).2
        h
  have g0 : phi (v : R) = 0 := (rootsOK k b).1; change (w : R) = v; apply sub_eq_zero.mp
  apply u.mul_right_cancel; unfold t; unfold phi at hw g0; linear_combination hw - g0

private lemma mainCount (k : Fin 12) (w : ℕ) (hw : phi (w : ZMod (modulus k)) = 0) :
    (affine (modulus k) w false).card =
      if k.val = 0 ∧ w % 73 = 65 then 72 else 71 * 73 ^ k.val := by
  have h : 73 ∣ modulus k := dvd_pow_self _ (by omega)
  have hp : phi (w : K) = 0 := by
    have he := congrArg (ZMod.castHom h K) hw
    simpa only [phi, map_add, map_sub, map_pow, map_one, map_zero, map_natCast] using he
  by_cases zero : k.val = 0
  · have eq : modulus k = 73 := by simp [modulus, zero]
    rw [eq]; rcases (roots.1 _).1 hp with b | b
    · have v : w % 73 = 9 := congrArg ZMod.val b
      rw [sameLevel 73 w 9 b b, baseCounts.1, zero, v]; decide
    · have v : w % 73 = 65 := congrArg ZMod.val b
      rw [sameLevel 73 w 65 b b, baseCounts.2.1, zero, v]; decide
  · have hd : 5329 ∣ modulus k := pow_dvd_pow 73 (show 2 ≤ k.val + 1 by omega)
    rw [allSmooth w _ hd hw, ite_eq_right (fun g => zero g.1)]
    exact smoothCount w k.val hp

/-- **Equal lift counts at the two primes above 73.** Put $\eta=(1+\sqrt{-3})/2$, so
$\eta^2-\eta+1=0$. Use the elliptic curve $E_\eta:y^2+xy=x^3+(1+\eta)x^2+\eta x$. For $1\le
n\le12$ work in $R_n=\mathbf Z/73^n\mathbf Z$. Take either root $w$ of $w^2-w+1=0$ there.
Count affine solutions $x,y\in R_n$ of $y^2+xy=x^3+(1+w)x^2+wx$. The elliptic discriminant
is $w^2(9-8w)$, and the norm of $9-8\eta$ is 73.

At $n=1$ there are 71 affine points for $w=9$ and 72 for $w=65$. The latter curve has a
single singular point $x=49,y=12$, with two distinct tangent slopes 29 and 43. It has no
lift modulo $73^2$ on the branch $w\equiv65\pmod{73}$. In fact $w\equiv3131\pmod{73^2}$
there, and at $x=49,y=12$ the curve equation, left side minus right side divided by 73, is
ten modulo 73. All the other points lift smoothly. Consequently both branches have exactly
$71\cdot73^{n-1}$ affine points for every $2\le n\le12$, despite the different first counts.

Source: Dinakar Ramakrishnan,
[Modular forms over CM fields](https://swc-math.github.io/aws/2001/01RamakrishnanPD.pdf#page=2),
course and project description for the Arizona Winter School 2001, §2, p. 2, explicit curve over
$\mathbf Q(\sqrt{-3})$, which it introduces as an example from R. Taylor, "$\ell$-adic
representations associated to modular forms over imaginary quadratic fields. II", Invent. Math. 116
(1994) (not read; unverified). The two lifting problems and their coincidence from the second level
onward are derived here.
-/
public theorem coincident_lift_counts_at_the_two_primes_above_seventy_three :
    (∀ (R : Type) [CommRing R] (w : R),
        w ^ 2 - w + 1 = 0 →
          (⟨1, 1 + w, 0, w, 0⟩ : WeierstrassCurve R).Δ = w ^ 2 * (9 - 8 * w) ∧
            (9 - 8 * w) * (9 - 8 * (1 - w)) = 73) ∧
      (∀ w x y : ZMod 73,
          w ^ 2 - w + 1 = 0 →
            y ^ 2 + x * y - x ^ 3 - (1 + w) * x ^ 2 - w * x = 0 →
              (y - 3 * x ^ 2 - 2 * (1 + w) * x - w = 0 ∧ 2 * y + x = 0 ↔
                w = 65 ∧ x = 49 ∧ y = 12)) ∧
        (∀ a : ZMod 73, a ^ 2 + a + 6 = 0 ↔ a = 29 ∨ a = 43) ∧
          (∀ w : ZMod 5329, w ^ 2 - w + 1 = 0 ↔ w = 2199 ∨ w = 3131) ∧
            (∀ x y : ℕ,
                x % 73 = 49 →
                  y % 73 = 12 →
                    let X : ZMod 5329 := x
                    let Y : ZMod 5329 := y
                    Y ^ 2 + X * Y - X ^ 3 - (1 + 3131) * X ^ 2 - 3131 * X = 730) ∧
              ∀ k : Fin 12,
                let n := k.val + 1
                let q := 73 ^ n
                ∃ u v : ℕ,
                  u % 73 = 9 ∧
                    v % 73 = 65 ∧
                      (∀ w : ℕ,
                          (w : ZMod q) ^ 2 - w + 1 = 0 ↔
                            (w : ZMod q) = u ∨ (w : ZMod q) = v) ∧
                        ∀ w : ℕ,
                          (w : ZMod q) ^ 2 - w + 1 = 0 →
                            ∃ S : Finset (ℕ × ℕ),
                              (∀ x y,
                                  (x, y) ∈ S ↔
                                    x < q ∧
                                      y < q ∧
                                        let X : ZMod q := x
                                        let Y : ZMod q := y
                                        Y ^ 2 + X * Y =
                                          X ^ 3 + (1 + (w : ZMod q)) * X ^ 2 + w * X) ∧
                                S.card =
                                  (if n = 1 ∧ w % 73 = 65 then 72
                                  else 71 * 73 ^ (n - 1)) := by
  refine ⟨?_, baseSing, tangents, roots.2, obstruction, ?_⟩
  · intro R _ w hw; constructor
    · simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      linear_combination 16 * w ^ 2 * hw
    · linear_combination -64 * hw
  · intro k n q
    refine
      ⟨rootAt k false, rootAt k true, congrArg ZMod.val (rootsOK k false).2,
        congrArg ZMod.val (rootsOK k true).2, ?_, ?_⟩
    · intro w; constructor
      · intro hw; have hd : 73 ∣ q := dvd_pow_self _ (by omega)
        have e := congrArg (ZMod.castHom hd K) hw
        have h : phi (w : K) = 0 := by
          simpa only [phi, map_add, map_sub, map_pow, map_one, map_zero,
            map_natCast] using e
        exact ((roots.1 _).1 h).imp (classify k w hw false) (classify k w hw true)
      · rintro (e | e) <;> rw [e]
        · exact (rootsOK k false).1
        · exact (rootsOK k true).1
    · intro w hw; refine ⟨affine q w false, ?_, ?_⟩
      · intro x y; rw [mem, equation]; unfold F; simp only [true_or, and_true]
        apply and_congr_right; intro _; apply and_congr_right; intro _
        constructor <;> intro h <;> linear_combination h
      · have e : n = 1 ↔ k.val = 0 := by dsimp [n]; omega
        simp only [e, show n - 1 = k.val by simp [n]]; exact mainCount k w hw


end SplitPrimeLiftCounts
