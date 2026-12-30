/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Local orders and the missing quadratic sign at 1729 -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def G {R : Type} [_inst : CommRing R] (z : R) : R :=
  -z ^ 10 + z ^ 9 - z ^ 8 - z ^ 7 - z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 - z ^ 2 + z

private def Phi {R : Type} [_inst : CommRing R] (z : R) : R :=
  z ^ 10 + z ^ 9 + z ^ 8 + z ^ 7 + z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1

private noncomputable def zt (m : ℕ) : AdjoinRoot (Polynomial.cyclotomic 11 (ZMod m)) :=
  AdjoinRoot.root _

private theorem squareG {R : Type} [CommRing R] (z : R) (h : Phi z = 0) : G z ^ 2 = -11 := by
  unfold G; unfold Phi at h;
  linear_combination
    (z ^ 10 - 3 * z ^ 9 + 5 * z ^ 8 - 3 * z ^ 7 + z ^ 6 - 3 * z ^ 5 + 5 * z ^ 4 - 3 * z ^ 3 +
            z ^ 2 -
          11 * z +
        11) *
      h

private theorem rootPhi (m : ℕ) : Phi (zt m) = 0 := by
  have hp : Fact (Nat.Prime 11) := ⟨by decide⟩; let f := Polynomial.cyclotomic 11 (ZMod m);
  have h := AdjoinRoot.mk_self (f := f);
  change AdjoinRoot.mk f (Polynomial.cyclotomic 11 (ZMod m)) = 0 at h
  rw [Polynomial.cyclotomic_prime] at h; simp [Finset.sum_range_succ, AdjoinRoot.mk_X] at h;
  unfold Phi zt; dsimp only [f] at h; linear_combination h

private theorem zPow (m : ℕ) : (zt m) ^ 11 = 1 := by
  have h := rootPhi m; unfold Phi at h
  linear_combination (zt m - 1) * h

private theorem constInj (m : ℕ) [NeZero m] [Nontrivial (ZMod m)] :
    Function.Injective (AdjoinRoot.of (Polynomial.cyclotomic 11 (ZMod m))) := by
  apply AdjoinRoot.of.injective_of_monic_of_degree_pos (Polynomial.cyclotomic.monic _ _);
  rw [Polynomial.degree_cyclotomic]; norm_num

private theorem evenPower (m k : ℕ) :
    G (zt m) ^ (2 * k) = AdjoinRoot.of _ ((-11 : ZMod m) ^ k) := by
  rw [pow_mul, squareG _ (rootPhi m)]; simp [map_ofNat]

private theorem period (m d : ℕ) [NeZero m] [Nontrivial (ZMod m)] (h : 0 < d)
    (full : (-11 : ZMod m) ^ d = 1)
    (ds :
      ∀ p ∈ (2 * d).primeFactors, 2 ∣ (2 * d / p) ∧ (-11 : ZMod m) ^ (2 * d / p / 2) ≠ 1) :
    orderOf (G (zt m)) = 2 * d := by
  apply orderOf_eq_of_pow_and_pow_div_prime
  · rw [evenPower, full, map_one]
  · intro p hp dv; have mbr := Nat.mem_primeFactors.mpr ⟨hp, dv, by positivity⟩;
    obtain ⟨ev, neq⟩ := ds p mbr; have e := Nat.mul_div_cancel' ev
    intro eq; rw [← e, evenPower] at eq; apply neq; apply constInj m; simpa using eq

private instance nt7 : Nontrivial (ZMod 7) :=
  (ZMod.nontrivial_iff).mpr (by decide)

private instance nt13 : Nontrivial (ZMod 13) :=
  (ZMod.nontrivial_iff).mpr (by decide)

private instance nt19 : Nontrivial (ZMod 19) :=
  (ZMod.nontrivial_iff).mpr (by decide)

private instance nt1729 : Nontrivial (ZMod 1729) :=
  (ZMod.nontrivial_iff).mpr (by decide)

private theorem ordN : orderOf (G (zt 1729)) = 24 :=
  period 1729 12 (by decide) (by decide +kernel) (by decide +kernel)

private theorem half : G (zt 1729) ^ 12 = 1065 := by
  change G (zt 1729) ^ (2 * 6) = _
  rw [evenPower, show (-11 : ZMod 1729) ^ 6 = 1065 by decide +kernel]; exact map_ofNat _ _

private theorem conjugate : G ((zt 1729) ^ 1729) = -G (zt 1729) := by
  let z := zt 1729; have h : z ^ 11 = 1 := zPow _;
  have red (n : ℕ) : z ^ n = z ^ (n % 11) := by
    conv_lhs => rw [← Nat.mod_add_div n 11, pow_add, pow_mul, h, one_pow, mul_one]
  change G (z ^ 1729) = -G z; unfold G; simp only [← pow_mul]; norm_num; rw [red 1729];
  norm_num
  rw [red 3458]; norm_num
  rw [red 5187]; norm_num
  rw [red 6916]; norm_num
  rw [red 8645]; norm_num
  rw [red 10374]; norm_num
  rw [red 12103]; norm_num
  rw [red 13832]; norm_num
  rw [red 15561]; norm_num
  rw [red 17290]; norm_num; ring

private theorem noSign (k : ℕ) : G (zt 1729) ^ k ≠ G ((zt 1729) ^ 1729) := by
  rw [conjugate]; intro eq; let g := G (zt 1729); change g ^ k = -g at eq;
  have ord : orderOf g = 24 := ordN;
  have per : g ^ 24 = 1 := by rw [← ord, pow_orderOf_eq_one]
  have a : g ^ (k + 23) = -1 := by rw [pow_add, eq, neg_mul, ← pow_succ', per]
  have b : g ^ ((k + 23) * 2) = 1 := by rw [pow_mul, a]; ring
  have dt := orderOf_dvd_of_pow_eq_one b; rw [ord] at dt
  have e := pow_mod_orderOf g (k + 23); rw [ord, a] at e
  rcases (show (k + 23) % 24 = 0 ∨ (k + 23) % 24 = 12 by omega) with v | v
  · rw [v, pow_zero] at e;
    have bad : (1 : ZMod 1729) = -1 := constInj 1729 (by
    simpa using e)
    exact (by decide : (1 : ZMod 1729) ≠ -1) bad
  · change (G (zt 1729)) ^ ((k + 23) % 24) = -1 at e; rw [v, half] at e;
    have bad : (1065 : ZMod 1729) = -1 := constInj 1729 (by
    simpa [map_ofNat] using e)
    exact (by decide : (1065 : ZMod 1729) ≠ -1) bad

/-- **Local orders and the missing quadratic sign at 1729**

Let $G(T)=\sum_{u=1}^{10}(u/11)T^u$, with positive signs at $1,3,4,5,9$ and negative
signs elsewhere. In the quotient by $1+T+\cdots+T^{10}$ one has $G^2=-11$.
Modulo $7,13,19$ its orders are $12,24,12$; modulo $1729=7\cdot13\cdot19$ its order is 24.
There $G^{1729}=G$ but $G(T^{1729})=-G$ is not any power of $G$. In fact $G^{12}=1065$,
which is $1,-1,1$ at the three prime factors and is not $-1$ modulo 1729.

Source: H. W. Lenstra Jr., [Primality testing algorithms](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1981b/art.pdf#page=3),
§2, (2.1)–(2.3), Example (2.9), pp. 245–246. We use the positive Gauss-sum convention;
the local orders and the missing sign are derived here. -/
public theorem local_orders_and_the_missing_quadratic_sign_at_seventeen_hundred_twenty_nine :
    let G {R : Type} [_inst : CommRing R] (z : R) : R :=
      -z ^ 10 + z ^ 9 - z ^ 8 - z ^ 7 - z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 - z ^ 2 + z
    let Phi {R : Type} [_inst : CommRing R] (z : R) : R :=
      z ^ 10 + z ^ 9 + z ^ 8 + z ^ 7 + z ^ 6 + z ^ 5 + z ^ 4 + z ^ 3 + z ^ 2 + z + 1
    let zt (m : ℕ) : AdjoinRoot (Polynomial.cyclotomic 11 (ZMod m)) := AdjoinRoot.root _
    (∀ (R : Type) [_inst : CommRing R] (z : R), Phi z = 0 → G z ^ 2 = -11) ∧
      orderOf (G (zt 7)) = 12 ∧
        orderOf (G (zt 13)) = 24 ∧
          orderOf (G (zt 19)) = 12 ∧
            orderOf (G (zt 1729)) = 24 ∧
              G (zt 1729) ^ 12 = 1065 ∧
                G (zt 1729) ^ 1729 = G (zt 1729) ∧
                  G ((zt 1729) ^ 1729) = -G (zt 1729) ∧
                    ∀ k : ℕ, G (zt 1729) ^ k ≠ G ((zt 1729) ^ 1729) := by
  intro G Phi zt
  refine
    ⟨fun _ _ _ ↦ squareG _, period 7 6 (by decide) (by decide +kernel) (by decide +kernel),
      period 13 12 (by decide) (by decide +kernel) (by decide +kernel),
      period 19 6 (by decide) (by decide +kernel) (by decide +kernel), ordN, half, ?_,
      conjugate, noSign⟩
  change
    MetaMathlibExt.G (MetaMathlibExt.zt 1729) ^ 1729 =
      MetaMathlibExt.G (MetaMathlibExt.zt 1729)
  have e := pow_mod_orderOf (MetaMathlibExt.G (MetaMathlibExt.zt 1729)) 1729; rw [ordN] at e;
  exact e.symm.trans (pow_one _)

end MetaMathlibExt
