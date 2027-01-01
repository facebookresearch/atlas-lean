/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # The two cubic quotients of the discriminant-minus-nineteen sextic at split primes -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def pr : Fin 10 → ℕ :=
  ![5, 7, 11, 17, 23, 43, 47, 61, 73, 83]

private def rootS : Fin 10 → ℕ :=
  ![1, 3, 5, 7, 2, 14, 13, 15, 28, 8]

private def nums : Fin 10 → Fin 3 → ℕ :=
  ![![4, 5, 5], ![8, 5, 11], ![12, 17, 7], ![32, 25, 25], ![24, 28, 20], ![44, 43, 45],
    ![48, 61, 35], ![32, 47, 47], ![52, 63, 63], ![84, 68, 100]]

private def f {K : Type} [_i : CommRing K] (s u : K) : K :=
  2 * u ^ 3 - 3 * (1 + 9 * s) * u ^ 2 - 3 * (1 - 9 * s) * u + 2

private def der {K : Type} [_i : CommRing K] (s u : K) : K :=
  6 * u ^ 2 - 6 * (1 + 9 * s) * u - 3 * (1 - 9 * s)

private def rho (n : ℕ) [_n : NeZero n] (u : ZMod n) : ℕ :=
  (univ.filter (fun y : ZMod n ↦ y ^ 2 = u)).card

private def ec (n : ℕ) [_n : NeZero n] (s : ZMod n) : ℕ :=
  1 + ∑ u : ZMod n, rho n (f s u)

private def hc (n : ℕ) [_n : NeZero n] (s : ZMod n) : ℕ :=
  rho n 2 + ∑ t : ZMod n, rho n (f s (t ^ 2))

private theorem separ {K : Type} [Field K] (s : K) (hr : s ^ 2 = -19) (hd : (13824 : K) ≠ 0)
    (x : K) (h : f s x = 0) : der s x ≠ 0 := by
  intro g; apply hd;
  have e :
    (12 * x - 6 - 108 * s) * f s x +
        (-4 * x ^ 2 + 4 * x + 54 * s * x + 5 - 27 * s) * der s x =
      13824 - 729 * (s ^ 2 + 19) :=
    by unfold f der; ring
  rw [h, g, hr] at e; linear_combination -e

private theorem recF {K : Type} [Field K] (s t : K) (ht : t ≠ 0) :
    f (-s) t⁻¹ = f s t / t ^ 3 := by unfold f; field_simp; ring

private theorem twoMaps {K : Type} [Field K] (s t y : K) (ht : t ≠ 0)
    (hy : y ^ 2 = f s (t ^ 2)) : (y / t ^ 3) ^ 2 = f (-s) (t⁻¹ ^ 2) := by
  rw [inv_pow, recF s (t ^ 2) (pow_ne_zero _ ht), div_pow, hy]; ring

private theorem allSmooth {K : Type} [Field K] (s : K) (hr : s ^ 2 = -19) (h2 : (2 : K) ≠ 0)
    (hd : (13824 : K) ≠ 0) :
    (∀ u : K, f s u = 0 → der s u ≠ 0) ∧
      (∀ t : K, f s (t ^ 2) = 0 → 2 * t * der s (t ^ 2) ≠ 0) ∧
        (∀ y : K, y ^ 2 = 2 → 2 * y ≠ 0) := by
  refine ⟨separ s hr hd, ?_, ?_⟩
  · intro t h; have ht : t ≠ 0 := by intro z; apply h2; simpa [z, f] using h
    exact mul_ne_zero (mul_ne_zero h2 ht) (separ s hr hd _ h)
  · intro y h; apply mul_ne_zero h2; intro z; apply h2; rw [← h, z]; norm_num

private instance nonZero (i : Fin 10) : NeZero (pr i) :=
  ⟨(by decide +kernel : ∀ j : Fin 10, pr j ≠ 0) i⟩

private theorem sample (i : Fin 10) :
    let n := pr i;
    let s : ZMod n := (rootS i : ℕ);
    s ^ 2 = -19 ∧
      (2 : ZMod n) ≠ 0 ∧
        (13824 : ZMod n) ≠ 0 ∧
          (∀ t : Fin (pr i), t.val < rootS i → ((t.val : ZMod n) ^ 2) ≠ -19) ∧
            hc n s = nums i 0 ∧
              ec n s = nums i 1 ∧
                ec n (-s) = nums i 2 ∧
                  hc n s + (n + 1) = ec n s + ec n (-s) ∧
                    (∀ u : ZMod n,
                      u ≠ 0 →
                        rho n (f s u) + rho n (f (-s) u⁻¹) =
                          rho n u * rho n (f s u) + (if rho n u = 0 then 2 else 0)) :=
  by fin_cases i <;> decide +kernel

/-- **The two cubic quotients of the discriminant-minus-nineteen sextic at split primes**

Write $f_s(u)=2u^3-3(1+9s)u^2-3(1-9s)u+2$, where $s^2=-19$. The sextic
$C:y^2=f_s(t^2)$ maps to $E_+:v^2=f_s(u)$ by $(t,y)\mapsto(t^2,y)$ and, for $t\ne0$,
to $E_-:v^2=f_{-s}(u)$ by $(t,y)\mapsto(t^{-2},y/t^3)$. Both $t=0$ and infinity
on the sextic have as many points as $y^2=2$; each cubic has one point at infinity.
For nonzero $u$, write $N(a)=\#\{y:y^2=a\}$. The fiber of $E_+$ over $u$ and that of $E_-$
over $u^{-1}$ together have $N(u)N(f_s(u))$ points when $u$ is a square, and two points otherwise.
Thus $\#C=\#E_++\#E_--(p+1)$ at the ten primes considered here.

For $p=5,7,11,17,23,43,47,61,73,83$ choose the least residues $s=1,3,5,7,2,14,13,15,28,8$.
The counts $(\#C,\#E_+,\#E_-)$ are $(4,5,5),(8,5,11),(12,17,7),(32,25,25),(24,28,20)$,
$(44,43,45),(48,61,35),(32,47,47),(52,63,63),(84,68,100)$. The branch polynomials
have no repeated roots in any field extension at these primes.

Source: John Voight, [Shimura curve computations](https://jvoight.github.io/articles/shimura-clay-proceedings-071707.pdf#page=6),
§4.4, p. 6, the Baba–Granath sextic. The two quotients and their finite point counts
are derived here. -/
public theorem two_cubic_quotients_of_the_minus_nineteen_shimura_sextic_at_split_primes :
    let pr : Fin 10 → ℕ := ![5, 7, 11, 17, 23, 43, 47, 61, 73, 83]
    let rootS : Fin 10 → ℕ := ![1, 3, 5, 7, 2, 14, 13, 15, 28, 8]
    let nums : Fin 10 → Fin 3 → ℕ :=
      ![![4, 5, 5], ![8, 5, 11], ![12, 17, 7], ![32, 25, 25], ![24, 28, 20], ![44, 43, 45],
        ![48, 61, 35], ![32, 47, 47], ![52, 63, 63], ![84, 68, 100]]
    let f {K : Type} [_i : CommRing K] (s u : K) : K :=
      2 * u ^ 3 - 3 * (1 + 9 * s) * u ^ 2 - 3 * (1 - 9 * s) * u + 2
    let der {K : Type} [_i : CommRing K] (s u : K) : K :=
      6 * u ^ 2 - 6 * (1 + 9 * s) * u - 3 * (1 - 9 * s)
    let rho (n : ℕ) [_n : NeZero n] (u : ZMod n) : ℕ :=
      (univ.filter (fun y : ZMod n ↦ y ^ 2 = u)).card
    let ec (n : ℕ) [_n : NeZero n] (s : ZMod n) : ℕ := 1 + ∑ u : ZMod n, rho n (f s u)
    let hc (n : ℕ) [_n : NeZero n] (s : ZMod n) : ℕ :=
      rho n 2 + ∑ t : ZMod n, rho n (f s (t ^ 2))
    (∀ (K : Type) [_i : Field K] (s t y : K),
        t ≠ 0 → y ^ 2 = f s (t ^ 2) → (y / t ^ 3) ^ 2 = f (-s) (t⁻¹ ^ 2)) ∧
      (∀ (K : Type) [_i : Field K] (s : K),
          s ^ 2 = -19 →
            (2 : K) ≠ 0 →
              (13824 : K) ≠ 0 →
                (∀ u : K, f s u = 0 → der s u ≠ 0) ∧
                  (∀ t : K, f s (t ^ 2) = 0 → 2 * t * der s (t ^ 2) ≠ 0) ∧
                    (∀ y : K, y ^ 2 = 2 → 2 * y ≠ 0)) ∧
        ∀ i : Fin 10,
          let n := pr i;
          letI : NeZero n := ⟨by fin_cases i <;> decide⟩;
          let s : ZMod n := (rootS i : ℕ);
          s ^ 2 = -19 ∧
            (2 : ZMod n) ≠ 0 ∧
              (13824 : ZMod n) ≠ 0 ∧
                (∀ t : Fin (pr i), t.val < rootS i → ((t.val : ZMod n) ^ 2) ≠ -19) ∧
                  hc n s = nums i 0 ∧
                    ec n s = nums i 1 ∧
                      ec n (-s) = nums i 2 ∧
                        hc n s + (n + 1) = ec n s + ec n (-s) ∧
                          (∀ u : ZMod n,
                            u ≠ 0 →
                              rho n (f s u) + rho n (f (-s) u⁻¹) =
                                rho n u * rho n (f s u) + (if rho n u = 0 then 2 else 0)) := by
  intro pr rootS nums f der rho ec hc
  exact ⟨fun _ _ ↦ twoMaps, fun _ _ ↦ allSmooth, sample⟩

end MetaMathlibExt
