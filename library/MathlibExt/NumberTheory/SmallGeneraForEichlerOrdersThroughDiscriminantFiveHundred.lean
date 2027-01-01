/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
import Mathlib

/-! # Small genera computed from the rational Eichler genus formula -/

namespace MetaMathlibExt
set_option maxRecDepth 65536
open Finset
private def c4 (p : ℕ) : ℤ :=
  if p = 2 then 0 else if p % 4 = 1 then 1 else -1

private def c3 (p : ℕ) : ℤ :=
  if p = 3 then 0 else if p % 3 = 1 then 1 else -1

private def em (c : ℕ → ℤ) (bad d m : ℕ) :=
  if bad ∣ m then 0 else (∏ p ∈ d.primeFactors, (1 - c p)) * (∏ p ∈ m.primeFactors, (1 + c p))

private def volume (d m : ℕ) : ℕ :=
  (∏ p ∈ d.primeFactors, (p - 1)) *
    (∏ p ∈ m.primeFactors, ((p + 1) * p ^ (m.primeFactorsList.count p - 1)))

private def num (d m : ℕ) : ℤ :=
  12 + (volume d m : ℤ) - 3 * em c4 4 d m - 4 * em c3 9 d m

private def adm :=
  ((Icc 2 500) ×ˢ (Icc 1 30)).filter
    (fun z : ℕ × ℕ ↦
      z.1.primeFactorsList.Nodup ∧ z.1.primeFactors.card % 2 = 0 ∧ z.1.Coprime z.2)

private def zeroes : Finset (ℕ × ℕ) :=
  {(6, 1), (10, 1), (22, 1)}

private def ones : Finset (ℕ × ℕ) :=
  {(6, 5), (6, 7), (6, 13), (10, 3), (10, 7), (14, 1), (15, 1), (21, 1), (33, 1), (34, 1),
    (46, 1)}

private theorem computed :
    adm.card = 2944 ∧
      (∀ z ∈ adm, 0 ≤ num z.1 z.2 ∧ 12 ∣ num z.1 z.2 ∧ num z.1 z.2 ≤ 12 * 2689) ∧
        adm.filter (fun z ↦ num z.1 z.2 = 0) = zeroes ∧
          adm.filter (fun z ↦ num z.1 z.2 = 12) = ones ∧
            adm.filter (fun z ↦ num z.1 z.2 = 12 * 2689) = {(493, 30)} ∧
              (adm.filter (fun z ↦ em c4 4 z.1 z.2 ≠ 0 ∧ em c3 9 z.1 z.2 ≠ 0)).card = 46 :=
  by decide +kernel

private theorem levels {S : Finset (ℕ × ℕ)} {N : ℕ → ℕ → ℤ} (g : ℕ → ℕ → ℤ)
    (h : ∀ z ∈ S, 12 * g z.1 z.2 = N z.1 z.2) (v : ℤ) :
    S.filter (fun z ↦ g z.1 z.2 = v) = S.filter (fun z ↦ N z.1 z.2 = 12 * v) := by
  apply filter_congr; intro z hz; rw [← h z hz]; omega

private theorem useC (S : Finset (ℕ × ℕ)) (t : ℕ → ℕ → ℤ) (Z O : Finset (ℕ × ℕ))
    (b : ∀ z ∈ S, 0 ≤ t z.1 z.2 ∧ 12 ∣ t z.1 z.2 ∧ t z.1 z.2 ≤ 12 * 2689)
    (z : S.filter (fun v ↦ t v.1 v.2 = 0) = Z) (o : S.filter (fun v ↦ t v.1 v.2 = 12) = O)
    (m : S.filter (fun v ↦ t v.1 v.2 = 12 * 2689) = {(493, 30)}) (g : ℕ → ℕ → ℤ)
    (h : ∀ z ∈ S, 12 * g z.1 z.2 = t z.1 z.2) :
    S.filter (fun v ↦ g v.1 v.2 = 0) = Z ∧
      S.filter (fun v ↦ g v.1 v.2 = 1) = O ∧
        (∀ v ∈ S, g v.1 v.2 ≤ 2689) ∧ S.filter (fun v ↦ g v.1 v.2 = 2689) = {(493, 30)} := by
  refine
    ⟨(levels g h 0).trans (by simpa only [mul_zero] using z),
      (levels g h 1).trans (by
  simpa only [mul_one] using o), ?_, (levels g h 2689).trans m⟩
  intro v hv; have B := (b v hv).2.2; have e := h v hv; omega

/-- **Small genera for Eichler orders through algebra discriminant five hundred**

The input is the genus formula for a rational indefinite quaternion algebra of squarefree
algebra discriminant $1<D\le500$ with an even number of prime factors and coprime level
$1\le M\le30$. The order has reduced discriminant $DM$. Set $A=\varphi(D)\psi(M)$, where
$\psi(M)=\prod_{p^e\Vert M}(p+1)p^{e-1}$. For $\delta=-4,-3$ take the product of
$1-(\delta/p)$ over $p\mid D$ and $1+(\delta/p)$ over $p\mid M$. The products give
$m_2,m_3$, except $m_2=0$ when $4\mid M$ and $m_3=0$ when $9\mid M$.
Assuming $12g=12+A-3m_2-4m_3$, the genus-zero set is $\{(6,1),(10,1),(22,1)\}$.
The genus-one set is $\{(6,5),(6,7),(6,13),(10,3),(10,7),(14,1),(15,1),(21,1),$
$(33,1),(34,1),(46,1)\}$. For all 2944 pairs the numerator is nonnegative and divisible
by 12. The maximum genus is 2689 only at $(493,30)$; 46 pairs have both counts nonzero.

Source: John Voight, [Quaternion Algebras](https://jvoight.github.io/quat-book.pdf#page=748),
Theorem 39.4.20 and Example 39.4.21, pp. 728–729. The enumeration uses this finite range. -/
public theorem small_genera_for_eichler_orders_through_discriminant_five_hundred :
    let S :=
      ((Icc 2 500) ×ˢ (Icc 1 30)).filter
        (fun z : ℕ × ℕ ↦
          z.1.primeFactorsList.Nodup ∧ z.1.primeFactors.card % 2 = 0 ∧ z.1.Coprime z.2)
    let c (b p : ℕ) : ℤ :=
      if b = 4 then (if p = 2 then 0 else if p % 4 = 1 then 1 else -1)
      else (if p = 3 then 0 else if p % 3 = 1 then 1 else -1)
    let m (b d n : ℕ) : ℤ :=
      if b ∣ n then 0
      else (∏ p ∈ d.primeFactors, (1 - c b p)) * (∏ p ∈ n.primeFactors, (1 + c b p))
    let a (d n : ℕ) : ℕ :=
      (∏ p ∈ d.primeFactors, (p - 1)) *
        (∏ p ∈ n.primeFactors, ((p + 1) * p ^ (n.primeFactorsList.count p - 1)))
    let t (d n : ℕ) : ℤ := 12 + (a d n : ℤ) - 3 * m 4 d n - 4 * m 9 d n
    S.card = 2944 ∧
      (∀ z ∈ S, 0 ≤ t z.1 z.2 ∧ 12 ∣ t z.1 z.2) ∧
        (S.filter (fun z ↦ m 4 z.1 z.2 ≠ 0 ∧ m 9 z.1 z.2 ≠ 0)).card = 46 ∧
          ∀ g : ℕ → ℕ → ℤ,
            (∀ z ∈ S, 12 * g z.1 z.2 = t z.1 z.2) →
              S.filter (fun z ↦ g z.1 z.2 = 0) = {(6, 1), (10, 1), (22, 1)} ∧
                S.filter (fun z ↦ g z.1 z.2 = 1) =
                    {(6, 5), (6, 7), (6, 13), (10, 3), (10, 7), (14, 1), (15, 1), (21, 1),
                      (33, 1), (34, 1), (46, 1)} ∧
                  (∀ z ∈ S, g z.1 z.2 ≤ 2689) ∧
                    S.filter (fun z ↦ g z.1 z.2 = 2689) = {(493, 30)} := by
  intro S c m a t; obtain ⟨card, bounds, z, o, mx, both⟩ := computed
  exact
    ⟨card, fun v h ↦ ⟨(bounds v h).1, (bounds v h).2.1⟩, both,
      useC adm num zeroes ones bounds z o mx⟩

end MetaMathlibExt
