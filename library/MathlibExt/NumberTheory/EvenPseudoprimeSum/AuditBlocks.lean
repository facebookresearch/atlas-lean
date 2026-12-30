/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Nat.GCD.Basic

/-!
# Two totals for the middle range

Sum two integer weights by halving each block. Separate evaluations
on short blocks keep the arithmetic local. The link with reciprocal
sums is established in `MiddleAudit`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.EvenPseudoprimeSum

namespace Mid

/-- For `p > 1` and `e > 0`, round `10^12 / (p * e)` up if
`2^e ≡ 1` modulo `p`, and return zero otherwise. -/
def hit (p e : ℕ) : ℕ :=
  if 2 ^ e % p = 1 then (10 ^ 12 - 1) / (p * e) + 1 else 0

/-- Among the first `r` positive odd numbers take those dividing
`m`. Maximize `hit` on them and their paired divisors, starting at zero. -/
def check (p m : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 =>
    let d := 2 * r + 1
    if m % d = 0 then max (max (hit p d) (hit p (m / d))) (check p m r) else check p m r

/-- Two integer weights. From 1024 on, test the residue modulo eight,
coprimality with the product of the odd primes through 31, and the
power congruence. The second weight uses scale `10^8`. -/
def term (p : ℕ) : ℕ × ℕ :=
  let m := (p - 1) / Nat.gcd (p - 1) 262144
  if (1024 ≤ p && (p % 8 == 1 || p % 8 == 7) && Nat.gcd p 100280245065 == 1 && 2 ^ m % p == 1)
  then (check p m 256, (10 ^ 8 - 1) / (p - 1) + 1)
  else (0, 0)

/-- Add the weights on `2^n` consecutive integers starting at `p`. -/
def audit (p : ℕ) : ℕ → ℕ × ℕ
  | 0 => term p
  | n + 1 => audit p n + audit (p + 2 ^ n) n

private theorem join {p n : ℕ} {a b : ℕ × ℕ}
    (ha : audit p n = a) (hb : audit (p + 2 ^ n) n = b) : audit p (n + 1) = a + b := by
  rw [audit, ha, hb]

private theorem block0 : audit 0 13 = (233228434, 7571101) := by decide +kernel
private theorem block1 : audit 8192 13 = (18112235, 2141121) := by decide +kernel
private theorem block2 : audit 16384 13 = (5916656, 1143871) := by decide +kernel
private theorem block3 : audit 24576 13 = (2375881, 777202) := by decide +kernel
private theorem block4 : audit 32768 13 = (1568759, 661505) := by decide +kernel
private theorem block5 : audit 40960 13 = (1910035, 466074) := by decide +kernel
private theorem block6 : audit 49152 13 = (1043156, 437162) := by decide +kernel
private theorem block7 : audit 57344 13 = (562531, 368692) := by decide +kernel
private theorem block8 : audit 65536 13 = (1126385, 317919) := by decide +kernel
private theorem block9 : audit 73728 13 = (340164, 283922) := by decide +kernel
private theorem block10 : audit 81920 13 = (309195, 230443) := by decide +kernel
private theorem block11 : audit 90112 13 = (537903, 212186) := by decide +kernel
private theorem block12 : audit 98304 13 = (306199, 210042) := by decide +kernel
private theorem block13 : audit 106496 13 = (250485, 187397) := by decide +kernel
private theorem block14 : audit 114688 13 = (378081, 160114) := by decide +kernel
private theorem block15 : audit 122880 13 = (780822, 163296) := by decide +kernel
private theorem block16 : audit 131072 13 = (191179, 157949) := by decide +kernel
private theorem block17 : audit 139264 13 = (73397, 137658) := by decide +kernel
private theorem block18 : audit 147456 13 = (222026, 128838) := by decide +kernel
private theorem block19 : audit 155648 13 = (51456, 124167) := by decide +kernel
private theorem block20 : audit 163840 13 = (111009, 119287) := by decide +kernel
private theorem block21 : audit 172032 13 = (408759, 113616) := by decide +kernel
private theorem block22 : audit 180224 13 = (87970, 111860) := by decide +kernel
private theorem block23 : audit 188416 13 = (62271, 104031) := by decide +kernel
private theorem block24 : audit 196608 13 = (194767, 95779) := by decide +kernel
private theorem block25 : audit 204800 13 = (28401, 91148) := by decide +kernel
private theorem block26 : audit 212992 13 = (149851, 91330) := by decide +kernel
private theorem block27 : audit 221184 13 = (94027, 85384) := by decide +kernel
private theorem block28 : audit 229376 13 = (26360, 83279) := by decide +kernel
private theorem block29 : audit 237568 13 = (16879, 82003) := by decide +kernel
private theorem block30 : audit 245760 13 = (33118, 78102) := by decide +kernel
private theorem block31 : audit 253952 13 = (157754, 70985) := by decide +kernel

/-- The exact pair of integer totals below 262144. -/
theorem midTotal : audit 0 18 = (270656145, 17007463) :=
  (join
    (join
      (join
        (join (join block0 block1) (join block2 block3))
        (join (join block4 block5) (join block6 block7)))
      (join
        (join (join block8 block9) (join block10 block11))
        (join (join block12 block13) (join block14 block15))))
    (join
      (join
        (join (join block16 block17) (join block18 block19))
        (join (join block20 block21) (join block22 block23)))
      (join
        (join (join block24 block25) (join block26 block27))
        (join (join block28 block29) (join block30 block31)))))

end Mid
end MathlibExt.NumberTheory.EvenPseudoprimeSum
