/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.PocklingtonPrimePowerCriterion
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality

/-! # A Pocklington certificate for Penk's divisor of the 257th Mersenne number -/

namespace MetaMathlibExt

private theorem certify {P t q b r : ℕ} (qprime : q.Prime) (small : t < q) (pos : 0 < t)
    (fac : P = t * q ^ 1 + 1) (div : (P - 1) / q = t) (base : 0 < b) (rr : 1 ≤ r)
    (one : b ^ (P - 1) ≡ 1 [MOD P]) (pow : b ^ t ≡ r [MOD P]) (g : (r - 1).gcd P = 1) :
    P.Prime := by
  apply pocklington_prime_power_criterion P t q 1 pos qprime fac (by simpa using small)
  refine ⟨b,one,?_⟩; rw [div]
  exact ((pow.sub_right (a:=1) (Nat.one_le_pow t b base) rr).gcd_eq).trans g

set_option exponentiation.threshold 257 in
/-- **Penk's divisor of the 257th Mersenne number is prime.**
Let $P=535006138814359$ and $q=2328563701$. Then $q$ is prime, $P-1=229758\,q$ and
$q^2>P$; moreover $3^{P-1}\equiv1\pmod P$, $3^{229758}\equiv202700052670019\pmod P$ and
$\gcd(202700052670018,P)=1$. Hence $P$ is prime (by Pocklington's criterion), and $P$ divides
$2^{257}-1$ with $P<2^{257}-1$, so $P$ is a proper divisor of $2^{257}-1$.

Source: K. Conrad, [*Perfect numbers and Mersenne primes*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/perfect-numbers-mersenne.pdf),
p. 3, last paragraph before References. Penk's divisor is stated; its Pocklington primality
proof and the modular certificate are derived here. -/
public theorem penk_factor_of_mersenne_257_pocklington_certificate :
    let P : ℕ := 535006138814359; let q : ℕ := 2328563701
    q.Prime ∧ P-1 = 229758*q ∧ q^2 > P ∧ 3^(P-1) ≡ 1 [MOD P] ∧
    3^229758 ≡ 202700052670019 [MOD P] ∧ Nat.gcd 202700052670018 P = 1 ∧
    P.Prime ∧ P ∣ 2^257-1 ∧ P < 2^257-1 := by
  let P : ℕ := 535006138814359; let q : ℕ := 2328563701
  have Q : q.Prime := by
    dsimp [q]; primality (cert := .witnesses [
      .lucas { root := 2, primeFactors := [2,3,5,23,29,431] },
      .lucas { root := 7, primeFactors := [2,5,43] }]) [
        (by norm_num : Nat.Prime 23), (by norm_num : Nat.Prime 29), (by norm_num : Nat.Prime 43)]
  have a : 3^(P-1) ≡ 1 [MOD P] := by
    change 3^(P-1)%P=1%P; rw [← Nat.powMod_def]; decide +kernel
  have b : 3^229758 ≡ 202700052670019 [MOD P] := by
    change 3^229758%P=202700052670019%P; rw [← Nat.powMod_def]; decide +kernel
  have pr : P.Prime := certify (P:=P) (t:=229758) (q:=q) (b:=3) (r:=202700052670019) Q
    (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide) a b (by decide +kernel)
  change q.Prime ∧ P-1 = 229758*q ∧ q^2>P ∧ 3^(P-1) ≡ 1 [MOD P] ∧
    3^229758 ≡ 202700052670019 [MOD P] ∧ Nat.gcd 202700052670018 P=1 ∧
    P.Prime ∧ P ∣ 2^257-1 ∧ P<2^257-1
  refine ⟨Q,by decide +kernel,by decide +kernel,?_,?_,by decide +kernel,pr,by decide,by decide⟩
  · exact a
  · exact b

end MetaMathlibExt
