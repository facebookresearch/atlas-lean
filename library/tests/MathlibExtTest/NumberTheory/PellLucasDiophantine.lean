/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PellLucasDiophantine

open MathlibExt.NumberTheory.PellLucasDiophantineWanted
open MetaMathlibExt

example (n : ℕ) : Nat.gcd (pellLucasSequence n) (pellLucasSequence (n + 1)) = 1 :=
  gcd_pellLucasSequence_succ (n := n)

example : Nat.gcd (pellLucasSequence 0) (pellLucasSequence 1) = 1 :=
  gcd_pellLucasSequence_succ (n := 0)

-- The terms at indices 4 and 5 are 17 and 41.
example : Nat.gcd 17 41 = 1 :=
  gcd_pellLucasSequence_succ (n := 4)

example (n : ℕ) : Nat.gcd (pellNumber n) (pellLucasSequence n) = 1 :=
  gcd_pellNumber_pellLucasSequence (n := n)

-- The Pell and Pell–Lucas numbers at index 5 are 29 and 41.
example : Nat.gcd 29 41 = 1 :=
  gcd_pellNumber_pellLucasSequence (n := 5)

#print axioms MathlibExt.NumberTheory.PellLucasDiophantineWanted.gcd_pellLucasSequence_succ
#print axioms MathlibExt.NumberTheory.PellLucasDiophantineWanted.gcd_pellNumber_pellLucasSequence
