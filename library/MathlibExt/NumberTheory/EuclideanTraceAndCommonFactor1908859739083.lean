/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum.Prime

/-! # Recovering a common factor by four Euclidean divisions -/

namespace MetaMathlibExt
open scoped Matrix

/-- **Four Euclidean divisions recover the common factor of 19088597 and 39083.**
Starting from $(a,b)=(19088597,39083)$ and repeatedly replacing a pair $(x,y)$ by
$(y, x \bmod y)$ gives the pairs $(19088597,39083)$, $(39083,16093)$, $(16093,6897)$,
$(6897,2299)$, $(2299,0)$, so the successive remainders are $16093, 6897, 2299, 0$, and the
quotients of the first four pairs are $488,2,2,3$ in that order. The prime decompositions are
$a=11^2\cdot19^3\cdot23$ and $b=11^2\cdot17\cdot19$, and $\gcd(a,b)=11^2\cdot19=2299$.
For $S(q)=\begin{pmatrix}0&1\\1&-q\end{pmatrix}$ over $\mathbb{Z}$, the product
$M=S(3)\,S(2)\,S(2)\,S(488)$ equals $\begin{pmatrix}5&-2442\\-17&8303\end{pmatrix}$, has
determinant $1$, and sends the vector $(a,b)^{\mathsf T}$ to $(2299,0)^{\mathsf T}$.

Source: K. Conrad, [*Divisibility and greatest common divisor*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/divgcd.pdf),
Examples 3.1, 3.3 and 3.6, pp. 2–4. The unimodular matrix certificate is derived here. -/
public theorem euclidean_trace_and_common_factor_19088597_39083 :
    let a : ℕ := 19088597; let b : ℕ := 39083
    let pairs := List.ofFn fun i : Fin 5 ↦ (fun p : ℕ × ℕ ↦ (p.2, p.1 % p.2))^[i.val] (a,b)
    let step (q : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0,1; 1,-q]
    let M := step 3 * step 2 * step 2 * step 488
    pairs = [(19088597,39083),(39083,16093),(16093,6897),(6897,2299),(2299,0)] ∧
    (pairs.take 4 |>.map fun p ↦ p.1 / p.2) = [488,2,2,3] ∧
    a = 11^2 * 19^3 * 23 ∧ b = 11^2 * 17 * 19 ∧ a.gcd b = 11^2 * 19 ∧ a.gcd b = 2299 ∧
    M = !![5,-2442; -17,8303] ∧ M.det = 1 ∧ M *ᵥ ![(a:ℤ),(b:ℤ)] = ![2299,0] := by
  refine ⟨by decide +kernel,by decide +kernel,by decide,by decide,by decide,by decide,?_,?_,?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> decide +kernel
  · rw [Matrix.det_fin_two]; decide +kernel
  · funext i; fin_cases i <;> decide +kernel

end MetaMathlibExt
