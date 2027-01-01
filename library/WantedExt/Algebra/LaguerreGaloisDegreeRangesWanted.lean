/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Basic

public section

namespace WantedExt.Algebra.LaguerreGaloisDegreeRangesWanted

/-- **Finite degree ranges for the Laguerre Galois computation.** For each integer $r$ with
$23 \le r \le 60$, the degree set is $B_r = \{n \in \mathbb{Z} : 1 \le n \le b(r)\}$, where
$$
b(r) = \begin{cases}
31 & 23 \le r \le 28,\\
33 & 29 \le r \le 30,\\
39 & 31 \le r \le 36,\\
43 & 37 \le r \le 40,\\
45 & 41 \le r \le 42,\\
49 & 43 \le r \le 46,\\
55 & 47 \le r \le 52,\\
61 & 53 \le r \le 58,\\
63 & 59 \le r \le 60.
\end{cases}
$$

Source: Ankita Jindal, Shanta Laishram, and Ritumoni Sarma, “Irreducibility and Galois groups
of generalized Laguerre polynomials $L_n^{(-1-n-r)}(x)$,” *Journal of Number Theory* 183
(2018), 388–406, doi:10.1016/j.jnt.2017.08.003; locations in arXiv:1901.01071v1, §5, p. 13. -/
def_wanted B (r : Int) (_hr : 23 ≤ r ∧ r ≤ 60) :
    {S : Set Int //
      let b : Int :=
        if r ≤ 28 then 31
        else if r ≤ 30 then 33
        else if r ≤ 36 then 39
        else if r ≤ 40 then 43
        else if r ≤ 42 then 45
        else if r ≤ 46 then 49
        else if r ≤ 52 then 55
        else if r ≤ 58 then 61
        else 63
      ∀ n : Int, n ∈ S ↔ 1 ≤ n ∧ n ≤ b}

end WantedExt.Algebra.LaguerreGaloisDegreeRangesWanted
