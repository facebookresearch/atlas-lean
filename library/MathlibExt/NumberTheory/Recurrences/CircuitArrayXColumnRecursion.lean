/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Recurrences.CircuitArray

/-!
# Column recursion for the one-variable circuit array

For $c \ge 2$, the left-perimeter rule computes row $2(c-1)$ in column $c$, the interior
left-edge rule computes that row in columns $j > c$, and the right-edge rule computes row
$2c-3$ in columns $j \ge c$. The initial entry is $(X-3)/X$, and negative row indices are
assigned $1$ (only rows $-3$, $-2$, and $-1$ are used in these recurrences).

The proof obtains the required row independence and equality of right and base edges directly
from the local reduction rules on the grid without a bottom boundary.

## References

* Emily J. Evans and Russell Jay Hendel, *Recursions and Characteristic Polynomials of the Rows
  of the Circuit Array*, The Fibonacci Quarterly 62 (2024), no. 4, 290–304, Proposition 4.1,
  pp. 297–298.
* Emily J. Evans and Russell Jay Hendel, *Resistance values under transformations in regular
  triangular grids*, Discrete Applied Mathematics 355 (2024), 129–141, Theorem 6.5
  (Uniform Center Theorem, cited for the grid properties in Proposition 4.1).
-/

namespace MetaMathlibExt

section Grid

variable {K : Type*} [Field K] (bdry : ℕ → Option K)

/- Each reduction can bring the right boundary one diagonal closer. The left edge does not
use the next diagonal, so it is constant in the row one step closer to that boundary. -/
private theorem grid_row_invariant (m : ℕ) :
    (∀ r s d, m + d ≤ r + 1 → m + d ≤ s + 1 →
        circuitGrid bdry m r d .left = circuitGrid bdry m s d .left) ∧
      (∀ r s d, m + d ≤ r → m + d ≤ s →
        circuitGrid bdry m r d = circuitGrid bdry m s d) := by
  induction m with
  | zero => exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | succ m ih =>
    have hleft : ∀ r s d, m + 1 + d ≤ r + 1 → m + 1 + d ≤ s + 1 →
        circuitGrid bdry (m + 1) r d .left = circuitGrid bdry (m + 1) s d .left := by
      intro r s d hr hs
      by_cases hd : d = 1
      · subst d
        simp only [circuitGrid, circuitReduce, ite_true]
        rw [ih.2 r s 1 (by omega) (by omega), ih.2 (r + 1) (s + 1) 1 (by omega) (by omega)]
      · rw [circuitGrid_succ_left _ _ _ _ hd, circuitGrid_succ_left _ _ _ _ hd,
          ih.2 r s (d - 1) (by omega) (by omega), ih.2 r s d (by omega) (by omega),
          ih.2 (r + 1) (s + 1) d (by omega) (by omega)]
    refine ⟨hleft, fun r s d hr hs => ?_⟩
    funext e
    cases e with
    | left => exact hleft r s d (by omega) (by omega)
    | right =>
      rw [circuitGrid_succ_right _ _ r d (by omega), circuitGrid_succ_right _ _ s d (by omega),
        ih.2 r s d (by omega) (by omega), ih.2 r s (d + 1) (by omega) (by omega),
        ih.2 (r + 1) (s + 1) (d + 1) (by omega) (by omega)]
    | base =>
      rw [circuitGrid_succ_base, circuitGrid_succ_base,
        ih.2 (r + 2) (s + 2) (d + 1) (by omega) (by omega),
        ih.2 (r + 1) (s + 1) d (by omega) (by omega),
        ih.2 (r + 1) (s + 1) (d + 1) (by omega) (by omega)]

/- With row independence, the base and right reductions use the same two triangles. In the
triangle on diagonal `d + 1`, equality of the right edge and base makes the corresponding
star's top and bottom-left arms equal. -/
private theorem grid_base_eq_right (m r d : ℕ) (hr : m + d ≤ r) :
    circuitGrid bdry m r d .base = circuitGrid bdry m r d .right := by
  induction m generalizing r d with
  | zero => rfl
  | succ m ih =>
    have hrow := (grid_row_invariant bdry m).2
    rw [circuitGrid_succ_base, circuitGrid_succ_right _ _ _ _ (by omega),
      hrow (r + 2) r (d + 1) (by omega) (by omega), hrow (r + 1) r d (by omega) (by omega),
      hrow (r + 1) r (d + 1) (by omega) (by omega)]
    have harm : circuitTopArm (circuitGrid bdry m r (d + 1)) =
        circuitLeftArm (circuitGrid bdry m r (d + 1)) := by
      simp only [circuitTopArm, circuitLeftArm, circuitDelta, ih r (d + 1) (by omega)]
      congr 1 <;> ac_rfl
    rw [circuitBaseEdge, circuitRightEdge, harm]

end Grid

local notation "xBoundary" =>
  (fun m : ℕ => ite (m = 1) (some ((RatFunc.X - 3) / RatFunc.X : RatFunc ℚ)) none)

private noncomputable def signedCircuitEntry (i : ℤ) (j : ℕ) : RatFunc ℚ :=
  if i < 0 then 1 else circuitArrayX i.toNat j

private noncomputable def arrayTriangle (i : ℤ) (j : ℕ) : CircuitEdge → RatFunc ℚ
  | .left => signedCircuitEntry i j
  | .right => signedCircuitEntry (i - 1) j
  | .base => signedCircuitEntry (i - 1) j

private theorem signedCircuitEntry_nat (i j : ℕ) : signedCircuitEntry i j = circuitArrayX i j := by
  simp [signedCircuitEntry]

private theorem arrayX_even (j k : ℕ) :
    circuitArrayX (2 * k) j = circuitGrid xBoundary j (2 * j - 1) (j - k) .left := by
  rw [circuitArrayX, circuitArrayOf, ite_eq_left (even_two_mul k),
    show (2 * k + 1) / 2 = k by omega]

private theorem arrayX_odd (j k : ℕ) (hk : 0 < k) :
    circuitArrayX (2 * k - 1) j = circuitGrid xBoundary j (2 * j - 1) (j - k) .right := by
  rw [circuitArrayX, circuitArrayOf, ite_eq_right (by rintro ⟨l, hl⟩; omega),
    show (2 * k - 1 + 1) / 2 = k by omega]

/- Read a triangle from the even array index of its left edge. At `d = m`, its right and base
edges are still `1` by the interior-edge bounds. For `d > m`, all three edges are still `1`,
matching the extension to negative array indices. -/
private theorem grid_eq_arrayTriangle (m r d : ℕ) (hd : 0 < d) (hr : m + d ≤ r) :
    circuitGrid xBoundary m r d = arrayTriangle (2 * ((m : ℤ) - d)) m := by
  by_cases hdm : d ≤ m
  · let k := m - d
    have hdiag : m - k = d := by omega
    have hidx : 2 * ((m : ℤ) - d) = ((2 * k : ℕ) : ℤ) := by omega
    have hleft : circuitGrid xBoundary m r d .left = signedCircuitEntry (2 * ((m : ℤ) - d)) m := by
      rw [hidx, signedCircuitEntry_nat, arrayX_even, hdiag]
      exact (grid_row_invariant xBoundary m).1 _ _ _ (by omega) (by omega)
    have hright : circuitGrid xBoundary m r d .right =
        signedCircuitEntry (2 * ((m : ℤ) - d) - 1) m := by
      by_cases hfront : d = m
      · rw [(circuitGrid_eq_one xBoundary m).2.1 r d (by omega) hr]
        simp [signedCircuitEntry, hfront]
      · have hidx' : 2 * ((m : ℤ) - d) - 1 = ((2 * k - 1 : ℕ) : ℤ) := by omega
        rw [hidx', signedCircuitEntry_nat, arrayX_odd _ _ (by omega), hdiag]
        exact congrFun ((grid_row_invariant xBoundary m).2 _ _ _ hr (by omega)) .right
    funext e
    cases e with
    | left => exact hleft
    | right => exact hright
    | base => exact (grid_base_eq_right xBoundary m r d hr).trans hright
  · rw [circuitGrid_eq_one_fun xBoundary m r d (by omega) hr]
    have hi : 2 * ((m : ℤ) - d) < 0 := by omega
    have hi' : 2 * ((m : ℤ) - d) - 1 < 0 := by omega
    funext e
    cases e <;> simp [arrayTriangle, signedCircuitEntry, hi, hi']

private theorem column_perimeter (c : ℕ) (hc : 2 ≤ c) :
    signedCircuitEntry (2 * ((c : ℤ) - 1)) c =
      circuitPerimeter (arrayTriangle (2 * ((c : ℤ) - 2)) (c - 1))
        (arrayTriangle (2 * ((c : ℤ) - 2)) (c - 1)) := by
  rw [show 2 * ((c : ℤ) - 1) = ((2 * (c - 1) : ℕ) : ℤ) by omega,
    signedCircuitEntry_nat, arrayX_even, show c - (c - 1) = 1 by omega]
  have hr : circuitGrid xBoundary c (2 * c - 1) 1 .left =
      circuitPerimeter (circuitGrid xBoundary (c - 1) (2 * c - 1) 1)
        (circuitGrid xBoundary (c - 1) (2 * c - 1 + 1) 1) := by
    generalize 2 * c - 1 = r
    obtain ⟨m, rfl⟩ : ∃ m, c = m + 1 := ⟨c - 1, by omega⟩
    simp only [Nat.add_sub_cancel, circuitGrid, circuitReduce, ite_true,
      ite_eq_right (show m + 1 ≠ 1 by omega), Option.getD_none]
  rw [hr]
  have ht := grid_eq_arrayTriangle (c - 1) (2 * c - 1) 1 (by omega) (by omega)
  have hu := grid_eq_arrayTriangle (c - 1) (2 * c - 1 + 1) 1 (by omega) (by omega)
  rw [show 2 * (((c - 1 : ℕ) : ℤ) - (1 : ℕ)) = 2 * ((c : ℤ) - 2) by omega] at ht hu
  rw [ht, hu]

private theorem column_left (c j : ℕ) (hc : 2 ≤ c) (hj : c < j) :
    signedCircuitEntry (2 * ((c : ℤ) - 1)) j =
      circuitLeftEdge (arrayTriangle (2 * ((c : ℤ) - 1)) (j - 1))
        (arrayTriangle (2 * ((c : ℤ) - 1) - 2) (j - 1))
        (arrayTriangle (2 * ((c : ℤ) - 1) - 2) (j - 1)) := by
  let r := 2 * j - 1
  let d := j - (c - 1)
  have hentry : signedCircuitEntry (2 * ((c : ℤ) - 1)) j =
      circuitGrid xBoundary j r d .left := by
    rw [show 2 * ((c : ℤ) - 1) = ((2 * (c - 1) : ℕ) : ℤ) by omega,
      signedCircuitEntry_nat, arrayX_even]
  rw [hentry]
  rw [show circuitGrid xBoundary j r d .left =
    circuitLeftEdge (circuitGrid xBoundary (j - 1) r (d - 1))
      (circuitGrid xBoundary (j - 1) r d) (circuitGrid xBoundary (j - 1) (r + 1) d) by
    have h := circuitGrid_succ_left xBoundary (j - 1) r d (by omega)
    rwa [show (j - 1) + 1 = j by omega] at h]
  simp only [grid_eq_arrayTriangle (j - 1) r (d - 1) (by omega) (by omega),
    grid_eq_arrayTriangle (j - 1) r d (by omega) (by omega),
    grid_eq_arrayTriangle (j - 1) (r + 1) d (by omega) (by omega),
    show 2 * (((j - 1 : ℕ) : ℤ) - ((d - 1 : ℕ) : ℤ)) = 2 * ((c : ℤ) - 1) by omega,
    show 2 * (((j - 1 : ℕ) : ℤ) - (d : ℤ)) = 2 * ((c : ℤ) - 1) - 2 by omega]

private theorem column_right (c j : ℕ) (hc : 2 ≤ c) (hj : c ≤ j) :
    signedCircuitEntry (2 * ((c : ℤ) - 1) - 1) j =
      circuitRightEdge (arrayTriangle (2 * ((c : ℤ) - 1) - 2) (j - 1))
        (arrayTriangle (2 * ((c : ℤ) - 1) - 4) (j - 1))
        (arrayTriangle (2 * ((c : ℤ) - 1) - 4) (j - 1)) := by
  let r := 2 * j - 1
  let d := j - (c - 1)
  rw [show 2 * ((c : ℤ) - 1) - 1 = ((2 * (c - 1) - 1 : ℕ) : ℤ) by omega,
    signedCircuitEntry_nat, arrayX_odd _ _ (by omega)]
  change circuitGrid xBoundary j r d .right = _
  rw [show circuitGrid xBoundary j r d .right =
    circuitRightEdge (circuitGrid xBoundary (j - 1) r d)
      (circuitGrid xBoundary (j - 1) r (d + 1)) (circuitGrid xBoundary (j - 1) (r + 1) (d + 1)) by
    have h := circuitGrid_succ_right xBoundary (j - 1) r d (by omega)
    rwa [show (j - 1) + 1 = j by omega] at h]
  simp only [grid_eq_arrayTriangle (j - 1) r d (by omega) (by omega),
    grid_eq_arrayTriangle (j - 1) r (d + 1) (by omega) (by omega),
    grid_eq_arrayTriangle (j - 1) (r + 1) (d + 1) (by omega) (by omega),
    show 2 * (((j - 1 : ℕ) : ℤ) - (d : ℤ)) = 2 * ((c : ℤ) - 1) - 2 by omega,
    show 2 * (((j - 1 : ℕ) : ℤ) - ((d + 1 : ℕ) : ℤ)) = 2 * ((c : ℤ) - 1) - 4 by omega]

/-- **Column recursion for the one-variable circuit array.** Extend the one-variable circuit array
$C^X$, with entries in the field $\mathbb{Q}(X)$ of rational functions over $\mathbb{Q}$, to integer
row indices by $C_{i,j} = C^X_{i,j}$ for $i \ge 0$ and $C_{i,j} = 1$ for $i < 0$. For an integer
$i$ and a natural number $j$, let $\tau_{i,j}$ be the triangle with left edge $C_{i,j}$ and right
and base edges $C_{i-1,j}$. Let $\mathcal{P}$, $\mathcal{L}$ and $\mathcal{R}$ be the
left-perimeter, left-edge and right-edge functions of the reduction. Then:
(i) $C_{2(c-1),c} = \mathcal{P}(\tau_{2(c-2),c-1}, \tau_{2(c-2),c-1})$ for every natural number
$c \ge 2$;
(ii) $C_{2(c-1),j} = \mathcal{L}(\tau_{2(c-1),j-1}, \tau_{2c-4,j-1}, \tau_{2c-4,j-1})$ for all
natural numbers $c$, $j$ with $2 \le c < j$;
(iii) $C_{2c-3,j} = \mathcal{R}(\tau_{2c-4,j-1}, \tau_{2c-6,j-1}, \tau_{2c-6,j-1})$ for all
natural numbers $c$, $j$ with $2 \le c \le j$;
(iv) $C^X_{0,1} = (X - 3)/X$.

Here $\mathcal{R}$ is the right-edge function of the reduction algorithm, not the misprinted
display (2.4), and the printed $C_{2(c-1-4),j-1}$ in (iii) is read as $C_{2(c-1)-4,j-1}$.

Source: Emily J. Evans and Russell Jay Hendel, *Recursions and Characteristic Polynomials of the
Rows of the Circuit Array*, Fibonacci Quarterly 62 (2024), Article 62-4/hendel08232024rev2,
Proposition 4.1 (`fq-2024-hendel08232024rev2-prop-4.1`). -/
public theorem circuitArrayX_inductive :
    let C : ℤ → ℕ → RatFunc ℚ := fun i j => if i < 0 then 1 else circuitArrayX i.toNat j
    let tri : ℤ → ℕ → CircuitEdge → RatFunc ℚ := fun i j e =>
      match e with
      | .left => C i j
      | .right => C (i - 1) j
      | .base => C (i - 1) j
    (∀ c : ℕ, 2 ≤ c →
        C (2 * ((c : ℤ) - 1)) c = circuitPerimeter (tri (2 * ((c : ℤ) - 2)) (c - 1))
          (tri (2 * ((c : ℤ) - 2)) (c - 1))) ∧
      (∀ c j : ℕ, 2 ≤ c → c < j →
        C (2 * ((c : ℤ) - 1)) j = circuitLeftEdge (tri (2 * ((c : ℤ) - 1)) (j - 1))
          (tri (2 * ((c : ℤ) - 1) - 2) (j - 1)) (tri (2 * ((c : ℤ) - 1) - 2) (j - 1))) ∧
      (∀ c j : ℕ, 2 ≤ c → c ≤ j →
        C (2 * ((c : ℤ) - 1) - 1) j = circuitRightEdge (tri (2 * ((c : ℤ) - 1) - 2) (j - 1))
          (tri (2 * ((c : ℤ) - 1) - 4) (j - 1)) (tri (2 * ((c : ℤ) - 1) - 4) (j - 1))) ∧
      circuitArrayX 0 1 = (RatFunc.X - 3) / RatFunc.X := by
  exact ⟨column_perimeter, column_left, column_right, circuitArrayX_zero_one⟩

end MetaMathlibExt
