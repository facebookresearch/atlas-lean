/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedProjectiveSimplexHStar
import Mathlib.Algebra.GCDMonoid.Multiset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Geometric factorization of the weighted simplex h-star formula

Let `r` be a nonempty tuple of distinct positive weights and `x` a tuple of positive
multiplicities. If the simplex of the expanded list is reflexive, its explicit h-star formula
factors as the geometric sum of length `ℓ` times `g`. Here `ℓ` is the quotient of one plus the
sum of the expanded weights by the least common multiple of the support weights. The proof
splits each summation index into its quotient and remainder modulo `ℓ`. This factors the
explicit polynomial; it does not identify it with the Ehrhart numerator.

## References

* Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
  Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024),
  Article A60, pp. 1–59, Setup 1, Theorems 1, 5 and 6, Definition 2 and Example 2.
* Benjamin Braun and Fu Liu, *h\*-Polynomials with Roots on the Unit Circle*, Experimental
  Mathematics 30 (2021), no. 3, pp. 332–348, Section 3.1 (geometric factorization).
* Benjamin Braun, Robert Davis, and Liam Solus, *Detecting the integer decomposition property
  and Ehrhart unimodality in reflexive simplices*, Advances in Applied Mathematics 100 (2018),
  pp. 122–142, Theorem 2.2 (explicit formula).
* Heinke Conrads, *Weighted projective spaces and reflexive simplices*, Manuscripta Mathematica
  107 (2002), no. 2, pp. 215–227 (the reflexivity criterion, restated as Theorem 1 above).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The integer $\ell$ of support data.** For tuples $r = (r_1, \dots, r_d)$ and
$x = (x_1, \dots, x_d)$ of natural numbers, let $L = \operatorname{lcm}(r_1, \dots, r_d)$, with
$L = 1$ when $d = 0$. Then $\ell(r, x)$ is the natural-number quotient
$\lfloor (1 + \sum_{i=1}^{d} x_i r_i) / L \rfloor$, taken to be $0$ when $L = 0$.

For valid support data whose expansion is reflexive, as assumed by the results that use $\ell$,
$L$ divides $1 + \sum_i x_i r_i$, so the division is exact.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Setup 1, equation (2). -/
public def setupEll {d : ℕ} (r x : Fin d → ℕ) : ℕ :=
  (1 + ∑ i, x i * r i) / weightLcm (List.ofFn r)

/-- **The exponent $u(\alpha)$ of support data.** For tuples $r = (r_1, \dots, r_d)$ and
$x = (x_1, \dots, x_d)$ of natural numbers and a natural number $\alpha$, let $\ell = \ell(r, x)$
be the integer of the support data and $s_1, \dots, s_d$ its complementary factors. Then
$u(\alpha) = \alpha \ell - \sum_{i=1}^{d} x_i \lfloor \alpha / s_i \rfloor$, computed in the
natural numbers: the subtraction is truncated at $0$, and $\lfloor \alpha / s_i \rfloor$ is
taken to be $0$ when $s_i = 0$.

The results that use $u$ assume valid support data and reflexivity.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Definition 2. -/
public def setupU {d : ℕ} (r x : Fin d → ℕ) (α : ℕ) : ℕ :=
  α * setupEll r x - ∑ i, x i * (α / setupS r i)

/-- **The polynomial $g_r^x$.** For tuples $r = (r_1, \dots, r_d)$ and $x = (x_1, \dots, x_d)$
of natural numbers, let $L = \operatorname{lcm}(r_1, \dots, r_d)$, with $L = 1$ when $d = 0$, and
let $u(\alpha)$ be the exponent of the support data $(r, x)$ at $\alpha$. Then $g_r^x$ is the
polynomial with integer coefficients $g_r^x(z) = \sum_{\alpha = 0}^{L - 1} z^{u(\alpha)}$, which
is $0$ when $L = 0$.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Definition 2. -/
public noncomputable def setupG {d : ℕ} (r x : Fin d → ℕ) : Polynomial ℤ :=
  ∑ α ∈ Finset.range (weightLcm (List.ofFn r)), Polynomial.X ^ setupU r x α

/-- **The integer $\ell$ for the weights $(1^7, 3^4, 5^5)$.** For the support values
$r = (1, 3, 5)$ with multiplicities $x = (7, 4, 5)$, that is, for the weight vector
$q = (1^7, 3^4, 5^5)$, the integer
$\ell(r, x) = \lfloor (1 + \sum_i x_i r_i) / \operatorname{lcm}(r_1, r_2, r_3) \rfloor$ equals $3$.

Indeed $1 + 7 \cdot 1 + 4 \cdot 3 + 5 \cdot 5 = 45$ and $\operatorname{lcm}(1, 3, 5) = 15$.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article A60,
example after Theorem 6. -/
public theorem setupEll_example : setupEll ![1, 3, 5] ![7, 4, 5] = 3 := by
  decide

end

-- Group an arbitrary natural-number statistic by the blocks of equal weights.
private theorem sum_map_expandSupport {d : ℕ} (r x : Fin d → ℕ) (f : ℕ → ℕ) :
    ((expandSupport r x).map f).sum = ∑ i, x i * f (r i) := by
  simp [expandSupport, List.map_flatten, List.sum_flatten, List.map_ofFn, List.sum_ofFn]

/-- **Geometric factorization of the $h^*$ formula.** Let $d \ge 1$, let $r_1, \dots, r_d$ be
pairwise distinct positive integers, let $x_1, \dots, x_d$ be positive integers, and let
$q = (r_1^{x_1}, \dots, r_d^{x_d})$ be the list in which each $r_i$ is repeated $x_i$ times.
Suppose that the weighted simplex $\Delta_{(1,q)}$, the convex hull of the standard basis vectors
and $-q$, is reflexive. Put $L = \operatorname{lcm}(r_1, \dots, r_d)$,
$\ell = \lfloor (1 + \sum_i x_i r_i) / L \rfloor$, $s_i = L / r_i$ and
$u(\alpha) = \alpha \ell - \sum_i x_i \lfloor \alpha / s_i \rfloor$, and let
$g_r^x(z) = \sum_{0 \le \alpha < L} z^{u(\alpha)}$. Then the $h^*$ formula of $q$ equals
$(\sum_{0 \le t < \ell} z^t) \, g_r^x(z)$.

The subtraction in $u(\alpha)$ is truncated at $0$, as in the natural numbers. Reflexivity
supplies exactness of $\ell$.

Source: Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
A60, Theorem 6. -/
public theorem hStar_geometric_factorization {d : ℕ} (r x : Fin d → ℕ)
    (hvalid : ValidSupport r x)
    (href : IsReflexive (weightedSimplexList (expandSupport r x))) :
    hStarFormula (expandSupport r x) =
      (∑ t ∈ Finset.range (setupEll r x), Polynomial.X ^ t) * setupG r x := by
  obtain ⟨-, -, hr, hx⟩ := hvalid
  let q := expandSupport r x
  let L := weightLcm (List.ofFn r)
  let ℓ := setupEll r x
  have hq : ∀ a ∈ q, 1 ≤ a := by
    intro a ha
    obtain ⟨l, hl, ha⟩ := List.mem_flatten.mp ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
    exact (List.mem_replicate.mp ha).2.symm ▸ hr i
  have hdiv := (isReflexive_weightedSimplexList_iff q hq).mp href
  have hL : L = (↑(List.ofFn r) : Multiset ℕ).lcm := by
    rw [show L = (List.ofFn r).foldl Nat.lcm 1 from rfl, Multiset.lcm, Multiset.coe_fold_l]
    rfl
  have hLN : L ∣ 1 + q.sum := by
    rw [hL, Multiset.lcm_dvd]
    intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp ha)
    exact hdiv _ (mem_expandSupport (Nat.ne_of_gt (hx i)))
  have hqsum : q.sum = ∑ i, x i * r i := by
    simpa only [List.map_id, id_eq] using sum_map_expandSupport r x id
  have hN : 1 + q.sum = L * ℓ := by
    change 1 + q.sum = L * ((1 + ∑ i, x i * r i) / L)
    rw [← hqsum, Nat.mul_div_cancel' hLN]
  have hpos : 0 < L * ℓ := by rw [← hN]; omega
  have hLpos : 0 < L := Nat.pos_of_ne_zero fun he => by simp [he] at hpos
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero fun he => by simp [he] at hpos
  have hs (i : Fin d) : setupS r i * r i = L := by
    rw [setupS]
    apply Nat.div_mul_cancel
    change r i ∣ L
    rw [hL]
    exact Multiset.dvd_lcm (Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
  -- For `t < ℓ`, the floor contributions depend only on the quotient `α`.
  have hfloor (α t : ℕ) (ht : t < ℓ) (i : Fin d) :
      r i * (t + ℓ * α) / (1 + q.sum) = α / setupS r i := by
    have hden : 1 + q.sum = r i * (ℓ * setupS r i) := by
      rw [hN, ← hs i]
      ac_rfl
    rw [hden, Nat.mul_div_mul_left _ _ (hr i), ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ hℓ, Nat.div_eq_of_lt ht, zero_add]
  have hstat (α t : ℕ) (ht : t < ℓ) :
      weightStatistic q (t + ℓ * α) = t + setupU r x α := by
    -- Bound the floor sum at `t = 0` so that subtraction can be moved past `t`.
    have hbound : ∑ i, x i * (α / setupS r i) ≤ α * ℓ := by
      refine Nat.le_of_mul_le_mul_right (c := L) ?_ hLpos
      calc
        (∑ i, x i * (α / setupS r i)) * L ≤ ∑ i, α * (x i * r i) := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => calc
            x i * (α / setupS r i) * L =
                (x i * r i) * (α / setupS r i * setupS r i) := by rw [← hs i]; ac_rfl
            _ ≤ (x i * r i) * α := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
            _ = α * (x i * r i) := Nat.mul_comm ..
        _ = α * q.sum := by rw [← Finset.mul_sum, ← hqsum]
        _ ≤ α * (1 + q.sum) := Nat.mul_le_mul_left _ (by omega)
        _ = α * ℓ * L := by rw [hN]; ac_rfl
    rw [weightStatistic]
    change t + ℓ * α - ((expandSupport r x).map fun a => a * (t + ℓ * α) / (1 + q.sum)).sum = _
    rw [sum_map_expandSupport]
    simp only [hfloor α t ht, setupU]
    rw [Nat.mul_comm ℓ α, Nat.add_sub_assoc hbound]
  change (∑ b ∈ Finset.range (q.sum + 1), Polynomial.X ^ weightStatistic q b) = _
  rw [Nat.add_comm q.sum, hN, ← Fin.sum_univ_eq_sum_range, ← finProdFinEquiv.sum_comp,
    Fintype.sum_prod_type]
  calc
    _ = ∑ α : Fin L, ∑ t : Fin ℓ, Polynomial.X ^ (t.val + setupU r x α) := by
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun t _ => ?_
      rw [finProdFinEquiv_apply_val, hstat _ _ t.isLt]
    _ = (∑ t : Fin ℓ, (Polynomial.X : Polynomial ℤ) ^ t.val) *
        ∑ α : Fin L, Polynomial.X ^ setupU r x α := by
      simp only [pow_add, ← Finset.sum_mul, ← Finset.mul_sum]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun t => (Polynomial.X : Polynomial ℤ) ^ t),
        Fin.sum_univ_eq_sum_range (fun α => (Polynomial.X : Polynomial ℤ) ^ setupU r x α)]
      rfl

end MetaMathlibExt
