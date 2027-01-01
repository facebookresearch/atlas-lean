/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.RademacherEnfloType.Cube
public import Mathlib.Data.EReal.Inv
import Mathlib.Data.EReal.BigOperators
import MathlibExt.Probability.WeightedRademacherFirstMoment

/-!
# Vector contraction for Rademacher averages

Let $\Theta$ be a set, $b : \Theta \to \mathbb{R}$, and $a_l : \Theta \to \mathbb{R}^k$
for $l < n$, and let each $c_l : \mathbb{R}^k \to \mathbb{R}$ be $1$-Lipschitz for the Euclidean
norm. For uniform signs $\varepsilon \in \{-1, 1\}^n$ and $\sigma \in \{-1, 1\}^{n \times k}$
(`vector_contraction`),

$$
\mathbb{E}_{\varepsilon} \sup_{\theta}
  \Big(b(\theta) + \sum_{l} \varepsilon_l c_l(a_l(\theta))\Big) \le
\mathbb{E}_{\sigma} \sup_{\theta}
  \Big(b(\theta) + \sqrt{2} \sum_{l} \sum_{j} \sigma_{lj} a_{lj}(\theta)\Big),
$$

the suprema being taken in $[-\infty, \infty]$, so that an unbounded supremum is $\infty$, and the
expectations being uniform averages over the signs.

The coordinates are replaced one at a time. For one coordinate, with $G : \Theta \to \mathbb{R}$
and $Y_s(\theta) = G(\theta) + \sqrt{2} \sum_j s_j a_j(\theta)$, the two values of the sign give

$$
G(\theta) + G(\theta') + c(a(\theta)) - c(a(\theta')) \le
G(\theta) + G(\theta') + \|a(\theta) - a(\theta')\|_2 \le
\mathbb{E}_s \max\big(Y_s(\theta) + Y_{-s}(\theta'),\, Y_s(\theta') + Y_{-s}(\theta)\big),
$$

by the first absolute moment of a weighted Rademacher sum
(`WeightedRademacherFirstMoment.sqrt_sum_sq_le_sqrt_two_mul_integral_abs`), and the right side
is at most $\mathbb{E}_s (\sup Y_s + \sup Y_{-s}) = 2\, \mathbb{E}_s \sup Y_s$.

## References

* F. Bach, *Learning Theory from First Principles*, MIT Press (2024).
* A. Maurer, *A vector-contraction inequality for Rademacher complexities*, Algorithmic Learning
  Theory (2016).
-/

public section

open MeasureTheory Finset
open MathlibExt.Analysis.RademacherEnfloTypeWanted.RademacherEnfloType

namespace CSLibExt.MachineLearning.GeneralizationBounds

/-! ### Signs and extended reals -/

-- A sum over the two signs.
private theorem sum_signs {M : Type*} [AddCommMonoid M] (f : ({-1, 1} : Set ℤ) → M) :
    ∑ e, f e = f ⟨1, by simp⟩ + f ⟨-1, by simp⟩ := by
  have huniv : (Finset.univ : Finset ({-1, 1} : Set ℤ)) = {⟨1, by simp⟩, ⟨-1, by simp⟩} := by
    ext ⟨e, he⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases he with h | h
    · exact Or.inr (Subtype.ext h)
    · exact Or.inl (Subtype.ext h)
  rw [huniv, Finset.sum_pair]
  intro h
  have := congrArg Subtype.val h
  norm_num at this

-- Negating every sign is a bijection of the sign vectors.
private def negSigns (k : ℕ) : (Fin k → ({-1, 1} : Set ℤ)) ≃ (Fin k → ({-1, 1} : Set ℤ)) where
  toFun s j := -s j
  invFun s j := -s j
  left_inv s := funext fun j ↦ Subtype.ext (neg_neg (s j : ℤ))
  right_inv s := funext fun j ↦ Subtype.ext (neg_neg (s j : ℤ))

-- If every `f θ + g θ'` is at most `C`, then so is `sup f + sup g`.
private theorem iSup_add_iSup_le {Θ : Type*} {f g : Θ → ℝ} {C : EReal}
    (h : ∀ θ θ', ((f θ + g θ' : ℝ) : EReal) ≤ C) :
    (⨆ θ, (f θ : EReal)) + (⨆ θ, (g θ : EReal)) ≤ C := by
  refine EReal.add_le_of_forall_lt fun x hx y hy ↦ ?_
  obtain ⟨θ, hθ⟩ := lt_iSup_iff.1 hx
  obtain ⟨θ', hθ'⟩ := lt_iSup_iff.1 hy
  calc x + y ≤ (f θ : EReal) + (g θ' : EReal) := add_le_add hθ.le hθ'.le
    _ = ((f θ + g θ' : ℝ) : EReal) := (EReal.coe_add _ _).symm
    _ ≤ C := h θ θ'

-- Multiplying by two positive reals in turn is multiplying by their product.
private theorem coe_mul_coe_mul (x y : ℝ) (z : EReal) :
    (x : EReal) * ((y : EReal) * z) = ((x * y : ℝ) : EReal) * z := by
  rw [← mul_assoc, EReal.coe_mul]

/-! ### One coordinate -/

-- The real inequality behind one step: `G θ + G θ' + c(a θ) - c(a θ')` is at most the average
-- over the signs `s` of `max (Y_s θ + Y_{-s} θ', Y_s θ' + Y_{-s} θ)`.
private theorem one_step_real {Θ : Type*} {k : ℕ} (G : Θ → ℝ) (a : Θ → Fin k → ℝ)
    (c : (Fin k → ℝ) → ℝ) (hc : ∀ u v, |c u - c v| ≤ √(∑ j, (u j - v j) ^ 2)) (θ θ' : Θ) :
    G θ + c (a θ) + (G θ' - c (a θ')) ≤ ((2 : ℝ) ^ k)⁻¹ * ∑ s : Fin k → ({-1, 1} : Set ℤ),
      max ((G θ + √2 * ∑ j, signReal (s j) * a θ j) +
          (G θ' + √2 * ∑ j, signReal (-s j) * a θ' j))
        ((G θ' + √2 * ∑ j, signReal (s j) * a θ' j) +
          (G θ + √2 * ∑ j, signReal (-s j) * a θ j)) := by
  set d : Fin k → ℝ := fun j ↦ a θ j - a θ' j with hd
  have hmom :=
    MathlibExt.Probability.WeightedRademacherFirstMoment.sqrt_sum_sq_le_sqrt_two_mul_integral_abs d
  rw [MathlibExt.Probability.WeightedRademacherFirstMoment.integral_eq_sum_div _
    fun _ ↦ abs_nonneg _] at hmom
  have hc' : c (a θ) - c (a θ') ≤ √(∑ j, d j ^ 2) := (le_abs_self _).trans (hc _ _)
  have hterm : ∀ s : Fin k → ({-1, 1} : Set ℤ),
      max ((G θ + √2 * ∑ j, signReal (s j) * a θ j) +
          (G θ' + √2 * ∑ j, signReal (-s j) * a θ' j))
        ((G θ' + √2 * ∑ j, signReal (s j) * a θ' j) +
          (G θ + √2 * ∑ j, signReal (-s j) * a θ j)) =
        G θ + G θ' + √2 * |∑ j, signReal (s j) * d j| := fun s ↦ by
    simp only [signReal_neg, neg_mul, Finset.sum_neg_distrib, hd, mul_sub, Finset.sum_sub_distrib]
    rw [abs_eq_max_neg, mul_max_of_nonneg _ _ (Real.sqrt_nonneg 2)]
    rw [← max_add_add_left]
    congr 1 <;> ring
  simp only [hterm]
  have hcard : Fintype.card ({-1, 1} : Set ℤ) = 2 := rfl
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, hcard, nsmul_eq_mul, ← Finset.mul_sum, mul_add]
  push_cast
  have h2 : ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * (G θ + G θ')) = G θ + G θ' := by
    field_simp
  rw [h2]
  have h3 : √(∑ j, d j ^ 2) ≤ ((2 : ℝ) ^ k)⁻¹ * (√2 * ∑ s : Fin k → ({-1, 1} : Set ℤ),
      |∑ j, signReal (s j) * d j|) := by
    rw [div_eq_inv_mul] at hmom
    linarith
  linarith

-- One coordinate: the average over a sign `e` of `sup (G + e c ∘ a)` is at most the average over
-- `s` of `sup (G + √2 ∑ⱼ sⱼ aⱼ)`.
private theorem one_step {Θ : Type*} {k : ℕ} (G : Θ → ℝ) (a : Θ → Fin k → ℝ)
    (c : (Fin k → ℝ) → ℝ) (hc : ∀ u v, |c u - c v| ≤ √(∑ j, (u j - v j) ^ 2)) :
    ((2⁻¹ : ℝ) : EReal) * ∑ e : ({-1, 1} : Set ℤ),
        ⨆ θ, ((G θ + signReal e * c (a θ) : ℝ) : EReal) ≤
      ((((2 : ℝ) ^ k)⁻¹ : ℝ) : EReal) * ∑ s : Fin k → ({-1, 1} : Set ℤ),
        ⨆ θ, ((G θ + √2 * ∑ j, signReal (s j) * a θ j : ℝ) : EReal) := by
  set Y : (Fin k → ({-1, 1} : Set ℤ)) → Θ → ℝ := fun s θ ↦
    G θ + √2 * ∑ j, signReal (s j) * a θ j with hY
  set R := ∑ s : Fin k → ({-1, 1} : Set ℤ), ⨆ θ, (Y s θ : EReal) with hR
  have hRneg : ∑ s : Fin k → ({-1, 1} : Set ℤ), ⨆ θ, (Y (fun j ↦ -s j) θ : EReal) = R :=
    Fintype.sum_equiv (negSigns k) _ _ fun _ ↦ rfl
  have hk0 : (0 : EReal) ≤ ((((2 : ℝ) ^ k)⁻¹ : ℝ) : EReal) := by
    exact_mod_cast (inv_nonneg.2 (by positivity) : (0 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹)
  -- Each maximum is at most the sum of the two suprema.
  have hterm : ∀ (s : Fin k → ({-1, 1} : Set ℤ)) (θ θ' : Θ),
      ((max (Y s θ + Y (fun j ↦ -s j) θ') (Y s θ' + Y (fun j ↦ -s j) θ) : ℝ) : EReal) ≤
        (⨆ θ, (Y s θ : EReal)) + ⨆ θ, (Y (fun j ↦ -s j) θ : EReal) := by
    intro s θ θ'
    have h1 : ∀ x y, ((Y s x + Y (fun j ↦ -s j) y : ℝ) : EReal) ≤
        (⨆ θ, (Y s θ : EReal)) + ⨆ θ, (Y (fun j ↦ -s j) θ : EReal) := fun x y ↦ by
      rw [EReal.coe_add]
      exact add_le_add (le_iSup (fun θ ↦ (Y s θ : EReal)) x)
        (le_iSup (fun θ ↦ (Y (fun j ↦ -s j) θ : EReal)) y)
    rcases le_total (Y s θ + Y (fun j ↦ -s j) θ') (Y s θ' + Y (fun j ↦ -s j) θ) with h | h
    · rw [max_eq_right h]
      exact h1 θ' θ
    · rw [max_eq_left h]
      exact h1 θ θ'
  have hpair : (⨆ θ, ((G θ + c (a θ) : ℝ) : EReal)) + ⨆ θ, ((G θ - c (a θ) : ℝ) : EReal) ≤
      ((((2 : ℝ) ^ k)⁻¹ : ℝ) : EReal) * (R + R) := by
    refine iSup_add_iSup_le fun θ θ' ↦
      (EReal.coe_le_coe_iff.2 (one_step_real G a c hc θ θ')).trans ?_
    rw [EReal.coe_mul, EReal.coe_finsetSum]
    refine mul_le_mul_of_nonneg_left ?_ hk0
    conv_rhs => enter [2]; rw [← hRneg]
    rw [hR, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ ↦ hterm s θ θ'
  have hRR : R + R = ((2 : ℝ) : EReal) * R := by
    rw [← two_nsmul, EReal.nsmul_eq_mul]
    rfl
  rw [sum_signs, signReal_one, signReal_neg_one]
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg]
  calc ((2⁻¹ : ℝ) : EReal) * ((⨆ θ, ((G θ + c (a θ) : ℝ) : EReal)) +
        ⨆ θ, ((G θ - c (a θ) : ℝ) : EReal))
      ≤ ((2⁻¹ : ℝ) : EReal) * (((((2 : ℝ) ^ k)⁻¹ : ℝ) : EReal) * (R + R)) :=
        mul_le_mul_of_nonneg_left hpair (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 2⁻¹))
    _ = ((((2 : ℝ) ^ k)⁻¹ : ℝ) : EReal) * R := by
        rw [hRR, coe_mul_coe_mul, coe_mul_coe_mul]
        congr 2
        field_simp

-- A sum over the functions on `Fin (n + 1)` splits off the value at `0`.
private theorem sum_cons {T M : Type*} [Fintype T] [AddCommMonoid M] {n : ℕ}
    (F : (Fin (n + 1) → T) → M) : ∑ x, F x = ∑ e, ∑ x' : Fin n → T, F (Fin.cons e x') := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ ↦ T) _ _ fun _ ↦ rfl).symm

-- The contraction, by induction on the number of coordinates.
private theorem contraction_aux {Θ : Type*} {k : ℕ} : ∀ (n : ℕ) (b : Θ → ℝ)
    (a : Fin n → Θ → Fin k → ℝ) (c : Fin n → (Fin k → ℝ) → ℝ),
    (∀ l u v, |c l u - c l v| ≤ √(∑ j, (u j - v j) ^ 2)) →
    ((((2 : ℝ) ^ n)⁻¹ : ℝ) : EReal) * ∑ ε : Fin n → ({-1, 1} : Set ℤ),
        ⨆ θ, ((b θ + ∑ l, signReal (ε l) * c l (a l θ) : ℝ) : EReal) ≤
      ((((2 : ℝ) ^ (n * k))⁻¹ : ℝ) : EReal) * ∑ σ : Fin n → Fin k → ({-1, 1} : Set ℤ),
        ⨆ θ, ((b θ + √2 * ∑ l, ∑ j, signReal (σ l j) * a l θ j : ℝ) : EReal)
  | 0, b, a, c, _ => by simp
  | n + 1, b, a, c, hc => by
    have h0 : ∀ m : ℕ, (0 : EReal) ≤ ((((2 : ℝ) ^ m)⁻¹ : ℝ) : EReal) := fun m ↦ by
      exact_mod_cast (inv_nonneg.2 (by positivity) : (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹)
    have htop : ∀ m : ℕ, ((((2 : ℝ) ^ m)⁻¹ : ℝ) : EReal) ≠ ⊤ := fun m ↦ EReal.coe_ne_top _
    set G : (Fin n → ({-1, 1} : Set ℤ)) → Θ → ℝ := fun ε' θ ↦
      b θ + ∑ l : Fin n, signReal (ε' l) * c l.succ (a l.succ θ) with hG
    set B : (Fin k → ({-1, 1} : Set ℤ)) → Θ → ℝ := fun s θ ↦
      b θ + √2 * ∑ j, signReal (s j) * a 0 θ j with hB
    have hX : ∀ e (ε' : Fin n → ({-1, 1} : Set ℤ)),
        ⨆ θ, ((b θ + ∑ l, signReal ((Fin.cons e ε' : Fin (n + 1) → ({-1, 1} : Set ℤ)) l) *
          c l (a l θ) : ℝ) : EReal) = ⨆ θ, ((G ε' θ + signReal e * c 0 (a 0 θ) : ℝ) : EReal) := by
      intro e ε'
      congr 1
      funext θ
      congr 1
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hG]
      ring
    have hmid : ∀ (ε' : Fin n → ({-1, 1} : Set ℤ)) (s : Fin k → ({-1, 1} : Set ℤ)),
        ⨆ θ, ((G ε' θ + √2 * ∑ j, signReal (s j) * a 0 θ j : ℝ) : EReal) =
          ⨆ θ, ((B s θ + ∑ l : Fin n, signReal (ε' l) * c l.succ (a l.succ θ) : ℝ) : EReal) := by
      intro ε' s
      congr 1
      funext θ
      congr 1
      simp only [hG, hB]
      ring
    have hY : ∀ (s : Fin k → ({-1, 1} : Set ℤ)) (σ' : Fin n → Fin k → ({-1, 1} : Set ℤ)),
        ⨆ θ, ((b θ + √2 * ∑ l, ∑ j,
          signReal ((Fin.cons s σ' : Fin (n + 1) → Fin k → ({-1, 1} : Set ℤ)) l j) * a l θ j :
            ℝ) : EReal) =
          ⨆ θ, ((B s θ + √2 * ∑ l : Fin n, ∑ j, signReal (σ' l j) * a l.succ θ j : ℝ) : EReal) := by
      intro s σ'
      congr 1
      funext θ
      congr 1
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hB]
      ring
    calc ((((2 : ℝ) ^ (n + 1))⁻¹ : ℝ) : EReal) * ∑ ε : Fin (n + 1) → ({-1, 1} : Set ℤ),
          ⨆ θ, ((b θ + ∑ l, signReal (ε l) * c l (a l θ) : ℝ) : EReal)
        = ((((2 : ℝ) ^ n)⁻¹ : ℝ) : EReal) * ∑ ε' : Fin n → ({-1, 1} : Set ℤ),
            ((2⁻¹ : ℝ) : EReal) * ∑ e : ({-1, 1} : Set ℤ),
              ⨆ θ, ((G ε' θ + signReal e * c 0 (a 0 θ) : ℝ) : EReal) := by
          rw [sum_cons, Finset.sum_comm]
          simp only [hX]
          rw [← EReal.mul_sum_of_nonneg_of_ne_top
            (by exact_mod_cast (by norm_num : (0 : ℝ) ≤ 2⁻¹)) (EReal.coe_ne_top _),
            coe_mul_coe_mul]
          congr 2
          rw [pow_succ, mul_inv]
      _ ≤ ((((2 : ℝ) ^ n)⁻¹ : ℝ) : EReal) * ∑ ε' : Fin n → ({-1, 1} : Set ℤ),
            ((((2 : ℝ) ^ k)⁻¹ : ℝ) : EReal) * ∑ s : Fin k → ({-1, 1} : Set ℤ),
              ⨆ θ, ((G ε' θ + √2 * ∑ j, signReal (s j) * a 0 θ j : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ε' _ ↦
            one_step (G ε') (a 0) (c 0) (hc 0)) (h0 n)
      _ = ((((2 : ℝ) ^ k)⁻¹ : ℝ) : EReal) * ∑ s : Fin k → ({-1, 1} : Set ℤ),
            ((((2 : ℝ) ^ n)⁻¹ : ℝ) : EReal) * ∑ ε' : Fin n → ({-1, 1} : Set ℤ),
              ⨆ θ, ((B s θ + ∑ l : Fin n, signReal (ε' l) * c l.succ (a l.succ θ) : ℝ) :
                EReal) := by
          simp only [hmid]
          rw [← EReal.mul_sum_of_nonneg_of_ne_top (h0 k) (htop k),
            ← EReal.mul_sum_of_nonneg_of_ne_top (h0 n) (htop n), coe_mul_coe_mul,
            coe_mul_coe_mul, Finset.sum_comm, mul_comm (((2 : ℝ) ^ n)⁻¹)]
      _ ≤ ((((2 : ℝ) ^ k)⁻¹ : ℝ) : EReal) * ∑ s : Fin k → ({-1, 1} : Set ℤ),
            ((((2 : ℝ) ^ (n * k))⁻¹ : ℝ) : EReal) * ∑ σ' : Fin n → Fin k → ({-1, 1} : Set ℤ),
              ⨆ θ, ((B s θ + √2 * ∑ l : Fin n, ∑ j, signReal (σ' l j) * a l.succ θ j : ℝ) :
                EReal) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦
            contraction_aux n (B s) (fun l ↦ a l.succ) (fun l ↦ c l.succ)
              (fun l ↦ hc l.succ)) (h0 k)
      _ = ((((2 : ℝ) ^ ((n + 1) * k))⁻¹ : ℝ) : EReal) *
            ∑ σ : Fin (n + 1) → Fin k → ({-1, 1} : Set ℤ),
              ⨆ θ, ((b θ + √2 * ∑ l, ∑ j, signReal (σ l j) * a l θ j : ℝ) : EReal) := by
          rw [sum_cons]
          simp only [hY]
          rw [← EReal.mul_sum_of_nonneg_of_ne_top (h0 (n * k)) (htop (n * k)), coe_mul_coe_mul]
          congr 2
          rw [add_mul, one_mul, pow_add, mul_inv, mul_comm]

/-- **Vector contraction for Rademacher averages: for a set $\Theta$, a function
$b : \Theta \to \mathbb{R}$, functions $a_l : \Theta \to \mathbb{R}^k$ for $l < n$, and functions
$c_l : \mathbb{R}^k \to \mathbb{R}$ with $|c_l(u) - c_l(v)| \le \|u - v\|_2$,
$\mathbb{E}_\varepsilon \sup_\theta (b(\theta) + \sum_l \varepsilon_l c_l(a_l(\theta)))$ is at most
$\mathbb{E}_\sigma \sup_\theta (b(\theta) + \sqrt{2} \sum_l \sum_j \sigma_{lj} a_{lj}(\theta))$,
where $a_{lj}$ is coordinate $j$ of $a_l$, $\varepsilon$ is uniform on $\{-1, 1\}^n$, $\sigma$ is
uniform on $\{-1, 1\}^{n \times k}$ and the suprema are taken in $[-\infty, \infty]$.** The
expectations are uniform averages over the signs, and an unbounded supremum is $\infty$. When
$\Theta$ is nonempty no supremum is $-\infty$, so the averages are sums in $(-\infty, \infty]$; when
$\Theta$ is empty both sides are $-\infty$. The cases $n = 0$ and $k = 0$ are allowed.

Source: in substance, F. Bach, *Learning Theory from First Principles*, MIT Press (2024), and
A. Maurer, *A vector-contraction inequality for Rademacher complexities*, Algorithmic Learning
Theory (2016). -/
theorem vector_contraction {Θ : Type*} {n k : ℕ} (b : Θ → ℝ) (a : Fin n → Θ → Fin k → ℝ)
    (c : Fin n → (Fin k → ℝ) → ℝ) (hc : ∀ l u v, |c l u - c l v| ≤ √(∑ j, (u j - v j) ^ 2)) :
    ((((2 : ℝ) ^ n)⁻¹ : ℝ) : EReal) * ∑ ε : Fin n → ({-1, 1} : Set ℤ),
        ⨆ θ, ((b θ + ∑ l, signReal (ε l) * c l (a l θ) : ℝ) : EReal) ≤
      ((((2 : ℝ) ^ (n * k))⁻¹ : ℝ) : EReal) * ∑ σ : Fin n → Fin k → ({-1, 1} : Set ℤ),
        ⨆ θ, ((b θ + √2 * ∑ l, ∑ j, signReal (σ l j) * a l θ j : ℝ) : EReal) :=
  contraction_aux n b a c hc

end CSLibExt.MachineLearning.GeneralizationBounds
