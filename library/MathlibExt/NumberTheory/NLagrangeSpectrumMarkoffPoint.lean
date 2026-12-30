/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.NLagrangeSpectrumDivisibility
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.EReal.Lemmas
import MathlibExt.NumberTheory.LagrangeUnimodularInvariance

/-!
# Markoff points in the $p$-Lagrange spectrum

Let $x \le y \le z$ be a sorted Markoff triple and let $p$ be a prime. The point
$\sqrt{9 - 4/z^2}$ lies in the $p$-Lagrange spectrum when $p$ or $-p$ is the norm of an element of
the quadratic order attached to $z$. The converse holds when no other sorted Markoff triple with
largest entry at most $z$ gives the same quadratic field.

The main result is `MetaMathlibExt.markoff_point_mem_nLagrangeSpectrum_iff_principal_norm`.
-/

namespace MetaMathlibExt

open Filter Topology

/-! ### Markoff edges -/

-- The integer vectors `(a, b)` and `(c, d)` are the ends of an edge of type `k` in the
-- triangulation of the upper half-plane attached to the Markoff triple `(i, j, k)`. The next vertex
-- `(e, f)` satisfies `k * (e, f) = i * (a, b) + j * (c, d)`.
private structure MarkoffEdge (i j k a b c d : ℤ) : Prop where
  i_pos : 0 < i
  j_pos : 0 < j
  k_pos : 0 < k
  eq : i ^ 2 + j ^ 2 + k ^ 2 = 3 * i * j * k
  ij : IsCoprime i j
  jk : IsCoprime j k
  ki : IsCoprime k i
  det : b * c - a * d = k
  num : k ∣ i * a + j * c
  den : k ∣ i * b + j * d
  num' : k ∣ i * c - j * a
  den' : k ∣ i * d - j * b

namespace MarkoffEdge

variable {i j k a b c d : ℤ}

-- The edges from `(a, b)` and from `(c, d)` to the next vertex are again Markoff edges.
private theorem left (h : MarkoffEdge i j k a b c d) {e f : ℤ}
    (he : i * a + j * c = k * e) (hf : i * b + j * d = k * f) : MarkoffEdge k i j a b e f := by
  have hk := h.k_pos.ne'
  obtain ⟨e', he'⟩ := h.num'
  obtain ⟨f', hf'⟩ := h.den'
  refine ⟨h.k_pos, h.i_pos, h.j_pos, by linear_combination h.eq, h.ki, h.ij, h.jk, ?_,
    ⟨3 * i * a + e', ?_⟩, ⟨3 * i * b + f', ?_⟩, ⟨c, by linear_combination -he⟩,
    ⟨d, by linear_combination -hf⟩⟩ <;> apply mul_left_cancel₀ hk
  · linear_combination -b * he + a * hf + j * h.det
  · linear_combination a * h.eq - i * he + j * he'
  · linear_combination b * h.eq - i * hf + j * hf'

private theorem right (h : MarkoffEdge i j k a b c d) {e f : ℤ}
    (he : i * a + j * c = k * e) (hf : i * b + j * d = k * f) : MarkoffEdge j k i e f c d := by
  have hk := h.k_pos.ne'
  obtain ⟨e', he'⟩ := h.num'
  obtain ⟨f', hf'⟩ := h.den'
  refine ⟨h.j_pos, h.k_pos, h.i_pos, by linear_combination h.eq, h.jk, h.ki, h.ij, ?_,
    ⟨3 * j * c - e', ?_⟩, ⟨3 * j * d - f', ?_⟩, ⟨-a, by linear_combination he⟩,
    ⟨-b, by linear_combination hf⟩⟩ <;> apply mul_left_cancel₀ hk
  · linear_combination -c * hf + d * he + i * h.det
  · linear_combination c * h.eq - j * he - i * he'
  · linear_combination d * h.eq - j * hf - i * hf'

private theorem mirror (h : MarkoffEdge i j k a b c d) : MarkoffEdge j i k (-c) d (-a) b := by
  obtain ⟨e, he⟩ := h.num
  obtain ⟨f, hf⟩ := h.den
  obtain ⟨e', he'⟩ := h.num'
  obtain ⟨f', hf'⟩ := h.den'
  exact ⟨h.j_pos, h.i_pos, h.k_pos, by linear_combination h.eq, h.ij.symm, h.ki.symm, h.jk.symm,
    by linear_combination h.det, ⟨-e, by linear_combination -he⟩, ⟨f, by linear_combination hf⟩,
    ⟨e', by linear_combination he'⟩, ⟨-f', by linear_combination -hf'⟩⟩

-- The Markoff mutation at `j` keeps the edges of type `k`.
private theorem flip (h : MarkoffEdge i j k a b c d) (hj : 0 < 3 * i * k - j) :
    MarkoffEdge (3 * i * k - j) i k a b c d := by
  obtain ⟨e, he⟩ := h.num
  obtain ⟨f, hf⟩ := h.den
  obtain ⟨e', he'⟩ := h.num'
  obtain ⟨f', hf'⟩ := h.den'
  obtain ⟨r, s, hrs⟩ := h.ij
  obtain ⟨r', s', hrs'⟩ := h.jk
  exact ⟨hj, h.i_pos, h.k_pos, by linear_combination h.eq,
    ⟨-s, r + 3 * k * s, by linear_combination hrs⟩, h.ki.symm,
    ⟨s' + 3 * i * r', -r', by linear_combination hrs'⟩, h.det,
    ⟨3 * i * a + e', by linear_combination he'⟩, ⟨3 * i * b + f', by linear_combination hf'⟩,
    ⟨3 * i * c - e, by linear_combination -he⟩, ⟨3 * i * d - f, by linear_combination -hf⟩⟩

private theorem root (n : ℤ) : MarkoffEdge 1 1 1 n 1 (n + 1) 1 := by
  refine ⟨one_pos, one_pos, one_pos, by norm_num, isCoprime_one_left, isCoprime_one_left,
    isCoprime_one_left, by ring, ?_, ?_, ?_, ?_⟩ <;> exact one_dvd _

private theorem cast (h : MarkoffEdge i j k a b c d) : (0 : ℝ) < i ∧ (0 : ℝ) < j ∧ (0 : ℝ) < k ∧
    (i : ℝ) ^ 2 + j ^ 2 + k ^ 2 = 3 * i * j * k ∧ (b : ℝ) * c - a * d = k := by
  exact ⟨by exact_mod_cast h.i_pos, by exact_mod_cast h.j_pos, by exact_mod_cast h.k_pos,
    by exact_mod_cast h.eq, by exact_mod_cast h.det⟩

private theorem vertex_pos (h : MarkoffEdge i j k a b c d) (hb : 0 < b) (hd : 0 < d) {f : ℤ}
    (hf : i * b + j * d = k * f) : 0 < f := by
  have := h.i_pos
  have := h.j_pos
  apply pos_of_mul_pos_right (a := k) _ h.k_pos.le
  rw [← hf]; positivity

end MarkoffEdge

/-! ### The path of edges towards an irrational number -/

section Turns

-- The edge `(a / b, c / d)` contains `ξ`, lies in `(α, β)`, and its next vertex is right of `ξ`.
private structure LeftTurn (α β ξ : ℝ) (i j k a b c d : ℤ) : Prop where
  edge : MarkoffEdge i j k a b c d
  b_pos : 0 < b
  d_pos : 0 < d
  low : α * b < a
  high : c < β * d
  left_lt : (a : ℝ) - b * ξ < 0
  right_gt : 0 < (c : ℝ) - d * ξ
  turn : 0 < i * ((a : ℝ) - b * ξ) + j * (c - d * ξ)

-- The binary quadratic form fixed by two successive steps, on the edge and at `(ξ, 1)`.
private noncomputable def markoffForm (i j k a b c d : ℤ) (ξ : ℝ) : ℝ :=
  i * ((c : ℝ) - d * ξ) ^ 2 + (3 * i * k - 2 * j) * (a - b * ξ) * (c - d * ξ) -
    i * (a - b * ξ) ^ 2

variable {α β ξ : ℝ} {i j k a b c d : ℤ}

private theorem linear_ne_zero (hξ : Irrational ξ) (x : ℤ) {y : ℤ} (hy : y ≠ 0) :
    (x : ℝ) - y * ξ ≠ 0 := by
  intro h
  exact (hξ.intCast_mul hy).ne_int x (by linarith)

private theorem LeftTurn.mono (h : LeftTurn α β ξ i j k a b c d) {α' β' : ℝ} (hα : α' ≤ α)
    (hβ : β ≤ β') : LeftTurn α' β' ξ i j k a b c d := by
  have hb : (0 : ℝ) < b := by exact_mod_cast h.b_pos
  have hd : (0 : ℝ) < d := by exact_mod_cast h.d_pos
  exact ⟨h.edge, h.b_pos, h.d_pos, (mul_le_mul_of_nonneg_right hα hb.le).trans_lt h.low,
    h.high.trans_le (mul_le_mul_of_nonneg_right hβ hd.le), h.left_lt, h.right_gt, h.turn⟩

private theorem LeftTurn.bounds (h : LeftTurn α β ξ i j k a b c d) :
    α < ξ ∧ ξ < β ∧ a < β * b ∧ α * d < c := by
  have hb : (0 : ℝ) < b := by exact_mod_cast h.b_pos
  have hd : (0 : ℝ) < d := by exact_mod_cast h.d_pos
  have hα : α < ξ := lt_of_mul_lt_mul_right (by linarith [h.low, h.left_lt] : α * b < ξ * b) hb.le
  have hβ : ξ < β :=
    lt_of_mul_lt_mul_right (by linarith [h.high, h.right_gt] : ξ * d < β * d) hd.le
  exact ⟨hα, hβ, by linarith [h.left_lt, mul_lt_mul_of_pos_right hβ hb],
    by linarith [h.right_gt, mul_lt_mul_of_pos_right hα hd]⟩

private theorem LeftTurn.exists_vertex (h : LeftTurn α β ξ i j k a b c d) :
    ∃ e f : ℤ, i * a + j * c = k * e ∧ i * b + j * d = k * f ∧ 0 < f ∧ (e : ℝ) < β * f ∧
      (k : ℝ) * (e - f * ξ) = i * (a - b * ξ) + j * (c - d * ξ) ∧ 0 < (e : ℝ) - f * ξ := by
  obtain ⟨e, he⟩ := h.edge.num
  obtain ⟨f, hf⟩ := h.edge.den
  obtain ⟨Hi, Hj, Hk, -, -⟩ := h.edge.cast
  have He : (i : ℝ) * a + j * c = k * e := by exact_mod_cast he
  have Hf : (i : ℝ) * b + j * d = k * f := by exact_mod_cast hf
  have hlw : (k : ℝ) * (e - f * ξ) = i * (a - b * ξ) + j * (c - d * ξ) := by
    linear_combination -He + ξ * Hf
  refine ⟨e, f, he, hf, h.edge.vertex_pos h.b_pos h.d_pos hf, ?_, hlw,
    pos_of_mul_pos_right (hlw ▸ h.turn) Hk.le⟩
  have h1 : 0 < β * b - a := by linarith [h.bounds.2.2.1]
  have h2 : 0 < β * d - c := by linarith [h.high]
  have h3 : 0 < (k : ℝ) * (β * f - e) := by
    calc 0 < (i : ℝ) * (β * b - a) + j * (β * d - c) := by positivity
      _ = _ := by linear_combination -He + β * Hf
  linarith [pos_of_mul_pos_right h3 Hk.le]

-- After a left turn, the path either turns left again, which is a left turn for the mutation at
-- `j`, or turns right twice, or repeats the first turn two steps later.
private theorem LeftTurn.next (h : LeftTurn α β ξ i j k a b c d) (hξ : Irrational ξ)
    (hj : j ≤ i) (hk : k ≤ i) :
    LeftTurn α β ξ (3 * i * k - j) i k a b c d ∨
    (∃ e f : ℤ, i * a + j * c = k * e ∧ i * b + j * d = k * f ∧
      LeftTurn (-β) (-α) (-ξ) (3 * i * j - k) i j (-e) f (-a) b) ∨
    ∃ a' b' c' d' : ℤ, LeftTurn α β ξ i j k a' b' c' d' ∧ b < b' ∧ b < d' ∧
      markoffForm i j k a' b' c' d' ξ = markoffForm i j k a b c d ξ := by
  obtain ⟨e, f, he, hf, hf0, hhigh, hlw, hw⟩ := h.exists_vertex
  have hl := h.edge.left he hf
  obtain ⟨a', ha'⟩ := hl.num
  obtain ⟨b', hb'⟩ := hl.den
  obtain ⟨Hi, Hj, Hk, Heq, -⟩ := h.edge.cast
  have hi0 := h.edge.i_pos
  have hj0 := h.edge.j_pos
  have hk0 := h.edge.k_pos
  have hb0 := h.b_pos
  have hd0 := h.d_pos
  have h1 := h.left_lt
  have h2 := h.right_gt
  have hik : i ≤ i * k := le_mul_of_one_le_right hi0.le hk0
  have hij : i ≤ i * j := le_mul_of_one_le_right hi0.le hj0
  have hj' : 0 < 3 * i * k - j := by linarith
  have hk' : 0 < 3 * i * j - k := by linarith
  have hb'' : k * b' = (3 * i * k - j) * b + i * d := by
    apply mul_left_cancel₀ hj0.ne'
    linear_combination -k * hb' - i * hf + b * h.edge.eq
  have hbf : b < f := by
    refine lt_of_mul_lt_mul_left (?_ : k * b < k * f) hk0.le
    linarith [mul_le_mul_of_nonneg_right hk hb0.le, mul_pos hj0 hd0]
  have hbb' : b < b' := by
    refine lt_of_mul_lt_mul_left (?_ : k * b < k * b') hk0.le
    linarith [mul_le_mul_of_nonneg_right (by linarith : k ≤ 3 * i * k - j) hb0.le, mul_pos hi0 hd0]
  have He : (k : ℝ) * a + i * e = j * a' := by exact_mod_cast ha'
  have Hf : (k : ℝ) * b + i * f = j * b' := by exact_mod_cast hb'
  have Hf0 : (0 : ℝ) < f := by exact_mod_cast hf0
  have hlw' : (k : ℝ) * (a' - b' * ξ) = (3 * i * k - j) * (a - b * ξ) + i * (c - d * ξ) := by
    apply mul_left_cancel₀ Hj.ne'
    linear_combination -k * He + k * ξ * Hf + i * hlw + (a - b * ξ) * Heq
  by_cases hA : 0 < (3 * i * k - j : ℝ) * (a - b * ξ) + i * (c - d * ξ)
  · exact Or.inl ⟨h.edge.flip hj', hb0, hd0, h.low, h.high, h1, h2, by push_cast; exact hA⟩
  have hA' : (a' : ℝ) - b' * ξ < 0 := by
    refine lt_of_le_of_ne (le_of_not_gt fun h0 => hA ?_)
      (linear_ne_zero hξ a' (hb0.trans hbb').ne')
    rw [← hlw']; positivity
  have hlow' : α * b' < a' := by
    have h3 : 0 < (a : ℝ) - α * b := by linarith [h.low]
    have h4 : 0 < (e : ℝ) - α * f := by linarith [mul_lt_mul_of_pos_right h.bounds.1 Hf0]
    have h5 : 0 < (j : ℝ) * (a' - α * b') := by
      calc 0 < (k : ℝ) * (a - α * b) + i * (e - α * f) := by positivity
        _ = _ := by linear_combination He - α * Hf
    linarith [pos_of_mul_pos_right h5 Hj.le]
  by_cases hB : 0 < (3 * i * j - k : ℝ) * (-e + f * ξ) + i * (-a + b * ξ)
  · refine Or.inr (Or.inl ⟨e, f, he, hf, (hl.mirror).flip hk', hf0, hb0, ?_, ?_, ?_, ?_, ?_⟩) <;>
      push_cast <;> linarith [h.low]
  refine Or.inr (Or.inr ⟨a', b', e, f,
    ⟨hl.right ha' hb', hb0.trans hbb', hf0, hlow', hhigh, hA', hw, ?_⟩, hbb', hbf, ?_⟩)
  · have hne : ((i * a' + j * e : ℤ) : ℝ) - ((i * b' + j * f : ℤ) : ℝ) * ξ ≠ 0 :=
      have := hb0.trans hbb'
      linear_ne_zero hξ _ (by positivity)
    push_cast at hne
    have hid : (j : ℝ) * (i * (a' - b' * ξ) + j * (e - f * ξ)) =
        k * ((3 * i * j - k) * (e - f * ξ) + i * (a - b * ξ)) := by
      linear_combination -i * He + i * ξ * Hf + (e - f * ξ) * Heq
    have h5 : 0 ≤ (j : ℝ) * (i * (a' - b' * ξ) + j * (e - f * ξ)) := by
      rw [hid]
      exact mul_nonneg Hk.le (by linarith [not_lt.mp hB])
    exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right h5 Hj) fun h6 => hne (by linarith)
  · apply mul_left_cancel₀ (pow_ne_zero 2 Hk.ne')
    calc (k : ℝ) ^ 2 * markoffForm i j k a' b' e f ξ = i * (k * (e - f * ξ)) ^ 2 +
          (3 * i * k - 2 * j) * (k * (a' - b' * ξ)) * (k * (e - f * ξ)) -
            i * (k * (a' - b' * ξ)) ^ 2 := by rw [markoffForm]; ring
      _ = _ := by
        rw [hlw, hlw', markoffForm]
        generalize (a : ℝ) - b * ξ = X
        generalize (c : ℝ) - d * ξ = Y
        linear_combination (i * X ^ 2 - i * Y ^ 2 + (2 * j - 3 * i * k) * X * Y) * Heq

-- The arithmetic used in `LeftTurn.exists_close`.
private theorem no_three_large {i j k x y z B δ : ℝ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hji : j ≤ i) (hki : k ≤ i) (heq : i ^ 2 + j ^ 2 + k ^ 2 = 3 * i * j * k)
    (hδ : 0 < δ) (hδ' : δ ^ 2 * (9 * i ^ 2 - 4) = i ^ 2) (hx : δ < x) (hy : δ < y) (hz : δ < z)
    (hB : j * k * B = k ^ 2 * z + j ^ 2 * y + i ^ 2 * x) (hB' : B ^ 2 = 4 * y * z + i ^ 2) :
    False := by
  obtain ⟨y', hy', rfl⟩ : ∃ y', 0 < y' ∧ y = δ + y' := ⟨y - δ, by linarith, by ring⟩
  obtain ⟨z', hz', rfl⟩ : ∃ z', 0 < z' ∧ z = δ + z' := ⟨z - δ, by linarith, by ring⟩
  obtain ⟨P, hP⟩ : ∃ P, P = k ^ 2 * z' + j ^ 2 * y' := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  have h1 : 3 * i * j * k * δ + P ≤ j * k * B := by
    have : i ^ 2 * δ ≤ i ^ 2 * x := by gcongr
    rw [← heq, hB, hP]; linarith
  have h2 : (3 * i * j * k * δ + P) ^ 2 ≤ (j * k * B) ^ 2 := by gcongr
  have h3 : 4 * (j * k) ^ 2 * (y' * z') ≤ P ^ 2 := by
    rw [hP]; linarith [sq_nonneg (k ^ 2 * z' - j ^ 2 * y')]
  have h4 : 4 * (j * k) ^ 2 * (δ * (y' + z')) < 6 * i * j * k * δ * P := by
    have a1 : j * k * z' ≤ i * k * k * z' := by
      have : j ≤ i * k := hji.trans (le_mul_of_one_le_right (by linarith) hk)
      gcongr
    have a2 : j * k * y' ≤ j * (i * j) * y' := by
      have : k ≤ i * j := hki.trans (le_mul_of_one_le_right (by linarith) hj)
      gcongr
    have a3 : 0 < i * P := by positivity
    have a4 : 4 * (j * k * (y' + z')) < 6 * (i * P) := by rw [hP] at a3 ⊢; linarith
    linarith [mul_lt_mul_of_pos_left a4 (by positivity : 0 < j * k * δ)]
  have h5 : (j * k * B) ^ 2 = (j * k) ^ 2 * (4 * (δ + y') * (δ + z') + i ^ 2) := by
    rw [← hB']; ring
  have h6 : (j * k) ^ 2 * (δ ^ 2 * (9 * i ^ 2 - 4)) = (j * k) ^ 2 * i ^ 2 := by rw [hδ']
  linarith

-- One of the three vertices around a left turn is close to `ξ` when `i` is the largest entry.
private theorem LeftTurn.exists_close (h : LeftTurn α β ξ i j k a b c d) (hj : j ≤ i) (hk : k ≤ i)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ^ 2 * (9 * (i : ℝ) ^ 2 - 4) = (i : ℝ) ^ 2) :
    ∃ s t : ℤ, 0 < t ∧ α * t < s ∧ s < β * t ∧ t * |(s : ℝ) - t * ξ| ≤ δ := by
  obtain ⟨e, f, he, hf, hf0, hhigh, hlw, hw⟩ := h.exists_vertex
  obtain ⟨-, -, -, Heq, -⟩ := h.edge.cast
  have Hf0 : (0 : ℝ) < f := by exact_mod_cast hf0
  have Hf : (i : ℝ) * b + j * d = k * f := by exact_mod_cast hf
  have Hdet : (f : ℝ) * c - e * d = i := (h.edge.right he hf).cast.2.2.2.2
  obtain ⟨hα, -, hhigh', hlow'⟩ := h.bounds
  by_contra! hno
  refine no_three_large (i := i) (j := j) (k := k) (x := b * (b * ξ - a)) (y := d * (c - d * ξ))
    (z := f * (e - f * ξ)) (B := f * (c - d * ξ) + d * (e - f * ξ)) (δ := δ)
    (by exact_mod_cast h.edge.i_pos) (by exact_mod_cast h.edge.j_pos)
    (by exact_mod_cast h.edge.k_pos) (by exact_mod_cast hj) (by exact_mod_cast hk) Heq hδ hδ'
    ?_ ?_ ?_ ?_ ?_
  · have := hno a b h.b_pos h.low hhigh'
    rwa [abs_of_neg h.left_lt, neg_sub] at this
  · have := hno c d h.d_pos hlow' h.high
    rwa [abs_of_pos h.right_gt] at this
  · have := hno e f hf0 (by linarith [mul_lt_mul_of_pos_right hα Hf0]) hhigh
    rwa [abs_of_pos hw] at this
  · have hib : (i : ℝ) * b = k * f - j * d := by linarith
    have hil : (i : ℝ) * (b * ξ - a) = j * (c - d * ξ) - k * (e - f * ξ) := by linarith
    have : (i : ℝ) ^ 2 * (b * (b * ξ - a)) = (i * b) * (i * (b * ξ - a)) := by ring
    rw [this, hib, hil]; ring
  · have : (f : ℝ) * (c - d * ξ) - d * (e - f * ξ) = i := by linear_combination Hdet
    linear_combination ((f : ℝ) * (c - d * ξ) - d * (e - f * ξ) + i) * this

-- Without the other two outcomes of `LeftTurn.next`, the turn repeats with large denominators.
private theorem LeftTurn.exists_deep (h : LeftTurn α β ξ i j k a b c d) (hξ : Irrational ξ)
    (hj : j ≤ i) (hk : k ≤ i)
    (hno : ∀ a' b' c' d' : ℤ, LeftTurn α β ξ i j k a' b' c' d' →
      markoffForm i j k a' b' c' d' ξ = markoffForm i j k a b c d ξ →
      ¬ LeftTurn α β ξ (3 * i * k - j) i k a' b' c' d' ∧
      ¬ ∃ e f : ℤ, i * a' + j * c' = k * e ∧ i * b' + j * d' = k * f ∧
        LeftTurn (-β) (-α) (-ξ) (3 * i * j - k) i j (-e) f (-a') b') (n : ℕ) :
    ∃ a' b' c' d' : ℤ, LeftTurn α β ξ i j k a' b' c' d' ∧ (n : ℤ) < b' ∧ (n : ℤ) ≤ d' ∧
      markoffForm i j k a' b' c' d' ξ = markoffForm i j k a b c d ξ := by
  induction n with
  | zero => exact ⟨a, b, c, d, h, by simpa using h.b_pos, by simpa using h.d_pos.le, rfl⟩
  | succ n ih =>
    obtain ⟨a₁, b₁, c₁, d₁, h₁, hb₁, hd₁, hG⟩ := ih
    obtain ⟨hA, hB⟩ := hno a₁ b₁ c₁ d₁ h₁ hG
    obtain hA' | hB' | ⟨a', b', c', d', h', hb', hd', hG'⟩ := h₁.next hξ hj hk
    · exact (hA hA').elim
    · exact (hB hB').elim
    · exact ⟨a', b', c', d', h', by push_cast; omega, by push_cast; omega, hG'.trans hG⟩

private theorem LeftTurn.abs_form_le (h : LeftTurn α β ξ i j k a b c d) {n : ℝ} (hn : 0 < n)
    (hb : n ≤ b) (hd : n ≤ d) :
    |markoffForm i j k a b c d ξ| ≤ (2 * i + |3 * (i : ℝ) * k - 2 * j|) * k ^ 2 / n ^ 2 := by
  obtain ⟨Hi, -, Hk, -, hdet⟩ := h.edge.cast
  have h1 := h.left_lt
  have h2 := h.right_gt
  have hsum : (b : ℝ) * (c - d * ξ) + d * (b * ξ - a) = k := by linear_combination hdet
  have hv : |(c : ℝ) - d * ξ| ≤ k / n := by
    rw [abs_of_pos h2, le_div_iff₀ hn]
    linarith [mul_le_mul_of_nonneg_left hb h2.le, mul_nonneg (hn.le.trans hd) (neg_pos.mpr h1).le]
  have hu : |(a : ℝ) - b * ξ| ≤ k / n := by
    rw [abs_of_neg h1, le_div_iff₀ hn]
    linarith [mul_le_mul_of_nonneg_left hd (neg_pos.mpr h1).le, mul_nonneg (hn.le.trans hb) h2.le]
  have hkn : 0 ≤ (k : ℝ) / n := by positivity
  calc _ ≤ |(i : ℝ) * (c - d * ξ) ^ 2| + |(3 * i * k - 2 * j) * (a - b * ξ) * (c - d * ξ)| +
        |i * (a - b * ξ) ^ 2| := (abs_sub _ _).trans (by gcongr; exact abs_add_le _ _)
    _ = i * |(c : ℝ) - d * ξ| ^ 2 + |3 * (i : ℝ) * k - 2 * j| * |(a : ℝ) - b * ξ| *
        |(c : ℝ) - d * ξ| + i * |(a : ℝ) - b * ξ| ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos Hi, abs_pow, abs_pow]
    _ ≤ i * (k / n) ^ 2 + |3 * (i : ℝ) * k - 2 * j| * (k / n) * (k / n) + i * (k / n) ^ 2 := by
      gcongr
    _ = _ := by ring

-- Unless the form vanishes at `ξ`, one of the other two outcomes occurs further along the path.
private theorem LeftTurn.exists_break (h : LeftTurn α β ξ i j k a b c d) (hξ : Irrational ξ)
    (hj : j ≤ i) (hk : k ≤ i) :
    markoffForm i j k a b c d ξ = 0 ∨
    (∃ a' b' c' d' : ℤ, LeftTurn α β ξ (3 * i * k - j) i k a' b' c' d') ∨
    ∃ a' b' c' d' : ℤ, LeftTurn (-β) (-α) (-ξ) (3 * i * j - k) i j a' b' c' d' := by
  by_contra! hno
  obtain ⟨hG, hA, hB⟩ := hno
  have hlim : Tendsto (fun n : ℕ => (2 * i + |3 * (i : ℝ) * k - 2 * j|) * k ^ 2 /
      ((n : ℝ) + 1) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
  refine hG (abs_nonpos_iff.mp (ge_of_tendsto' hlim fun n => ?_))
  obtain ⟨a', b', c', d', h', hb', hd', hG'⟩ := h.exists_deep hξ hj hk
    (fun a' b' c' d' _ _ => ⟨hA a' b' c' d', fun ⟨_, _, _, _, hB'⟩ => hB _ _ _ _ hB'⟩) (n + 1)
  rw [← hG']
  exact h'.abs_form_le (by positivity) (by exact_mod_cast hb'.le) (by exact_mod_cast hd')

-- An edge with large denominators lies in a given neighbourhood of `ξ`.
private theorem MarkoffEdge.mem_interval (h : MarkoffEdge i j k a b c d) (hb : 0 < b) (hd : 0 < d)
    (h1 : (a : ℝ) - b * ξ < 0) (h2 : 0 < (c : ℝ) - d * ξ) (hα : α < ξ) (hβ : ξ < β)
    (hn : max (k / (ξ - α)) (k / (β - ξ)) < b * d) : α * b < a ∧ c < β * d := by
  have hdet := h.cast.2.2.2.2
  have Hb : (0 : ℝ) < b := by exact_mod_cast hb
  have Hd : (0 : ℝ) < d := by exact_mod_cast hd
  have hsum : (b : ℝ) * (c - d * ξ) + d * (b * ξ - a) = k := by linear_combination hdet
  have h3 := (div_lt_iff₀ (sub_pos.mpr hα)).mp ((le_max_left _ _).trans_lt hn)
  have h4 := (div_lt_iff₀ (sub_pos.mpr hβ)).mp ((le_max_right _ _).trans_lt hn)
  have h5 : 0 < (d : ℝ) * (a - α * b) := by linarith [mul_pos Hb h2]
  have h6 : 0 < (b : ℝ) * (β * d - c) := by linarith [mul_neg_of_pos_of_neg Hd h1]
  exact ⟨by linarith [pos_of_mul_pos_right h5 Hd.le], by linarith [pos_of_mul_pos_right h6 Hb.le]⟩

end Turns

/-! ### Irrational numbers of Lagrange value below three -/

section Classification

variable {ξ : ℝ} {i j k : ℤ}

-- Left turns of type `(i, j, k)` occur arbitrarily close to `ξ`.
private def Frequent (ξ : ℝ) (i j k : ℤ) : Prop :=
  ∀ α β : ℝ, α < ξ → ξ < β → ∃ a b c d : ℤ, LeftTurn α β ξ i j k a b c d

-- The path to `ξ` alternates for ever between left and right turns.
private def Periodic (ξ : ℝ) (i j k : ℤ) : Prop :=
  ∃ α β : ℝ, ∃ a b c d : ℤ, LeftTurn α β ξ i j k a b c d ∧ markoffForm i j k a b c d ξ = 0

private theorem frequent_or {i' j' k' : ℤ} (h : ∀ α β : ℝ, α < ξ → ξ < β →
      (∃ a b c d : ℤ, LeftTurn α β ξ i j k a b c d) ∨
      ∃ a b c d : ℤ, LeftTurn (-β) (-α) (-ξ) i' j' k' a b c d) :
    Frequent ξ i j k ∨ Frequent (-ξ) i' j' k' := by
  by_contra! hno
  simp only [Frequent, not_forall] at hno
  obtain ⟨⟨α₀, β₀, hα₀, hβ₀, h₀⟩, ⟨α₁, β₁, hα₁, hβ₁, h₁⟩⟩ := hno
  obtain ⟨a, b, c, d, H⟩ | ⟨a, b, c, d, H⟩ := h (max α₀ (-β₁)) (min β₀ (-α₁))
    (max_lt hα₀ (by linarith)) (lt_min hβ₀ (by linarith))
  · exact h₀ ⟨a, b, c, d, H.mono (le_max_left _ _) (min_le_left _ _)⟩
  · exact h₁ ⟨a, b, c, d, H.mono (by linarith [min_le_right β₀ (-α₁)])
      (by linarith [le_max_right α₀ (-β₁)])⟩

private theorem exists_root_edge (hξ : Irrational ξ) (n : ℕ) :
    ∃ a b c d : ℤ, MarkoffEdge 1 1 1 a b c d ∧ 0 < b ∧ 0 < d ∧ (a : ℝ) - b * ξ < 0 ∧
      0 < (c : ℝ) - d * ξ ∧ (n : ℤ) ≤ b + d := by
  induction n with
  | zero =>
    refine ⟨⌊ξ⌋, 1, ⌊ξ⌋ + 1, 1, .root _, one_pos, one_pos, ?_, ?_, by simp⟩ <;> push_cast
    · linarith [(Int.floor_le ξ).lt_of_ne (hξ.ne_int _).symm]
    · linarith [Int.lt_floor_add_one ξ]
  | succ n ih =>
    obtain ⟨a, b, c, d, h, hb, hd, h1, h2, hn⟩ := ih
    have he : 1 * a + 1 * c = 1 * (a + c) := by ring
    have hf : 1 * b + 1 * d = 1 * (b + d) := by ring
    rcases (linear_ne_zero hξ (a + c) (by omega : b + d ≠ 0)).lt_or_gt with h0 | h0
    · exact ⟨a + c, b + d, c, d, h.right he hf, by omega, hd, h0, h2, by push_cast; omega⟩
    · exact ⟨a, b, a + c, b + d, h.left he hf, hb, by omega, h1, h0, by push_cast; omega⟩

private theorem frequent_root (hξ : Irrational ξ) : Frequent ξ 1 1 1 ∨ Frequent (-ξ) 1 1 1 := by
  refine frequent_or fun α β hα hβ => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max (((1 : ℤ) : ℝ) / (ξ - α)) ((1 : ℤ) / (β - ξ)) + 1)
  obtain ⟨a, b, c, d, h, hb, hd, h1, h2, hbd⟩ := exists_root_edge hξ n
  have Hb : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have Hd : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have Hbd : (n : ℝ) ≤ b + d := by exact_mod_cast hbd
  obtain ⟨hlow, hhigh⟩ := h.mem_interval hb hd h1 h2 hα hβ (by nlinarith)
  rcases (linear_ne_zero hξ (a + c) (by omega : b + d ≠ 0)).lt_or_gt with h0 | h0 <;>
    push_cast at h0
  · refine Or.inr ⟨-c, d, -a, b, ⟨h.mirror, hd, hb, ?_, ?_, ?_, ?_, ?_⟩⟩ <;> push_cast <;> linarith
  · exact Or.inl ⟨a, b, c, d, ⟨h, hb, hd, hlow, hhigh, h1, h2, by push_cast; linarith⟩⟩

private theorem le_approximability {δ : ℝ} (hξ : Irrational ξ)
    (h : ∀ α β : ℝ, α < ξ → ξ < β →
      ∃ s t : ℤ, 0 < t ∧ α * t < s ∧ s < β * t ∧ t * |(s : ℝ) - t * ξ| ≤ δ) :
    ((1 / δ : ℝ) : EReal) ≤ nLagrangeApproximability 1 ξ := by
  rw [nLagrangeApproximability_one]
  refine le_limsup_of_frequently_le ?_
  rw [((nhdsWithin_hasBasis (nhds_basis_Ioo ξ) {ξ}ᶜ).comap _).frequently_iff]
  rintro ⟨α, β⟩ ⟨hα, hβ⟩
  obtain ⟨s, t, ht, h1, h2, h3⟩ := h α β hα hβ
  have Ht : (0 : ℝ) < t := by exact_mod_cast ht
  have hq : ((Rat.divInt s t : ℚ) : ℝ) = s / t := Rat.cast_divInt s t
  refine ⟨Rat.divInt s t, ⟨⟨?_, ?_⟩, (hξ.ne_rat _).symm⟩, EReal.coe_le_coe_iff.mpr ?_⟩
  · rw [hq, lt_div_iff₀ Ht]; exact h1
  · rw [hq, div_lt_iff₀ Ht]; exact h2
  have hden : ((Rat.divInt s t).den : ℝ) ≤ t := by
    exact_mod_cast Int.le_of_dvd ht (Rat.den_dvd s t)
  have hden0 : (0 : ℝ) < (Rat.divInt s t).den := by exact_mod_cast (Rat.divInt s t).pos
  have hne : ((Rat.divInt s t : ℚ) : ℝ) - ξ ≠ 0 := sub_ne_zero.mpr (hξ.ne_rat _).symm
  have hdist : (s : ℝ) - t * ξ = t * (((Rat.divInt s t : ℚ) : ℝ) - ξ) := by
    rw [hq]; field_simp
  rw [hdist, abs_mul, abs_of_pos Ht] at h3
  apply one_div_le_one_div_of_le (by positivity)
  calc _ ≤ (t : ℝ) ^ 2 * |((Rat.divInt s t : ℚ) : ℝ) - ξ| := by gcongr
    _ ≤ δ := by linarith

-- The Markoff point attached to the Markoff number `i`.
private noncomputable def markoffValue (i : ℤ) : ℝ := Real.sqrt (9 - 4 / (i : ℝ) ^ 2)

private theorem four_div_sq_le (hi : 0 < i) : 4 / (i : ℝ) ^ 2 ≤ 4 :=
  div_le_self (by norm_num) (one_le_pow₀ (by exact_mod_cast hi))

private theorem markoffValue_sq (hi : 0 < i) : markoffValue i ^ 2 = 9 - 4 / (i : ℝ) ^ 2 :=
  Real.sq_sqrt (by linarith [four_div_sq_le hi])

private theorem markoffValue_pos (hi : 0 < i) : 0 < markoffValue i :=
  Real.sqrt_pos.mpr (by linarith [four_div_sq_le hi])

private theorem Frequent.le_approximability (h : Frequent ξ i j k) (hξ : Irrational ξ)
    (hj : j ≤ i) (hk : k ≤ i) :
    ((markoffValue i : ℝ) : EReal) ≤ nLagrangeApproximability 1 ξ := by
  obtain ⟨a, b, c, d, h0⟩ := h (ξ - 1) (ξ + 1) (by linarith) (by linarith)
  have hi := h0.edge.i_pos
  have Hi := h0.edge.cast.1
  have hm := markoffValue_pos hi
  have hδ : (1 / markoffValue i) ^ 2 * (9 * (i : ℝ) ^ 2 - 4) = (i : ℝ) ^ 2 := by
    have h1 : 9 * (i : ℝ) ^ 2 - 4 = markoffValue i ^ 2 * (i : ℝ) ^ 2 := by
      rw [markoffValue_sq hi]; field_simp
    rw [h1]; field_simp
  rw [← one_div_one_div (markoffValue i)]
  refine MetaMathlibExt.le_approximability hξ fun α β hα hβ => ?_
  obtain ⟨a, b, c, d, H⟩ := h α β hα hβ
  exact H.exists_close hj hk (one_div_pos.mpr hm) hδ

private theorem irrational_of_eq_or_eq_neg {η : ℝ} (hξ : Irrational ξ) (hη : η = ξ ∨ η = -ξ) :
    Irrational η ∧ nLagrangeApproximability 1 η = nLagrangeApproximability 1 ξ := by
  rcases hη with rfl | rfl
  · exact ⟨hξ, rfl⟩
  · exact ⟨hξ.neg, by simpa using lagrange_value_unimodular hξ (-1) 0 0 1 (by norm_num)⟩

-- Repeated mutation makes the largest entry `i` exceed any bound unless a periodic point occurs.
private theorem exists_periodic_or_frequent (hξ : Irrational ξ) (n : ℕ) :
    (∃ η i j k, (η = ξ ∨ η = -ξ) ∧ j ≤ i ∧ k ≤ i ∧ Periodic η i j k) ∨
    ∃ η i j k, (η = ξ ∨ η = -ξ) ∧ j ≤ i ∧ k ≤ i ∧ (n : ℤ) < i ∧ Frequent η i j k := by
  induction n with
  | zero =>
    obtain h | h := frequent_root hξ
    · exact Or.inr ⟨ξ, 1, 1, 1, Or.inl rfl, le_rfl, le_rfl, by simp, h⟩
    · exact Or.inr ⟨-ξ, 1, 1, 1, Or.inr rfl, le_rfl, le_rfl, by simp, h⟩
  | succ n ih =>
    obtain h | ⟨η, i, j, k, hη, hj, hk, hn, h⟩ := ih
    · exact Or.inl h
    by_cases hper : Periodic η i j k
    · exact Or.inl ⟨η, i, j, k, hη, hj, hk, hper⟩
    have hηi := (irrational_of_eq_or_eq_neg hξ hη).1
    have hη' : -η = ξ ∨ -η = -ξ := by
      rcases hη with rfl | rfl
      exacts [Or.inr rfl, Or.inl (neg_neg _)]
    obtain ⟨a, b, c, d, h0⟩ := h (η - 1) (η + 1) (by linarith) (by linarith)
    have hi0 := h0.edge.i_pos
    have hik : i ≤ i * k := le_mul_of_one_le_right hi0.le h0.edge.k_pos
    have hij : i ≤ i * j := le_mul_of_one_le_right hi0.le h0.edge.j_pos
    obtain h' | h' := frequent_or (ξ := η) (i := 3 * i * k - j) (j := i) (k := k)
        (i' := 3 * i * j - k) (j' := i) (k' := j) fun α β hα hβ => by
      obtain ⟨a, b, c, d, H⟩ := h α β hα hβ
      exact (H.exists_break hηi hj hk).resolve_left fun h1 => hper ⟨α, β, a, b, c, d, H, h1⟩
    · exact Or.inr ⟨η, _, _, _, hη, by linarith, by linarith, by push_cast; linarith, h'⟩
    · exact Or.inr ⟨-η, _, _, _, hη', by linarith, by linarith, by push_cast; linarith, h'⟩

private theorem exists_periodic_of_lt_three (hξ : Irrational ξ)
    (h : nLagrangeApproximability 1 ξ < ((3 : ℝ) : EReal)) :
    ∃ η i j k, (η = ξ ∨ η = -ξ) ∧ j ≤ i ∧ k ≤ i ∧ Periodic η i j k := by
  by_contra hno
  refine absurd h (not_lt.mpr ?_)
  have hlim : Tendsto (fun n : ℕ => ((markoffValue ((n : ℤ) + 1) : ℝ) : EReal)) atTop
      (𝓝 ((3 : ℝ) : EReal)) := by
    refine EReal.tendsto_coe.mpr ?_
    have h1 : Tendsto (fun n : ℕ => 9 - 4 / ((n : ℝ) + 1) ^ 2) atTop (𝓝 (9 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)))
    have h2 := (Real.continuous_sqrt.tendsto _).comp h1
    rw [show Real.sqrt (9 - 0) = 3 by
      rw [show (9 : ℝ) - 0 = 3 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)] at h2
    exact h2.congr fun n => by simp [markoffValue]
  refine le_of_tendsto' hlim fun n => ?_
  obtain ⟨η, i, j, k, hη, hj, hk, hn, hf⟩ :=
    (exists_periodic_or_frequent hξ n).resolve_left hno
  obtain ⟨hηi, hval⟩ := irrational_of_eq_or_eq_neg hξ hη
  rw [← hval]
  refine le_trans (EReal.coe_le_coe_iff.mpr (Real.sqrt_le_sqrt ?_))
    (hf.le_approximability hηi hj hk)
  have h1 : (0 : ℝ) < ((n : ℤ) + 1 : ℤ) := by push_cast; positivity
  have h2 : (((n : ℤ) + 1 : ℤ) : ℝ) ≤ i := by exact_mod_cast hn
  gcongr

private theorem LeftTurn.not_break {α β : ℝ} {a b c d : ℤ} (h : LeftTurn α β ξ i j k a b c d)
    (hG : markoffForm i j k a b c d ξ = 0) :
    ¬ LeftTurn α β ξ (3 * i * k - j) i k a b c d ∧
    ¬ ∃ e f : ℤ, i * a + j * c = k * e ∧ i * b + j * d = k * f ∧
      LeftTurn (-β) (-α) (-ξ) (3 * i * j - k) i j (-e) f (-a) b := by
  obtain ⟨-, Hj, Hk, Heq, -⟩ := h.edge.cast
  have h1 := h.left_lt
  have h2 := h.right_gt
  have h3 := h.turn
  unfold markoffForm at hG
  constructor
  · intro hA
    have h4 := hA.turn
    push_cast at h4
    have h5 : ((c : ℝ) - d * ξ) * ((3 * i * k - j) * (a - b * ξ) + i * (c - d * ξ)) =
        (a - b * ξ) * (i * (a - b * ξ) + j * (c - d * ξ)) := by linear_combination hG
    linarith [mul_pos h2 h4, mul_neg_of_neg_of_pos h1 h3]
  · rintro ⟨e, f, he, hf, hB⟩
    have h4 := hB.turn
    push_cast at h4
    have He : (i : ℝ) * a + j * c = k * e := by exact_mod_cast he
    have Hf : (i : ℝ) * b + j * d = k * f := by exact_mod_cast hf
    have hlw : (k : ℝ) * (e - f * ξ) = i * (a - b * ξ) + j * (c - d * ξ) := by
      linear_combination -He + ξ * Hf
    have h4' : (3 * i * j - k) * ((e : ℝ) - f * ξ) + i * (a - b * ξ) < 0 := by linarith
    generalize (a : ℝ) - b * ξ = X at *
    generalize (c : ℝ) - d * ξ = Y at *
    generalize (e : ℝ) - f * ξ = W at *
    have h5 : (k : ℝ) ^ 2 * (Y * ((3 * i * j - k) * W + i * X)) = j * (k * W) ^ 2 := by
      rw [hlw]
      linear_combination (k * Y * (3 * i * j - k)) * hlw + i * j * hG - j * Y ^ 2 * Heq
    have h6 : 0 ≤ (j : ℝ) * (k * W) ^ 2 := by positivity
    have h7 : (k : ℝ) ^ 2 * (Y * ((3 * i * j - k) * W + i * X)) < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg h2 h4')
    linarith

private theorem Periodic.frequent (h : Periodic ξ i j k) (hξ : Irrational ξ) (hj : j ≤ i)
    (hk : k ≤ i) : Frequent ξ i j k := by
  obtain ⟨α₀, β₀, a₀, b₀, c₀, d₀, h₀, hG₀⟩ := h
  intro α β hα hβ
  obtain ⟨n, hn⟩ := exists_nat_gt (max (k / (ξ - α)) (k / (β - ξ)))
  obtain ⟨a, b, c, d, h, hb, hd, -⟩ := h₀.exists_deep hξ hj hk
    (fun a b c d h h' => h.not_break (h'.trans hG₀)) (n + 1)
  have Hb : (n : ℝ) + 1 ≤ b := by exact_mod_cast hb.le
  have Hd : (n : ℝ) + 1 ≤ d := by exact_mod_cast hd
  have hn0 : (0 : ℝ) ≤ n := by positivity
  obtain ⟨hlow, hhigh⟩ := h.edge.mem_interval h.b_pos h.d_pos h.left_lt h.right_gt hα hβ
    (hn.trans_le (by nlinarith))
  exact ⟨a, b, c, d, ⟨h.edge, h.b_pos, h.d_pos, hlow, hhigh, h.left_lt, h.right_gt, h.turn⟩⟩

end Classification

/-! ### The minimum of a Markoff form -/

section Minimum

variable {i j k a b c d : ℤ}

private theorem MarkoffEdge.coprime_left (h : MarkoffEdge i j k a b c d) : IsCoprime a b := by
  obtain ⟨e, he⟩ := h.num
  obtain ⟨f, hf⟩ := h.den
  obtain ⟨r, s, hrs⟩ := h.jk
  exact ⟨-(r * f + s * d), r * e + s * c, by
    linear_combination hrs + r * (h.left he hf).det + s * h.det⟩

private theorem MarkoffEdge.coprime_right (h : MarkoffEdge i j k a b c d) : IsCoprime c d := by
  obtain ⟨r, s, hrs⟩ := h.mirror.coprime_left
  exact ⟨-r, s, by linear_combination hrs⟩

private theorem le_of_isCoprime {k n a b s t : ℤ} (h : IsCoprime a b) (hn : 0 < n)
    (h1 : k * s = n * a) (h2 : k * t = n * b) : k ≤ n := by
  obtain ⟨x, y, hxy⟩ := h
  exact Int.le_of_dvd hn ⟨x * s + y * t, by linear_combination -n * hxy - x * h1 - y * h2⟩

-- Integer points `(s, t)` in the cone over an edge, measured against the two ends of the edge.
private theorem outer_bound (N : ℕ) : ∀ {i j k a b c d : ℤ}, MarkoffEdge i j k a b c d →
    ∀ {s t m n : ℤ}, s * b - t * a = m → c * t - s * d = n → 0 ≤ m → 0 ≤ n → 0 < m + n →
      i * j * m * n ≤ N → k ^ 2 ≤ m ^ 2 + n ^ 2 + 3 * k * m * n := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro i j k a b c d h s t m n hm hn hm0 hn0 hmn hN
  have hi := h.i_pos
  have hj := h.j_pos
  have hk := h.k_pos
  have hs : k * s = n * a + m * c := by subst hm hn; linear_combination -s * h.det
  have ht : k * t = n * b + m * d := by subst hm hn; linear_combination -t * h.det
  rcases hm0.eq_or_lt with rfl | hm1
  · nlinarith [le_of_isCoprime (n := n) h.coprime_left (by omega) (hs.trans (by ring))
      (ht.trans (by ring))]
  rcases hn0.eq_or_lt with rfl | hn1
  · nlinarith [le_of_isCoprime h.coprime_right hm1 (hs.trans (by ring)) (ht.trans (by ring))]
  obtain ⟨e, he⟩ := h.num
  obtain ⟨f, hf⟩ := h.den
  have hl : k * (s * f - t * e) = i * m - j * n := by
    subst hm hn; linear_combination t * he - s * hf
  have hN0 : 0 < i * j * m * n := by positivity
  rcases le_or_gt (s * f - t * e) 0 with hle | hgt
  · have hrel : j * n = k * (e * t - s * f) + i * m := by linear_combination hl
    have hn' : 0 ≤ e * t - s * f := by linarith
    have h1 := ih (i * j * m * n - 1).toNat (by omega) (h.left he hf) hm rfl hm0 hn' (by omega) (by
        rw [show k * i * m * (e * t - s * f) = i * j * m * n - i ^ 2 * m ^ 2 by
          linear_combination -i * m * hrel, Int.toNat_of_nonneg (by omega)]
        linarith [(by positivity : 0 < i ^ 2 * m ^ 2)])
    generalize e * t - s * f = n' at *
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < j ^ 2)
    calc j ^ 2 * k ^ 2 ≤ k ^ 2 * (m ^ 2 + n' ^ 2 + 3 * j * m * n') + 2 * (i ^ 2 + j ^ 2) * m ^ 2 +
          2 * i * k * m * n' := by
          have : 0 ≤ 2 * (i ^ 2 + j ^ 2) * m ^ 2 + 2 * i * k * m * n' := by positivity
          linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg k)]
      _ = j ^ 2 * (m ^ 2 + n ^ 2 + 3 * k * m * n) := by
          linear_combination m ^ 2 * h.eq - (j * n + k * n' + i * m + 3 * j * k * m) * hrel
  · have hrel : i * m = k * (s * f - t * e) + j * n := by linear_combination -hl
    have h1 := ih (i * j * m * n - 1).toNat (by omega) (h.right he hf) rfl hn hgt.le hn0
      (by omega) (by
        rw [show j * k * (s * f - t * e) * n = i * j * m * n - j ^ 2 * n ^ 2 by
          linear_combination -j * n * hrel, Int.toNat_of_nonneg (by omega)]
        linarith [(by positivity : 0 < j ^ 2 * n ^ 2)])
    generalize s * f - t * e = m' at *
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < i ^ 2)
    calc i ^ 2 * k ^ 2 ≤ k ^ 2 * (m' ^ 2 + n ^ 2 + 3 * i * m' * n) + 2 * (i ^ 2 + j ^ 2) * n ^ 2 +
          2 * j * k * m' * n := by
          have : 0 ≤ 2 * (i ^ 2 + j ^ 2) * n ^ 2 + 2 * j * k * m' * n := by positivity
          linarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg k)]
      _ = i ^ 2 * (m ^ 2 + n ^ 2 + 3 * k * m * n) := by
          linear_combination n ^ 2 * h.eq - (i * m + k * m' + j * n + 3 * i * k * n) * hrel

-- The absolute value of the Markoff form is at least `i` on these points.
private theorem inner_bound (N : ℕ) : ∀ {i j k a b c d : ℤ}, MarkoffEdge i j k a b c d →
    ∀ {s t m n : ℤ}, s * b - t * a = m → c * t - s * d = n → 0 ≤ m → 0 ≤ n → 0 < m + n →
      i * j * m * n ≤ N → i * k ^ 2 ≤ |i * n ^ 2 - (3 * i * k - 2 * j) * m * n - i * m ^ 2| := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro i j k a b c d h s t m n hm hn hm0 hn0 hmn hN
  have hi := h.i_pos
  have hj := h.j_pos
  have hk := h.k_pos
  have hs : k * s = n * a + m * c := by subst hm hn; linear_combination -s * h.det
  have ht : k * t = n * b + m * d := by subst hm hn; linear_combination -t * h.det
  rcases hm0.eq_or_lt with rfl | hm1
  · have := le_of_isCoprime (n := n) h.coprime_left (by omega) (hs.trans (by ring))
      (ht.trans (by ring))
    rw [show i * n ^ 2 - (3 * i * k - 2 * j) * 0 * n - i * 0 ^ 2 = i * n ^ 2 by ring,
      abs_of_nonneg (by positivity)]
    gcongr
  rcases hn0.eq_or_lt with rfl | hn1
  · have := le_of_isCoprime h.coprime_right hm1 (hs.trans (by ring)) (ht.trans (by ring))
    rw [show i * 0 ^ 2 - (3 * i * k - 2 * j) * m * 0 - i * m ^ 2 = -(i * m ^ 2) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
    gcongr
  obtain ⟨e, he⟩ := h.num
  obtain ⟨f, hf⟩ := h.den
  have hl : k * (s * f - t * e) = i * m - j * n := by
    subst hm hn; linear_combination t * he - s * hf
  have hN0 : 0 < i * j * m * n := by positivity
  rcases le_or_gt (s * f - t * e) 0 with hle | hgt
  · have hrel : j * n = k * (e * t - s * f) + i * m := by linear_combination hl
    have hn' : 0 ≤ e * t - s * f := by linarith
    have h1 := ih (i * j * m * n - 1).toNat (by omega) (h.left he hf).mirror
      (show -s * f - t * -e = e * t - s * f by ring)
      (show -a * t - -s * b = m by linear_combination hm) hn' hm0 (by omega) (by
        rw [show i * k * (e * t - s * f) * m = i * j * m * n - i ^ 2 * m ^ 2 by
          linear_combination -i * m * hrel, Int.toNat_of_nonneg (by omega)]
        linarith [(by positivity : 0 < i ^ 2 * m ^ 2)])
    generalize e * t - s * f = n' at *
    have h2 : j ^ 2 * (i * n ^ 2 - (3 * i * k - 2 * j) * m * n - i * m ^ 2) =
        -(k ^ 2 * (i * m ^ 2 - (3 * i * j - 2 * k) * n' * m - i * n' ^ 2)) := by
      linear_combination (i * (j * n + k * n' + i * m) - (3 * i * k - 2 * j) * j * m) * hrel +
        (i * m ^ 2 + 2 * k * m * n') * h.eq
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < j ^ 2)
    calc j ^ 2 * (i * k ^ 2) = k ^ 2 * (i * j ^ 2) := by ring
      _ ≤ k ^ 2 * |i * m ^ 2 - (3 * i * j - 2 * k) * n' * m - i * n' ^ 2| := by gcongr
      _ = _ := by
        rw [← abs_of_pos (by positivity : 0 < j ^ 2), ← abs_mul, h2, abs_neg, abs_mul,
          abs_of_pos (by positivity : 0 < k ^ 2)]
  · have hrel : i * m = k * (s * f - t * e) + j * n := by linear_combination -hl
    have h1 := outer_bound _ (h.right he hf) rfl hn hgt.le hn0 (by omega) (Int.self_le_toNat _)
    generalize s * f - t * e = m' at *
    have h2 : i ^ 2 * (i * n ^ 2 - (3 * i * k - 2 * j) * m * n - i * m ^ 2) =
        -(k ^ 2 * (i * (m' ^ 2 + n ^ 2 + 3 * i * m' * n))) := by
      linear_combination (-i * (i * m + k * m' + j * n) - (3 * i * k - 2 * j) * i * n) * hrel +
        i * n ^ 2 * h.eq
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < i ^ 2)
    calc i ^ 2 * (i * k ^ 2) = k ^ 2 * (i * i ^ 2) := by ring
      _ ≤ k ^ 2 * (i * (m' ^ 2 + n ^ 2 + 3 * i * m' * n)) := by gcongr
      _ = _ := by
        rw [← abs_of_pos (by positivity : 0 < i ^ 2), ← abs_mul, h2, abs_neg,
          abs_of_nonneg (by positivity)]

end Minimum

/-! ### The Lagrange value of a periodic point -/

section Value

variable {ξ : ℝ} {i j k a b c d : ℤ}

private theorem LeftTurn.approximability_le {α β : ℝ} (h : LeftTurn α β ξ i j k a b c d)
    (hξ : Irrational ξ) (hG : markoffForm i j k a b c d ξ = 0) :
    nLagrangeApproximability 1 ξ ≤ ((markoffValue i : ℝ) : EReal) := by
  obtain ⟨Hi, -, Hk, Heq, Hdet⟩ := h.edge.cast
  have Hb : (0 : ℝ) < b := by exact_mod_cast h.b_pos
  have Hd : (0 : ℝ) < d := by exact_mod_cast h.d_pos
  obtain ⟨x, hx⟩ : ∃ x : ℝ, b * ξ - a = x := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, c - d * ξ = y := ⟨_, rfl⟩
  have hx0 : 0 < x := by linarith [h.left_lt]
  have hy0 : 0 < y := by linarith [h.right_gt]
  have hG' : i * y ^ 2 - (3 * i * k - 2 * j) * x * y - i * x ^ 2 = 0 := by
    rw [← hG, ← hx, ← hy, markoffForm]; ring
  let g : ℝ → ℝ := fun r => ((c - d * r) * y + (b * r - a) * x) / (k * x * y)
  have hgξ : g ξ = markoffValue i := by
    have h0 : g ξ = (y * y + x * x) / (k * x * y) := by simp only [g]; rw [hx, hy]
    rw [h0]
    refine (pow_left_inj₀ (by positivity) (markoffValue_pos h.edge.i_pos).le two_ne_zero).mp ?_
    rw [markoffValue_sq h.edge.i_pos]
    field_simp
    linear_combination (i * y ^ 2 + (3 * i * k - 2 * j) * x * y - i * x ^ 2) * hG' +
      4 * x ^ 2 * y ^ 2 * Heq
  have hR : Tendsto (fun r : ℚ ↦ (r : ℝ)) (comap ((↑) : ℚ → ℝ) (𝓝[≠] ξ)) (𝓝 ξ) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  have hg : Tendsto g (𝓝 ξ) (𝓝 (markoffValue i)) := by
    rw [← hgξ]; exact (by fun_prop : Continuous g).tendsto ξ
  rw [nLagrangeApproximability_one]
  refine (limsup_le_iff).mpr fun z hz => ?_
  have h1 : a / b < ξ := by rw [div_lt_iff₀ Hb]; linarith
  have h2 : ξ < c / d := by rw [lt_div_iff₀ Hd]; linarith
  filter_upwards [(EReal.tendsto_coe.mpr (hg.comp hR)).eventually_lt_const hz,
    hR.eventually_const_lt h1, hR.eventually_lt_const h2] with q hq1 hq2 hq3
  refine lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ?_) hq1
  have Ht : (0 : ℝ) < q.den := by exact_mod_cast q.pos
  have hs : (q.num : ℝ) = q * q.den := by exact_mod_cast q.mul_den_eq_num.symm
  have hm : (0 : ℝ) < q.num * b - q.den * a := by
    rw [div_lt_iff₀ Hb] at hq2; rw [hs]; nlinarith
  have hn : (0 : ℝ) < c * q.den - q.num * d := by
    rw [lt_div_iff₀ Hd] at hq3; rw [hs]; nlinarith
  have hm' : 0 < q.num * b - q.den * a := by exact_mod_cast hm
  have hn' : 0 < c * q.den - q.num * d := by exact_mod_cast hn
  have hF : (i : ℝ) * k ^ 2 ≤ |i * (c * q.den - q.num * d : ℝ) ^ 2 -
      (3 * i * k - 2 * j) * (q.num * b - q.den * a) * (c * q.den - q.num * d) -
        i * (q.num * b - q.den * a) ^ 2| := by
    exact_mod_cast inner_bound _ h.edge rfl rfl hm'.le hn'.le (by omega) (Int.self_le_toNat _)
  have hlin : (k : ℝ) * (q.num - q.den * ξ) =
      (q.num * b - q.den * a) * y - (c * q.den - q.num * d) * x := by
    rw [← hx, ← hy]; linear_combination -(q.num - q.den * ξ) * Hdet
  have hdist : (q.den : ℝ) * |(q : ℝ) - ξ| = |(q.num : ℝ) - q.den * ξ| := by
    rw [hs, ← abs_of_pos Ht, ← abs_mul, abs_of_pos Ht]; congr 1; ring
  have hval : (c - d * (q : ℝ)) * y + (b * q - a) * x =
      ((c * q.den - q.num * d) * y + (q.num * b - q.den * a) * x) / q.den := by
    rw [hs]; field_simp
  simp only [g, Function.comp_apply]
  rw [hval]
  generalize (q.num : ℝ) * b - q.den * a = m at *
  generalize (c : ℝ) * q.den - q.num * d = n at *
  have hfac : x * y * |i * n ^ 2 - (3 * i * k - 2 * j) * m * n - i * m ^ 2| =
      i * (k * |(q.num : ℝ) - q.den * ξ|) * (n * y + m * x) := by
    have h3 : x * y * (i * n ^ 2 - (3 * i * k - 2 * j) * m * n - i * m ^ 2) =
        -(i * (k * (q.num - q.den * ξ)) * (n * y + m * x)) := by
      rw [hlin]; linear_combination m * n * hG'
    rw [← abs_of_pos (mul_pos hx0 hy0), ← abs_mul, h3, abs_neg, abs_mul, abs_mul, abs_mul,
      abs_of_pos Hi, abs_of_pos Hk, abs_of_pos (by positivity : 0 < n * y + m * x)]
  have hmain : k * x * y ≤ |(q.num : ℝ) - q.den * ξ| * (n * y + m * x) := by
    have h3 := mul_le_mul_of_nonneg_left hF (mul_pos hx0 hy0).le
    rw [hfac] at h3
    exact le_of_mul_le_mul_left (by linarith) (mul_pos Hi Hk)
  have hpos : 0 < |(q : ℝ) - ξ| := abs_pos.mpr (sub_ne_zero.mpr (hξ.ne_rat q).symm)
  rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 1 * (q.den * (k * x * y)) = q.den * (k * x * y) := one_mul _
    _ ≤ q.den * (|(q.num : ℝ) - q.den * ξ| * (n * y + m * x)) := by gcongr
    _ = _ := by rw [← hdist]; ring

private theorem Periodic.approximability_eq (h : Periodic ξ i j k) (hξ : Irrational ξ)
    (hj : j ≤ i) (hk : k ≤ i) :
    nLagrangeApproximability 1 ξ = ((markoffValue i : ℝ) : EReal) := by
  refine le_antisymm ?_ ((h.frequent hξ hj hk).le_approximability hξ hj hk)
  obtain ⟨α, β, a, b, c, d, h, hG⟩ := h
  exact h.approximability_le hξ hG

end Value

/-! ### The primitive form of a periodic point -/

section Forms

variable {i j k a b c d : ℤ}

private theorem MarkoffEdge.exists_sq_quotients (h : MarkoffEdge i j k a b c d) :
    ∃ A B C : ℤ, k * A = b ^ 2 + d ^ 2 ∧ k * B = a * b + c * d ∧ k * C = a ^ 2 + c ^ 2 := by
  obtain ⟨e, he⟩ := h.num
  obtain ⟨f, hf⟩ := h.den
  obtain ⟨e', he'⟩ := h.num'
  obtain ⟨f', hf'⟩ := h.den'
  obtain ⟨A, hA⟩ : k ∣ b ^ 2 + d ^ 2 :=
    h.ki.dvd_of_dvd_mul_left ⟨b * f + d * f', by linear_combination b * hf + d * hf'⟩
  obtain ⟨B, hB⟩ : k ∣ a * b + c * d :=
    h.ki.dvd_of_dvd_mul_left ⟨a * f + c * f' + j, by
      linear_combination a * hf + c * hf' + j * h.det⟩
  obtain ⟨C, hC⟩ : k ∣ a ^ 2 + c ^ 2 :=
    h.ki.dvd_of_dvd_mul_left ⟨a * e + c * e', by linear_combination a * he + c * he'⟩
  exact ⟨A, B, C, hA.symm, hB.symm, hC.symm⟩

-- The coefficients of `markoffForm` as a polynomial in `ξ` are divisible by `k ^ 2`.
private theorem MarkoffEdge.exists_form (h : MarkoffEdge i j k a b c d) :
    ∃ g₀ g₁ g₂ : ℤ, k ^ 2 * g₀ = i * d ^ 2 + (3 * i * k - 2 * j) * b * d - i * b ^ 2 ∧
      k ^ 2 * g₁ = 2 * i * a * b - 2 * i * c * d - (3 * i * k - 2 * j) * (b * c + a * d) ∧
      k ^ 2 * g₂ = i * c ^ 2 + (3 * i * k - 2 * j) * a * c - i * a ^ 2 := by
  obtain ⟨e, he⟩ := h.num
  obtain ⟨f, hf⟩ := h.den
  obtain ⟨A₀, B₀, C₀, hA₀, hB₀, hC₀⟩ := h.exists_sq_quotients
  obtain ⟨A₁, B₁, C₁, hA₁, hB₁, hC₁⟩ := (h.left he hf).exists_sq_quotients
  have hA₁' : j * (k ^ 2 * A₁) = k ^ 2 * b ^ 2 + (i * b + j * d) ^ 2 := by
    rw [hf]; linear_combination k ^ 2 * hA₁
  have hB₁' : j * (k ^ 2 * B₁) = k ^ 2 * (a * b) + (i * a + j * c) * (i * b + j * d) := by
    rw [he, hf]; linear_combination k ^ 2 * hB₁
  have hC₁' : j * (k ^ 2 * C₁) = k ^ 2 * a ^ 2 + (i * a + j * c) ^ 2 := by
    rw [he]; linear_combination k ^ 2 * hC₁
  refine ⟨A₁ * B₀ - A₀ * B₁, A₀ * C₁ - A₁ * C₀, B₁ * C₀ - B₀ * C₁, ?_, ?_, ?_⟩ <;>
    apply mul_left_cancel₀ (mul_ne_zero h.j_pos.ne' h.k_pos.ne')
  · linear_combination k * B₀ * hA₁' + (k ^ 2 * b ^ 2 + (i * b + j * d) ^ 2) * hB₀ -
      k * A₀ * hB₁' - (k ^ 2 * (a * b) + (i * a + j * c) * (i * b + j * d)) * hA₀ +
      (k ^ 2 * b * d + (i * b + j * d) * (i * d - j * b)) * h.det + k * b * d * h.eq
  · linear_combination k * A₀ * hC₁' + (k ^ 2 * a ^ 2 + (i * a + j * c) ^ 2) * hA₀ -
      k * C₀ * hA₁' - (k ^ 2 * b ^ 2 + (i * b + j * d) ^ 2) * hC₀ +
      ((j ^ 2 - k ^ 2 - i ^ 2) * (b * c + a * d) + 2 * i * j * (a * b - c * d)) * h.det -
      k * (b * c + a * d) * h.eq
  · linear_combination k * C₀ * hB₁' + (k ^ 2 * (a * b) + (i * a + j * c) * (i * b + j * d)) * hC₀ -
      k * B₀ * hC₁' - (k ^ 2 * a ^ 2 + (i * a + j * c) ^ 2) * hB₀ +
      (k ^ 2 * a * c + (i * a + j * c) * (i * c - j * a)) * h.det + k * a * c * h.eq

-- The discriminant of the quadratic order attached to the Markoff number `i`.
private def orderDisc (i : ℤ) : ℤ := if i % 2 = 1 then 9 * i ^ 2 - 4 else (9 * i ^ 2 - 4) / 4

private theorem exists_sq_mul_orderDisc (i : ℤ) :
    ∃ t : ℤ, t ≠ 0 ∧ t ^ 2 * orderDisc i = 9 * i ^ 2 - 4 := by
  unfold orderDisc
  by_cases hi : i % 2 = 1
  · exact ⟨1, one_ne_zero, by rw [ite_eq_left hi]; ring⟩
  · obtain ⟨l, hl⟩ : ∃ l, i = 2 * l := ⟨i / 2, by omega⟩
    refine ⟨2, two_ne_zero, ?_⟩
    rw [ite_eq_right hi, show 9 * i ^ 2 - 4 = 4 * (9 * l ^ 2 - 1) by rw [hl]; ring,
      Int.mul_ediv_cancel_left _ (by norm_num)]
    norm_num

private theorem orderDisc_ne_zero (hi : 0 < i) : orderDisc i ≠ 0 := by
  obtain ⟨t, -, ht⟩ := exists_sq_mul_orderDisc i
  rintro h0
  rw [h0, mul_zero] at ht
  nlinarith

-- A primitive form of discriminant `orderDisc i` with the same roots as `markoffForm`.
private theorem MarkoffEdge.exists_primitive_form (h : MarkoffEdge i j k a b c d) :
    ∃ h₀ h₁ h₂ r₀ r₁ r₂ : ℤ, h₁ ^ 2 - 4 * h₀ * h₂ = orderDisc i ∧
      r₀ * h₀ + r₁ * h₁ + r₂ * h₂ = 1 ∧
      ∀ ξ : ℝ, markoffForm i j k a b c d ξ = 0 → (h₀ : ℝ) * ξ ^ 2 + h₁ * ξ + h₂ = 0 := by
  obtain ⟨g₀, g₁, g₂, hg₀, hg₁, hg₂⟩ := h.exists_form
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 h.k_pos.ne'
  have hdisc : g₁ ^ 2 - 4 * g₀ * g₂ = 9 * i ^ 2 - 4 := by
    apply mul_left_cancel₀ (mul_ne_zero hk2 hk2)
    calc k ^ 2 * k ^ 2 * (g₁ ^ 2 - 4 * g₀ * g₂) =
          (k ^ 2 * g₁) ^ 2 - 4 * (k ^ 2 * g₀) * (k ^ 2 * g₂) := by ring
      _ = ((3 * i * k - 2 * j) ^ 2 + 4 * i ^ 2) * (b * c - a * d) ^ 2 := by
        rw [hg₀, hg₁, hg₂]; ring
      _ = _ := by rw [h.det]; linear_combination 4 * k ^ 2 * h.eq
  have hu : g₀ * a ^ 2 + g₁ * (a * b) + g₂ * b ^ 2 = i := by
    apply mul_left_cancel₀ hk2
    linear_combination a ^ 2 * hg₀ + a * b * hg₁ + b ^ 2 * hg₂ + i * (b * c - a * d + k) * h.det
  have hv : g₀ * c ^ 2 + g₁ * (c * d) + g₂ * d ^ 2 = -i := by
    apply mul_left_cancel₀ hk2
    linear_combination c ^ 2 * hg₀ + c * d * hg₁ + d ^ 2 * hg₂ - i * (b * c - a * d + k) * h.det
  have huv : 2 * g₀ * (a * c) + g₁ * (b * c + a * d) + 2 * g₂ * (b * d) = 2 * j - 3 * i * k := by
    apply mul_left_cancel₀ hk2
    linear_combination 2 * a * c * hg₀ + (b * c + a * d) * hg₁ + 2 * b * d * hg₂ -
      (3 * i * k - 2 * j) * (b * c - a * d + k) * h.det
  have hform (ξ : ℝ) (hξ : markoffForm i j k a b c d ξ = 0) :
      (g₀ : ℝ) * ξ ^ 2 + g₁ * ξ + g₂ = 0 := by
    have hg₀' : (k : ℝ) ^ 2 * g₀ = i * d ^ 2 + (3 * i * k - 2 * j) * b * d - i * b ^ 2 := by
      exact_mod_cast hg₀
    have hg₁' : (k : ℝ) ^ 2 * g₁ =
        2 * i * a * b - 2 * i * c * d - (3 * i * k - 2 * j) * (b * c + a * d) := by
      exact_mod_cast hg₁
    have hg₂' : (k : ℝ) ^ 2 * g₂ = i * c ^ 2 + (3 * i * k - 2 * j) * a * c - i * a ^ 2 := by
      exact_mod_cast hg₂
    refine (mul_eq_zero.mp ?_).resolve_left (by exact_mod_cast hk2 : (k : ℝ) ^ 2 ≠ 0)
    rw [← hξ, markoffForm]
    linear_combination ξ ^ 2 * hg₀' + ξ * hg₁' + hg₂'
  obtain ⟨r, s, hrs⟩ := h.ij
  obtain ⟨r₀, r₁, r₂, hr⟩ : ∃ r₀ r₁ r₂ : ℤ, r₀ * g₀ + r₁ * g₁ + r₂ * g₂ = 2 :=
    ⟨(2 * r + 3 * k * s) * a ^ 2 + 2 * s * (a * c),
      (2 * r + 3 * k * s) * (a * b) + s * (b * c + a * d),
      (2 * r + 3 * k * s) * b ^ 2 + 2 * s * (b * d), by
        linear_combination (2 * r + 3 * k * s) * hu + s * huv + 2 * hrs⟩
  unfold orderDisc
  by_cases hi : i % 2 = 1
  · rw [ite_eq_left hi]
    obtain ⟨l, hl⟩ : ∃ l, i = 2 * l + 1 := ⟨i / 2, by omega⟩
    exact ⟨g₀, g₁, g₂, a ^ 2 - l * r₀, a * b - l * r₁, b ^ 2 - l * r₂, hdisc,
      by linear_combination hu - l * hr + hl, hform⟩
  · rw [ite_eq_right hi]
    obtain ⟨l, hl⟩ : ∃ l, i = 2 * l := ⟨i / 2, by omega⟩
    have hie : Even i := ⟨l, by omega⟩
    have hko : ¬ Even k := by
      rintro ⟨m, hm⟩
      obtain ⟨x, y, hxy⟩ := h.ki
      have : 2 * (x * m + y * l) = 1 := by rw [← hxy, hl, hm]; ring
      omega
    have hg₁e : Even g₁ := by
      refine (Int.even_pow.mp (?_ : Even (g₁ ^ 2))).1
      exact ⟨18 * l ^ 2 - 2 + 2 * g₀ * g₂, by rw [hl] at hdisc; linarith⟩
    have hu' : Even (g₀ * a ^ 2 + g₁ * (a * b) + g₂ * b ^ 2) := hu ▸ hie
    have hv' : Even (g₀ * c ^ 2 + g₁ * (c * d) + g₂ * d ^ 2) := hv ▸ hie.neg
    have hdet : ¬ Even (b * c - a * d) := h.det ▸ hko
    have h02 : Even g₀ ∧ Even g₂ := by
      simp only [Int.even_add, Int.even_sub, Int.even_mul, Int.even_pow, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, and_true, hg₁e, true_or, iff_true] at hu' hv' hdet
      tauto
    obtain ⟨⟨h₀, hh₀⟩, ⟨h₂, hh₂⟩⟩ := h02
    obtain ⟨h₁, hh₁⟩ := hg₁e
    subst hh₀ hh₁ hh₂
    refine ⟨h₀, h₁, h₂, r₀, r₁, r₂, ?_, by linarith, fun ξ hξ => ?_⟩
    · rw [← hdisc]
      exact (Int.ediv_eq_of_eq_mul_right (by norm_num) (by ring)).symm
    · have := hform ξ hξ
      push_cast at this
      linarith

end Forms

/-! ### Unimodular equivalence of periodic points of one type -/

section Equivalence

variable {ξ : ℝ} {i j k : ℤ}

-- One step further along the path, seen in the mirror image.
private theorem Periodic.swap (h : Periodic ξ i j k) : Periodic (-ξ) i k j := by
  obtain ⟨α, β, a, b, c, d, h, hG⟩ := h
  obtain ⟨e, f, he, hf, hf0, hhigh, hlw, hw⟩ := h.exists_vertex
  obtain ⟨-, Hj, Hk, Heq, -⟩ := h.edge.cast
  have h1 := h.left_lt
  have h3 := h.turn
  have h2 := h.right_gt
  unfold markoffForm at hG
  have hturn : i * ((e : ℝ) - f * ξ) + k * (a - b * ξ) < 0 := by
    have h4 : k * (((c : ℝ) - d * ξ) * (i * (e - f * ξ) + k * (a - b * ξ))) =
        j * ((a - b * ξ) * (i * (a - b * ξ) + j * (c - d * ξ))) := by
      linear_combination i * ((c : ℝ) - d * ξ) * hlw + j * hG + (a - b * ξ) * (c - d * ξ) * Heq
    have h5 := mul_neg_of_pos_of_neg Hj (mul_neg_of_neg_of_pos h1 h3)
    rw [← h4] at h5
    by_contra! h6
    exact absurd h5 (not_lt.mpr (by positivity))
  have hL : LeftTurn (-β) (-α) (-ξ) i k j (-e) f (-a) b := by
    refine ⟨(h.edge.left he hf).mirror, hf0, h.b_pos, ?_, ?_, ?_, ?_, ?_⟩ <;> push_cast <;>
      linarith [h.low]
  refine ⟨_, _, _, _, _, _, hL, (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 Hk.ne')⟩
  unfold markoffForm
  push_cast
  linear_combination ((3 * i * j - 2 * k) * k * (a - b * ξ) -
    i * (k * (e - f * ξ) + i * (a - b * ξ) + j * (c - d * ξ))) * hlw - j ^ 2 * hG -
      (i * (a - b * ξ) ^ 2 + 2 * j * (a - b * ξ) * (c - d * ξ)) * Heq

private theorem cross_dvd {x y x' y' : ℤ} (hki : IsCoprime k i) (h : k ∣ i * y - j * x)
    (h' : k ∣ i * y' - j * x') : k ∣ y' * x - x' * y := by
  refine hki.dvd_of_dvd_mul_left ?_
  have := dvd_sub (dvd_mul_of_dvd_right h' x) (dvd_mul_of_dvd_right h x')
  convert this using 1; ring

private theorem root_ratio {i B x y x' y' : ℝ} (hi : 0 < i) (hx : 0 < x) (hy : 0 < y)
    (hx' : 0 < x') (hy' : 0 < y') (h : i * y ^ 2 - B * x * y - i * x ^ 2 = 0)
    (h' : i * y' ^ 2 - B * x' * y' - i * x' ^ 2 = 0) : x * y' = x' * y := by
  have h1 : (y * x' - y' * x) * (i * y * y' * x + i * x ^ 2 * x') = 0 := by
    linear_combination y * x' ^ 2 * h - x * y * x * h' + (y * x' - y' * x) * (-x') * h
  have h2 : 0 < i * y * y' * x + i * x ^ 2 * x' := by positivity
  linarith [(mul_eq_zero.mp h1).resolve_right h2.ne']

-- Two points of the same type are unimodularly equivalent.
private theorem Periodic.equiv {ξ' : ℝ} (h : Periodic ξ i j k) (h' : Periodic ξ' i j k) :
    ∃ A B C E : ℤ, A * E - B * C = 1 ∧ ξ' * (C * ξ + E) = A * ξ + B := by
  obtain ⟨_, _, a, b, c, d, h, hG⟩ := h
  obtain ⟨_, _, a', b', c', d', h', hG'⟩ := h'
  obtain ⟨A, hA⟩ := cross_dvd h.edge.ki h.edge.den' h'.edge.num'
  obtain ⟨B, hB⟩ := cross_dvd h.edge.ki h.edge.num' h'.edge.num'
  obtain ⟨C, hC⟩ := cross_dvd h.edge.ki h.edge.den' h'.edge.den'
  obtain ⟨E, hE⟩ := cross_dvd h.edge.ki h.edge.num' h'.edge.den'
  have hk := h.edge.k_pos.ne'
  have Hi0 : (0 : ℝ) < i := by exact_mod_cast h.edge.i_pos
  have Hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  refine ⟨A, -B, C, -E, ?_, ?_⟩
  · apply mul_left_cancel₀ (mul_ne_zero hk hk)
    linear_combination (d' * a - b' * c) * hA + k * A * hE - (d' * b - b' * d) * hB -
      k * B * hC + (b * c - a * d) * h'.edge.det + k * h.edge.det
  · have hr := root_ratio (B := 3 * i * k - 2 * j) (x := b * ξ - a) (y := c - d * ξ)
      (x' := b' * ξ' - a') (y' := c' - d' * ξ') Hi0 (by linarith [h.left_lt]) h.right_gt
      (by linarith [h'.left_lt]) h'.right_gt (by rw [← hG, markoffForm]; ring)
      (by rw [← hG', markoffForm]; ring)
    have HA : (c' : ℝ) * b - a' * d = k * A := by exact_mod_cast hA
    have HB : (c' : ℝ) * a - a' * c = k * B := by exact_mod_cast hB
    have HC : (d' : ℝ) * b - b' * d = k * C := by exact_mod_cast hC
    have HE : (d' : ℝ) * a - b' * c = k * E := by exact_mod_cast hE
    apply mul_left_cancel₀ Hk0
    push_cast
    linear_combination -hr + ξ * HA - HB - ξ' * ξ * HC + ξ' * HE

private theorem Periodic.markoff (h : Periodic ξ i j k) :
    0 < i ∧ 0 < j ∧ 0 < k ∧ i ^ 2 + j ^ 2 + k ^ 2 = 3 * i * j * k := by
  obtain ⟨_, _, a, b, c, d, h, _⟩ := h
  exact ⟨h.edge.i_pos, h.edge.j_pos, h.edge.k_pos, h.edge.eq⟩

private theorem exists_sorted_of_lt_three (hξ : Irrational ξ)
    (h : nLagrangeApproximability 1 ξ < ((3 : ℝ) : EReal)) :
    ∃ (η : ℝ) (x y z : ℕ), (η = ξ ∨ η = -ξ) ∧ 0 < x ∧ x ≤ y ∧ y ≤ z ∧
      x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z ∧ Periodic η z x y ∧
      nLagrangeApproximability 1 ξ = ((markoffValue z : ℝ) : EReal) := by
  obtain ⟨η, i, j, k, hη, hj, hk, hper⟩ := exists_periodic_of_lt_three hξ h
  wlog hjk : j ≤ k generalizing η j k
  · refine this (-η) k j ?_ hk hj hper.swap (le_of_not_ge hjk)
    rcases hη with rfl | rfl
    exacts [Or.inr rfl, Or.inl (neg_neg _)]
  obtain ⟨hηi, hval⟩ := irrational_of_eq_or_eq_neg hξ hη
  obtain ⟨hi0, hj0, hk0, heq⟩ := hper.markoff
  lift i to ℕ using hi0.le
  lift j to ℕ using hj0.le
  lift k to ℕ using hk0.le
  refine ⟨η, j, k, i, hη, by exact_mod_cast hj0, by exact_mod_cast hjk, by exact_mod_cast hk, ?_,
    hper, hval ▸ hper.approximability_eq hηi hj hk⟩
  have : (j : ℤ) ^ 2 + k ^ 2 + i ^ 2 = 3 * j * k * i := by linear_combination heq
  exact_mod_cast this

end Equivalence

/-! ### Norms from the quadratic order -/

section Norms

variable {ξ : ℝ}

-- Integer quadratic equations with a common irrational root are proportional.
private theorem quadratic_proportional (hξ : Irrational ξ) {a b c a' b' c' : ℤ}
    (h : (a : ℝ) * ξ ^ 2 + b * ξ + c = 0) (h' : (a' : ℝ) * ξ ^ 2 + b' * ξ + c' = 0) :
    a * b' = a' * b ∧ a * c' = a' * c := by
  have h1 : ((a' * c - a * c' : ℤ) : ℝ) - ((a * b' - a' * b : ℤ) : ℝ) * ξ = 0 := by
    push_cast; linear_combination a' * h - a * h'
  have h2 : a * b' - a' * b = 0 := by
    by_contra h3
    exact linear_ne_zero hξ _ h3 h1
  rw [h2] at h1
  have h3 : a' * c - a * c' = 0 := by
    have : ((a' * c - a * c' : ℤ) : ℝ) = 0 := by simpa using h1
    exact_mod_cast this
  constructor <;> linarith

private theorem exists_quarter (h₀ h₁ h₂ : ℤ) :
    ∃ m : ℤ, (h₁ ^ 2 - 4 * h₀ * h₂) ^ 2 - (h₁ ^ 2 - 4 * h₀ * h₂) = 4 * m := by
  obtain ⟨l, hl | hl⟩ := Int.even_or_odd' h₁
  · exact ⟨(l ^ 2 - h₀ * h₂) * (4 * (l ^ 2 - h₀ * h₂) - 1), by rw [hl]; ring⟩
  · exact ⟨(4 * (l ^ 2 + l - h₀ * h₂) + 1) * (l ^ 2 + l - h₀ * h₂), by rw [hl]; ring⟩

private theorem exists_half (h₀ h₁ h₂ : ℤ) :
    ∃ e : ℤ, h₁ ^ 2 - 4 * h₀ * h₂ + h₁ = 2 * e := by
  obtain ⟨l, hl | hl⟩ := Int.even_or_odd' h₁
  · exact ⟨2 * l ^ 2 - 2 * h₀ * h₂ + l, by rw [hl]; ring⟩
  · exact ⟨2 * l ^ 2 + 2 * l - 2 * h₀ * h₂ + l + 1, by rw [hl]; ring⟩

private theorem lead_ne_zero (hξ : Irrational ξ) {h₀ h₁ h₂ : ℤ}
    (hh : (h₀ : ℝ) * ξ ^ 2 + h₁ * ξ + h₂ = 0) (hdisc : h₁ ^ 2 - 4 * h₀ * h₂ ≠ 0) : h₀ ≠ 0 := by
  rintro rfl
  have h1 : h₁ ≠ 0 := by rintro rfl; simp at hdisc
  apply linear_ne_zero hξ (-h₂) h1
  push_cast at hh ⊢; linear_combination -hh

-- An equivalence of `ξ` with `p * ξ` gives an element of norm `p` or `-p`.
private theorem exists_norm_of_equiv (hξ : Irrational ξ) {p : ℤ} {h₀ h₁ h₂ r₀ r₁ r₂ : ℤ}
    (hr : r₀ * h₀ + r₁ * h₁ + r₂ * h₂ = 1) (hdisc : h₁ ^ 2 - 4 * h₀ * h₂ ≠ 0)
    (hh : (h₀ : ℝ) * ξ ^ 2 + h₁ * ξ + h₂ = 0)
    {A B C E : ℤ} (heq : (p : ℝ) * ξ * (C * ξ + E) = A * ξ + B) :
    ∃ u v : ℤ, u ^ 2 + (h₁ ^ 2 - 4 * h₀ * h₂) * u * v +
      ((h₁ ^ 2 - 4 * h₀ * h₂) ^ 2 - (h₁ ^ 2 - 4 * h₀ * h₂)) / 4 * v ^ 2 = p * (A * E - B * C) := by
  have heq' : ((p * C : ℤ) : ℝ) * ξ ^ 2 + ((p * E - A : ℤ) : ℝ) * ξ + ((-B : ℤ) : ℝ) = 0 := by
    push_cast; linear_combination heq
  obtain ⟨h1, h2⟩ := quadratic_proportional hξ hh heq'
  have hh0 := lead_ne_zero hξ hh hdisc
  obtain ⟨V, hV⟩ : ∃ V : ℤ, V = r₀ * (p * C) + r₁ * (p * E - A) + r₂ * -B := ⟨_, rfl⟩
  have hV0 : V * h₀ = p * C := by
    rw [hV]; linear_combination r₁ * h1 + r₂ * h2 + p * C * hr
  have hV1 : V * h₁ = p * E - A := by
    apply mul_left_cancel₀ hh0; linear_combination h₁ * hV0 - h1
  have hV2 : V * h₂ = -B := by
    apply mul_left_cancel₀ hh0; linear_combination h₂ * hV0 - h2
  obtain ⟨m, hm⟩ := exists_quarter h₀ h₁ h₂
  obtain ⟨e, he⟩ := exists_half h₀ h₁ h₂
  refine ⟨p * E - V * e, V, ?_⟩
  rw [hm, Int.mul_ediv_cancel_left _ (by norm_num : (4 : ℤ) ≠ 0)]
  apply mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0)
  linear_combination -V ^ 2 * hm + (V * (4 * p * E - V * (2 * e + (h₁ ^ 2 - 4 * h₀ * h₂) + h₁)) +
    2 * (h₁ ^ 2 - 4 * h₀ * h₂) * V ^ 2) * he - 4 * p * E * hV1 + 4 * V * h₂ * hV0 + 4 * p * C * hV2

private theorem den_ne_zero (hξ : Irrational ξ) {a b c d : ℤ} (h : a * d - b * c ≠ 0) :
    (c : ℝ) * ξ + d ≠ 0 := by
  intro h0
  by_cases hc : c = 0
  · have : (d : ℝ) = 0 := by simpa [hc] using h0
    have : d = 0 := by exact_mod_cast this
    simp [hc, this] at h
  · exact linear_ne_zero hξ d (neg_ne_zero.mpr hc) (by push_cast; linarith)

-- An element of norm `p` or `-p` gives a point `ζ` with `ζ` and `p * ζ` both equivalent to `ξ`.
private theorem exists_scaled_of_norm (hξ : Irrational ξ) {p : ℕ} (hp : p.Prime) {h₀ h₁ h₂ : ℤ}
    (hh : (h₀ : ℝ) * ξ ^ 2 + h₁ * ξ + h₂ = 0) {u v : ℤ}
    (huv : |u ^ 2 + (h₁ ^ 2 - 4 * h₀ * h₂) * u * v +
      ((h₁ ^ 2 - 4 * h₀ * h₂) ^ 2 - (h₁ ^ 2 - 4 * h₀ * h₂)) / 4 * v ^ 2| = (p : ℤ)) :
    ∃ ζ : ℝ, Irrational ζ ∧ nLagrangeApproximability 1 ζ = nLagrangeApproximability 1 ξ ∧
      nLagrangeApproximability 1 (p * ζ) = nLagrangeApproximability 1 ξ := by
  obtain ⟨m, hm⟩ := exists_quarter h₀ h₁ h₂
  obtain ⟨e, he⟩ := exists_half h₀ h₁ h₂
  rw [hm, Int.mul_ediv_cancel_left _ (by norm_num : (4 : ℤ) ≠ 0)] at huv
  obtain ⟨a, ha⟩ : ∃ a, a = u + v * e - v * h₁ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = -(v * h₂) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = v * h₀ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = u + v * e := ⟨_, rfl⟩
  have hdet : a * d - b * c = u ^ 2 + (h₁ ^ 2 - 4 * h₀ * h₂) * u * v + m * v ^ 2 := by
    apply mul_left_cancel₀ (by norm_num : (4 : ℤ) ≠ 0)
    rw [ha, hb, hc, hd]
    linear_combination v ^ 2 * hm - (v * (4 * u + v * (2 * e + (h₁ ^ 2 - 4 * h₀ * h₂) + h₁)) -
      2 * v ^ 2 * h₁) * he
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨σ, hσ, hdet'⟩ : ∃ σ : ℤ, |σ| = 1 ∧ a * d - b * c = σ * p := by
    rw [hdet]
    rcases abs_eq (by positivity : (0 : ℤ) ≤ p) |>.mp huv with h | h
    · exact ⟨1, by simp, by rw [h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [h, neg_one_mul]⟩
  have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
  have hfix : ((c : ℝ) * ξ + d) * ξ = a * ξ + b := by
    rw [ha, hb, hc, hd]; push_cast; linear_combination v * hh
  have hgcd : Int.gcd c d ∣ p := by
    have h1 : (Int.gcd c d : ℤ) ∣ σ * p := by
      rw [← hdet']
      exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) a)
        (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) b)
    have h2 : (Int.gcd c d : ℤ) ∣ |σ * p| := (dvd_abs _ _).mpr h1
    rw [abs_mul, hσ, one_mul, Nat.abs_cast] at h2
    exact_mod_cast h2
  rcases (Nat.dvd_prime hp).mp hgcd with hg | hg
  · obtain ⟨r, s, hrs⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hg
    have hcd := den_ne_zero hξ (hdet' ▸ mul_ne_zero hσ0 hp0)
    have hrs' : (r : ℝ) * c + s * d = 1 := by exact_mod_cast hrs
    have hdet'' : (a : ℝ) * d - b * c = σ * p := by exact_mod_cast hdet'
    have hσ' : (σ : ℝ) * σ = 1 := by
      have : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
      exact_mod_cast this
    have hmul : (p : ℝ) * ((s * ξ + (-r : ℤ)) / (c * ξ + d)) =
        (σ * ξ + ((-(σ * (a * r + b * s)) : ℤ) : ℝ)) / ((0 : ℤ) * ξ + (1 : ℤ)) := by
      push_cast
      rw [zero_mul, zero_add, div_one, ← mul_div_assoc, div_eq_iff hcd]
      linear_combination -(s * ξ - r) * p * hσ' - (s * ξ - r) * σ * hdet'' - σ * hfix +
        (σ * (a * ξ + b)) * hrs'
    have hσ1 : |σ * 1 - (-(σ * (a * r + b * s))) * 0| = 1 := by simpa using hσ
    refine ⟨(s * ξ + (-r : ℤ)) / (c * ξ + d), ?_, ?_, ?_⟩
    · have h1 : Irrational ((p : ℝ) * ((s * ξ + (-r : ℤ)) / (c * ξ + d))) := by
        rw [hmul]
        simpa using (hξ.intCast_mul hσ0).add_intCast (-(σ * (a * r + b * s)))
      exact (irrational_natCast_mul_iff.mp h1).2
    · exact lagrange_value_unimodular hξ s (-r) c d
        (by rw [show s * d - -r * c = 1 by linear_combination hrs, abs_one])
    · rw [hmul]
      exact lagrange_value_unimodular hξ σ (-(σ * (a * r + b * s))) 0 1 hσ1
  · obtain ⟨c', hc'⟩ : (p : ℤ) ∣ c := hg ▸ Int.gcd_dvd_left c d
    obtain ⟨d', hd'⟩ : (p : ℤ) ∣ d := hg ▸ Int.gcd_dvd_right c d
    have hdet1 : a * d' - b * c' = σ := by
      apply mul_left_cancel₀ hp0
      rw [hc', hd'] at hdet'; linear_combination hdet'
    have hcd := den_ne_zero hξ (hdet1.symm ▸ hσ0)
    refine ⟨ξ, hξ, rfl, ?_⟩
    have : (p : ℝ) * ξ = (a * ξ + b) / (c' * ξ + d') := by
      rw [eq_div_iff hcd, ← hfix, hc', hd']; push_cast; ring
    rw [this]
    exact lagrange_value_unimodular hξ a b c' d' (by rw [hdet1, hσ])

end Norms

/-! ### Every Markoff triple has a periodic point -/

section Tree

variable {i j k : ℤ}

private def HasEdge (i j k : ℤ) : Prop :=
  ∃ a b c d : ℤ, 0 < b ∧ 0 < d ∧ MarkoffEdge i j k a b c d

private theorem HasEdge.mirror (h : HasEdge i j k) : HasEdge j i k := by
  obtain ⟨a, b, c, d, hb, hd, h⟩ := h
  exact ⟨-c, d, -a, b, hd, hb, h.mirror⟩

private theorem HasEdge.rotate (h : HasEdge i j k) : HasEdge k i j := by
  obtain ⟨a, b, c, d, hb, hd, h⟩ := h
  obtain ⟨e, he⟩ := h.num
  obtain ⟨f, hf⟩ := h.den
  exact ⟨a, b, e, f, hb, h.vertex_pos hb hd hf, h.left he hf⟩

private theorem markoff_descent (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hji : j ≤ i) (hki : k ≤ i)
    (h : i ^ 2 + j ^ 2 + k ^ 2 = 3 * i * j * k) :
    (i = 1 ∧ j = 1 ∧ k = 1) ∨ (0 < 3 * j * k - i ∧ 3 * j * k - i < i) := by
  by_contra! hno
  obtain ⟨h1, h2⟩ := hno
  have hprod : i * (3 * j * k - i) = j ^ 2 + k ^ 2 := by linear_combination -h
  have hpos : 0 < 3 * j * k - i := by
    apply pos_of_mul_pos_right (a := i) _ hi.le
    rw [hprod]; positivity
  have h3 := h2 hpos
  have hjk : j = 1 ∧ k = 1 := by
    rcases le_total k j with hkj | hjk
    · have h4 : 0 ≤ (i - j) * (3 * j * k - i - j) := mul_nonneg (by omega) (by omega)
      have hk1 : k = 1 := by
        by_contra hk1
        have : 2 ≤ k := by omega
        nlinarith [mul_pos hj hj]
      subst hk1
      exact ⟨by nlinarith, rfl⟩
    · have h4 : 0 ≤ (i - k) * (3 * j * k - i - k) := mul_nonneg (by omega) (by omega)
      have hj1 : j = 1 := by
        by_contra hj1
        have : 2 ≤ j := by omega
        nlinarith [mul_pos hk hk]
      subst hj1
      exact ⟨rfl, by nlinarith⟩
  obtain ⟨rfl, rfl⟩ := hjk
  have : i = 1 := by omega
  exact h1 this rfl rfl

private theorem hasEdge (N : ℕ) : ∀ {i j k : ℤ}, 0 < i → 0 < j → 0 < k →
    i ^ 2 + j ^ 2 + k ^ 2 = 3 * i * j * k → i + j + k ≤ N → HasEdge i j k := by
  induction N with
  | zero => intro i j k hi hj hk _ hN; push_cast at hN; omega
  | succ N ih =>
    have key : ∀ {i j k : ℤ}, 0 < i → 0 < j → 0 < k → i ^ 2 + j ^ 2 + k ^ 2 = 3 * i * j * k →
        i + j + k ≤ (N + 1 : ℕ) → j ≤ i → k ≤ i → HasEdge i j k := by
      intro i j k hi hj hk h hN hji hki
      rcases markoff_descent hi hj hk hji hki h with ⟨rfl, rfl, rfl⟩ | ⟨h1, h2⟩
      · exact ⟨0, 1, 0 + 1, 1, one_pos, one_pos, .root 0⟩
      · obtain ⟨a, b, c, d, hb, hd, H⟩ := ih (i := j) (j := 3 * j * k - i) (k := k) hj h1 hk
          (by linear_combination h) (by push_cast at hN; omega)
        refine ⟨a, b, c, d, hb, hd, ?_⟩
        have := H.flip (by omega)
        rwa [show 3 * j * k - (3 * j * k - i) = i by ring] at this
    intro i j k hi hj hk h hN
    by_cases h1 : j ≤ i ∧ k ≤ i
    · exact key hi hj hk h hN h1.1 h1.2
    by_cases h2 : i ≤ j ∧ k ≤ j
    · exact (key hj hi hk (by linear_combination h) (by omega) h2.1 h2.2).mirror
    · exact (key hk hi hj (by linear_combination h) (by omega) (by omega) (by omega)).rotate.rotate

private theorem not_isSquare_disc (hi : 0 < i) : ¬ IsSquare ((9 * i ^ 2 - 4 : ℤ) : ℚ) := by
  rw [Rat.isSquare_intCast_iff]
  rintro ⟨r, hr⟩
  rw [← abs_mul_abs_self r] at hr
  have h0 := abs_nonneg r
  generalize |r| = r at *
  have h1 : r < 3 * i := by nlinarith
  have h2 : 3 * i - 1 < r := by nlinarith
  omega

private theorem exists_periodic (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (h : i ^ 2 + j ^ 2 + k ^ 2 = 3 * i * j * k) : ∃ η : ℝ, Irrational η ∧ Periodic η i j k := by
  obtain ⟨a, b, c, d, hb, hd, H⟩ := hasEdge (i + j + k).toNat hi hj hk h (Int.self_le_toNat _)
  obtain ⟨Hi, Hj, Hk, Heq, Hdet⟩ := H.cast
  have Hb0 : (0 : ℝ) < b := by exact_mod_cast hb
  have Hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨θ, hθ, hroot⟩ : ∃ θ : ℝ, 0 < θ ∧ i * θ ^ 2 - (3 * i * k - 2 * j) * θ - i = 0 := by
    obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 3 * i * k - 2 * j := ⟨_, rfl⟩
    obtain ⟨s, hs, hlt⟩ : ∃ s : ℝ, s ^ 2 = B ^ 2 + 4 * i ^ 2 ∧ |B| < s := by
      refine ⟨Real.sqrt (B ^ 2 + 4 * i ^ 2), Real.sq_sqrt (by positivity), ?_⟩
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    refine ⟨(B + s) / (2 * i), ?_, ?_⟩
    · have := neg_abs_le B
      apply div_pos <;> linarith
    · rw [← hB]; field_simp; linear_combination hs
  have hturn : i < j * θ := by
    have h1 : (i * (j * θ) + j ^ 2) * (j * θ - i) = k ^ 2 * (j * θ) := by
      linear_combination j ^ 2 * hroot - j * θ * Heq
    have h2 : 0 < k ^ 2 * (j * θ) := by positivity
    rw [← h1] at h2
    linarith [pos_of_mul_pos_right h2 (by positivity)]
  have hden : 0 < θ * b + d := by positivity
  obtain ⟨η, hη⟩ : ∃ η, η = (θ * a + c) / (θ * b + d) := ⟨_, rfl⟩
  have hx : (a : ℝ) - b * η = -(k / (θ * b + d)) := by
    rw [hη]; field_simp; linear_combination -Hdet
  have hy : (c : ℝ) - d * η = θ * (k / (θ * b + d)) := by
    rw [hη]; field_simp; linear_combination θ * Hdet
  have hq : 0 < k / (θ * b + d) := by positivity
  have hG : markoffForm i j k a b c d η = 0 := by
    rw [markoffForm, hx, hy]; linear_combination (k / (θ * b + d)) ^ 2 * hroot
  refine ⟨η, ?_, a / b - 1, c / d + 1, a, b, c, d, ⟨H, hb, hd, ?_, ?_, ?_, ?_, ?_⟩, hG⟩
  · rintro ⟨q, rfl⟩
    apply not_isSquare_disc hi
    have hG' : (i : ℚ) * (c - d * q) ^ 2 + (3 * i * k - 2 * j) * (a - b * q) * (c - d * q) -
        i * (a - b * q) ^ 2 = 0 := by
      unfold markoffForm at hG; exact_mod_cast hG
    have hx' : (a : ℚ) - b * q ≠ 0 := by
      intro h0
      have : (a : ℝ) - b * q = 0 := by exact_mod_cast h0
      rw [hx] at this; linarith
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    have Heq' : (i : ℚ) ^ 2 + j ^ 2 + k ^ 2 = 3 * i * j * k := by exact_mod_cast h
    refine ⟨(2 * i * (c - d * q) + (3 * i * k - 2 * j) * (a - b * q)) / (k * (a - b * q)), ?_⟩
    push_cast
    generalize (a : ℚ) - b * q = X at *
    generalize (c : ℚ) - d * q = Y at *
    field_simp
    linear_combination -4 * i * hG' - 4 * X ^ 2 * Heq'
  · rw [sub_mul, div_mul_cancel₀ _ Hb0.ne']; linarith
  · rw [add_mul, div_mul_cancel₀ _ Hd0.ne']; linarith
  · rw [hx]; linarith
  · rw [hy]; positivity
  · rw [hx, hy]
    have : 0 < k / (θ * b + d) * (j * θ - i) := mul_pos hq (by linarith)
    linarith

end Tree

/-! ### Markoff points -/

section Main

-- Periodic points in the same quadratic field have discriminants in the same square class.
private theorem isSquare_disc_ratio {η η' : ℝ} (hη : Irrational η) {i j k i' j' k' : ℤ}
    (h : Periodic η i j k) (h' : Periodic η' i' j' k') {p : ℤ} (hp : p ≠ 0) (hη' : η' = p * η) :
    IsSquare ((9 * (i : ℚ) ^ 2 - 4) / (9 * (i' : ℚ) ^ 2 - 4)) := by
  have hi := orderDisc_ne_zero h.markoff.1
  have hi' := orderDisc_ne_zero h'.markoff.1
  obtain ⟨_, _, a, b, c, d, h, hG⟩ := h
  obtain ⟨_, _, a', b', c', d', h', hG'⟩ := h'
  obtain ⟨g₀, g₁, g₂, -, -, -, hg, -, hform⟩ := h.edge.exists_primitive_form
  obtain ⟨g₀', g₁', g₂', -, -, -, hg', -, hform'⟩ := h'.edge.exists_primitive_form
  obtain ⟨t, -, htD⟩ := exists_sq_mul_orderDisc i
  obtain ⟨t', ht', htD'⟩ := exists_sq_mul_orderDisc i'
  rw [← hg] at hi htD
  rw [← hg'] at hi' htD'
  have h0' := lead_ne_zero (hη' ▸ hη.intCast_mul hp) (hform' η' hG') hi'
  have hroot' : ((g₀' * p ^ 2 : ℤ) : ℝ) * η ^ 2 + ((g₁' * p : ℤ) : ℝ) * η + (g₂' : ℤ) = 0 := by
    have := hform' η' hG'
    rw [hη'] at this
    push_cast; linear_combination this
  obtain ⟨e1, e2⟩ := quadratic_proportional hη (hform η hG) hroot'
  have key : g₀ ^ 2 * (g₁' ^ 2 - 4 * g₀' * g₂') = (g₀' * p) ^ 2 * (g₁ ^ 2 - 4 * g₀ * g₂) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp)
    linear_combination (g₀ * (g₁' * p) + g₀' * p ^ 2 * g₁) * e1 - 4 * p ^ 2 * g₀ * g₀' * e2
  have hD : (9 * (i : ℚ) ^ 2 - 4) = t ^ 2 * (g₁ ^ 2 - 4 * g₀ * g₂) := by exact_mod_cast htD.symm
  have hD' : (9 * (i' : ℚ) ^ 2 - 4) = t' ^ 2 * (g₁' ^ 2 - 4 * g₀' * g₂') := by
    exact_mod_cast htD'.symm
  have Hi' : (g₁' : ℚ) ^ 2 - 4 * g₀' * g₂' ≠ 0 := by exact_mod_cast hi'
  have key' : (g₀ : ℚ) ^ 2 * (g₁' ^ 2 - 4 * g₀' * g₂') =
      (g₀' * p) ^ 2 * (g₁ ^ 2 - 4 * g₀ * g₂) := by exact_mod_cast key
  have H0' : (g₀' : ℚ) ≠ 0 := by exact_mod_cast h0'
  have Hp : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have Ht' : (t' : ℚ) ≠ 0 := by exact_mod_cast ht'
  refine ⟨t * g₀ / (t' * (g₀' * p)), ?_⟩
  rw [hD, hD', div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  linear_combination -(t : ℚ) ^ 2 * t' ^ 2 * key'

private theorem le_of_markoffValue_le {i i' : ℕ} (hi : 0 < i')
    (h : ((markoffValue i : ℝ) : EReal) ≤ ((markoffValue i' : ℝ) : EReal)) : i ≤ i' := by
  by_contra! h1
  have Hi : (0 : ℝ) < ((i' : ℤ) : ℝ) := by exact_mod_cast hi
  have Hii : ((i' : ℤ) : ℝ) < ((i : ℤ) : ℝ) := by exact_mod_cast h1
  have h2 := markoffValue_pos (i := i') (by exact_mod_cast hi)
  refine absurd (EReal.coe_le_coe_iff.mp h) (not_le.mpr ?_)
  refine Real.sqrt_lt_sqrt (Real.sqrt_pos.mp h2).le ?_
  gcongr

private theorem markoffValue_lt_three {i : ℤ} (hi : 0 < i) : markoffValue i < 3 := by
  have Hi : (0 : ℝ) < i := by exact_mod_cast hi
  rw [markoffValue, Real.sqrt_lt' (by norm_num)]
  have : 0 < 4 / (i : ℝ) ^ 2 := by positivity
  linarith

private theorem prime_approximability_eq {p : ℕ} (hp : p.Prime) {ξ : ℝ} (hξ : Irrational ξ) :
    nLagrangeApproximability p ξ =
      nLagrangeApproximability 1 ξ ⊔ nLagrangeApproximability 1 (p * ξ) := by
  have hξ₁ : Irrational (ξ + 1) := by simpa using hξ.add_intCast 1
  rw [(nApproximability_eq_sup_divisors p hp.one_le ξ (ξ + 1) hξ hξ₁ (by simp)).1, hp.divisors,
    Finset.sup_insert, Finset.sup_singleton, Nat.cast_one, one_mul]

private theorem eq_or_eq_neg_mul {ξ η η' : ℝ} {p : ℕ} (hη : η = ξ ∨ η = -ξ)
    (hη' : η' = p * ξ ∨ η' = -(p * ξ)) : ∃ σ : ℤ, |σ| = 1 ∧ η' = ((σ * p : ℤ) : ℝ) * η := by
  rcases hη with rfl | rfl <;> rcases hη' with rfl | rfl
  · exact ⟨1, by simp, by simp⟩
  · exact ⟨-1, by simp, by simp⟩
  · exact ⟨-1, by simp, by simp⟩
  · exact ⟨1, by simp, by simp⟩

/-- **Markoff points in the $p$-Lagrange spectrum.** Let $x \le y \le z$ be positive integers with
$x^2 + y^2 + z^2 = 3xyz$ (a sorted Markoff triple), let $\lambda_z = \sqrt{9 - 4/z^2}$, let
$D = 9z^2 - 4$ if $z$ is odd and $D = (9z^2 - 4)/4$ if $z$ is even, and let $p$ be a prime.
Call $p$ a principal norm if $|u^2 + Duv + \frac{D^2 - D}{4} v^2| = p$ for some integers $u, v$,
that is, if some element $u + v \frac{D + \sqrt{D}}{2}$ of the quadratic order $\mathcal{O}_D$ has
norm $\pm p$. Then: (a) if $p$ is a principal norm, then $\lambda_z$ lies in the $p$-Lagrange
spectrum $L_p$; (b) if $\lambda_z \in L_p$ and, for every sorted Markoff triple
$(x', y', z') \ne (x, y, z)$ with $z' \le z$, the rational number $(9z^2 - 4)/(9z'^2 - 4)$ is not
a square in $\mathbb{Q}$, then $p$ is a principal norm.

Source: Brandon Dong, Soren Dupont, Evan M. O'Dorney and W. Theo Waitkus, *Raney Transducers and the
Lowest Point of the n-Lagrange Spectrum*, INTEGERS 25 (2025), Article A47,
Proposition 26 (`integers-2025-A47-prop-26`); the printed `λ_p ∈ L_p` is read as `λ_z ∈ L_p`, as in
the proof. -/
public theorem markoff_point_mem_nLagrangeSpectrum_iff_principal_norm (x y z p : ℕ)
    (hx : 0 < x) (hxy : x ≤ y) (hyz : y ≤ z) (hM : x ^ 2 + y ^ 2 + z ^ 2 = 3 * x * y * z)
    (hp : p.Prime) :
    let D : ℤ := if z % 2 = 1 then 9 * (z : ℤ) ^ 2 - 4 else (9 * (z : ℤ) ^ 2 - 4) / 4
    let principalNorm : Prop :=
      ∃ u v : ℤ, |u ^ 2 + D * u * v + (D ^ 2 - D) / 4 * v ^ 2| = (p : ℤ)
    (principalNorm → Real.sqrt (9 - 4 / (z : ℝ) ^ 2) ∈ nLagrangeSpectrum p) ∧
      (Real.sqrt (9 - 4 / (z : ℝ) ^ 2) ∈ nLagrangeSpectrum p →
        (∀ x' y' z' : ℕ, 0 < x' → x' ≤ y' → y' ≤ z' →
          x' ^ 2 + y' ^ 2 + z' ^ 2 = 3 * x' * y' * z' → z' ≤ z → (x', y', z') ≠ (x, y, z) →
          ¬ IsSquare ((9 * (z : ℚ) ^ 2 - 4) / (9 * (z' : ℚ) ^ 2 - 4))) →
        principalNorm) := by
  intro D principalNorm
  have hD : D = orderDisc z := if_congr (by omega) rfl rfl
  have hz0 : 0 < z := by omega
  have hz0' : (0 : ℤ) < z := by exact_mod_cast hz0
  have hval : Real.sqrt (9 - 4 / (z : ℝ) ^ 2) = markoffValue z := by simp [markoffValue]
  rw [hval]
  constructor
  · rintro ⟨u, v, huv⟩
    have heq : (z : ℤ) ^ 2 + (x : ℤ) ^ 2 + (y : ℤ) ^ 2 = 3 * z * x * y := by
      have : (x : ℤ) ^ 2 + (y : ℤ) ^ 2 + (z : ℤ) ^ 2 = 3 * x * y * z := by exact_mod_cast hM
      linear_combination this
    obtain ⟨η, hη, hper⟩ := exists_periodic hz0' (by exact_mod_cast hx)
      (by exact_mod_cast hx.trans_le hxy) heq
    have hηval := hper.approximability_eq hη (by exact_mod_cast hxy.trans hyz)
      (by exact_mod_cast hyz)
    obtain ⟨_, _, a, b, c, d, h, hG⟩ := hper
    obtain ⟨h₀, h₁, h₂, -, -, -, hdisc, -, hform⟩ := h.edge.exists_primitive_form
    rw [hD, ← hdisc] at huv
    obtain ⟨ζ, hζ, hζ1, hζ2⟩ := exists_scaled_of_norm hη hp (hform η hG) huv
    refine (mem_nLagrangeSpectrum _ _).mpr ⟨ζ, hζ, ?_⟩
    rw [prime_approximability_eq hp hζ, hζ1, hζ2, sup_idem, hηval]
  · intro hmem hsq
    obtain ⟨ξ, hξ, hξval⟩ := (mem_nLagrangeSpectrum _ _).mp hmem
    rw [prime_approximability_eq hp hξ] at hξval
    have hpξ : Irrational ((p : ℝ) * ξ) := irrational_natCast_mul_iff.mpr ⟨hp.ne_zero, hξ⟩
    have hlt := EReal.coe_lt_coe_iff.mpr (markoffValue_lt_three hz0')
    have hle1 : nLagrangeApproximability 1 ξ ≤ ((markoffValue z : ℝ) : EReal) :=
      hξval ▸ le_sup_left
    have hle2 : nLagrangeApproximability 1 (p * ξ) ≤ ((markoffValue z : ℝ) : EReal) :=
      hξval ▸ le_sup_right
    obtain ⟨η₁, x₁, y₁, z₁, hη₁, hx₁, hxy₁, hyz₁, hM₁, hper₁, hval₁⟩ :=
      exists_sorted_of_lt_three hξ (hle1.trans_lt hlt)
    obtain ⟨η₂, x₂, y₂, z₂, hη₂, hx₂, hxy₂, hyz₂, hM₂, hper₂, hval₂⟩ :=
      exists_sorted_of_lt_three hpξ (hle2.trans_lt hlt)
    rw [hval₁] at hle1
    rw [hval₂] at hle2
    have hz₁ := le_of_markoffValue_le hz0 hle1
    have hz₂ := le_of_markoffValue_le hz0 hle2
    have hηi := (irrational_of_eq_or_eq_neg hξ hη₁).1
    obtain ⟨σ, hσ, hησ⟩ := eq_or_eq_neg_mul hη₁ hη₂
    have hσ0 : σ ≠ 0 := by rintro rfl; simp at hσ
    have hσp : σ * (p : ℤ) ≠ 0 := mul_ne_zero hσ0 (by exact_mod_cast hp.ne_zero)
    have hratio := isSquare_disc_ratio hηi hper₁ hper₂ hσp hησ
    simp only [Int.cast_natCast] at hratio
    have hratio' : IsSquare ((9 * (z₂ : ℚ) ^ 2 - 4) / (9 * (z₁ : ℚ) ^ 2 - 4)) := by
      rw [← inv_div]; exact hratio.inv
    have hself : IsSquare ((9 * (z : ℚ) ^ 2 - 4) / (9 * (z : ℚ) ^ 2 - 4)) := by
      have h9 : (1 : ℚ) ≤ z := by exact_mod_cast hz0
      rw [div_self (by nlinarith)]; exact IsSquare.one
    have hor : z₁ = z ∨ z₂ = z := by
      rw [hval₁, hval₂] at hξval
      rcases max_choice ((markoffValue z₁ : ℝ) : EReal) (markoffValue z₂ : ℝ) with h | h
      · exact Or.inl (hz₁.antisymm (le_of_markoffValue_le (by omega) (hξval ▸ h).le))
      · exact Or.inr (hz₂.antisymm (le_of_markoffValue_le (by omega) (hξval ▸ h).le))
    have hs1 : IsSquare ((9 * (z : ℚ) ^ 2 - 4) / (9 * (z₁ : ℚ) ^ 2 - 4)) := by
      rcases hor with rfl | rfl
      exacts [hself, hratio']
    have hs2 : IsSquare ((9 * (z : ℚ) ^ 2 - 4) / (9 * (z₂ : ℚ) ^ 2 - 4)) := by
      rcases hor with rfl | rfl
      exacts [hratio, hself]
    have ht1 : (x₁, y₁, z₁) = (x, y, z) := by
      by_contra h
      exact hsq x₁ y₁ z₁ hx₁ hxy₁ hyz₁ hM₁ hz₁ h hs1
    have ht2 : (x₂, y₂, z₂) = (x, y, z) := by
      by_contra h
      exact hsq x₂ y₂ z₂ hx₂ hxy₂ hyz₂ hM₂ hz₂ h hs2
    simp only [Prod.mk.injEq] at ht1 ht2
    obtain ⟨rfl, rfl, rfl⟩ := ht1
    obtain ⟨rfl, rfl, rfl⟩ := ht2
    obtain ⟨A, B, C, E, hdet, heqv⟩ := hper₁.equiv hper₂
    obtain ⟨_, _, a, b, c, d, h, hG⟩ := hper₁
    obtain ⟨h₀, h₁, h₂, r₀, r₁, r₂, hdisc, hr, hform⟩ := h.edge.exists_primitive_form
    have hσ' : (σ : ℝ) * σ = 1 := by
      have : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
      exact_mod_cast this
    obtain ⟨u, v, huv⟩ := exists_norm_of_equiv hηi (p := p) (A := σ * A) (B := σ * B) (C := C)
      (E := E) hr (hdisc ▸ orderDisc_ne_zero hz0') (hform _ hG) (by
        rw [hησ] at heqv
        push_cast at heqv ⊢
        linear_combination (σ : ℝ) * heqv - p * η₁ * (C * η₁ + E) * hσ')
    refine ⟨u, v, ?_⟩
    rw [hD, ← hdisc, huv, show σ * A * E - σ * B * C = σ * (A * E - B * C) by ring, hdet, mul_one,
      abs_mul, hσ, mul_one, Nat.abs_cast]

end Main

end MetaMathlibExt
