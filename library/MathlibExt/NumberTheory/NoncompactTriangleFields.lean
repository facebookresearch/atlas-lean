/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Niven
import Mathlib.Tactic.NormNum.IsSquare

/-!
# Rational trace fields for cusped hyperbolic triangles

Takeuchi's criterion makes rationality of the invariant trace field the arithmeticity test
in the presence of a cusp. The cited notes state that only nine cusped signatures can pass this
test (Theorems 5.12–5.13, citing Takeuchi, Thm. 3). Takeuchi's paper states both directions
(Theorem 1(ii) and Theorem 3(ii)). The Lean proof obtains the restriction of the entries to
$\{2,3,4,6,\infty\}$ from Niven's theorem applied to the double angles.

## References

* A. V. Sutherland, MIT 18.786, Spring 2024, Lecture 5, Theorems 5.12–5.13, p. 4,
  <https://math.mit.edu/classes/18.786/2024/LectureNotes5.pdf>.
* K. Takeuchi, *Arithmetic triangle groups*, J. Math. Soc. Japan 29 (1977), 91–106,
  Theorem 1(ii), p. 100, and Theorem 3(ii), pp. 105–106.
-/

namespace MathlibExt.NumberTheory

open Real

private noncomputable abbrev C (n : ℕ) := Real.cos (π/(n:ℝ))
private abbrev rat (r : ℝ) := ∃ q : ℚ, r = q
private lemma restrict (n : ℕ) (hn : n = 0 ∨ 2 ≤ n) (h : rat ((C n) ^ 2)) :
    n = 0 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 := by
  rcases hn with rfl|hn; · simp
  obtain ⟨q,hq⟩ := h
  have hp : (0:ℚ)<n := by exact_mod_cast (by omega : 0<n)
  have H := niven_angle_div_pi_eq (r := 2/(n:ℚ)) (by
    refine ⟨2*q-1,?_⟩; push_cast; rw [show (2/(n:ℝ))*π=2*(π/n) by ring,cos_two_mul,← hq])
    (by constructor; · positivity
        exact (div_le_one hp).mpr (by exact_mod_cast hn))
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at H
  rcases H with h|h|h|h|h <;> field_simp at h <;> norm_cast at h <;> omega
private def w (n : ℕ) : ℚ := if n = 0 then 1 else if n = 2 then 0 else if n = 3 then 1/4
  else if n = 4 then 1/2 else 3/4
private lemma val {n : ℕ} (hn : n = 0 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6) : (C n)^2 = (w n:ℝ) := by
  rcases hn with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [C,w,Real.cos_pi_div_two,Real.cos_pi_div_three,Real.cos_pi_div_four,
      Real.cos_pi_div_six,
      div_pow,Real.sq_sqrt]
private lemma rat_sq {z : ℝ} {r : ℚ} (hr : z ^ 2 = (r : ℝ)) : rat z ↔ IsSquare r := by
  constructor
  · rintro ⟨x,rfl⟩; exact ⟨x,by exact_mod_cast (show (r:ℝ)=x*x by nlinarith)⟩
  · rintro ⟨x,rfl⟩; push_cast at hr
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa [sq] using hr : z^2=(x:ℝ)^2) with h|h
    · exact ⟨x,h⟩
    · exact ⟨-x,by simpa using h⟩

/-- **The nine cusped triangle signatures with rational invariant trace field.**
In a signature $(a,b,\infty)$ let zero encode infinity also in the first two entries. The
entries are in nondecreasing order with infinity last: $b=0$ or $0<a\le b$. Finite entries are
at least two. The reciprocal sum is less than one (with $1/0=0$). Put $c_n=\cos(\pi/n)$, with
$c_0=1$. Takeuchi's rational trace-field condition says that $c_a^2,c_b^2,c_a c_b$ are rational.
It holds exactly for the nine pairs $(2,3),(2,4),(2,6),(2,\infty),(3,3),(3,\infty),(4,4),(6,6)$
and $(\infty,\infty)$.

Source: A. V. Sutherland, MIT 18.786, Spring 2024, Lecture 5, Theorems 5.12–5.13, p. 4,
<https://math.mit.edu/classes/18.786/2024/LectureNotes5.pdf> (citing Takeuchi), and
K. Takeuchi, *Arithmetic triangle groups*, J. Math. Soc. Japan 29 (1977), 91–106, Theorem 1(ii)
and Theorem 3(ii), for both directions. The restriction to $e\in\{2,3,4,6,\infty\}$ is stated in
the proof of Takeuchi's Theorem 2, p. 104; the Lean proof obtains it from Niven's theorem
(`niven_angle_div_pi_eq`). -/
public theorem noncompact_triangle_rational_trace_fields (a b : ℕ)
    (ha : a = 0 ∨ 2 ≤ a) (hb : b = 0 ∨ 2 ≤ b) (ho : b = 0 ∨ 0 < a ∧ a ≤ b)
    (hh : (a : ℚ)⁻¹ + (b : ℚ)⁻¹ < 1) :
    let c := fun n : ℕ ↦ Real.cos (π/(n:ℝ)); let Q := fun z : ℝ ↦ ∃ q : ℚ, z=(q:ℝ)
    (Q ((c a)^2) ∧ Q ((c b)^2) ∧ Q (c a*c b)) ↔
      (a,b) ∈ [(2,3),(2,4),(2,6),(2,0),(3,3),(3,0),(4,4),(6,6),(0,0)] := by
  intro c Q
  have H {i j : ℕ} (hi : i=0 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=6) (hj : j=0 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=6) :
      (Q ((c i)^2) ∧ Q ((c j)^2) ∧ Q (c i*c j)) ↔ IsSquare (w i*w j) := by
    have hi' := val hi; have hj' := val hj
    have h := rat_sq (z := c i*c j) (r := w i*w j) (by
      rw [mul_pow,Rat.cast_mul]; exact congrArg₂ (·*·) hi' hj')
    exact ⟨fun A ↦ h.mp A.2.2,fun A ↦ ⟨⟨_,hi'⟩,⟨_,hj'⟩,h.mpr A⟩⟩
  constructor
  · intro A; have hi := restrict a ha A.1; have hj := restrict b hb A.2.1
    have hs := (H hi hj).mp A
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl|rfl <;>
      first | solve | norm_num [w] at hs | norm_num at hh | norm_num at ho | decide
  · intro A; simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at A
    rcases A with h|h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;>
      apply (H (by decide) (by decide)).mpr <;> norm_num [w]

end MathlibExt.NumberTheory
