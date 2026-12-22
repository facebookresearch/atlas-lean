/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.HammingBall
public import MathlibExt.InformationTheory.HammingBallVolume
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Close pairs in an independently sampled codebook

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.5(1)–(2), p. 88.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.RandomCodePairDistances

open Finset

/-- **Uniform finite mean.** For a nonempty finite type of equally likely outcomes, sum the
real-valued statistic and divide by the number of outcomes. On an empty type the value is zero.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.5(1)–(2), p. 88 (finite product model). -/
noncomputable def avg {S : Type*} [Fintype S] (f : S → ℝ) : ℝ :=
  (∑ s, f s) / Fintype.card S

variable {A : Type*} [Fintype A] [DecidableEq A] {M n : ℕ}

private abbrev Edge (M : ℕ) := {ij : Fin M × Fin M // ij.1 < ij.2}
private abbrev Word (A : Type*) (n : ℕ) := Fin n → A
private abbrev Book (A : Type*) (M n : ℕ) := Fin M → Word A n

/-- **Close message pairs.** For a table of $M$ length-$n$ words over an alphabet with
decidable equality and a natural radius $e$, count pairs of labels $i<j$ whose assigned words
have Hamming distance at most $e$. In particular an encoding collision counts once per pair.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.5(1)–(2), p. 88. The exercise samples one
independent uniform word per message and asks about minimum distance. Here unordered pairs of
distinct labels within a closed radius are counted, including collisions. -/
def closePairs (e : ℕ) (C : Fin M → Fin n → A) : ℕ :=
  (univ.filter fun u : {ij : Fin M × Fin M // ij.1 < ij.2} ↦
    hammingDist (C u.val.1) (C u.val.2) ≤ e).card

/-- **Normalized closed-ball volume.** For $q\ge2$ alphabet symbols this is the probability
that two independent uniform length-$n$ words differ in at most $e$ positions. The numerator
counts every weight through $e$, not just the shell; the count uses $\max\{q-1,0\}$ other symbols.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.5, p. 88. For its independent uniform codeword
model, the probability of a single close pair is expressed here using the full closed-ball
volume. -/
noncomputable def ballRatio (q n e : ℕ) : ℝ :=
  ((∑ i ∈ range (e + 1), n.choose i * (q - 1) ^ i : ℕ) : ℝ) / (q : ℝ) ^ n

private theorem edge_card (M : ℕ) : Fintype.card (Edge M) = M.choose 2 := by
  let E : Edge M ≃ ((j : Fin M) × Fin j.val) :=
    { toFun := fun u ↦ ⟨u.val.2, ⟨u.val.1.val, u.property⟩⟩
      invFun := fun u ↦ ⟨(⟨u.2.val, u.2.isLt.trans u.1.isLt⟩, u.1), u.2.isLt⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr E, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun j ↦ j)]
  induction M with
  | zero => decide
  | succ k ih => rw [sum_range_succ, ih, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private theorem avg_sum {S I : Type*} [Fintype S] [Fintype I] (f : I → S → ℝ) :
    avg (fun s ↦ ∑ i, f i s) = ∑ i, avg (f i) := by
  simp only [avg, ← sum_div]
  rw [sum_comm]

private theorem avg_const {S : Type*} [Fintype S] [Nonempty S] (c : ℝ) :
    avg (fun _ : S ↦ c) = c := by simp [avg, Fintype.card_ne_zero]

private def hit (e : ℕ) (a b : Word A n) : ℝ := if hammingDist a b ≤ e then 1 else 0
private def I (e : ℕ) (u : Edge M) (C : Book A M n) : ℝ := hit e (C u.val.1) (C u.val.2)

omit [Fintype A] in
private theorem hit_comm (e : ℕ) (a b : Word A n) : hit e a b = hit e b a := by
  simp only [hit, hammingDist_comm a b]

private theorem hit_sum [Nonempty A] (e : ℕ) (a : Word A n) :
    ∑ b : Word A n, hit e a b = ballRatio (Fintype.card A) n e * Fintype.card (Word A n) := by
  have h : (univ.filter fun b ↦ hammingDist a b ≤ e) = Hamming.ball a e := by ext; simp
  rw [show (∑ b, hit e a b) = _ from sum_boole _ _, h, Hamming.card_ball]
  simp [ballRatio, Fintype.card_ne_zero]

-- Split off one independent table entry. A factor constant when this entry changes can be
-- pulled out of the conditional mean, even if it depends on every other entry.
private theorem factor_leaf [Nonempty A] (e : ℕ) (i j : Fin M) (hij : i ≠ j)
    (g : Book A M n → ℝ) (hg : ∀ C v, g (Function.update C i v) = g C) :
    avg (fun C : Book A M n ↦ hit e (C i) (C j) * g C) =
      ballRatio (Fintype.card A) n e * avg g := by
  let E := Equiv.piSplitAt i (fun _ : Fin M ↦ Word A n)
  have section_sum (r : {k : Fin M // k ≠ i} → Word A n) :
      (∑ v, hit e (E.symm (v,r) i) (E.symm (v,r) j) * g (E.symm (v,r))) =
        ballRatio (Fintype.card A) n e * ∑ v, g (E.symm (v,r)) := by
    let C₀ := E.symm (r ⟨j, hij.symm⟩, r)
    have update (v : Word A n) : Function.update C₀ i v = E.symm (v,r) := by
      funext k
      by_cases hk : k = i <;> simp [E, C₀, Equiv.piSplitAt_symm_apply, hk]
    have hval (v : Word A n) : g (E.symm (v,r)) = g C₀ := update v ▸ hg C₀ v
    simp only [hval, E, Equiv.piSplitAt_symm_apply, dite_eq_right hij.symm, ↓reduceDIte]
    simp_rw [hit_comm e _ (r ⟨j, hij.symm⟩)]
    rw [← sum_mul, hit_sum, sum_const, card_univ, nsmul_eq_mul]; ring
  unfold avg
  rw [← Equiv.sum_comp E.symm (fun C ↦ hit e (C i) (C j) * g C), ← Equiv.sum_comp E.symm g,
    Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  simp_rw [section_sum]
  rw [← mul_sum]; ring

private theorem mean_hit [Nonempty A] (e : ℕ) (u : Edge M) :
    avg (I (A := A) (n := n) e u) = ballRatio (Fintype.card A) n e := by
  change avg (fun C : Book A M n ↦ hit e (C u.val.1) (C u.val.2)) = _
  simpa only [mul_one, avg_const] using
    factor_leaf (A := A) (n := n) e u.val.1 u.val.2 u.property.ne (fun _ ↦ 1) (by simp)

private theorem joint_hit [Nonempty A] (e : ℕ) (u v : Edge M) (hne : u ≠ v) :
    avg (fun C : Book A M n ↦ I e u C * I e v C) = ballRatio (Fintype.card A) n e ^ 2 := by
  have leaf {i j : Fin M} (hij : i ≠ j) (hi : i ≠ v.val.1) (hi' : i ≠ v.val.2) :=
    factor_leaf (A := A) (n := n) e i j hij (I e v) (by
      intro C y
      simp [I, Function.update_of_ne hi.symm, Function.update_of_ne hi'.symm])
  have h₁ := u.property
  have h₂ := v.property
  have hnot : ¬(u.val.1 = v.val.1 ∧ u.val.2 = v.val.2) := fun h ↦
    hne (Subtype.ext (Prod.ext h.1 h.2))
  by_cases a : u.val.1 = v.val.1 ∨ u.val.1 = v.val.2
  · have b : u.val.2 ≠ v.val.1 ∧ u.val.2 ≠ v.val.2 := by omega
    change avg (fun C : Book A M n ↦ hit e (C u.val.1) (C u.val.2) * I e v C) = _
    have step (C : Book A M n) := hit_comm e (C u.val.1) (C u.val.2)
    simp_rw [step]
    rw [leaf h₁.ne.symm b.1 b.2, mean_hit]; ring
  · push Not at a
    change avg (fun C : Book A M n ↦ hit e (C u.val.1) (C u.val.2) * I e v C) = _
    rw [leaf h₁.ne a.1 a.2, mean_hit]; ring

omit [Fintype A] in
private theorem count_eq (C : Book A M n) (e : ℕ) :
    (closePairs e C : ℝ) = ∑ u : Edge M, I e u C := by
  exact (sum_boole (R := ℝ) (fun u : Edge M ↦ hammingDist (C u.val.1) (C u.val.2) ≤ e) univ).symm

private theorem avg_sq_sub {S : Type*} [Fintype S] [Nonempty S] (f : S → ℝ) (c : ℝ) :
    avg (fun s ↦ (f s - c) ^ 2) = avg (fun s ↦ f s ^ 2) - 2 * c * avg f + c ^ 2 := by
  have ht (s : S) : (f s - c) ^ 2 = f s ^ 2 - 2 * c * f s + c ^ 2 := by ring
  simp only [avg, ht, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    nsmul_eq_mul]
  field_simp [Fintype.card_ne_zero]

private theorem ep_sq [Nonempty A] (e : ℕ) (u v : Edge M) :
    avg (fun C : Book A M n ↦ I e u C * I e v C) =
      (if u = v then ballRatio (Fintype.card A) n e - ballRatio (Fintype.card A) n e ^ 2 else 0) +
        ballRatio (Fintype.card A) n e ^ 2 := by
  by_cases he : u = v
  · subst v
    have hId (C : Book A M n) : I e u C * I e u C = I e u C := by simp [I, hit]
    simp [hId, mean_hit]
  · simp [he, joint_hit e u v he]

/-- **Mean and variance of the close-pair count.** Choose each of the $M$ labeled codewords
independently and uniformly over all length-$n$ words on a nonempty $q$-letter alphabet.
For natural $e$, let $P$ be the radius-$e$ ball volume divided by $q^n$, and put
$\mu=\binom M2 P$. The number of pairs with distinct labels at distance at most $e$ has mean
$\mu$ and variance $\mu(1-P)$.
No linearity or injectivity is assumed. Distinct edge indicators are pairwise independent,
including pairs sharing one message; this does not assert joint independence of all edges.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.5(1)–(2), p. 88. The exercise asks for typical
distance and suggests Chebyshev. The exact mean μ and variance μ(1−P), including pairs that
share a message label, are proved here. -/
theorem closePair_moments (A : Type*) [Fintype A] [Nonempty A] [DecidableEq A] (M n e : ℕ) :
    let P := ballRatio (Fintype.card A) n e
    let μ := M.choose 2 * P
    avg (fun C : Fin M → Fin n → A ↦ (closePairs e C : ℝ)) = μ ∧
    avg (fun C : Fin M → Fin n → A ↦ ((closePairs e C : ℝ) - μ) ^ 2) = μ * (1 - P) := by
  dsimp only
  have hmean : avg (fun C : Book A M n ↦ (closePairs e C : ℝ)) =
      M.choose 2 * ballRatio (Fintype.card A) n e := by
    simp_rw [count_eq, avg_sum, mean_hit]
    simp [edge_card]
  refine ⟨hmean, ?_⟩
  rw [avg_sq_sub, hmean]
  have expand (C : Book A M n) : (closePairs e C : ℝ) ^ 2 =
      ∑ u : Edge M, ∑ v : Edge M, I e u C * I e v C := by rw [count_eq, sq, sum_mul_sum]
  simp_rw [expand, avg_sum, ep_sq]
  simp [sum_add_distrib, edge_card]
  ring

private theorem avg_mono {S : Type*} [Fintype S] {f g : S → ℝ}
    (h : ∀ s, f s ≤ g s) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun s _ ↦ h s) (Nat.cast_nonneg _)

private theorem avg_mul_const {S : Type*} [Fintype S] (f : S → ℝ) (k : ℝ) :
    avg (fun x ↦ f x * k) = avg f * k := by
  rw [avg, avg, ← sum_mul]; ring

/-- **Upper and lower thresholds for a close pair.** Draw a table uniformly on all maps from
$M$ labels to length-$n$ words over a finite nonempty alphabet. For natural radius $e$, let
$\mu=\binom M2 V_q(n,e)/q^n$. The probability of a close pair is at most $\mu$, whereas the
probability of no close pair is at most $1/(1+\mu)$. Thus along any sequence the first event
becomes rare if $\mu$ tends to zero, and the second if $\mu$ tends to infinity. The count
includes collisions and does not condition the table on injectivity.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.5(1)–(2), p. 88. The exercise asks for asymptotic
high-probability distance bounds. Here the finite close-pair and no-close-pair bounds μ and
1/(1+μ) are proved. -/
theorem closePair_thresholds (A : Type*) [Fintype A] [Nonempty A] [DecidableEq A] (M n e : ℕ) :
    let μ := M.choose 2 * ballRatio (Fintype.card A) n e
    avg (fun C : Fin M → Fin n → A ↦ if 0 < closePairs e C then 1 else 0) ≤ μ ∧
    avg (fun C : Fin M → Fin n → A ↦ if closePairs e C = 0 then 1 else 0) ≤ 1 / (1 + μ) := by
  let P := ballRatio (Fintype.card A) n e
  let μ := M.choose 2 * P
  let X (C : Book A M n) := (closePairs e C : ℝ)
  have hP : 0 ≤ P := by dsimp [P, ballRatio]; positivity
  have hμ : 0 ≤ μ := mul_nonneg (Nat.cast_nonneg _) hP
  obtain ⟨h₁, h₂⟩ := closePair_moments A M n e
  change avg X = μ at h₁
  change avg (fun C ↦ (X C - μ) ^ 2) = μ * (1 - P) at h₂
  refine ⟨(avg_mono (g := X) (fun C ↦ ?_)).trans h₁.le, ?_⟩
  · split_ifs with h
    · change (1 : ℝ) ≤ (closePairs e C : ℝ)
      exact_mod_cast (show 1 ≤ closePairs e C from h)
    · exact Nat.cast_nonneg _
  · let Z (C : Book A M n) : ℝ := if closePairs e C = 0 then 1 else 0
    have hpoint (C : Book A M n) : Z C * (1 + μ) ^ 2 ≤ (X C - (1 + μ)) ^ 2 := by
      by_cases h : closePairs e C = 0
      · simp [Z, X, h]; nlinarith
      · simpa [Z, h] using sq_nonneg (X C - (1 + μ))
    have h := avg_mono hpoint
    rw [avg_mul_const, avg_sq_sub, h₁] at h
    rw [avg_sq_sub, h₁] at h₂
    change avg Z ≤ 1 / (1 + μ)
    apply (le_div_iff₀ (by positivity)).2
    apply le_of_mul_le_mul_right (a := 1 + μ) _ (by positivity)
    nlinarith only [h, h₂, mul_nonneg hμ hP]

open Real MathlibExt.InformationTheory.HammingBallVolume

/-- **Entropy threshold for independently sampled codewords.** Fix a finite nonempty alphabet
of size $q\ge2$, a relative radius $0\le\rho\le1-1/q$, and a gap $\gamma>0$. For all sufficiently
large $n$ and every $M\ge2$, draw an independent uniform word for each label. With $R=\log_q(M)/n$
and $H=H_q(\rho)$ in base $q$, if $2R\le1-H-\gamma$, the probability of a pair within distance
$\lfloor\rho n\rfloor$ is at most $q^{-\gamma n}$. If $2R\ge1-H+\gamma$, the probability that
there is no such pair is at most $4q^{-\gamma n/2}$. Here $H_q$ is entropy normalized to base $q$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.5(1)–(2), p. 88. It asks for inverse-entropy
bounds with slack. The floored radius and bounds q^(−γn) and 4q^(−γn/2) on the two failure
probabilities are obtained here. -/
theorem entropy_thresholds (A : Type*) [Fintype A] [Nonempty A] [DecidableEq A]
    (hq : 2 ≤ Fintype.card A) {ρ γ : ℝ} (hρ : ρ ∈ Set.Icc 0 (1 - 1 / (Fintype.card A : ℝ)))
    (hγ : 0 < γ) : ∃ N : ℕ, ∀ n ≥ N, ∀ M : ℕ, 2 ≤ M →
      let q := Fintype.card A
      let e := ⌊ρ * n⌋₊
      (2 * log M ≤ n * (log q - qaryEntropy q ρ - γ * log q) →
        avg (fun C : Fin M → Fin n → A ↦ if 0 < closePairs e C then 1 else 0) ≤
          (q : ℝ) ^ (-(γ * n))) ∧
      (n * (log q - qaryEntropy q ρ + γ * log q) ≤ 2 * log M →
        avg (fun C : Fin M → Fin n → A ↦ if closePairs e C = 0 then 1 else 0) ≤
          4 * (q : ℝ) ^ (-(γ / 2 * n))) := by
  let q := Fintype.card A
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have hq₀ := zero_lt_one.trans hq'
  have hl := log_pos hq'
  let η := γ / 2 * log q
  have hη : 0 < η := mul_pos (half_pos hγ) hl
  obtain ⟨N, hN⟩ := sum_choose_mul_pow_ge_exp hq hρ.1
    (hρ.2.trans (sub_le_self _ (by positivity))) hη
  refine ⟨max N 1, fun n hn M hM ↦ ?_⟩
  let e := ⌊ρ * n⌋₊
  let V : ℝ := (∑ i ∈ range (e + 1), n.choose i * (q - 1) ^ i : ℕ)
  let H := qaryEntropy q ρ
  let μ := M.choose 2 * ballRatio q n e
  have hV₀ : 0 ≤ V := Nat.cast_nonneg _
  have hVlo : exp (n * H - η * n) ≤ V := hN n (le_of_max_le_left hn)
  have hVhi : V ≤ exp (n * H) := sum_choose_mul_pow_le_exp hq hρ.1 hρ.2
    (Nat.floor_le (mul_nonneg hρ.1 (Nat.cast_nonneg _)))
  have hden : exp (n * log q) = (q : ℝ) ^ n := by rw [exp_nat_mul, exp_log hq₀]
  have hM₀ : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hMexp : exp (2 * log M) = (M : ℝ) ^ 2 := by rw [two_mul, exp_add, exp_log hM₀, sq]
  have hpair : (M.choose 2 : ℝ) * 2 = M * ((M : ℝ) - 1) := by
    have h := Nat.choose_succ_right_eq M 1
    rw [Nat.choose_one_right] at h
    have hn : M.choose 2 * 2 = M * (M - 1) := h
    simpa only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ M by omega), Nat.cast_one, Nat.cast_ofNat]
      using congrArg (fun a : ℕ ↦ (a : ℝ)) hn
  have hp₁ : (M.choose 2 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hp₂ : (M : ℝ) ^ 2 ≤ 4 * M.choose 2 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith [mul_nonneg (sub_nonneg.mpr this) hM₀.le]
  have hμ : μ = M.choose 2 * V / (q : ℝ) ^ n := by dsimp [μ, ballRatio, V]; ring
  have hμ₀ : 0 ≤ μ := by rw [hμ]; positivity
  obtain ⟨upper, lower⟩ := closePair_thresholds A M n e
  constructor
  · intro hR
    apply upper.trans
    change μ ≤ _
    rw [hμ, rpow_def_of_pos hq₀]
    calc _ ≤ (M : ℝ) ^ 2 * exp (n * H) / (q : ℝ) ^ n := by
           gcongr
         _ = exp (2 * log M + n * H - n * log q) := by rw [exp_sub, exp_add, hMexp, hden]
         _ ≤ _ := exp_le_exp.mpr (by dsimp [H, q] at *; linarith only [hR])
  · intro hR
    apply lower.trans
    change 1 / (1 + μ) ≤ 4 * (q : ℝ) ^ (-(γ / 2 * n))
    have hpow : exp (η * n) ≤ 4 * μ := by
      rw [hμ]
      calc _ ≤ exp (2 * log M + (n * H - η * n) - n * log q) :=
             exp_le_exp.mpr (by dsimp [H, η, q] at *; linarith only [hR])
           _ = (M : ℝ) ^ 2 * exp (n * H - η * n) / (q : ℝ) ^ n := by
             rw [exp_sub, exp_add, hMexp, hden]
           _ ≤ (4 * M.choose 2) * V / (q : ℝ) ^ n := by gcongr
           _ = _ := by ring
    rw [rpow_neg hq₀.le, ← div_eq_mul_inv, rpow_def_of_pos hq₀,
      show log (q : ℝ) * (γ / 2 * n) = η * n by dsimp [η]; ring,
      div_le_div_iff₀ (by positivity) (exp_pos _)]
    linarith

end MathlibExt.Combinatorics.Coding.RandomCodePairDistances
