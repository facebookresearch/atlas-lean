/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import MathlibExt.InformationTheory.HammingBall
import Mathlib.Tactic

/-!
# Conditional-expectation construction of a generator matrix

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Algorithm 4.5.1 and Exercise 4.8(1)–(4), pp. 89–90. The
algorithm fixes columns by conditional expectation and the exercise asks for its GV guarantee.
Here correctness is proved under a strict finite ball-volume inequality; no claim is made about
the time to compute the scores.
-/

public section
namespace Cslib.CodingTheory.ConditionalGV

open Finset Matrix
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {k : ℕ}

private def tails (q d : ℕ) : ℕ → ℕ → ℕ
  | 0, w => if w < d then 1 else 0
  | r+1, w => tails q d r w + (q - 1) * tails q d r (w+1)

private def bump (w : (Fin k → F) → ℕ) (v m : Fin k → F) :=
  w m + if m ⬝ᵥ v = 0 then 0 else 1

private def score (d r : ℕ) (w : (Fin k → F) → ℕ) :=
  ∑ m ∈ (univ : Finset (Fin k → F)).erase 0, tails (Fintype.card F) d r (w m)

private noncomputable def pick (d r : ℕ) (w : (Fin k → F) → ℕ) : Fin k → F :=
  (univ.exists_min_image (fun v ↦ score d r (bump w v)) univ_nonempty).choose

omit [DecidableEq F] in
private lemma balance (m : Fin k → F) (hm : m ≠ 0) (H : F → ℕ) :
    Fintype.card F * (∑ v : Fin k → F, H (m ⬝ᵥ v)) = Fintype.card (Fin k → F) * ∑ b, H b := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  change m i ≠ 0 at hi
  have step (b : F) : (∑ v : Fin k → F, H (m ⬝ᵥ v + b)) = ∑ v, H (m ⬝ᵥ v) := by
    let z : Fin k → F := Pi.single i ((m i)⁻¹ * b)
    have hz : m ⬝ᵥ z = b := by simp [z, dotProduct_single, hi]
    have he := Equiv.sum_comp (Equiv.addRight z) (fun v ↦ H (m ⬝ᵥ v))
    change (∑ v : Fin k → F, H (m ⬝ᵥ (v + z))) = _ at he
    simpa only [dotProduct_add, hz] using he
  calc
    _ = ∑ _b : F, ∑ v : Fin k → F, H (m ⬝ᵥ v) := by simp
    _ = ∑ b : F, ∑ v : Fin k → F, H (m ⬝ᵥ v + b) := sum_congr rfl fun b _ ↦ (step b).symm
    _ = ∑ v : Fin k → F, ∑ b : F, H (m ⬝ᵥ v + b) := sum_comm
    _ = ∑ _v : Fin k → F, ∑ b, H b :=
      sum_congr rfl fun v _ ↦ Equiv.sum_comp (Equiv.addLeft (m ⬝ᵥ v)) H
    _ = _ := by simp

private lemma pick_le (d r : ℕ) (w : (Fin k → F) → ℕ) :
    Fintype.card F * score d r (bump w (pick d r w)) ≤ score d (r+1) w := by
  classical
  let q := Fintype.card F
  let V := Fintype.card (Fin k → F)
  have hav (m : Fin k → F) (hm : m ≠ 0) :
      q * ∑ v : Fin k → F, tails q d r (bump w v m) = V * tails q d (r+1) (w m) := by
    let H (b : F) := tails q d r (w m + if b = 0 then 0 else 1)
    have ht : ∑ b, H b = tails q d (r+1) (w m) := by
      rw [← sum_erase_add univ _ (mem_univ (0 : F))]
      have hn (b : F) (hb : b ∈ univ.erase (0 : F)) : H b = tails q d r (w m + 1) := by
        simp only [H, ite_eq_right (mem_erase.mp hb).1]
      rw [sum_congr rfl hn]
      simp [H, tails, q, Nat.add_comm]
    exact (balance m hm H).trans (congrArg (V * ·) ht)
  apply Nat.le_of_mul_le_mul_left (c := V) _ Fintype.card_pos
  calc
    _ = q * ∑ _v : Fin k → F, score d r (bump w (pick d r w)) := by simp [q, V]; ring
    _ ≤ q * ∑ v : Fin k → F, score d r (bump w v) := by
      apply Nat.mul_le_mul_left
      exact sum_le_sum fun v _ ↦ (univ.exists_min_image
        (fun u ↦ score d r (bump w u)) univ_nonempty).choose_spec.2 v (mem_univ v)
    _ = ∑ m ∈ (univ : Finset (Fin k → F)).erase 0, q * ∑ v, tails q d r (bump w v m) := by
      unfold score; rw [sum_comm, mul_sum]
    _ = ∑ m ∈ (univ : Finset (Fin k → F)).erase 0, V * tails q d (r+1) (w m) :=
      sum_congr rfl fun m hm ↦ hav m (mem_erase.mp hm).1
    _ = _ := (mul_sum ..).symm

/-- **Greedy generator by conditional bad-word counts.** Work over a finite field of size $q$
with decidable equality. For each nonzero message of length $k$, track a starting weight $w$.
With $r$ columns left, score a prefix by the sum, over those messages, of the numbers of
length-$r$ field words whose weight added to the tracked weight is below $d$. Select a column
minimizing the next score and update each tracked weight according to whether the message's
dot product with that column is nonzero. This gives a generator with $k$ rows, one column
per step; the choice of minimizer resolves ties.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Algorithm 4.5.1 and Exercise 4.8(1)–(4), pp. 89–90. The
algorithm minimizes the expected number of bad nonzero messages as columns are fixed. Here a
minimizer is selected using unnormalized suffix counts from the accumulated weights, with an
explicit continuation from each prefix. -/
noncomputable def columns (d : ℕ) : (n : ℕ) → ((Fin k → F) → ℕ) → Matrix (Fin k) (Fin n) F
  | 0, _ => fun _ j ↦ Fin.elim0 j
  | n+1, w => let v := pick d n w; fun i ↦ Fin.cons (v i) (columns d n (bump w v) i)

omit [Fintype F] in
private lemma weight_cons {n : ℕ} (v : Fin k → F) (G : Matrix (Fin k) (Fin n) F) (m : Fin k → F) :
    hammingNorm (m ᵥ* (fun i ↦ Fin.cons (v i) (G i))) =
      (if m ⬝ᵥ v = 0 then 0 else 1) + hammingNorm (m ᵥ* G) := by
  change (univ.filter (fun j : Fin (n + 1) ↦
    m ⬝ᵥ (fun i ↦ Fin.cons (α := fun _ ↦ F) (v i) (G i) j) ≠ 0)).card =
    _ + (univ.filter (fun j ↦ m ⬝ᵥ (fun i ↦ G i j) ≠ 0)).card
  simp only [card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  split_ifs <;> simp_all

private lemma score_final {d n : ℕ} (w : (Fin k → F) → ℕ)
    (h : score d n w < Fintype.card F ^ n) :
    ∀ m ≠ 0, d ≤ w m + hammingNorm (m ᵥ* columns d n w) := by
  induction n generalizing w with
  | zero =>
    intro m hm
    by_contra! hh
    have hw : w m < d := by omega
    have hterm := single_le_sum (f := fun v ↦ tails (Fintype.card F) d 0 (w v))
      (fun _ _ ↦ Nat.zero_le _) (mem_erase.mpr ⟨hm, mem_univ m⟩)
    have hle : 1 ≤ score d 0 w := by
      calc 1 = tails (Fintype.card F) d 0 (w m) := by simp [tails, hw]
           _ ≤ _ := hterm
    exact (not_lt_of_ge hle) (by simpa only [pow_zero] using h)
  | succ n ih =>
    let v := pick d n w
    have hmul := (pick_le d n w).trans_lt h
    rw [pow_succ'] at hmul
    have hn := Nat.lt_of_mul_lt_mul_left hmul
    intro m hm
    have := ih (bump w v) hn m hm
    simpa only [columns, weight_cons, bump, Nat.add_assoc] using this

private lemma tails_eq (d r w : ℕ) : tails (Fintype.card F) d r w =
    ∑ z : Fin r → F, (if w + hammingNorm z < d then 1 else 0 : ℕ) := by
  induction r generalizing w with
  | zero => simp [tails, hammingNorm]
  | succ r ih =>
    rw [← (Fin.consEquiv fun _ : Fin (r+1) ↦ F).sum_comp, Fintype.sum_prod_type]
    have step (b : F) (z : Fin r → F) :
        hammingNorm ((Fin.consEquiv fun _ : Fin (r+1) ↦ F) (b,z)) =
          (if b = 0 then 0 else 1) + hammingNorm z := by
      change (univ.filter fun j ↦ Fin.cons (α := fun _ ↦ F) b z j ≠ 0).card =
        _ + (univ.filter fun i ↦ z i ≠ 0).card
      simp only [card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      split_ifs <;> simp_all
    simp_rw [step, ← Nat.add_assoc, ← ih]
    rw [← sum_erase_add univ _ (mem_univ (0 : F))]
    have hn (b : F) (hb : b ∈ univ.erase (0 : F)) :
        tails (Fintype.card F) d r (w + if b = 0 then 0 else 1) =
          tails (Fintype.card F) d r (w + 1) := by rw [ite_eq_right (mem_erase.mp hb).1]
    rw [sum_congr rfl hn]
    simp [tails, Nat.add_comm]

/-- **Distance of the column-by-column generator.** Take a finite field of size $q$ with
 decidable equality, a positive target distance $d$, a message length $k$, and a block length
 $n$. Let $V$ count the length-$n$ field words of Hamming weight below $d$. If
 $(\max\{q^k-1,0\})V<q^n$, construct $G$ by minimizing the conditional bad-word count at each step,
 starting with all message weights zero. The map $m\mapsto mG$ is injective, and every nonzero
 message encodes to a word of weight at least $d$.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Exercise 4.8(1)–(4) and Algorithm 4.5.1, pp. 89–90
(finite correctness criterion; no implementation complexity is asserted). -/
theorem columns_correct (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n d : ℕ) (hd : 0 < d)
    (h : (Fintype.card F ^ k - 1) * #{z : Fin n → F | hammingNorm z < d} < Fintype.card F ^ n) :
    let G := columns (F := F) (k := k) d n (fun _ ↦ 0)
    Function.Injective (fun m ↦ m ᵥ* G) ∧ ∀ m ≠ 0, d ≤ hammingNorm (m ᵥ* G) := by
  intro G
  have hw : score (F := F) (k := k) d n (fun _ ↦ 0) < Fintype.card F ^ n := by
    simpa only [score, tails_eq, Nat.zero_add, sum_boole, sum_const, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, Nat.cast_id] using h
  have hwt (m : Fin k → F) (hm : m ≠ 0) : d ≤ hammingNorm (m ᵥ* G) := by
    simpa only [Nat.zero_add] using score_final (fun _ ↦ 0) hw m hm
  refine ⟨?_, hwt⟩
  intro a b hab
  by_contra hne
  have hh := hwt (a-b) (sub_ne_zero.mpr hne)
  change a ᵥ* G = b ᵥ* G at hab
  rw [Matrix.sub_vecMul, hab, sub_self, hammingNorm_zero] at hh
  omega

/-- **Parameters of the conditionally constructed linear code.** Fix a finite field of $q$
 elements with decidable equality, and natural $k,n,d$ with $d>0$. Write $a=\max\{q-1,0\}$
 and $u=\max\{q^k-1,0\}$. Suppose $u\sum_{0\le j<d}\binom{n}{j}a^j<q^n$. Build $n$ columns
 by minimizing at each stage the total number of low-weight suffixes for the nonzero messages.
 The binary or nonbinary code spanned by the rows has dimension $k$ and Hamming distance at
 least $d$. The zero code is assigned infinite minimum distance.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §4.5, Algorithm 4.5.1 and Exercise 4.8(1)–(4), pp. 89–90. Part (4)
asks for distance and parameters of the constructed GV code. Here a finite strict inequality
using q^k−1 nonzero messages and the ball of weight below d gives full dimension k and distance
at least d, including the stated zero-code convention. -/
theorem code_parameters (F : Type*) [Field F] [Fintype F] [DecidableEq F] (k n d : ℕ)
    (hd : 0 < d) (h : (Fintype.card F ^ k - 1) *
      (∑ j ∈ range d, n.choose j * (Fintype.card F - 1) ^ j) < Fintype.card F ^ n) :
    let G := columns (F := F) (k := k) d n (fun _ ↦ 0)
    Module.finrank F (LinearCode.ofGenerator G) = k ∧
      (d : ℕ∞) ≤ (LinearCode.ofGenerator G).minDist := by
  intro G
  have hball : (univ.filter (fun z : Fin n → F ↦ hammingNorm z < d)) =
      Hamming.ball (0 : Fin n → F) (d-1) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, Hamming.mem_ball, hammingDist_zero_left]
    omega
  obtain ⟨hi, hw⟩ := columns_correct F k n d hd (by
    rw [hball, Hamming.card_ball, Fintype.card_fin, Nat.sub_add_cancel hd]; exact h)
  refine ⟨(LinearMap.finrank_range_of_inj (f := G.vecMulLinear) hi).trans
    (Module.finrank_fin_fun ..), ?_⟩
  rw [LinearCode.minDist_eq_minWeight, LinearCode.le_minWeight_iff]
  intro v hv hn
  obtain ⟨m, rfl⟩ := LinearCode.mem_ofGenerator.mp hv
  exact_mod_cast hw m (fun hm ↦ hn (hm ▸ G.vecMulLinear.map_zero))

end Cslib.CodingTheory.ConditionalGV
