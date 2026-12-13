/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Matrix.PositiveMinors
public import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Fin.Tuple
import Mathlib.Tactic

/-! # Bounded products of permanents on totally positive matrices

For block families with equal row and column multiplicities, the numbers of aligned pairs
in northwest rectangles detect boundedness of a ratio of products of permanents.
The sufficiency proof uses the logarithms of the entries and only the one- and two-row
minors. For necessity a fixed base separates the identity permutation from every other
term of each minor while a parameter grows on one northwest rectangle.
-/

public noncomputable section
namespace Matrix.PermanentalRatio
open Finset Equiv
open scoped BigOperators Matrix

/-- **Generalized square submatrix index.** A block of size $m$ specifies weakly increasing
row and column maps into the ambient $n$ indices. Repeated rows or columns are allowed.
Pairing the two maps at the same position gives the diagonal monomial of the block.

Source: M. Skandera and D. Soskin, *Permanental inequalities for totally positive matrices*,
Electron. J. Combin. 32 (2025), no. 1, P1.14, DOI: 10.37236/13098, read in
[arXiv:2406.00963v1](https://arxiv.org/pdf/2406.00963v1), (17) and the following definition, p. 3,
and (32)–(35), pp. 7–8. -/
abbrev Block (n : ℕ) := Σ m : ℕ, (Fin m →o Fin n) × (Fin m →o Fin n)

private abbrev Slots {n b} (P : Fin b → Block n) := Σ k, Fin (P k).1

private abbrev rows {n b} (P : Fin b → Block n) (x : Slots P) := (P x.1).2.1 x.2

private abbrev cols {n b} (P : Fin b → Block n) (x : Slots P) := (P x.1).2.2 x.2

/-- **Matched index multiplicities.** Each ambient index must occur equally often as a row
in the two block families and equally often as a column. Counts include repetitions both
within a block and across different blocks.

Source: M. Skandera and D. Soskin, *Permanental inequalities for totally positive matrices*,
Electron. J. Combin. 32 (2025), no. 1, P1.14, DOI: 10.37236/13098, read in
[arXiv:2406.00963v1](https://arxiv.org/pdf/2406.00963v1), (33)–(36), p. 8. -/
@[expose] def Balanced {n b d} (P : Fin b → Block n) (Q : Fin d → Block n) : Prop :=
  ∀ i : Fin n,
    (∑ k, ∑ a : Fin (P k).1, if (P k).2.1 a = i then 1 else 0 : ℕ) =
      (∑ k, ∑ a : Fin (Q k).1, if (Q k).2.1 a = i then 1 else 0 : ℕ) ∧
    (∑ k, ∑ a : Fin (P k).1, if (P k).2.2 a = i then 1 else 0 : ℕ) =
      (∑ k, ∑ a : Fin (Q k).1, if (Q k).2.2 a = i then 1 else 0 : ℕ)

/-- **Northwest count of aligned pairs.** Count all diagonal positions of all blocks whose
row is at most $i$ and column at most $j$. This is the northwest prefix sum of the exponent
matrix of the product of diagonal monomials, not of the entire permanent product.

Source: M. Skandera and D. Soskin, *Permanental inequalities for totally positive matrices*,
Electron. J. Combin. 32 (2025), no. 1, P1.14, DOI: 10.37236/13098, read in
[arXiv:2406.00963v1](https://arxiv.org/pdf/2406.00963v1), (27), p. 5, and (39), p. 8. -/
@[expose] def northwest {n b} (P : Fin b → Block n) (i j : Fin n) : ℕ :=
  ∑ k, ∑ a : Fin (P k).1, if (P k).2.1 a ≤ i ∧ (P k).2.2 a ≤ j then 1 else 0

private abbrev TP {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :=
  MetaMathlibExt.Matrix.HasPositiveMinors A

private def nw {n} {α : Type*} [Fintype α] (r c : α → Fin n) (i j : Fin n) : ℕ :=
  ∑ a, if r a ≤ i ∧ c a ≤ j then 1 else 0

private lemma nw_slots {n b} (P : Fin b → Block n) (i j) :
    nw (rows P) (cols P) i j = northwest P i j := by rw [nw, northwest, Fintype.sum_sigma]

-- The two prefix indicators are decreasing. Rearrangement aligns their common support.
private lemma mono_nw {m n} (r c : Fin m →o Fin n) (σ : Perm (Fin m)) (i j) :
    nw (r ∘ σ) c i j ≤ nw r c i j := by
  let u (a : Fin m) : ℕ := if r a ≤ i then 1 else 0
  let v (a : Fin m) : ℕ := if c a ≤ j then 1 else 0
  have hu : Antitone u := by
    intro a b ab; have := r.monotone ab; dsimp [u]; split_ifs <;> omega
  have hv : Antitone v := by
    intro a b ab; have := c.monotone ab; dsimp [v]; split_ifs <;> omega
  have e (a b : Fin m) : (if r a ≤ i ∧ c b ≤ j then 1 else 0 : ℕ) = u a * v b := by
    dsimp [u, v]; split_ifs <;> simp_all
  have h : (∑ a, u (σ a) * v a) ≤ ∑ a, u a * v a :=
    (hu.monovary hv).sum_comp_perm_mul_le_sum_mul
  simpa only [nw, Function.comp_apply, e] using h

-- Summing a first difference over all cuts after the argument telescopes to the last value.
private lemma telesc (f : ℕ → ℝ) (i N : ℕ) (hi : i ≤ N) :
    (∑ k ∈ range N, if i ≤ k then f k - f (k + 1) else 0) = f i - f N := by
  induction N with
  | zero => have := Nat.eq_zero_of_le_zero hi; subst i; simp
  | succ N ih =>
    by_cases h : i ≤ N
    · rw [sum_range_succ, ite_eq_left h, ih h]; ring
    · have e : i = N + 1 := by omega
      subst i; rw [sum_eq_zero, sub_self]; intro a ha
      rw [ite_eq_right (by have := mem_range.mp ha; omega)]

private lemma rect (L : ℕ → ℕ → ℝ) {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    L i j = L i N + (L N j - L N N) + ∑ k ∈ range N, ∑ l ∈ range N,
      if i ≤ k ∧ j ≤ l then (L k l - L (k + 1) l) - (L k (l + 1) - L (k + 1) (l + 1)) else 0 := by
  have e (k : ℕ) : (∑ l ∈ range N, if i ≤ k ∧ j ≤ l then
      (L k l - L (k + 1) l) - (L k (l + 1) - L (k + 1) (l + 1)) else 0) =
      if i ≤ k then (L k j - L k N) - (L (k + 1) j - L (k + 1) N) else 0 := by
    by_cases h : i ≤ k
    · simp only [h, true_and, ite_true]; rw [telesc (fun l ↦ L k l - L (k + 1) l) j N hj]; ring
    · simp [h]
  simp_rw [e]; rw [telesc (fun i ↦ L i j - L i N) i N hi]; ring

private lemma log_minor {n} {A : Matrix (Fin n) (Fin n) ℝ} (h : TP A)
    {a b c d : Fin n} (ab : a < b) (cd : c < d) :
    0 ≤ (Real.log (A a c) - Real.log (A b c)) - (Real.log (A a d) - Real.log (A b d)) := by
  have rr : StrictMono ![a, b] := Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i; exact ab)
  have cc : StrictMono ![c, d] := Fin.strictMono_iff_lt_succ.mpr (by intro i; fin_cases i; exact cd)
  have t := h 2 ![a, b] ![c, d] rr cc; rw [det_fin_two] at t
  change 0 < A a c * A b d - A a d * A b c at t
  have l := Real.log_le_log (mul_pos (h.entry_pos a d) (h.entry_pos b c)) (le_of_lt (sub_pos.mp t))
  rw [Real.log_mul (h.entry_pos a d).ne' (h.entry_pos b c).ne',
    Real.log_mul (h.entry_pos a c).ne' (h.entry_pos b d).ne'] at l; linarith

-- The rectangular expansion separates two marginal terms from the mixed differences.
-- Only nonnegative mixed differences survive after comparing equally balanced families.
private lemma log_compare {n} {α β : Type} [Fintype α] [Fintype β]
    (r c : α → Fin n) (s d : β → Fin n) (A : Matrix (Fin n) (Fin n) ℝ) (h : TP A)
    (row : ∀ f : Fin n → ℝ, ∑ a, f (r a) = ∑ b, f (s b))
    (col : ∀ f : Fin n → ℝ, ∑ a, f (c a) = ∑ b, f (d b))
    (pref : ∀ i j, nw r c i j ≤ nw s d i j) :
    (∑ a, Real.log (A (r a) (c a))) ≤ ∑ b, Real.log (A (s b) (d b)) := by
  classical
  cases n with
  | zero =>
    let _ : IsEmpty α := ⟨fun x ↦ (r x).elim0⟩; let _ : IsEmpty β := ⟨fun x ↦ (s x).elim0⟩; simp
  | succ n =>
    let I (k : ℕ) := Fin.ofNat (n + 1) k
    let L (k l : ℕ) := Real.log (A (I k) (I l))
    let δ (k l : ℕ) := (L k l - L (k + 1) l) - (L k (l + 1) - L (k + 1) (l + 1))
    have valI (k : ℕ) (hk : k ≤ n) : (I k).val = k := Nat.mod_eq_of_lt (by omega)
    have Iv (a : Fin (n + 1)) : I a.val = a := Fin.ext (valI _ (by omega))
    have pos (k l : ℕ) (hk : k ∈ range n) (hl : l ∈ range n) : 0 ≤ δ k l := by
      apply log_minor h
      · change (I k).val < (I (k + 1)).val
        rw [valI k (mem_range.mp hk).le, valI (k + 1) (mem_range.mp hk)]; omega
      · change (I l).val < (I (l + 1)).val
        rw [valI l (mem_range.mp hl).le, valI (l + 1) (mem_range.mp hl)]; omega
    have decomp {γ : Type} [Fintype γ] (u v : γ → Fin (n + 1)) :
        (∑ a, Real.log (A (u a) (v a))) = (∑ a, L (u a).val n) + (∑ a, (L n (v a).val - L n n)) +
          ∑ k ∈ range n, ∑ l ∈ range n, (nw u v (I k) (I l) : ℝ) * δ k l := by
      calc
        _ = ∑ a, (L (u a).val n + (L n (v a).val - L n n) + ∑ k ∈ range n, ∑ l ∈ range n,
            if (u a).val ≤ k ∧ (v a).val ≤ l then δ k l else 0) := by
          apply sum_congr rfl; intro a _
          have e := rect L (i := (u a).val) (j := (v a).val) (N := n) (by omega) (by omega)
          simpa only [L, Iv, δ] using e
        _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, Finset.sum_comm (s := univ) (t := range n)]
          congr 1; apply sum_congr rfl; intro k hk
          rw [Finset.sum_comm]; apply sum_congr rfl; intro l hl; unfold nw; push_cast
          rw [sum_mul]; apply sum_congr rfl; intro a _
          simp only [Fin.le_def, valI k (mem_range.mp hk).le, valI l (mem_range.mp hl).le]
          split_ifs <;> simp
    rw [decomp r c, decomp s d, row (fun i ↦ L i.val n), col (fun j ↦ L n j.val - L n n)]
    apply add_le_add_right; apply sum_le_sum; intro k hk; apply sum_le_sum; intro l hl
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast pref (I k) (I l)) (pos k l hk hl)

private def aligned {n} (A : Matrix (Fin n) (Fin n) ℝ) (B : Block n) :=
  ∏ a, A (B.2.1 a) (B.2.2 a)

private def allDiag {n b} (A : Matrix (Fin n) (Fin n) ℝ) (P : Fin b → Block n) :=
  ∏ k, aligned A (P k)

private abbrev fac {n b} (P : Fin b → Block n) : ℝ := ∏ k, ((P k).1.factorial : ℝ)

/-- **Product of generalized submatrix permanents.** For a family of blocks in a real
square matrix, take the product of the actual permanents after repeating indices as specified.
The permanent counts every permutation of the positions, even for repeated indices.

Source: M. Skandera and D. Soskin, *Permanental inequalities for totally positive matrices*,
Electron. J. Combin. 32 (2025), no. 1, P1.14, DOI: 10.37236/13098, read in
[arXiv:2406.00963v1](https://arxiv.org/pdf/2406.00963v1), (32)–(33), pp. 7–8. -/
@[expose] def permanentProduct {n b} (A : Matrix (Fin n) (Fin n) ℝ) (P : Fin b → Block n) : ℝ :=
  ∏ k, (A.submatrix (P k).2.1 (P k).2.2).permanent

private lemma compare_prod {n} {α β : Type} [Fintype α] [Fintype β]
    (r c : α → Fin n) (s d : β → Fin n)
    (A : Matrix (Fin n) (Fin n) ℝ) (h : TP A)
    (row : ∀ f : Fin n → ℝ, ∑ a, f (r a) = ∑ b, f (s b))
    (col : ∀ f : Fin n → ℝ, ∑ a, f (c a) = ∑ b, f (d b))
    (pref : ∀ i j, nw r c i j ≤ nw s d i j) :
    (∏ a, A (r a) (c a)) ≤ ∏ b, A (s b) (d b) := by
  apply (Real.log_le_log_iff (prod_pos (fun a _ ↦ h.entry_pos _ _)) (prod_pos (fun a _ ↦
    h.entry_pos _ _))).mp
  rw [Real.log_prod (fun a _ ↦ (h.entry_pos _ _).ne'),
    Real.log_prod (fun a _ ↦ (h.entry_pos _ _).ne')]
  exact log_compare _ _ _ _ _ h row col pref

-- The identity is one permanent summand, and the prefix order makes it the largest.
private lemma sandwich {n} (A : Matrix (Fin n) (Fin n) ℝ) (h : TP A) (B : Block n) :
    aligned A B ≤ (A.submatrix B.2.1 B.2.2).permanent ∧
    (A.submatrix B.2.1 B.2.2).permanent ≤ B.1.factorial * aligned A B := by
  let term (σ : Perm (Fin B.1)) := ∏ i, A (B.2.1 (σ i)) (B.2.2 i)
  change _ ≤ ∑ σ, term σ ∧ _; constructor
  · exact (single_le_sum (f := term) (fun σ _ ↦ (prod_pos (fun i _ ↦ h.entry_pos _ _)).le)
      (mem_univ (1 : Perm (Fin B.1))) : term 1 ≤ _)
  · calc
      (∑ σ, term σ) ≤ ∑ _σ : Perm (Fin B.1), aligned A B := by
        apply sum_le_sum; intro σ _; apply compare_prod (B.2.1 ∘ σ) B.2.2 B.2.1 B.2.2 A h
        · intro f; exact Equiv.sum_comp σ (fun i ↦ f (B.2.1 i))
        · intro _; rfl
        · exact mono_nw _ _ _
      _ = _ := by simp [Fintype.card_perm]

private lemma diagPos {n b} {A : Matrix (Fin n) (Fin n) ℝ} (h : TP A) (P : Fin b → Block n) :
    0 < allDiag A P := prod_pos fun k _ ↦ prod_pos fun i _ ↦ h.entry_pos ((P k).2.1 i) ((P k).2.2 i)

private lemma productSandwich {n b} (A : Matrix (Fin n) (Fin n) ℝ) (h : TP A)
    (P : Fin b → Block n) :
    allDiag A P ≤ permanentProduct A P ∧ permanentProduct A P ≤ fac P * allDiag A P := by
  constructor
  · exact Finset.prod_le_prod₀ (fun k _ ↦ (prod_pos (fun i _ ↦ h.entry_pos _ _)).le) (fun k _ ↦
      (sandwich A h (P k)).1)
  · rw [allDiag, fac, ← prod_mul_distrib]
    apply Finset.prod_le_prod₀ _ (fun k _ ↦ (sandwich A h (P k)).2)
    intro k _; exact (prod_pos (fun i _ ↦ h.entry_pos _ _) : 0 < aligned A (P k)).le.trans
      (sandwich A h _).1

private lemma hist {α : Type} [Fintype α] {n} (r : α → Fin n) (f : Fin n → ℝ) :
    (∑ a, f (r a)) = ∑ i, ((∑ a, if r a = i then 1 else 0 : ℕ) : ℝ) * f i := by
  simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul, ite_mul, zero_mul,
    one_mul]; rw [sum_comm]; simp

private lemma diag_compare {n b d} (A : Matrix (Fin n) (Fin n) ℝ) (h : TP A)
    (P : Fin b → Block n) (Q : Fin d → Block n) (balance : Balanced P Q)
    (le : ∀ i j, northwest P i j ≤ northwest Q i j) : allDiag A P ≤ allDiag A Q := by
  have H := compare_prod (rows P) (cols P) (rows Q) (cols Q) A h
  unfold allDiag aligned; rw [← Fintype.prod_sigma', ← Fintype.prod_sigma']; apply H
  · intro f; rw [hist (rows P), hist (rows Q)]; apply sum_congr rfl; intro i _
    simp only [Fintype.sum_sigma]; rw [(balance i).1]
  · intro f; rw [hist (cols P), hist (cols Q)]; apply sum_congr rfl; intro i _
    simp only [Fintype.sum_sigma]; rw [(balance i).2]
  · simpa only [nw_slots] using le

/-- **Factorial bound for a permanental ratio.** For a strictly totally positive real square
matrix, suppose the numerator and denominator block families have matched row and column
multiplicities. If every numerator northwest count is at most the corresponding denominator
count, their permanent ratio is at most the product of the factorials of the numerator sizes.
Indices within blocks may repeat, and the denominator is strictly positive.

Source: M. Skandera and D. Soskin, *Permanental inequalities for totally positive matrices*,
Electron. J. Combin. 32 (2025), no. 1, P1.14, DOI: 10.37236/13098, read in
[arXiv:2406.00963v1](https://arxiv.org/pdf/2406.00963v1), Proposition 3.2 (37), p. 8,
and Theorem 3.3 (38)–(40), pp. 8–9. The logarithmic argument and the cases of empty
matrices or families are proved here. -/
theorem ratio_le_factorials {n b d} (P : Fin b → Block n) (Q : Fin d → Block n)
    (balance : Balanced P Q) (le : ∀ i j, northwest P i j ≤ northwest Q i j)
    (A : Matrix (Fin n) (Fin n) ℝ) (h : MetaMathlibExt.Matrix.HasPositiveMinors A) :
    permanentProduct A P / permanentProduct A Q ≤ ∏ k, ((P k).1.factorial : ℝ) := by
  have low := (productSandwich A h Q).1
  apply (div_le_iff₀ ((diagPos h Q).trans_le low)).mpr
  exact (productSandwich A h P).2.trans (mul_le_mul_of_nonneg_left
    ((diag_compare A h P Q balance le).trans low) (by positivity))

-- A large fixed base separates the identity from all other terms of every true minor.
-- The variable on one prefix can only increase that separation.
private def base (n : ℕ) : ℝ := (n.factorial : ℝ) + 1

private def family {n} (k l : Fin n) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  of fun i j ↦ base n ^ (i.val * j.val) * t ^ (if i ≤ k ∧ j ≤ l then 1 else 0 : ℕ)

private def degPair {n} {α : Type} [Fintype α] (r c : α → Fin n) := ∑ a, (r a).val * (c a).val

private lemma evalMon {n} {α : Type} [Fintype α] (r c : α → Fin n) (k l : Fin n) (t : ℝ) :
    (∏ a, family k l t (r a) (c a)) = base n ^ degPair r c * t ^ nw r c k l := by
  simp only [family, of_apply, prod_mul_distrib, degPair, nw, Finset.prod_pow_eq_pow_sum]

private lemma strict_deg {n m} (r c : Fin m → Fin n) (hr : StrictMono r) (hc : StrictMono c)
    (σ : Perm (Fin m)) (ne : σ ≠ 1) : degPair (r ∘ σ) c < degPair r c := by
  let u (a : Fin m) := (r a).val; let v (a : Fin m) := (c a).val
  have hu : StrictMono u := hr; have hv : StrictMono v := hc
  apply (hu.monotone.monovary hv.monotone).sum_comp_perm_mul_lt_sum_mul_iff.mpr
  intro h; have mono : StrictMono σ := by
    intro a b ab; have le := h (hv ab); have eq : σ a ≠ σ b := σ.injective.ne ab.ne
    exact lt_of_le_of_ne (hu.le_iff_le.mp le) eq
  exact ne (Equiv.ext (fun i ↦ congrFun mono.eq_id i))

private lemma family_tp {n} (k l : Fin n) (t : ℝ) (ht : 1 ≤ t) : TP (family k l t) := by
  classical
  intro m r c hr hc
  let B := base n
  have B1 : 1 ≤ B := by dsimp [B, base]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have Bpos := lt_of_lt_of_le zero_lt_one B1
  have tpos := lt_of_lt_of_le zero_lt_one ht
  let term (σ : Perm (Fin m)) := ∏ a, family k l t (r (σ a)) (c a)
  let D := term 1
  have tv (σ : Perm (Fin m)) : term σ = B ^ degPair (r ∘ σ) c * t ^ nw (r ∘ σ) c k l :=
    evalMon _ _ _ _ _
  have diag : D = B ^ degPair r c * t ^ nw r c k l := tv 1
  have dpos : 0 < D := by rw [diag]; positivity
  have small (σ : Perm (Fin m)) (ne : σ ≠ 1) : term σ ≤ D / B := by
    apply (le_div_iff₀ Bpos).mpr; rw [tv, diag]; calc
      _ = B ^ (degPair (r ∘ σ) c + 1) * t ^ nw (r ∘ σ) c k l := by rw [pow_succ]; ring
      _ ≤ _ := by
        apply mul_le_mul (pow_le_pow_right₀ B1 (strict_deg r c hr hc σ ne))
          (pow_le_pow_right₀ ht _) (by positivity) (by positivity)
        exact mono_nw ⟨r, hr.monotone⟩ ⟨c, hc.monotone⟩ σ k l
  let others := (univ : Finset (Perm (Fin m))).erase 1
  have rest : ∑ σ ∈ others, -(D / B) ≤ ∑ σ ∈ others, Perm.sign σ • term σ := by
    apply sum_le_sum; intro σ hs; have ne := (mem_erase.mp hs).1; have bound := small σ ne
    rcases Int.units_eq_one_or (Perm.sign σ) with eq | eq
    · rw [eq, one_smul]; have pos : 0 < term σ := by rw [tv]; positivity
      exact le_trans (neg_nonpos.mpr (div_nonneg dpos.le Bpos.le)) pos.le
    · simpa [eq] using neg_le_neg bound
  have size : (others.card : ℝ) < B := by
    have card : others.card ≤ Fintype.card (Perm (Fin m)) := card_le_univ _
    rw [Fintype.card_perm, Fintype.card_fin] at card
    have mn : m ≤ n := by simpa using Fintype.card_le_of_injective r hr.injective
    have e : (others.card : ℝ) ≤ n.factorial := by exact_mod_cast card.trans (Nat.factorial_le mn)
    dsimp [B, base]; linarith
  have rempos : 0 < D - (others.card : ℝ) * (D / B) := by
    have h := mul_lt_mul_of_pos_right size (div_pos dpos Bpos)
    rw [show B * (D / B) = D by field_simp] at h; linarith
  rw [det_apply]; change 0 < ∑ σ, Perm.sign σ • term σ
  rw [← sum_erase_add _ _ (mem_univ (1 : Perm (Fin m))), map_one, one_smul]
  change 0 < (∑ σ ∈ others, Perm.sign σ • term σ) + D
  simp only [sum_const, nsmul_eq_mul] at rest; linarith

private lemma diagFamily {n b} (P : Fin b → Block n) (k l : Fin n) (t : ℝ) :
    allDiag (family k l t) P = base n ^ degPair (rows P) (cols P) * t ^ northwest P k l := by
  rw [← nw_slots, ← evalMon, Fintype.prod_sigma]; rfl

private lemma exceeds {n b d} (P : Fin b → Block n) (Q : Fin d → Block n) (k l : Fin n)
    (gap : northwest Q k l < northwest P k l) (K : ℝ) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, TP A ∧ K < permanentProduct A P / permanentProduct A Q := by
  let U := base n ^ degPair (rows P) (cols P)
  let V := base n ^ degPair (rows Q) (cols Q)
  have bpos : 0 < base n := by unfold base; positivity
  have up : 0 < U := pow_pos bpos _; have vp : 0 < V := pow_pos bpos _
  have fp : 0 < fac Q := prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  let t := max 1 (K * (fac Q * V) / U) + 1
  have t1 : 1 ≤ t := by have := le_max_left (1 : ℝ) (K * (fac Q * V) / U); dsimp [t]; linarith
  have scale : K * (fac Q * V) < U * t := by
    have h := le_max_right (1 : ℝ) (K * (fac Q * V) / U); have e : K * (fac Q * V) / U < t := by
      dsimp [t]; linarith
    simpa only [mul_comm U t] using (div_lt_iff₀ up).mp e
  let A := family k l t; have tp := family_tp k l t t1; refine ⟨A, tp, ?_⟩
  have lp := (productSandwich A tp P).1; have uq := (productSandwich A tp Q).2
  have pq := (diagPos tp Q).trans_le (productSandwich A tp Q).1
  apply (lt_div_iff₀ pq).mpr
  rcases lt_or_ge K 0 with neg|nonneg
  · exact (mul_neg_of_neg_of_pos neg pq).trans ((diagPos tp P).trans_le lp)
  rw [diagFamily] at lp uq
  have e : K * (fac Q * (V * t ^ northwest Q k l)) < U * t ^ northwest P k l := by
    calc
      _ = (K * (fac Q * V)) * t ^ northwest Q k l := by ring
      _ < (U * t) * t ^ northwest Q k l := mul_lt_mul_of_pos_right scale (pow_pos
        (lt_of_lt_of_le zero_lt_one t1) _)
      _ = U * t ^ (northwest Q k l + 1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 gap) up.le
  exact (mul_le_mul_of_nonneg_left uq nonneg).trans_lt (e.trans_le lp)

/-- **Boundedness criterion for ratios of permanents.** For two matched block families,
the ratio of their products of submatrix permanents is bounded above over all strictly
totally positive real $n\times n$ matrices if and only if the numerator's northwest counts
are at most the denominator's at every cut. A failed cut gives arbitrarily large ratios
on strictly totally positive matrices, not just on their closure.

Source: M. Skandera and D. Soskin, *Permanental inequalities for totally positive matrices*,
Electron. J. Combin. 32 (2025), no. 1, P1.14, DOI: 10.37236/13098, read in
[arXiv:2406.00963v1](https://arxiv.org/pdf/2406.00963v1), Theorem 3.3 (38)–(40), pp. 8–9.
Skandera and Soskin use the northwest step matrix $E^{k,\ell}(t)$ in (29), p. 6, and in the
proof of Theorem 3.3, p. 9. Here the factor $B^{ij}$, with $B=n!+1$, makes that witness
strictly totally positive for every $t\ge1$. The logarithmic argument and empty-size cases
are proved here. -/
theorem bounded_iff_northwest {n b d} (P : Fin b → Block n) (Q : Fin d → Block n)
    (balance : Balanced P Q) :
    (∃ K : ℝ, ∀ A : Matrix (Fin n) (Fin n) ℝ, MetaMathlibExt.Matrix.HasPositiveMinors A →
      permanentProduct A P / permanentProduct A Q ≤ K) ↔ ∀ i j,
        northwest P i j ≤ northwest Q i j := by
  constructor
  · rintro ⟨K, hK⟩ i j; by_contra! gap; obtain ⟨A, tp, h⟩ := exceeds P Q i j gap K
    exact h.not_ge (hK A tp)
  · intro le; exact ⟨fac P, ratio_le_factorials P Q balance le⟩

end Matrix.PermanentalRatio
