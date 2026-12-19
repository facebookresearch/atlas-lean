/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Nat.Defs
public import MathlibExt.Combinatorics.Words.CobhamUniformMorphism
import MathlibExt.Combinatorics.Words.Automatic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Ring


/-!
# Automatic sequences from digit recurrences

Proves the Allouche–Shallit criterion by storing bounded shifted subsequences at
all depths up to the recurrence depth, together with a finite initial-segment tag.
These finite states are closed under digit decimation, so the sequence has a finite
kernel and is automatic by the Eilenberg bridge.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Theorem 2, quoting Allouche and Shallit
(2012), Theorem 2.2 (`jis-2026-26.4.1-thm-2`).
-/

namespace MetaMathlibExt

private theorem kernel_finite_of_state {A S : Type} [Finite A] [Finite S]
    (U : ℕ → A) (W : ℕ → S) (q : ℕ) (hq : 0 < q)
    (ho : Function.FactorsThrough U W)
    (hs : ∀ d, d < q → Function.FactorsThrough (fun n => W (q * n + d)) W) :
    (kKernel q U).Finite := by
  have hdec : ∀ e r, r < q ^ e →
      Function.FactorsThrough (fun n => W (q ^ e * n + r)) W := by
    intro e
    induction e with
    | zero =>
      intro r hr n m h
      have : r = 0 := by simpa using hr
      simpa [this] using h
    | succ e ih =>
      intro r hr n m h
      have hp : 0 < q ^ e := pow_pos hq _
      have hd : r / q ^ e < q := by
        apply (Nat.div_lt_iff_lt_mul hp).2
        simpa [pow_succ, mul_comm] using hr
      have ht := ih (r % q ^ e) (Nat.mod_lt _ hp) (hs _ hd h)
      convert ht using 1 <;> dsimp only at * <;> congr 1 <;>
        rw [pow_succ] <;> nlinarith [Nat.div_add_mod r (q ^ e)]
  have : Nonempty A := ⟨U 0⟩
  apply (Set.finite_range (fun g : S → A => g ∘ W)).subset
  rintro V ⟨e, r, hr, rfl⟩
  obtain ⟨g, hg⟩ := (Function.factorsThrough_iff _).1
    (fun _ _ h => ho (hdec e r hr h))
  exact ⟨g, hg.symm⟩
private def recurrenceState {A : Type} (U : ℕ → A) (q t L N n : ℕ) :
    Fin (N + 1) × (∀ i : Fin (t + 1), Fin (2 * L + 1) → Fin (q ^ i.val) → A) :=
  (⟨min n N, by omega⟩, fun i c r => U (q ^ i.val * (n + c.val - L) + r.val))
private theorem recurrenceState_output {A : Type} (U : ℕ → A) (q t L N : ℕ) :
    Function.FactorsThrough U (recurrenceState U q t L N) := by
  intro n m h
  have := congr_fun (congr_fun (congr_fun (congr_arg Prod.snd h)
    ⟨0, by omega⟩) ⟨L, by omega⟩) ⟨0, by simp⟩
  simpa [recurrenceState] using this
private theorem recurrenceState_step {A : Type} (U : ℕ → A) (q : ℕ) (hq : 2 ≤ q)
    (t a b n₀ : ℕ)
    (f : ℕ → ((Fin (a + b + 1) ⊕
      {p : ℕ × ℕ // p.1 ≤ t ∧ p.2 < q ^ p.1 ∧ p ≠ (0, 0)}) → A) → A)
    (hf : ∀ n, n₀ ≤ n → ∀ j, j < q ^ (t + 1) →
      U (q ^ (t + 1) * n + j) =
        f j (Sum.elim (fun i => U (n + i - a)) (fun p => U (q ^ p.1.1 * n + p.1.2))))
    (d : ℕ) (hd : d < q) :
    Function.FactorsThrough (fun n => recurrenceState U q t (q * (a + b + 1))
      (q * (a + b + 1) + n₀) (q * n + d))
      (recurrenceState U q t (q * (a + b + 1)) (q * (a + b + 1) + n₀)) := by
  let L := q * (a + b + 1)
  let N := L + n₀
  intro n m h
  have htag : min n N = min m N := congr_arg (fun s => s.1.val) h
  by_cases hn : n < N
  · have hnm : n = m := by
      rw [min_eq_left (by omega)] at htag
      omega
    subst m
    rfl
  have hm : N ≤ m := by
    rw [min_eq_right (by omega)] at htag
    omega
  have hnL : L ≤ n := by dsimp [N] at hn; omega
  have hmL : L ≤ m := by dsimp [N] at hm; omega
  have hvalues := congr_arg Prod.snd h
  apply Prod.ext
  · apply Fin.ext
    change min (q * n + d) N = min (q * m + d) N
    have hqn : N ≤ q * n + d := by nlinarith
    have hqm : N ≤ q * m + d := by nlinarith
    rw [min_eq_right hqn, min_eq_right hqm]
  funext i c r
  change U (q ^ i.val * (q * n + d + c.val - L) + r.val) =
    U (q ^ i.val * (q * m + d + c.val - L) + r.val)
  let D := d + c.val + (q - 1) * L
  let v := D / q
  let z := D % q
  have hqpos : 0 < q := by omega
  have hz : z < q := Nat.mod_lt _ hqpos
  have hqsub : q - 1 + 1 = q := by omega
  have hc : c.val ≤ 2 * L := by have := c.isLt; omega
  have hlo : a ≤ v := by
    apply (Nat.le_div_iff_mul_le hqpos).2
    have haL : a * q ≤ L := by dsimp [L]; nlinarith
    have hmul : L ≤ (q - 1) * L := by nlinarith
    dsimp [D]
    omega
  have hhi : v + b ≤ 2 * L := by
    have hbL : b ≤ 2 * L := by dsimp [L]; nlinarith
    have hdiv : v < 2 * L - b + 1 := by
      apply (Nat.div_lt_iff_lt_mul hqpos).2
      have hsub := Nat.sub_add_cancel hbL
      dsimp [D]
      have hL : L = q * (a + b + 1) := rfl
      nlinarith
    omega
  have hv : v < 2 * L + 1 := by omega
  have hsplit : ∀ x, L ≤ x → q * x + d + c.val - L = q * (x + v - L) + z := by
    intro x hx
    have hxv : L ≤ x + v := by omega
    have hxc : L ≤ q * x + d + c.val := by nlinarith
    have h1 := Nat.sub_add_cancel hxv
    have h2 := Nat.sub_add_cancel hxc
    have h3 := Nat.div_add_mod D q
    change q * v + z = d + c.val + (q - 1) * L at h3
    nlinarith [congr_arg (fun y : ℕ => q * y) h1,
      congr_arg (fun y : ℕ => y * L) hqsub]
  have hres : q ^ i.val * z + r.val < q ^ (i.val + 1) := by
    rw [pow_succ]
    have hr := r.isLt
    nlinarith
  rw [hsplit n hnL, hsplit m hmL]
  by_cases hi : i.val < t
  · have hvv := congr_fun (congr_fun (congr_fun hvalues ⟨i.val + 1, by omega⟩)
      ⟨v, hv⟩) ⟨q ^ i.val * z + r.val, hres⟩
    change U (q ^ (i.val + 1) * (n + v - L) + (q ^ i.val * z + r.val)) =
      U (q ^ (i.val + 1) * (m + v - L) + (q ^ i.val * z + r.val)) at hvv
    convert hvv using 1 <;> congr 1 <;> rw [pow_succ] <;> ring
  have hit : i.val = t := by have := i.isLt; omega
  have hnn : n₀ ≤ n + v - L := by dsimp [N] at hn; omega
  have hmn : n₀ ≤ m + v - L := by dsimp [N] at hm; omega
  have hres' : q ^ t * z + r.val < q ^ (t + 1) := by simpa [hit] using hres
  have heq : ∀ x, q ^ i.val * (q * (x + v - L) + z) + r.val =
      q ^ (t + 1) * (x + v - L) + (q ^ t * z + r.val) := by
    intro x
    simp only [hit, pow_succ]
    ring
  rw [heq n, heq m, hf _ hnn _ hres', hf _ hmn _ hres']
  congr 1
  funext s
  cases s with
  | inl k =>
    have hk : v + k.val - a < 2 * L + 1 := by have := k.isLt; omega
    have hvv := congr_fun (congr_fun (congr_fun hvalues ⟨0, by omega⟩)
      ⟨v + k.val - a, hk⟩) ⟨0, by simp⟩
    have hindex : ∀ x, L ≤ x → (x + v - L) + k.val - a =
        x + (v + k.val - a) - L := by
      intro x hx
      omega
    simpa [recurrenceState, hindex n hnL, hindex m hmL] using hvv
  | inr p =>
    exact congr_fun (congr_fun (congr_fun hvalues ⟨p.val.1, by have := p.property.1; omega⟩)
      ⟨v, hv⟩) ⟨p.val.2, p.property.2.1⟩
/-- **Allouche–Shallit criterion for automatic sequences.** Let $A$ be a finite set,
$U : \mathbb{N} \to A$ a sequence and $q \ge 2$ a natural number. Let $t, a, b, n_0$ be natural
numbers, let $P$ be the set of pairs $(i, j')$ of natural numbers with $i \le t$, $j' < q^i$ and
$(i, j') \ne (0, 0)$, and for each natural number $j$ let $f_j$ map families of elements of $A$
indexed by the disjoint union of $\{0, 1, \dots, a + b\}$ and $P$ to $A$. Suppose that for all
$n \ge n_0$ and $j < q^{t+1}$, $U(q^{t+1} n + j)$ is the value of $f_j$ at the family sending
$k \in \{0, \dots, a + b\}$ to $U(n + k - a)$ and $(i, j') \in P$ to $U(q^i n + j')$, where
$n + k - a$ is read as $0$ when it is negative. Then $U$ is $q$-automatic.

The arguments $U(n - a), \dots, U(n + b)$ are truncated only when $n < a$, which is harmless
since only large $n$ matter; the paper notes that the order of the arguments plays no role.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Theorem 2, quoting Allouche and Shallit
(2012), Theorem 2.2 (`jis-2026-26.4.1-thm-2`). -/
public theorem isKAutomaticSequence_of_digit_recurrence {A : Type} [Fintype A]
    (U : ℕ → A) (q : ℕ) (hq : 2 ≤ q) (t a b n₀ : ℕ)
    (f : ℕ → ((Fin (a + b + 1) ⊕
      {p : ℕ × ℕ // p.1 ≤ t ∧ p.2 < q ^ p.1 ∧ p ≠ (0, 0)}) → A) → A)
    (hf : ∀ n, n₀ ≤ n → ∀ j, j < q ^ (t + 1) →
      U (q ^ (t + 1) * n + j) =
        f j (Sum.elim (fun i => U (n + i - a)) (fun p => U (q ^ p.1.1 * n + p.1.2)))) :
    IsKAutomaticSequence q U := by
  apply (isKAutomatic_iff_isKAutomaticSequence q U).1
  refine ⟨hq, ?_⟩
  rw [Set.finite_coe_iff]
  exact kernel_finite_of_state U
    (recurrenceState U q t (q * (a + b + 1)) (q * (a + b + 1) + n₀)) q (by omega)
    (recurrenceState_output U q t _ _) (recurrenceState_step U q hq t a b n₀ f hf)
end MetaMathlibExt
