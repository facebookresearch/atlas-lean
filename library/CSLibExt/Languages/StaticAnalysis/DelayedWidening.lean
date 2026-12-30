/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.StaticAnalysis.WideningNarrowing
public import MathlibExt.Order.OmegaCompletePartialOrder.ContinuousHom

/-!
# Delayed widening iteration

On a pointed ω-complete partial order, a monotone map preserving suprema of increasing
ω-chains and a widening give an ascending iteration that stabilizes above the least fixed
point, even when widening starts only after a finite delay.
-/

@[expose] public section

namespace Cslib.StaticAnalysis

open Cslib.AbstractInterpretation OmegaCompletePartialOrder

open Classical in
/-- **Iteration with a delay before widening.** For a self-map $F$ of a partial order with
bottom, a binary operation $\nabla$ and a natural number $k$, start at $u_0 = \bot$.
Keep $u_n$ if $F(u_n) \le u_n$. Otherwise take $u_{n+1} = F(u_n)$ for $n < k$ and
$u_{n+1} = u_n \nabla F(u_n)$ for $n \ge k$. -/
noncomputable def delayedWidenIterate {L : Type*} [PartialOrder L] [OrderBot L]
    (F : L → L) (widen : L → L → L) (k : ℕ) : ℕ → L
  | 0 => ⊥
  | n + 1 =>
    let a := delayedWidenIterate F widen k n
    if F a ≤ a then a else if n < k then F a else widen a (F a)

private theorem exists_prefixed_of_widening {L : Type*} [PartialOrder L] {F : L → L}
    (hF : Monotone F) {widen : L → L → L} (hw : IsWidening widen) (v : ℕ → L)
    (hv : Monotone v) (h₀ : v 0 ≤ F (v 0))
    (hstep : ∀ n, ¬ F (v n) ≤ v n → v (n + 1) = widen (v n) (F (v n))) :
    ∃ n, F (v n) ≤ v n := by
  by_contra! hfail
  let x : ℕ → L := fun n => Nat.casesOn n (v 0) (fun i => F (v i))
  have hx : Monotone x := by
    apply monotone_nat_of_le_succ
    rintro (_ | n)
    · exact h₀
    · exact hF (hv (Nat.le_succ n))
  apply hw.2 x hx v rfl (fun n => hstep n (hfail n))
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [hstep n (hfail n)]
  exact lt_of_le_not_ge (hw.1 _ _).1 (fun h => hfail n ((hw.1 _ _).2.trans h))

/-- **Delayed widening iteration.** Let $L$ be an ω-complete partial order with bottom,
$F$ a monotone self-map preserving suprema of increasing ω-chains, and $\nabla$ a widening.
For any natural delay $k$, the delayed widening iterates $u_n$ from bottom are nondecreasing.
For $n \le k$, if $F(u_j) \not\le u_j$ for every $j < n$, then $u_n = F^n(\bot)$.
From some index $N$ onward all iterates equal $u_N$, with $F(u_N) \le u_N$ and
$\operatorname{lfp}(F) \le u_N$.

Source: [P. Cousot and R. Cousot, *Comparing the Galois connection and widening/narrowing
approaches to abstract interpretation* (Section 4)][cousot1992comparing];
[B. Blanchet, P. Cousot, R. Cousot, J. Feret, L. Mauborgne, A. Miné, D. Monniaux, and
X. Rival, *A static analyzer for large safety-critical software*
(Section 7.1.2)][blanchet2003static]. -/
theorem delayedWidenIterate_stabilizes {L : Type*} [OmegaCompletePartialOrder L] [OrderBot L]
    (F : L →𝒄 L) (widen : L → L → L) (hw : IsWidening widen) (k : ℕ) :
    let u := delayedWidenIterate F widen k
    Monotone u ∧ (∀ n ≤ k, (∀ j < n, ¬ F (u j) ≤ u j) → u n = F^[n] ⊥) ∧
      ∃ N, (∀ n ≥ N, u n = u N) ∧ F (u N) ≤ u N ∧ F.lfp ≤ u N := by
  classical
  intro u
  have hstep (n : ℕ) : u (n + 1) =
      if F (u n) ≤ u n then u n else if n < k then F (u n) else widen (u n) (F (u n)) := rfl
  have hbefore : ∀ n ≤ k, u n ≤ F (u n) := by
    intro n hn
    induction n with
    | zero => exact bot_le
    | succ n ih =>
      have h := ih (Nat.le_of_succ_le hn)
      rw [hstep, ite_eq_left (show n < k from hn)]
      split
      · exact h
      · exact F.monotone h
  have hmono : Monotone u := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [hstep]
    split
    · exact le_rfl
    · split
      · exact hbefore n (Nat.le_of_lt ‹n < k›)
      · exact (hw.1 _ _).1
  refine ⟨hmono, ?_, ?_⟩
  · intro n hn hfail
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hstep, ite_eq_right (hfail n (Nat.lt_succ_self n)), ite_eq_left (show n < k from hn),
        ih (Nat.le_of_succ_le hn) (fun j hj => hfail j (Nat.lt_succ_of_lt hj)),
        Function.iterate_succ_apply']
  · obtain ⟨i, hi⟩ := exists_prefixed_of_widening F.monotone hw (fun j => u (k + j))
      (fun _ _ h => hmono (Nat.add_le_add_left h k)) (hbefore k le_rfl) (by
        intro j hj
        rw [← Nat.add_assoc, hstep, ite_eq_right hj,
          ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right k j))])
    refine ⟨k + i, ?_, hi, F.lfp_le hi⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n _ ih => rw [hstep, ih, ite_eq_left hi]

end Cslib.StaticAnalysis
