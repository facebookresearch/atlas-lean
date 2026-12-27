/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-! # What a shorter first stage reveals about joint delivery delays -/

@[expose] public section
namespace MathlibExt.GameTheory.DeadlineCompressionReadout

/-- **Number of deliveries on time after accelerating the first stage.** A public
book lists the two nonnegative whole-day stage durations in each order. Reduce
the first duration by $h$ days, never below zero, without changing the second.
Count orders finished by the integer deadline $t$, including exact-time finishes.
Negative deadlines are allowed for taking differences and serve no order.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns comparing
choices. The acceleration experiment and order book are specified here. -/
def timely : List (ℕ × ℕ) → ℕ → ℤ → ℤ
  | [], _, _ => 0
  | (a, b)::L, h, t => (if ((a - h + b : ℕ):ℤ)≤t then 1 else 0) + timely L h t

/-- **A guaranteed deadline can be priced even when the ordinary completion curve stays ambiguous.**
For a common budget $H$ of integer acceleration days allocable between stages,
a deadline $t≥0$ can be met on every order precisely when every original total
is at most $H+t$ and the largest two stage-specific excesses above $t$ sum to at
most $H$ (separate excesses may come from different orders). Thus separate stage
histograms and total-duration counts suffice for the guarantee. In contrast, for
the first-stage-only experiments across all integer deadlines subtract the next acceleration's
reading one day earlier from today's reading. At deadline $t$ that difference counts exactly
orders having second duration $t$ and first duration at most the initial cut.
Two successive differences of this kind recover each positive first-duration
row; the first difference already gives the zero row. For every $k≥0$, two
three-order books can have identical marginal duration lists up to permutation
and identical counts at every deadline for every cut from zero through $k$.
At cut $k+1$ they disagree even at deadline zero. Unaccelerated total durations
and separate stage histograms therefore need not price the next intervention.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, supplies the
alternative-choice context. The readout and concealed pairing are derived here. -/
theorem depth (L : List (ℕ × ℕ)) :
    let delta := fun h t => timely L h t - timely L (h + 1) (t - 1)
    (∀ H t : ℕ, (∃ a≤H,∀ e ∈ L, e.1 - a + (e.2 - (H - a))≤t) ↔
      (∀ e ∈ L, e.1 + e.2≤H + t) ∧ ∀ i ∈ L,∀ j ∈ L, (i.1 - t) + (j.2 - t)≤H) ∧
    (∀ h t, delta h t=(L.countP (fun e => decide (e.1≤h ∧ (e.2:ℤ)=t)):ℤ)) ∧
      (∀ i j : ℕ, delta (i + 1) j - delta i j=(L.countP (fun e => decide (e=(i + 1, j))):ℤ)) ∧
        ∀ k : ℕ, let A : List (ℕ × ℕ) := [(k, 1), (k + 1, 2), (k + 2, 0)]
        let B : List (ℕ × ℕ) := [(k, 2), (k + 1, 0), (k + 2, 1)]
        (A.map Prod.fst).Perm (B.map Prod.fst) ∧ (A.map Prod.snd).Perm (B.map Prod.snd) ∧
          (∀ h≤k,∀ t, timely A h t=timely B h t) ∧ timely A (k + 1) 0=0 ∧ timely B (k + 1) 0=1 := by
  classical
  intro delta
  have one h t : delta h t=(L.countP (fun e => decide (e.1≤h ∧ (e.2:ℤ)=t)):ℤ) := by
    dsimp only [delta]; induction L with
    | nil => simp [timely]
    | cons a L ih =>
      obtain ⟨x, y⟩ := a; simp only [timely, List.countP_cons]
      split_ifs <;> simp_all <;> omega
  have cells (book : List (ℕ × ℕ)) (i j : ℕ) :
      (book.countP (fun e => decide (e.1 ≤ i + 1 ∧ (e.2:ℤ)=j)):ℤ)-
      (book.countP (fun e => decide (e.1 ≤ i ∧ (e.2:ℤ)=j)):ℤ)=
      (book.countP (fun e => decide (e=(i + 1, j))):ℤ) := by
    induction book with
    | nil => simp
    | cons a T ih =>
      obtain ⟨x, y⟩ := a; simp only [List.countP_cons, Prod.mk.injEq]
      split_ifs <;> simp_all <;> omega
  refine ⟨?_, one, ?_, ?_⟩
  · intro H t; constructor
    · rintro ⟨a, cap, works⟩; constructor
      · intro e he; have := works e he; omega
      · intro i hi j hj; have first := works i hi; have second := works j hj; omega
    · rintro ⟨total, gaps⟩; let a := L.toFinset.sup (fun e => e.1 - t)
      have upper v (h : ∀ e ∈ L, e.1 - t≤v) : a≤v :=
        Finset.sup_le (fun i hi => h i (List.mem_toFinset.mp hi))
      have ca : a≤H := upper H (fun e he => by have := gaps e he e he; omega)
      refine ⟨a, ca, ?_⟩; intro e he
      have early : e.1 - t≤a :=
        Finset.le_sup (f := fun q : ℕ × ℕ => q.1 - t) (List.mem_toFinset.mpr he)
      have late : a≤H - (e.2 - t) := upper _ (fun i hi => by have := gaps i hi e he; omega)
      have pair := gaps e he e he; have sum := total e he; omega
  · intro i j; rw [one, one]; exact cells L i j
  · intro k A B; refine ⟨by rfl, by change ([1, 2, 0] : List ℕ).Perm [2, 0, 1]; decide, ?_, ?_, ?_⟩
    · intro h hk t
      have same (j : ℕ) : k + j - h=k - h + j := by omega
      simp only [A, B, timely, same, add_zero]
      split_ifs <;> omega
    · simp [A, timely, show k - (k + 1)=0 by omega, show k + 2 - (k + 1)=1 by omega]
    · simp [B, timely, show k - (k + 1)=0 by omega, show k + 2 - (k + 1)=1 by omega]

end MathlibExt.GameTheory.DeadlineCompressionReadout
