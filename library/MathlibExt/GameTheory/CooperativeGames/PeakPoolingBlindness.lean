/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Small-coalition peak bills can fail to reveal the savings from full pooling -/

@[expose] public section
namespace MathlibExt.GameTheory.PeakPoolingBlindness

/-- **Bill for a coalition sharing one peak-load meter over two periods.** Each small
customer consumes zero in the first period and one in the second. A large customer's
loads are $N$ and $N-d$, with $0≤d≤N$. A group has $s$ small customers and may include
the large customer. It is billed for its larger aggregate period load. When the large
customer stays out, its two loads do not enter either reading.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, compares coalition
claims. The loads and pooled peak bills are specified here. -/
def bill (N d : ℝ) (large : Bool) (s : ℕ) :=
  max (if large then N else 0) ((if large then N - d else 0) + s)

/-- **All pooled bills through a chosen roster size can leave grand savings undetermined.**
There are $N$ small customers. Audit every group having at most $k+1$ members, including
the large one if present, with $k<N$. The entire audit agrees for parameters $d,e$ if
and only if their truncations at $k$ agree. If the readings match the high-slack system
$d=N$, every grand saving from $k$ to $N$ is possible and no other saving is. For two
levels $d<e$, exactly the groups containing the large customer and strictly more than
$d$ small ones distinguish them. Thus two systems agreeing on every audited bill can
have a ratio of full-pool savings as large as $N/k$ when $k>0$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.2.2, p. 206, discusses alternatives
for coalitions. The sharp audit equivalence and range of savings are proved here. -/
theorem audit (N k : ℕ) (room : k < N) :
    let legal := Set.Icc (0 : ℝ) N
    let same := fun d e => ∀ b s, s≤N → s + (if b then 1 else 0)≤k + 1 →
      bill N d b s=bill N e b s
    let saving := fun d => bill N d true 0 + N * bill N d false 1 - bill N d true N
    (∀ d ∈ legal,∀ e ∈ legal, same d e ↔ min d k=min e k) ∧
      (∀ d ∈ legal,∀ e ∈ legal, d<e → ∀ b s, s≤N →
        (bill N d b s≠bill N e b s ↔ b=true ∧ d<s)) ∧
      (∀ x : ℝ, (∃ d ∈ legal, same d N ∧ saving d=x) ↔ x ∈ Set.Icc (k : ℝ) N) ∧
      ∃ d e, d ∈ legal ∧ e ∈ legal ∧ same d e ∧ saving d=k ∧ saving e=N := by
  intro legal same saving
  have kn : (k : ℝ)<N := by exact_mod_cast room
  have model d s : bill N d true s=(N : ℝ) + s - min d s := by dsimp [bill]; grind
  have lone d s : bill N d false s=s := by simp [bill]
  have net d (h : d ∈ legal) : saving d=d := by
    dsimp [saving]; rw [model, lone, model]; grind [h.1, h.2]
  have eqv d e : same d e ↔ min d k=min e k := by
    constructor
    · intro obs; have h := obs true k room.le (by simp); rw [model, model] at h; linarith
    · intro q b s _ len; cases b with
      | false => rw [lone, lone]
      | true =>
        have le : s≤k := by simpa using len
        have re : (s : ℝ)≤k := by exact_mod_cast le
        rw [model, model]; grind
  have nlegal : (N : ℝ) ∈ legal := ⟨by positivity, le_rfl⟩
  have klegal : (k : ℝ) ∈ legal := ⟨by positivity, kn.le⟩
  refine ⟨fun d _ e _ => eqv d e, ?_, ?_, ?_⟩
  · intro d _ e _ less b s _; cases b <;> simp [model, lone]; grind
  · intro x; constructor
    · rintro ⟨d, hd, obs, ex⟩; rw [net _ hd] at ex; subst x
      have a := (eqv _ _).1 obs; exact ⟨by grind, hd.2⟩
    · intro hx; have hd : x ∈ legal := ⟨le_trans (by positivity : (0 : ℝ)≤k) hx.1, hx.2⟩
      exact ⟨x, hd, (eqv _ _).2 (by grind [hx.1]), net _ hd⟩
  · exact ⟨k, N, klegal, nlegal, (eqv _ _).2 (by grind), net _ klegal, net _ nlegal⟩

end MathlibExt.GameTheory.PeakPoolingBlindness
