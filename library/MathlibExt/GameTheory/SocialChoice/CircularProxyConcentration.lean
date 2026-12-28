/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Order.Monotone.Defs
import Mathlib.Tactic

/-! # Bounding how many votes arrive at one surviving proxy -/

@[expose] public section
namespace MathlibExt.GameTheory.CircularProxyConcentration

/-- **Safety against a run of unavailable proxies.** In an unrolled circular
roster $P(i)$ counts the voters before constituency $i$. Votes of an unavailable
proxy go clockwise to the next available one. If at most $h-1$ of the $k$ proxies
are absent, with $1≤h≤k$, a surviving proxy can receive any run of up to $h$
consecutive constituencies. The cap $L$ must cover every such receipt. Multiple
disjoint runs cause no larger receipt at any single survivor.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, illustrates votes with
unequal weights. The reassignment of absent proxies' votes is specified here. -/
def safe (P : ℕ → ℕ) (h L : ℕ) := ∀ i a, a≤h → P (i + a)≤P i + L

/-- **One proxy layout minimizes concentration at every absence budget.** There
are $n≥k>0$ voters and $k$ proxies, each initially representing at least one voter.
The layout with boundaries $\lfloor in/k\rfloor$ caps every surviving vote block at
$L$ for the $h-1$ absence budget exactly when $hn≤kL$; no other roster can improve
that test. If the average $hn/k$ is integral, achieving it forces every run of $h$
constituencies to have exactly the same size. Achieving exact average caps for
successive lengths $h,h+1$ therefore forces all individual weights equal. A
four-proxy roster can pass the one-absence test sharply with unequal weights and
still miss the best possible cap after two absences.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, uses votes carried
by individual members. The robust placement and rigidity are derived here. -/
theorem layout (k n : ℕ) (positive : 0 < k) (enough : k ≤ n) :
    let roster := fun P : ℕ → ℕ => StrictMono P ∧ ∀ i, P (i + k)=P i + n
    let even := fun i => i * n / k
    roster even ∧ (∀ h, 1≤h → h≤k → ∀ L,
      (safe even h L ↔ h * n≤k * L) ∧ ((∃ P, roster P ∧ safe P h L) ↔ h * n≤k * L)) ∧
      (∀ P, roster P → ∀ h L, h * n=k * L → safe P h L → ∀ i, P (i + h)=P i + L) ∧
      (∀ P, roster P → ∀ h L M, h * n=k * L → (h + 1) * n=k * M → safe P h L → safe P (h + 1) M →
        ∀ i, P (i + 1) + L=P i + M) ∧
      (let W := fun i : ℕ => 4 * (i / 2) + i % 2
       (∀ i, W (i + 4)=W i + 8) ∧ safe W 2 4 ∧ ¬safe W 3 6 ∧ W 1 - W 0≠W 2 - W 1) := by
  intro roster even
  have shift (a b : ℕ) : (a + b * k) / k=a / k + b := Nat.add_mul_div_right a b positive
  have pos : roster even := by
    constructor
    · apply strictMono_nat_of_lt_succ; intro i
      have grow : i * n + 1 * k≤(i + 1) * n := by simpa [Nat.add_mul] using enough
      have step : (i * n + 1 * k) / k≤((i + 1) * n) / k := Nat.div_le_div_right grow
      change i * n / k<(i + 1) * n / k; rw [shift] at step; omega
    · intro i; dsimp [even]; rw [Nat.add_mul, Nat.mul_comm k n, shift]
  have upper (h L : ℕ) (cap : h * n≤k * L) : safe even h L := by
    intro i a fits; change (i + a) * n / k ≤ i * n / k + L
    rw [← shift (i * n) L]; apply Nat.div_le_div_right; rw [Nat.add_mul, Nat.mul_comm L k]
    exact Nat.add_le_add_left ((Nat.mul_le_mul_right n fits).trans cap) _
  have full P (book : roster P) (i a : ℕ) : P (i + a * k)=P i + a * n := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_mul, Nat.succ_mul,← Nat.add_assoc, book.2, ih, Nat.add_assoc]
  have iter P h L (ok : safe P h L) (i a : ℕ) : P (i + a * h)≤P i + a * L := by
    induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_mul, Nat.succ_mul,← Nat.add_assoc]
                   have step := ok (i + a * h) h le_rfl
                   omega
  have lower P (book : roster P) h L (ok : safe P h L) : h * n≤k * L := by
    have v := iter P h L ok 0 k; rw [Nat.mul_comm k h, full P book] at v; omega
  have exactSize P (book : roster P) h L (exactCap : h * n=k * L) (ok : safe P h L) i :
      P (i + h)=P i + L := by
    have v := iter P h L ok (i + h) (k - 1)
    have len : i + h + (k - 1) * h=i + h * k := by
      calc
        _ = i + ((k - 1) + 1) * h := by ring
        _ = i + h * k := by rw [show k - 1 + 1=k by omega, Nat.mul_comm]
    rw [len, full P book, exactCap] at v
    have mult : (k - 1) * L + L=k * L := by rw [← Nat.succ_mul, show (k - 1).succ=k by omega]
    have step := ok i h le_rfl; omega
  refine ⟨pos, ?_, exactSize, ?_, ?_⟩
  · intro h _ _ L; exact ⟨⟨lower even pos h L, upper h L⟩,
      ⟨fun ⟨P, b, ok⟩ => lower P b h L ok, fun cap => ⟨even, pos, upper h L cap⟩⟩⟩
  · intro P b h L M e f u v i
    have l := exactSize P b h L e u (i + 1); have r := exactSize P b (h + 1) M f v i
    rw [show i + 1 + h=i + (h + 1) by omega] at l; omega
  · intro W; refine ⟨?_, ?_, ?_, by decide⟩
    · intro i; dsimp [W]; omega
    · intro i a ha; dsimp [W]; omega
    · intro falseCap; have bad := falseCap 1 3 le_rfl; norm_num [W] at bad

end MathlibExt.GameTheory.CircularProxyConcentration
