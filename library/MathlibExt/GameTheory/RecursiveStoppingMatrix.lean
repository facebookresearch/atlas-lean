/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-!
# A recursive stopping matrix with a distinct final stage

**A closed value and all security policies for every positive horizon.**
In each round the two players simultaneously choose a binary action. Only a pair of second
actions continues the game; the other outcomes stop it. For $n\ge1$ rounds remaining the
row value is $2/(n+1)-1$. With at least two rounds left both players mix, but in the final
round row has a whole interval of optimal actions and column has a unique optimal action.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.18, p. 53, gives the two matrices and asks
for optimal play and value. The closed value, the non-final frequencies and their uniqueness are
in
B. von Stengel, *Recursive Inspection Games*, arXiv:1412.0129v2 (7 February 2016), §2,
Theorem 1, eqs. (6)–(8), with $m=k=1$ and $b=r_1=1$ (not read; unverified).
Derived here: the final-round interval, and that zero is column's only final-round security
probability.
-/

@[expose] public section

namespace MathlibExt.GameTheory.RecursiveStoppingMatrix

/-- **Behavioral policies along the unique continuing history.**
With $k+1$ rounds initially left, for a natural $k$, a player's policy assigns a probability
in $[0,1]$ to its first action on every still-live public history. For one round this is one
probability. Otherwise there is a current probability and a policy for one fewer round: the
only live successor is the observed pair of second actions. All other action pairs stop play.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.18, p. 53, specifies the continuation entry.
This encoding of policies on all nonterminal histories is defined here. -/
def Plan : ℕ → Type
  | 0 => unitInterval
  | k + 1 => unitInterval × Plan k

/-- **Expected payoff of a pair of simultaneous policies.**
For $k+1$ rounds, $k$ natural, the draws from the row and column policies are independent
conditional on the current public history. In an early round the row-payoff matrix is
$((1,-1),(-1,w))$, where $w$ is the expected payoff after the two second actions. In the
final round the matrix is $((1,0),(-1,0))$: either row choice then pays zero against the
second column action. Column's payoff is the negative of row's.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.18, p. 53, gives both matrices. Their expected
payoff under an arbitrary pair of behavioral policies is encoded here. -/
noncomputable def play : (k : ℕ) → Plan k → Plan k → ℝ
  | 0, p, q => q.val * (2 * p.val - 1)
  | k + 1, p, q => q.1.val * (2 * p.1.val - 1) + (1 - q.1.val) *
      (-p.1.val + (1 - p.1.val) * play k p.2 q.2)

/-- **Closed value of the recursive stopping matrix.**
For any natural $k$, with $n=k+1$ rounds still to play, the candidate row value is
$2/(k+2)-1=(1-n)/(n+1)$, which is zero for one round and negative for longer horizons.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.18, p. 53, asks for the game value. The closed
formula is in
B. von Stengel, *Recursive Inspection Games*, arXiv:1412.0129v2 (7 February 2016), §2,
Theorem 1, eqs. (6)–(8), with $m=k=1$ and $b=r_1=1$ (not read; unverified). -/
noncomputable def value (k : ℕ) : ℝ := 2 / ((k : ℝ) + 2) - 1

/-- **Mixing frequency before the final stage.**
For $n=k+1$ rounds left, $k$ natural, `rate k` is the probability $1/(n+1)=1/(k+2)$.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.18, p. 53, asks for optimal strategies. This
frequency is the inspection and violation probability in
B. von Stengel, *Recursive Inspection Games*, arXiv:1412.0129v2 (7 February 2016), §2,
Theorem 1, eqs. (6)–(8), with $m=k=1$ and $b=r_1=1$ (not read; unverified). -/
noncomputable def rate (k : ℕ) : unitInterval :=
  ⟨1 / ((k : ℝ) + 2), by
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    linarith [Nat.cast_nonneg (α := ℝ) k]⟩

/-- **A pair of explicit game policies.**
For a game with $k+1$ rounds, $k$ natural, both policies choose their first action with
probability $1/(n+1)$ whenever the remaining horizon $n$ exceeds one. On the last round
the row policy (`true`) takes its first action surely and the column policy (`false`)
uses its second action surely. Each earlier continuation uses the indicated shorter policy.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.18, p. 53, asks for strategies in its matrix
game. The non-final probabilities are the inspection and violation probabilities of
B. von Stengel, *Recursive Inspection Games*, arXiv:1412.0129v2 (7 February 2016), §2,
Theorem 1, eqs. (7)–(8). The final-round choices are the play that the base case, eq. (1),
assumes when the inspections cover the remaining periods (inspect in every period, act
legally). Both use $m=k=1$ and $b=r_1=1$ (not read; unverified). -/
noncomputable def policy (row : Bool) : (k : ℕ) → Plan k
  | 0 => if row then (1 : unitInterval) else (0 : unitInterval)
  | k + 1 => (rate (k + 1), policy row k)

/-- **The complete policy conditions, including the exceptional last round.**
For $k+1$ remaining rounds, $k$ natural, `Form row k p` holds for row (`true`) or column
(`false`) when every non-final first-action probability equals $1/(n+1)$ with $n$
rounds remaining. In the last round row may use any probability in $[1/2,1]$, while column
must use zero. These conditions apply at all live continuations, not only at the first move.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.18, p. 53, distinguishes two stage matrices.
This policy condition is defined here. -/
noncomputable def Form (row : Bool) : (k : ℕ) → Plan k → Prop
  | 0, p => if row then 1 / 2 ≤ p.val else p.val = 0
  | k + 1, p => p.1 = rate (k + 1) ∧ Form row k p.2

private abbrev stage (w p q : ℝ) := q * (2 * p - 1) + (1 - q) * (-p + (1 - p) * w)

private theorem mono {w z : ℝ} (p q : unitInterval) (h : w ≤ z) :
    stage w p q ≤ stage z p q := by
  have := mul_nonneg (mul_nonneg (sub_nonneg.mpr p.2.2) (sub_nonneg.mpr q.2.2)) (sub_nonneg.mpr h)
  dsimp [stage]; linarith only [this]

private theorem equalize (k : ℕ) (x : ℝ) :
    stage (value k) (rate (k + 1)) x = value (k + 1) ∧
      stage (value k) x (rate (k + 1)) = value (k + 1) := by
  dsimp [value, rate, stage]; push_cast
  constructor <;> field_simp <;> ring

/-- **Backward recursion for the value and the nonfinal mixing probability.**
The one-round value is zero. For any natural $k$, if $v$ is the value at $k+1$ rounds, the
value at $k+2$ rounds is $(v-1)/(v+3)$, and the first-action mixing probability there is
$(v+1)/(v+3)$. In particular the same nonfinal formula is not imposed on the last column
move, whose displayed matrix is different.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.18, p. 53, gives the recursive matrix. The
value and probability recursions are in
B. von Stengel, *Recursive Inspection Games*, arXiv:1412.0129v2 (7 February 2016), §2,
Theorem 1, eqs. (6)–(8), with $m=k=1$ and $b=r_1=1$ (not read; unverified). -/
theorem value_recursion (k : ℕ) : value 0 = 0 ∧
    value (k + 1) = (value k - 1) / (value k + 3) ∧
    (rate (k + 1)).val = (value k + 1) / (value k + 3) := by
  have d : 0 < value k + 3 := by unfold value; linarith [show 0 < 2 / ((k : ℝ) + 2) by positivity]
  refine ⟨by norm_num [value], (eq_div_iff d.ne').mpr ?_, (eq_div_iff d.ne').mpr ?_⟩ <;>
    dsimp [value, rate] <;> push_cast <;> field_simp <;> ring

private theorem form_policy (r : Bool) (k : ℕ) : Form r k (policy r k) := by
  induction k with
  | zero => cases r <;> norm_num [Form, policy]
  | succ k ih => exact ⟨rfl, ih⟩

private theorem bounds (k : ℕ) (p q : Plan k) :
    (Form true k p → value k ≤ play k p q) ∧ (Form false k q → play k p q ≤ value k) := by
  induction k with
  | zero =>
    constructor
    · intro hp; change (1 / 2 : ℝ) ≤ p.val at hp
      change value 0 ≤ q.val * (2 * p.val - 1); rw [show value 0 = 0 by norm_num [value]]
      exact mul_nonneg q.2.1 (by linarith)
    · intro hq; change q.val = 0 at hq; change q.val * _ ≤ value 0; rw [hq]; norm_num [value]
  | succ k ih =>
    constructor
    · rintro ⟨h, tail⟩
      change _ ≤ stage (play k p.2 q.2) p.1 q.1
      rw [← (equalize k q.1).1, ← h]; exact mono _ _ ((ih p.2 q.2).1 tail)
    · rintro ⟨h, tail⟩
      change stage (play k p.2 q.2) p.1 q.1 ≤ _
      rw [← (equalize k p.1).2, ← h]; exact mono _ _ ((ih p.2 q.2).2 tail)

/-- **Saddle policies attain the closed value at every finite horizon.**
For $k+1$ rounds, $k$ natural, the displayed row policy guarantees at least $2/(k+2)-1$
against every column policy, and the displayed column policy guarantees at most that row
payoff against every row policy. When paired, the policies attain exactly that expected
payoff. All policies may condition on the observed prior action pairs.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.18, p. 53, asks for value and optimal play.
The value and the behavior strategies attaining it are in
B. von Stengel, *Recursive Inspection Games*, arXiv:1412.0129v2 (7 February 2016), §2,
Theorem 1, eqs. (1) and (6)–(8), with $m=k=1$ and $b=r_1=1$ (not read; unverified). -/
theorem saddle (k : ℕ) : play k (policy true k) (policy false k) = value k ∧
    ∀ s : Plan k, value k ≤ play k (policy true k) s ∧ play k s (policy false k) ≤ value k := by
  have low (q : Plan k) := (bounds k (policy true k) q).1 (form_policy true k)
  have high (p : Plan k) := (bounds k p (policy false k)).2 (form_policy false k)
  exact ⟨le_antisymm (high _) (low _), fun s => ⟨low s, high s⟩⟩

private theorem symm_stage (w x y : ℝ) : stage w x y = stage w y x := by unfold stage; ring

-- With the continuation at its value, testing the two pure actions gives opposite strict
-- slopes. The policy can meet both constraints only at the probability equalizing them.
private theorem pins (k : ℕ) (x : unitInterval) :
    ((∀ y : unitInterval, value (k + 1) ≤ stage (value k) x y) → x = rate (k + 1)) ∧
    ((∀ y : unitInterval, stage (value k) x y ≤ value (k + 1)) → x = rate (k + 1)) := by
  have pos : 0 < 1 + value k := by unfold value; ring_nf; positivity
  have rev (a b : ℝ) : stage (value k) a 0 ≤ stage (value k) b 0 ↔ b ≤ a := by
    calc stage (value k) a 0 ≤ stage (value k) b 0 ↔ (1 + value k) * b ≤ (1 + value k) * a := by
           unfold stage; constructor <;> intro h <;> linarith only [h]
         _ ↔ b ≤ a := mul_le_mul_iff_right₀ pos
  have inc (a b : ℝ) : stage (value k) a 1 ≤ stage (value k) b 1 ↔ a ≤ b := by
    unfold stage; constructor <;> intro h <;> linarith only [h]
  constructor <;> intro h <;> apply Subtype.ext
  · have zero := h 0
    have one := h 1
    rw [← (equalize k 0).1] at zero; rw [← (equalize k 1).1] at one
    exact le_antisymm ((rev ..).mp zero) ((inc ..).mp one)
  · have zero := h 0
    have one := h 1
    rw [← (equalize k 0).1] at zero; rw [← (equalize k 1).1] at one
    exact le_antisymm ((inc ..).mp one) ((rev ..).mp zero)

private theorem tail_order (k : ℕ) (a b : ℝ) :
    stage a (rate (k + 1)) 0 ≤ stage b (rate (k + 1)) 0 ↔ a ≤ b := by
  have small : (rate (k + 1)).val < 1 := by
    dsimp [rate]; apply (div_lt_one (by positivity)).mpr; push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]
  simp only [stage, zero_mul, sub_zero, one_mul, zero_add, add_le_add_iff_left,
    mul_le_mul_iff_right₀ (sub_pos.mpr small)]

private theorem necessary (k : ℕ) (p : Plan k) :
    ((∀ q, value k ≤ play k p q) → Form true k p) ∧
    ((∀ q, play k q p ≤ value k) → Form false k p) := by
  induction k with
  | zero =>
    constructor <;> intro h
    · have H := h (1 : unitInterval); change value 0 ≤ 1 * (2 * p.val - 1) at H
      norm_num [value] at H; change (1 / 2 : ℝ) ≤ p.val; linarith
    · have H := h (1 : unitInterval); change p.val * (2 * 1 - 1) ≤ value 0 at H
      norm_num [value] at H; change p.val = 0; exact le_antisymm H p.2.1
  | succ k ih =>
    constructor <;> intro safe
    · have root := (pins k p.1).1 fun y => (safe (y, policy false k)).trans
        (mono p.1 y ((saddle k).2 p.2).2)
      refine ⟨root, (ih p.2).1 (fun t => ?_)⟩
      have test := safe ((0 : unitInterval), t)
      change value (k + 1) ≤ stage (play k p.2 t) p.1 0 at test
      rw [root, ← (equalize k 0).1] at test
      exact (tail_order k ..).mp test
    · have root := (pins k p.1).2 fun y => by
        rw [symm_stage (value k) p.1 y]
        exact (mono y p.1 ((saddle k).2 p.2).1).trans (safe (y, policy true k))
      refine ⟨root, (ih p.2).2 (fun t => ?_)⟩
      have test := safe ((0 : unitInterval), t)
      change stage (play k t p.2) 0 p.1 ≤ value (k + 1) at test
      rw [symm_stage _ 0 p.1, root, ← (equalize k 0).1] at test
      exact (tail_order k ..).mp test

/-- **All optimal behavioral policies are characterized by their mixing frequencies.**
At horizon $n=k+1$ for any natural $k$, a row policy guarantees the value against every
column policy if and only if it uses $1/(j+1)$ with $j\ge2$ rounds remaining and some
probability in $[1/2,1]$ at the final round. A column policy holds the row payoff to the
value against every row policy if and only if it has the same earlier frequencies and zero
final frequency. The probabilities refer to the first action of the relevant player.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 2.18, p. 53, poses the policy question. The
non-final frequencies and their uniqueness are in
B. von Stengel, *Recursive Inspection Games*, arXiv:1412.0129v2 (7 February 2016), §2,
Theorem 1, eqs. (6)–(8), with $m=k=1$ and $b=r_1=1$ (not read; unverified).
Derived here: the final-round interval, and that zero is column's only final-round security
probability. -/
theorem optimal_iff (k : ℕ) (p : Plan k) :
    ((∀ q, value k ≤ play k p q) ↔ Form true k p) ∧
    ((∀ q, play k q p ≤ value k) ↔ Form false k p) :=
  ⟨⟨(necessary k p).1, fun hp q => (bounds k p q).1 hp⟩,
   ⟨(necessary k p).2, fun hp q => (bounds k q p).2 hp⟩⟩

end MathlibExt.GameTheory.RecursiveStoppingMatrix
