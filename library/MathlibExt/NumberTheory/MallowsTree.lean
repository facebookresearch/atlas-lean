/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.List.Induction
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.WellFounded
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Mallows tree

The two fractions inserted at a vertex split its open interval into three disjoint
open intervals. To locate a rational, we minimize the difference of the signed
cross products at the endpoints of an interval containing it.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The Mallows alphabet.** The letters of Mallows representations are the three distinct
letters $L$, $M$ and $R$, standing for "left", "middle" and "right".

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Definition 4. -/
inductive MallowsLetter
  | L
  | M
  | R
  deriving DecidableEq

/-- The alphabet `{L, M, R}` is finite.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Definition 4. -/
instance instFintypeMallowsLetter : Fintype MallowsLetter :=
  Fintype.ofList [.L, .M, .R] fun x => by cases x <;> simp

/-- **Real value of a fraction encoded as a pair.** The pair $(n, m)$ of natural numbers encodes
the fraction with numerator $n$ and denominator $m$, whose real value is $n / m$ (taken to be $0$
when $m = 0$).

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 2 (fractions `n / m` labelling the trees). -/
noncomputable def natPairToReal (p : ℕ × ℕ) : ℝ :=
  (p.1 : ℝ) / p.2

/-- **Mallows' insertion rule.** Let $n_1/m_1$ and $n_2/m_2$ be fractions, given as pairs of
natural numbers (numerator, denominator). Mallows' insertion rule inserts between them the
ordered pair of fractions
$\langle (n_1 + n_2)/(m_1 + m_2),\ (n_1 + 2n_2)/(m_1 + 2m_2) \rangle$ if $n_1$ is even, and
$\langle (2n_1 + n_2)/(2m_1 + m_2),\ (n_1 + n_2)/(m_1 + m_2) \rangle$ if $n_1$ is odd.
The rule is applied to adjacent fractions $n_1/m_1 < n_2/m_2$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 2.3 (definition of `MT_{i+1}`). -/
def mallowsInsert (a b : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  if a.1 % 2 = 0 then ((a.1 + b.1, a.2 + b.2), (a.1 + 2 * b.1, a.2 + 2 * b.2))
  else ((2 * a.1 + b.1, 2 * a.2 + b.2), (a.1 + b.1, a.2 + b.2))

/-- **Children of a Mallows-tree vertex.** Let a vertex of the Mallows tree have gap $(a, b)$,
where $a$ and $b$ are fractions, and let $\langle p, q \rangle$ be the pair of fractions that
Mallows' insertion rule inserts between $a$ and $b$. The left, middle and right children of the
vertex have gaps $(a, p)$, $(p, q)$ and $(q, b)$ respectively.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Definition 3. -/
def mallowsChild (I : (ℕ × ℕ) × (ℕ × ℕ)) : MallowsLetter → (ℕ × ℕ) × (ℕ × ℕ)
  | .L => (I.1, (mallowsInsert I.1 I.2).1)
  | .M => mallowsInsert I.1 I.2
  | .R => ((mallowsInsert I.1 I.2).2, I.2)

/-- **Gaps of the Mallows tree.** Fractions $n/m$ are written as pairs $(n, m)$ of natural
numbers. The root of the Mallows tree has gap $(0/1, 1/1)$. If a vertex has gap $(a, b)$ and
Mallows' insertion rule inserts $\langle p, q\rangle$ in $(a, b)$, then its children along the
letters $L$, $M$ and $R$ have gaps $(a, p)$, $(p, q)$ and $(q, b)$. The node of a word $w$ over
$L$, $M$, $R$ is the gap of the vertex reached from the root by following the letters of $w$
from left to right.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Definition 3. -/
def mallowsNode (w : List MallowsLetter) : (ℕ × ℕ) × (ℕ × ℕ) :=
  w.foldl mallowsChild ((0, 1), (1, 1))

/-- **Labels of the Mallows tree.** For a word $w$ over the letters $L$, $M$, $R$, the label of
the Mallows-tree vertex reached from the root by the path $w$ is the pair
$\langle p, q\rangle$ of fractions that Mallows' insertion rule inserts in the gap $(a, b)$ of
that vertex.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Definition 3 and Figure 3. -/
def mallowsLabel (w : List MallowsLetter) : (ℕ × ℕ) × (ℕ × ℕ) :=
  mallowsInsert (mallowsNode w).1 (mallowsNode w).2

end

open MallowsLetter

namespace MallowsTree

private def Valid (I : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  0 < I.1.2 ∧ 0 < I.2.2 ∧ natPairToReal I.1 < natPairToReal I.2

-- In all three children the cross product difference is unchanged.
private lemma valid_child {I : (ℕ × ℕ) × (ℕ × ℕ)} (h : Valid I) (b : MallowsLetter) :
    Valid (mallowsChild I b) := by
  obtain ⟨ha, hb, hab⟩ := h
  unfold natPairToReal at hab
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hab
  cases b <;> simp only [mallowsChild, mallowsInsert] <;> split <;>
    simp only [Valid, natPairToReal] <;>
    refine ⟨by positivity, by positivity, ?_⟩ <;>
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] <;> push_cast <;> linarith

private lemma node_step (u : List MallowsLetter) (b : MallowsLetter) :
    mallowsNode (u ++ [b]) = mallowsChild (mallowsNode u) b := by
  simp [mallowsNode]

private lemma valid_node (u : List MallowsLetter) : Valid (mallowsNode u) := by
  induction u using List.reverseRecOn with
  | nil => norm_num [Valid, mallowsNode, natPairToReal]
  | append_singleton u b ih => rw [node_step]; exact valid_child ih b

private lemma valid_label (u : List MallowsLetter) : Valid (mallowsLabel u) :=
  valid_child (valid_node u) M

private lemma bounds (u v : List MallowsLetter) :
    natPairToReal (mallowsNode u).1 < natPairToReal (mallowsLabel (u ++ v)).1 ∧
    natPairToReal (mallowsLabel (u ++ v)).2 < natPairToReal (mallowsNode u).2 := by
  induction v generalizing u with
  | nil =>
    rw [List.append_nil]
    exact ⟨(valid_child (valid_node u) L).2.2, (valid_child (valid_node u) R).2.2⟩
  | cons b v ih =>
    have hl : natPairToReal (mallowsNode u).1 < natPairToReal (mallowsLabel u).1 :=
      (valid_child (valid_node u) L).2.2
    have hr : natPairToReal (mallowsLabel u).2 < natPairToReal (mallowsNode u).2 :=
      (valid_child (valid_node u) R).2.2
    obtain ⟨h₁, h₂⟩ := ih (u ++ [b])
    rw [node_step, List.append_assoc, List.singleton_append] at h₁ h₂
    have hm := (valid_label u).2.2
    cases b with
    | L => exact ⟨h₁, h₂.trans (hm.trans hr)⟩
    | M => exact ⟨hl.trans h₁, h₂.trans hr⟩
    | R => exact ⟨(hl.trans hm).trans h₁, h₂⟩

private lemma branch_bounds (u v : List MallowsLetter) (b : MallowsLetter) :
    natPairToReal (mallowsChild (mallowsNode u) b).1 <
      natPairToReal (mallowsLabel (u ++ b :: v)).1 ∧
    natPairToReal (mallowsLabel (u ++ b :: v)).2 <
      natPairToReal (mallowsChild (mallowsNode u) b).2 := by
  simpa only [node_step, List.append_assoc, List.singleton_append] using bounds (u ++ [b]) v

private lemma separated (u v w : List MallowsLetter) (b c : MallowsLetter)
    (h : (b, c) ∈ [(L, M), (L, R), (M, R)]) :
    natPairToReal (mallowsLabel (u ++ b :: v)).2 <
      natPairToReal (mallowsLabel (u ++ c :: w)).1 := by
  have hv := (branch_bounds u v b).2
  have hw := (branch_bounds u w c).1
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hv.trans hw
  · exact hv.trans ((valid_label u).2.2.trans hw)
  · exact hv.trans hw

private noncomputable def value (w : List MallowsLetter) (s : Bool) : ℝ :=
  natPairToReal (if s then (mallowsLabel w).2 else (mallowsLabel w).1)

private lemma value_bounds (w : List MallowsLetter) (s : Bool) :
    natPairToReal (mallowsLabel w).1 ≤ value w s ∧
      value w s ≤ natPairToReal (mallowsLabel w).2 := by
  cases s
  · exact ⟨le_rfl, (valid_label w).2.2.le⟩
  · exact ⟨(valid_label w).2.2.le, le_rfl⟩

-- A label at the parent is a boundary, never an interior point of a child gap.
private lemma ne_descendant (u v : List MallowsLetter) (b : MallowsLetter) (s t : Bool) :
    value u s ≠ value (u ++ b :: v) t := by
  have ⟨hl, hr⟩ := branch_bounds u v b
  have ⟨h₁, h₂⟩ := value_bounds (u ++ b :: v) t
  cases b with
  | L => exact ((h₂.trans_lt hr).trans_le (value_bounds u s).1).ne'
  | M =>
    cases s
    · exact (hl.trans_le h₁).ne
    · exact (h₂.trans_lt hr).ne'
  | R => exact (((value_bounds u s).2.trans_lt hl).trans_le h₁).ne

private lemma unique (u v w : List MallowsLetter) (s t : Bool)
    (h : value (u ++ v) s = value (u ++ w) t) : v = w ∧ s = t := by
  induction v generalizing u w with
  | nil =>
    rw [List.append_nil] at h
    cases w with
    | nil =>
      rw [List.append_nil] at h
      refine ⟨rfl, ?_⟩
      cases s <;> cases t
      · rfl
      · exact ((valid_label u).2.2.ne h).elim
      · exact ((valid_label u).2.2.ne' h).elim
      · rfl
    | cons c w => exact (ne_descendant u w c s t h).elim
  | cons b v ih =>
    cases w with
    | nil =>
      rw [List.append_nil] at h
      exact (ne_descendant u v b t s h.symm).elim
    | cons c w =>
      have trichotomy : ∀ b c : MallowsLetter, b = c ∨
          (b, c) ∈ [(L, M), (L, R), (M, R)] ∨ (c, b) ∈ [(L, M), (L, R), (M, R)] := by
        decide
      have ⟨hl, hr⟩ := value_bounds (u ++ b :: v) s
      have ⟨hl', hr'⟩ := value_bounds (u ++ c :: w) t
      rcases trichotomy b c with rfl | hbc | hcb
      · obtain ⟨rfl, rfl⟩ := ih (u ++ [b]) w (by simpa using h)
        exact ⟨rfl, rfl⟩
      · exact ((hr.trans_lt (separated u v w b c hbc)).trans_le hl').ne h |>.elim
      · exact ((hr'.trans_lt (separated u w v c b hcb)).trans_le hl).ne h.symm |>.elim

-- The residual is integral and additive under mediants, with no reduction required.
private def residual (q : ℚ) (a : ℕ × ℕ) : ℤ := a.1 * (q.den : ℤ) - q.num * a.2

private lemma eq_of_residual_zero {q : ℚ} {a : ℕ × ℕ} (ha : 0 < a.2)
    (h : residual q a = 0) : natPairToReal a = q := by
  have hd := q.pos
  rw [natPairToReal, Rat.cast_def, div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast sub_eq_zero.mp h

private lemma label_residuals (q : ℚ) (u : List MallowsLetter) :
    let a := residual q (mallowsNode u).1
    let b := residual q (mallowsNode u).2
    let p := residual q (mallowsLabel u).1
    let r := residual q (mallowsLabel u).2
    (p = a + b ∧ r = a + 2 * b) ∨ (p = 2 * a + b ∧ r = a + b) := by
  simp only [mallowsLabel, mallowsInsert]
  split
  · left; constructor <;> simp only [residual] <;> push_cast <;> ring
  · right; constructor <;> simp only [residual] <;> push_cast <;> ring

private lemma exists_value (q : ℚ) (h₀ : 0 < q) (h₁ : q < 1) :
    ∃ u s, value u s = q := by
  let spans := fun I : (ℕ × ℕ) × (ℕ × ℕ) => residual q I.1 < 0 ∧ 0 < residual q I.2
  let width := fun I : (ℕ × ℕ) × (ℕ × ℕ) => (residual q I.2 - residual q I.1).toNat
  have root : spans (mallowsNode []) := by
    have hn := Rat.num_pos.mpr h₀
    have hd : q.num < (q.den : ℤ) := by
      rw [← q.num_div_den, div_lt_one (by exact_mod_cast q.pos)] at h₁
      exact_mod_cast h₁
    simp [spans, mallowsNode, residual, hn, hd]
  obtain ⟨u, hu, hmin⟩ := (measure fun w => width (mallowsNode w)).wf.has_min
    {w | spans (mallowsNode w)} ⟨[], root⟩
  -- If neither label equals q, one child still straddles q with strictly smaller width.
  have child (b : MallowsLetter) : spans (mallowsChild (mallowsNode u) b) →
      ¬width (mallowsChild (mallowsNode u) b) < width (mallowsNode u) := by
    rw [← node_step]
    exact hmin (u ++ [b])
  have h : residual q (mallowsLabel u).1 = 0 ∨ residual q (mallowsLabel u).2 = 0 := by
    have hl := child L
    have hm := child M
    have hr := child R
    change spans (mallowsNode u) at hu
    have hi := label_residuals q u
    simp only [spans, width, mallowsChild, mallowsLabel] at hu hl hm hr hi ⊢
    omega
  rcases h with hl | hr
  · exact ⟨u, false, eq_of_residual_zero (valid_label u).1 hl⟩
  · exact ⟨u, true, eq_of_residual_zero (valid_label u).2.1 hr⟩

end MallowsTree

open MallowsTree

/-- **Each rational in $(0, 1)$ occurs once in the Mallows tree, in increasing order on each
level.** For a finite word $w$ over $\{L, M, R\}$ let $\langle p_w, q_w \rangle$ be the label, a
pair of fractions, of the vertex of the Mallows tree reached from the root by the path $w$;
fractions are compared by their real values. Then: (i) for every rational number $r$ with
$0 < r < 1$ there is exactly one pair $(w, s)$ of a path $w$ and a side
$s \in \{\text{left}, \text{right}\}$ such that the fraction on side $s$ of the label of $w$
($p_w$ for left, $q_w$ for right) has value $r$; (ii) $p_w < q_w$ for every path $w$; (iii) for
all words $u$, $v_1$, $v_2$ over $\{L, M, R\}$ with $v_1$ and $v_2$ of the same length and every
pair $(b, c)$ among $(L, M)$, $(L, R)$, $(M, R)$, we have $q_{u b v_1} < p_{u c v_2}$.

Together, (ii) and (iii) say that on each level $\mathrm{MT}_i$ of the tree the left-to-right
order of the fractions agrees with their increasing order.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Proposition 3 (`integers-2025-A78-prop-3`). -/
public theorem mallowsTree_label_unique_order :
    (∀ q : ℚ, 0 < q → q < 1 → ∃! p : List MallowsLetter × Bool,
      natPairToReal (if p.2 then (mallowsLabel p.1).2 else (mallowsLabel p.1).1) = q) ∧
    (∀ w : List MallowsLetter,
      natPairToReal (mallowsLabel w).1 < natPairToReal (mallowsLabel w).2) ∧
    ∀ (u v₁ v₂ : List MallowsLetter) (b c : MallowsLetter), v₁.length = v₂.length →
      (b, c) ∈ [(.L, .M), (.L, .R), (.M, .R)] →
      natPairToReal (mallowsLabel (u ++ b :: v₁)).2 <
        natPairToReal (mallowsLabel (u ++ c :: v₂)).1 := by
  refine ⟨?_, fun w => (valid_label w).2.2, fun u v w b c _ => separated u v w b c⟩
  intro q h₀ h₁
  obtain ⟨u, s, hs⟩ := exists_value q h₀ h₁
  refine ⟨(u, s), hs, ?_⟩
  rintro ⟨v, t⟩ (ht : value v t = q)
  obtain ⟨rfl, rfl⟩ := MallowsTree.unique [] v u t s (ht.trans hs.symm)
  rfl

end MetaMathlibExt
