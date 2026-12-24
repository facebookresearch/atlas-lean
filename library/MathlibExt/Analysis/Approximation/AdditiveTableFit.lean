/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fitting a sum of row and column functions to a real table

Walking from row $i$ to row $i'$ through column $j$ gives a lower bound on the change
of the row function. These bounds can be realized simultaneously precisely when no closed
walk has positive total. Even for infinite tables, closing a walk by a single return step
bounds its weight; hence a supremum of path weights supplies a real row function.
-/

public section

open Set Finset

namespace Real

variable {I J : Type*}

/-- **A row-plus-column fit through table-entry bands.**
For each row $i$ and column $j$, choose the fitted value $a_i+b_j$ in the prescribed
closed interval $[l_{ij},u_{ij}]$. The same row and column functions serve all entries.

Source: defined here. -/
@[expose] def HasAdditiveTableFit (l u : I → J → ℝ) : Prop :=
  ∃ (a : I → ℝ) (b : J → ℝ), ∀ i j, a i + b j ∈ Icc (l i j) (u i j)

private abbrev weight (l u : I → J → ℝ) (n : ℕ) (i : ℕ → I) (j : ℕ → J) :=
  ∑ s ∈ range n, (l (i (s+1)) (j s) - u (i s) (j s))

private def paths (l u : I → J → ℝ) (o v : I) : Set ℝ :=
  {t | ∃ (n : ℕ) (i : ℕ → I) (j : ℕ → J), i 0 = o ∧ i n = v ∧ t = weight l u n i j}

private lemma extend {l u : I → J → ℝ} {o v : I} {t : ℝ} (ht : t ∈ paths l u o v)
    (z : I) (c : J) : t + (l z c - u v c) ∈ paths l u o z := by
  obtain ⟨n,i,j,hi,hv,rfl⟩ := ht
  let i' (s : ℕ) := if s ≤ n then i s else z
  let j' (s : ℕ) := if s < n then j s else c
  refine ⟨n+1, i', j', by simpa [i'], by simp [i'], ?_⟩
  have h : weight l u n i' j' = weight l u n i j := by
    apply sum_congr rfl; intro s hs
    have H := mem_range.mp hs
    simp [i',j',H,H.le,show s+1 ≤ n by omega]
  rw [show weight l u (n+1) i' j' = weight l u n i' j' +
    (l (i' (n+1)) (j' n) - u (i' n) (j' n)) from sum_range_succ .., h]
  simp [i',j',hv]

/-- **Cycle criterion for fitting arbitrary bands by row and column effects.**
Let the row and column index sets be nonempty, not necessarily finite. The bands admit
a fit $l_{ij}\le a_i+b_j\le u_{ij}$ exactly when on every finite closed row walk
$i_0,\ldots,i_n=i_0$ with chosen columns $j_0,\ldots,j_{n-1}$ one has
$$\sum_{s<n}\bigl(l_{i_{s+1},j_s}-u_{i_s,j_s}\bigr)\le0.$$
Rows and columns may repeat; a one-step walk tests an individual band.

Source: proved here. -/
theorem hasAdditiveTableFit_iff_cycles [Nonempty I] [Nonempty J] (l u : I → J → ℝ) :
    HasAdditiveTableFit l u ↔ ∀ (n : ℕ) (i : ℕ → I) (j : ℕ → J), i n = i 0 →
      (∑ s ∈ range n, (l (i (s+1)) (j s) - u (i s) (j s))) ≤ 0 := by
  constructor
  · rintro ⟨a,b,h⟩ n i j hi
    calc _ ≤ ∑ s ∈ range n, (a (i (s+1)) - a (i s)) := sum_le_sum fun s _ ↦ by
           linarith [(h (i (s+1)) (j s)).1, (h (i s) (j s)).2]
      _ = 0 := by rw [sum_range_sub (fun s ↦ a (i s)), hi, sub_self]
  · intro h
    obtain ⟨o⟩ := ‹Nonempty I›; obtain ⟨c⟩ := ‹Nonempty J›
    have h0 : 0 ∈ paths l u o o := ⟨0,fun _ ↦ o,fun _ ↦ c,rfl,rfl,by simp [weight]⟩
    have ne (v : I) : (paths l u o v).Nonempty := ⟨_, extend h0 v c⟩
    have bd (v : I) : BddAbove (paths l u o v) := by
      refine ⟨u v c - l o c, fun t ht ↦ ?_⟩
      obtain ⟨n,i,j,hi,hv,he⟩ := extend ht o c
      have H := h n i j (hv.trans hi.symm); change weight l u n i j ≤ 0 at H
      linarith only [H,he]
    let a (v : I) := sSup (paths l u o v)
    have step (v z : I) (j : J) : a v ≤ a z - (l z j - u v j) := by
      apply csSup_le (ne v); intro t ht
      have H : t + (l z j - u v j) ≤ a z := le_csSup (bd z) (extend ht z j)
      linarith only [H]
    let b (j : J) := ⨆ v, l v j - a v
    have H (v z : I) (j : J) : l z j - a z ≤ u v j - a v := by linarith only [step v z j]
    refine ⟨a,b,fun i j ↦ ⟨?_,?_⟩⟩
    · have hbd : BddAbove (Set.range (fun z ↦ l z j - a z)) :=
        ⟨u o j - a o, fun _ ⟨z,hz⟩ ↦ hz ▸ H o z j⟩
      have hLo : l i j - a i ≤ b j := le_ciSup hbd i
      linarith only [hLo]
    · have hHi : b j ≤ u i j - a i := ciSup_le (fun z ↦ H i z j)
      linarith only [hHi]

private abbrev cost (w : I → J → ℝ) (n : ℕ) (i : ℕ → I) (j : ℕ → J) :=
  ∑ s ∈ range n, (w (i (s+1)) (j s) + w (i s) (j s))

private lemma pos_cost {w : I → J → ℝ} (hw : ∀ i j, 0 < w i j) {n : ℕ} (hn : 0 < n)
    (i : ℕ → I) (j : ℕ → J) : 0 < cost w n i j :=
  sum_pos (fun s _ ↦ add_pos (hw (i (s+1)) (j s)) (hw (i s) (j s))) ⟨0,mem_range.mpr hn⟩

private lemma weight_bands (x w : I → J → ℝ) (r : ℝ) (n : ℕ) (i : ℕ → I) (j : ℕ → J) :
    weight (fun v c ↦ x v c - r*w v c) (fun v c ↦ x v c + r*w v c) n i j =
      weight x x n i j - r * cost w n i j := by
  unfold weight cost; rw [mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl; intro s _; ring

/-- **Weighted least uniform error of a row-plus-column approximation.**
Let the row and column index sets be nonempty, and give each entry $x_{ij}$ a positive
tolerance weight $w_{ij}$. For each nonempty closed row walk with one chosen column per step,
divide the sum of the entry differences
$x_{i_{s+1},j_s}-x_{i_s,j_s}$ by the sum of the corresponding weights at both ends of
each step. Let $D$ consist of zero and all such ratios. If $D$ is bounded above, the
least $r\ge0$ allowing $|a_i+b_j-x_{ij}|\le r w_{ij}$ everywhere is $\sup D$, and this
error is attained even for infinite tables.

Source: proved here. -/
theorem isLeast_weighted_additive_table_error [Nonempty I] [Nonempty J] (x w : I → J → ℝ)
    (hw : ∀ i j, 0 < w i j) :
    let D := insert (0 : ℝ) {d | ∃ (n : ℕ) (i : ℕ → I) (j : ℕ → J), 0 < n ∧ i n = i 0 ∧
      d = (∑ s ∈ range n, (x (i (s+1)) (j s) - x (i s) (j s))) /
        ∑ s ∈ range n, (w (i (s+1)) (j s) + w (i s) (j s))}
    BddAbove D → IsLeast {r : ℝ | 0 ≤ r ∧ ∃ (a : I → ℝ) (b : J → ℝ),
      ∀ i j, |a i + b j - x i j| ≤ r * w i j} (sSup D) := by
  intro D hD
  have H (r : ℝ) : (∃ (a : I → ℝ) (b : J → ℝ), ∀ i j, |a i + b j - x i j| ≤ r * w i j) ↔
      HasAdditiveTableFit (fun v c ↦ x v c - r*w v c) (fun v c ↦ x v c + r*w v c) := by
    have h (v z t : ℝ) : |v-z| ≤ t ↔ v ∈ Set.Icc (z-t) (z+t) := by
      rw [abs_le, Set.mem_Icc]; constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    simp only [HasAdditiveTableFit, h]
  have hz : (0 : ℝ) ∈ D := Or.inl rfl
  constructor
  · refine ⟨le_csSup hD hz, (H _).mpr ((hasAdditiveTableFit_iff_cycles ..).mpr ?_)⟩
    intro n i j hi
    change weight (fun v c ↦ x v c - sSup D * w v c) (fun v c ↦ x v c + sSup D * w v c) n i j ≤ 0
    rw [weight_bands]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [weight,cost]
    · have hd : weight x x n i j / cost w n i j ∈ D := Or.inr ⟨n,i,j,hn,hi,rfl⟩
      linarith only [(div_le_iff₀ (pos_cost hw hn i j)).mp (le_csSup hD hd)]
  · rintro r ⟨hr,h⟩
    apply csSup_le ⟨0,hz⟩; rintro d (rfl | ⟨n,i,j,hn,hi,rfl⟩)
    · exact hr
    · apply (div_le_iff₀ (pos_cost hw hn i j)).mpr
      have he := ((hasAdditiveTableFit_iff_cycles ..).mp ((H _).mp h)) n i j hi
      change weight (fun v c ↦ x v c - r*w v c) (fun v c ↦ x v c + r*w v c) n i j ≤ 0 at he
      rw [weight_bands] at he
      change weight x x n i j ≤ r * cost w n i j
      linarith only [he]

/-- **Exact additive decomposition from rectangular contrasts.**
On a nonempty rectangular table $x$, exact representation by $a_i+b_j$ is equivalent to
$x_{ij}+x_{kl}=x_{il}+x_{kj}$ on every rectangle, including repeated indices.

Source: proved here. -/
theorem hasAdditiveTableFit_self_iff_rectangles [Nonempty I] [Nonempty J] (x : I → J → ℝ) :
    HasAdditiveTableFit x x ↔ ∀ i k j c, x i j + x k c = x i c + x k j := by
  constructor
  · rintro ⟨a,b,h⟩ i k j c
    have H (i j) : x i j = a i + b j := le_antisymm (h i j).1 (h i j).2
    simp only [H]; ring
  · intro h; obtain ⟨o⟩ := ‹Nonempty I›; obtain ⟨c⟩ := ‹Nonempty J›
    refine ⟨fun i ↦ x i c, fun j ↦ x o j - x o c, fun i j ↦ ?_⟩
    have H := h i o j c; exact ⟨by linarith only [H], by linarith only [H]⟩

/-- **A rectangular contrast bound gives an additive fit at half that bound.**
If the absolute value of every rectangular contrast $x_{ij}+x_{kl}-x_{il}-x_{kj}$ is
at most $D$, there are row and column functions whose sum has uniform error at most
$D/2$. The entry values need not be bounded, and the nonempty index sets may be infinite.

Source: proved here. -/
theorem exists_additive_fit_of_rectangle_bound [Nonempty I] [Nonempty J] (x : I → J → ℝ)
    {D : ℝ} (h : ∀ i k j l, |x i j + x k l - x i l - x k j| ≤ D) :
    ∃ (a : I → ℝ) (b : J → ℝ), ∀ i j, |a i + b j - x i j| ≤ D / 2 := by
  obtain ⟨o⟩ := ‹Nonempty I›
  obtain ⟨c⟩ := ‹Nonempty J›
  let v (i : I) (j : J) := x i j - x o j
  have hh (i : I) (j k : J) : v i k ≤ v i j + D := by
    dsimp [v]; linarith only [(abs_le.mp (h i o k j)).2]
  let m (i : I) := ⨆ j, v i j
  refine ⟨fun i ↦ m i - D / 2, x o, fun i j ↦ ?_⟩
  have hb : BddAbove (Set.range (v i)) := ⟨v i c + D, fun _ ⟨k,e⟩ ↦ e ▸ hh i c k⟩
  have h₁ : v i j ≤ m i := le_ciSup hb j
  have h₂ : m i ≤ v i j + D := ciSup_le (hh i j)
  dsimp only [v] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₁], by linarith only [h₂]⟩

end Real
