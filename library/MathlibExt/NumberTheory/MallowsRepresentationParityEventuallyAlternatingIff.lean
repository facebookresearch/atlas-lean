/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
public import MathlibExt.NumberTheory.ContinuedFractions.LagrangePeriodic
public import MathlibExt.NumberTheory.MallowsRepresentation
public import MathlibExt.NumberTheory.SternBrocotRepresentation

/-!
# Eventually alternating Stern–Brocot numerators

`MetaMathlibExt.parity_eventually_alternating_iff` characterizes eventual alternation
by the letters between successive middle choices in the Mallows representation.
-/

namespace MetaMathlibExt

private abbrev Gap := (ℕ × ℕ) × (ℕ × ℕ)

private def shortSide (g : Gap) : MallowsLetter :=
  if g.1.1 % 2 = 0 then .L else .R

private abbrev middle (x : ℝ) (i : ℕ) := mallowsRep x i = .M

private lemma numerator_parities (x : ℝ) (i : ℕ) :
    (mallowsInterval x i).1.1 % 2 = Nat.count (middle x) i % 2 ∧
    (gapMediant (mallowsInterval x i)).1 % 2 = 1 := by
  induction i with
  | zero => exact ⟨rfl, rfl⟩
  | succ i ih =>
    let g := mallowsInterval x i
    obtain ⟨hl, hs⟩ := ih
    change g.1.1 % 2 = _ at hl
    change (g.1.1 + g.2.1) % 2 = 1 at hs
    rw [Nat.count_succ]
    have step (c : MallowsLetter) :
        (mallowsChild g c).1.1 % 2 = (Nat.count (middle x) i + if c = .M then 1 else 0) % 2 ∧
          (gapMediant (mallowsChild g c)).1 % 2 = 1 := by
      cases c <;> by_cases he : g.1.1 % 2 = 0 <;>
        simp [gapMediant, mallowsChild, mallowsInsert, he] <;> omega
    exact step (mallowsRep x i)

private lemma ordered_insert (x : ℝ) (i : ℕ) :
    let g := mallowsInterval x i
    natPairToReal (mallowsInsert g.1 g.2).1 < natPairToReal (mallowsInsert g.1 g.2).2 := by
  have hn (j : ℕ) : ∃ w, mallowsInterval x j = mallowsNode w := by
    induction j with
    | zero => exact ⟨[], rfl⟩
    | succ j ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨w ++ [mallowsRep x j], by
        change mallowsChild (mallowsInterval x j) (mallowsRep x j) = _
        rw [hw]
        simp [mallowsNode]⟩
  obtain ⟨w, hw⟩ := hn i
  dsimp only
  rw [hw]
  exact mallowsTree_label_unique_order.2.1 w

private noncomputable def sbStep (x : ℝ) (g : Gap) := sternBrocotChild g (sternBrocotChoose x g)

-- Exactly one of the two outer children is already a child in the binary tree.
private lemma expand_move (x : ℝ) (g : Gap)
    (ho : natPairToReal (mallowsInsert g.1 g.2).1 < natPairToReal (mallowsInsert g.1 g.2).2)
    (hs : (gapMediant g).1 % 2 = 1) :
    (if mallowsChoose x g = shortSide g then sbStep x g else sbStep x (sbStep x g)) =
        mallowsChild g (mallowsChoose x g) ∧
      (mallowsChoose x g ≠ shortSide g → (gapMediant (sbStep x g)).1 % 2 = 0) := by
  let m := gapMediant g
  let l := gapMediant (sternBrocotChild g .L)
  let r := gapMediant (sternBrocotChild g .R)
  change (g.1.1 + g.2.1) % 2 = 1 at hs
  have base : sternBrocotChoose x g = (if x < natPairToReal m then .L else .R) := rfl
  have left : sternBrocotChoose x (sternBrocotChild g .L) =
      (if x < natPairToReal l then .L else .R) := rfl
  have right : sternBrocotChoose x (sternBrocotChild g .R) =
      (if x < natPairToReal r then .L else .R) := rfl
  by_cases he : g.1.1 % 2 = 0
  · have hi : mallowsInsert g.1 g.2 = (m, r) := by
      simp [m, r, gapMediant, sternBrocotChild, mallowsInsert, he, two_mul, Nat.add_assoc]
    by_cases hm : x < natPairToReal m
    · simp [mallowsChoose, hi, hm, shortSide, he, sbStep, base, mallowsChild, sternBrocotChild, m]
    · have hr0 : r.1 % 2 = 0 := by dsimp [r, sternBrocotChild, gapMediant]; omega
      by_cases hr : x < natPairToReal r <;>
        simp only [mallowsChoose, hi, hm, hr, shortSide, he, sbStep, base, right, mallowsChild,
          ↓reduceIte, reduceCtorEq, ne_eq, not_false_eq_true, true_implies] <;>
        exact ⟨rfl, hr0⟩
  · have hi : mallowsInsert g.1 g.2 = (l, m) := by
      simp [l, m, gapMediant, sternBrocotChild, mallowsInsert, he, two_mul, Nat.add_assoc]
    rw [hi] at ho
    have hl0 : l.1 % 2 = 0 := by dsimp [l, sternBrocotChild, gapMediant]; omega
    by_cases hl : x < natPairToReal l
    · have hm : x < natPairToReal m := hl.trans ho
      simp only [mallowsChoose, hi, hl, hm, shortSide, he, sbStep, base, left, mallowsChild,
          ↓reduceIte, reduceCtorEq, ne_eq, not_false_eq_true, true_implies]
      exact ⟨rfl, hl0⟩
    · by_cases hm : x < natPairToReal m <;>
        simp only [mallowsChoose, hi, hl, hm, shortSide, he, sbStep, base, left, mallowsChild,
          ↓reduceIte, reduceCtorEq, ne_eq, not_false_eq_true, true_implies, not_true_eq_false,
          false_implies, and_true] <;>
        first | rfl | exact ⟨rfl, hl0⟩

private abbrev shortMove (x : ℝ) (i : ℕ) :=
  mallowsRep x i = shortSide (mallowsInterval x i)

private noncomputable def depth (x : ℝ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => depth x i + if shortMove x i then 1 else 2

private lemma depth_strict (x : ℝ) : StrictMono (depth x) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [depth]
  split <;> omega

private lemma at_depth (x : ℝ) (i : ℕ) :
    sternBrocotInterval x (depth x i) = mallowsInterval x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := (expand_move x _ (ordered_insert x i) (numerator_parities x i).2).1
    change (if shortMove x i then _ else _) = mallowsInterval x (i + 1) at h
    rw [depth]
    by_cases hc : shortMove x i
    · rw [ite_eq_left hc] at h ⊢
      change sbStep x (sternBrocotInterval x (depth x i)) = _
      rwa [ih]
    · rw [ite_eq_right hc] at h ⊢
      change sbStep x (sbStep x (sternBrocotInterval x (depth x i))) = _
      rwa [ih]

private lemma boundary_odd (x : ℝ) (i : ℕ) :
    (sternBrocotFrac x (depth x i)).1 % 2 = 1 := by
  simpa only [sternBrocotFrac, at_depth] using (numerator_parities x i).2

private lemma intermediate_even (x : ℝ) (i : ℕ) (h : ¬ shortMove x i) :
    (sternBrocotFrac x (depth x i + 1)).1 % 2 = 0 := by
  change (gapMediant (sbStep x (sternBrocotInterval x (depth x i)))).1 % 2 = 0
  rw [at_depth]
  exact (expand_move x _ (ordered_insert x i) (numerator_parities x i).2).2 h

private lemma alternating_iff_long (x : ℝ) :
    (∃ j₀, ∀ j, j₀ ≤ j → (sternBrocotFrac x (j + 1)).1 % 2 ≠ (sternBrocotFrac x j).1 % 2) ↔
      ∃ N, ∀ i, N ≤ i → ¬ shortMove x i := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, fun i hi hs => ?_⟩
    have h := hN _ (hi.trans ((depth_strict x).id_le i))
    have hn := boundary_odd x (i + 1)
    rw [depth, ite_eq_left hs] at hn
    exact h (hn.trans (boundary_odd x i).symm)
  · rintro ⟨N, hN⟩
    refine ⟨depth x N, fun j hj => ?_⟩
    obtain ⟨i, hi, hlo, hhi⟩ := (depth_strict x).tendsto_atTop.exists_le_lt_succ hj
    have hd : depth x (i + 1) = depth x i + 2 := by rw [depth, ite_eq_right (hN i hi)]
    have he := intermediate_even x i (hN i hi)
    have ho := boundary_odd x i
    have hn := boundary_odd x (i + 1)
    rw [hd] at hhi hn
    rcases (show j = depth x i ∨ j = depth x i + 1 by omega) with rfl | rfl
    · omega
    · change (sternBrocotFrac x (depth x i + 2)).1 % 2 ≠ _
      omega

-- The signs of the endpoint errors keep track of which side contains the irrational.
private noncomputable def residual (x : ℝ) (p : ℕ × ℕ) : ℝ := x * p.2 - p.1

private lemma residual_signs {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (hi : Irrational x) (i : ℕ) :
    let g := mallowsInterval x i
    0 < g.1.2 ∧ 0 < g.2.2 ∧ 0 < residual x g.1 ∧ residual x g.2 < 0 := by
  induction i with
  | zero =>
    simpa [mallowsInterval, residual] using hx
  | succ i ih =>
    let g := mallowsInterval x i
    let s := mallowsInsert g.1 g.2
    obtain ⟨ha, hb, hl, hr⟩ := ih
    have hd : 0 < s.1.2 ∧ 0 < s.2.2 := by
      change 0 < g.1.2 at ha
      change 0 < g.2.2 at hb
      dsimp [s, mallowsInsert]
      split <;> simp <;> omega
    have neg (p : ℕ × ℕ) (hp : 0 < p.2) (h : x < natPairToReal p) : residual x p < 0 :=
      sub_neg.mpr ((lt_div_iff₀ (by exact_mod_cast hp : (0 : ℝ) < p.2)).mp h)
    have pos (p : ℕ × ℕ) (hp : 0 < p.2) (h : ¬ x < natPairToReal p) : 0 < residual x p := by
      have hn : x ≠ natPairToReal p := by simpa [natPairToReal] using hi.ne_rational p.1 p.2
      exact sub_pos.mpr ((div_lt_iff₀ (by exact_mod_cast hp : (0 : ℝ) < p.2)).mp
        (lt_of_le_of_ne (le_of_not_gt h) hn.symm))
    change (let c := if x < natPairToReal s.1 then MallowsLetter.L
        else if x < natPairToReal s.2 then .M else .R
      let t := mallowsChild g c
      0 < t.1.2 ∧ 0 < t.2.2 ∧ 0 < residual x t.1 ∧ residual x t.2 < 0)
    by_cases h₁ : x < natPairToReal s.1
    · rw [ite_eq_left h₁]
      exact ⟨ha, hd.1, hl, neg _ hd.1 h₁⟩
    · rw [ite_eq_right h₁]
      by_cases h₂ : x < natPairToReal s.2
      · rw [ite_eq_left h₂]
        exact ⟨hd.1, hd.2, pos _ hd.1 h₁, neg _ hd.2 h₂⟩
      · rw [ite_eq_right h₂]
        exact ⟨hd.2, hb, pos _ hd.2 h₂, hr⟩

-- A constant outer choice fixes one endpoint. Its positive error is subtracted from
-- the error at the moving endpoint at least once per step.
private lemma no_outer_tail {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (hi : Irrational x)
    (N : ℕ) (c : MallowsLetter) (hc : c ≠ .M) (h : ∀ i, N ≤ i → mallowsRep x i = c) : False := by
  let fixed (g : Gap) := if c = .L then residual x g.1 else -residual x g.2
  let totalError (g : Gap) := residual x g.1 - residual x g.2
  let g (n : ℕ) := mallowsInterval x (N + n)
  have signs (n : ℕ) : 0 < residual x (g n).1 ∧ residual x (g n).2 < 0 :=
    (residual_signs hx hi (N + n)).2.2
  have step (n : ℕ) : fixed (g (n + 1)) = fixed (g n) ∧
      totalError (g (n + 1)) ≤ totalError (g n) - fixed (g n) := by
    have eqn : g (n + 1) = mallowsChild (g n) c := by
      change mallowsChild (g n) (mallowsRep x (N + n)) = _
      rw [h _ (by omega)]
    rw [eqn]
    obtain ⟨hl, hr⟩ := signs n
    cases c <;> try contradiction
    all_goals
      by_cases he : (g n).1.1 % 2 = 0 <;>
        simp [totalError, fixed, mallowsChild, mallowsInsert, he, residual] at hl hr ⊢ <;> linarith
  have bound (n : ℕ) : fixed (g n) = fixed (g 0) ∧
      totalError (g n) ≤ totalError (g 0) - n * fixed (g 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨hf, hw⟩ := step n
      rw [ih.1] at hf hw
      refine ⟨hf, ?_⟩
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith [ih.2]
  have hf : 0 < fixed (g 0) := by
    dsimp [fixed]
    split <;> linarith [(signs 0).1, (signs 0).2]
  obtain ⟨n, hn⟩ := exists_nat_gt (totalError (g 0) / fixed (g 0))
  have hn' := (div_lt_iff₀ hf).mp hn
  have hw := (bound n).2
  have hp : 0 < totalError (g n) := sub_pos.mpr ((signs n).2.trans (signs n).1)
  linarith

private def outer (n : ℕ) : MallowsLetter := if n % 2 = 0 then .R else .L

private lemma long_iff (x : ℝ) (i : ℕ) :
    ¬ shortMove x i ↔ middle x i ∨ mallowsRep x i = outer (Nat.count (middle x) i) := by
  unfold shortMove shortSide middle outer
  rw [(numerator_parities x i).1]
  by_cases he : Nat.count (middle x) i % 2 = 0 <;>
    simp only [he, ↓reduceIte] <;> cases mallowsRep x i <;> decide

private lemma infinite_middle_of_long {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (hi : Irrational x)
    {N : ℕ} (hN : ∀ i, N ≤ i → ¬ shortMove x i) : {i | middle x i}.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  by_contra h
  let K := N + B + 1
  have absent (i : ℕ) (hi : K ≤ i) : ¬ middle x i := fun hm =>
    h ⟨i, hm, by dsimp [K] at hi; omega⟩
  have count (i : ℕ) (hi : K ≤ i) : Nat.count (middle x) i = Nat.count (middle x) K := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih => simp [Nat.count_succ, absent i hi, ih]
  apply no_outer_tail hx hi K (outer (Nat.count (middle x) K))
  · unfold outer
    split <;> decide
  · intro i hi
    have hl := ((long_iff x i).mp (hN i (by dsimp [K] at hi; omega))).resolve_left (absent i hi)
    rwa [count i hi] at hl

private lemma between_middle {x : ℝ} (h : {i | middle x i}.Infinite) {t i : ℕ}
    (hl : Nat.nth (middle x) t < i) (hr : i < Nat.nth (middle x) (t + 1)) :
    ¬ middle x i ∧ outer (Nat.count (middle x) i) = (if Odd t then .R else .L) := by
  have h₁ := Nat.count_monotone (middle x) (Nat.succ_le_of_lt hl)
  have h₂ := Nat.count_monotone (middle x) hr.le
  rw [Nat.count_nth_succ_of_infinite h] at h₁
  rw [Nat.count_nth_of_infinite h] at h₂
  have eqn := le_antisymm h₂ h₁
  constructor
  · intro hm
    have he := Nat.nth_count (p := middle x) hm
    rw [eqn] at he
    omega
  · simp only [eqn, outer, Nat.odd_iff]
    by_cases ht : t % 2 = 1
    · simp [ht, show (t + 1) % 2 = 0 by omega]
    · simp [ht, show (t + 1) % 2 ≠ 0 by omega]

/-- **Eventually alternating parities of Stern–Brocot numerators.** Let $\alpha$ be an irrational
number with $0 < \alpha < 1$, let $f_1(\alpha), f_2(\alpha), \dots$ be the fractions on its
Stern–Brocot path, and let $M(\alpha) = \langle M_1(\alpha), M_2(\alpha), \dots \rangle$ be its
Mallows representation. The following are equivalent: (a) there is $j_0$ such that for every
$j \ge j_0$ the numerators of $f_j(\alpha)$ and $f_{j+1}(\alpha)$ have different parities;
(b) the letter $M$ occurs infinitely often in $M(\alpha)$, and, writing $m_1 < m_2 < \cdots$ for
the positions $i$ with $M_i(\alpha) = M$, there is an integer $k \ge 1$ such that for every
$t \ge 2k$ and every $i$ with $m_t < i < m_{t+1}$ we have $M_i(\alpha) = R$ if $t$ is even and
$M_i(\alpha) = L$ if $t$ is odd.

In other words, from the $2k$-th occurrence of $M$ on,
$M(\alpha) = M R^{e'_1} M L^{e'_2} M R^{e'_3} M \cdots$ with all $e'_i \ge 0$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Proposition 13 (`integers-2025-A78-prop-13`). -/
public theorem parity_eventually_alternating_iff (α : ℝ) (hα : α ∈ Set.Ioo 0 1)
    (hirr : Irrational α) :
    (∃ j₀, ∀ j, j₀ ≤ j → (sternBrocotFrac α (j + 1)).1 % 2 ≠ (sternBrocotFrac α j).1 % 2) ↔
      {i | mallowsRep α i = .M}.Infinite ∧ ∃ k, 1 ≤ k ∧ ∀ t, 2 * k - 1 ≤ t → ∀ i,
        Nat.nth (fun n => mallowsRep α n = .M) t < i →
        i < Nat.nth (fun n => mallowsRep α n = .M) (t + 1) →
        mallowsRep α i = if Odd t then .R else .L
    := by
  rw [alternating_iff_long]
  constructor
  · rintro ⟨N, hN⟩
    have hinf := infinite_middle_of_long hα hirr hN
    refine ⟨hinf, N + 1, by omega, fun t ht i hl hr => ?_⟩
    obtain ⟨hm, he⟩ := between_middle hinf hl hr
    have hpos : t ≤ Nat.nth (fun n => mallowsRep α n = .M) t := (Nat.nth_strictMono hinf).id_le t
    have hlong := (long_iff α i).mp (hN i (by omega))
    exact (hlong.resolve_left hm).trans he
  · rintro ⟨hinf, k, _, hk⟩
    let p := middle α
    refine ⟨Nat.nth p (2 * k - 1), fun i hi => ?_⟩
    apply (long_iff α i).mpr
    by_cases hm : middle α i
    · exact Or.inl hm
    · obtain ⟨t, ht, hl, hr⟩ := (Nat.nth_strictMono hinf).tendsto_atTop.exists_le_lt_succ hi
      have hlt : Nat.nth p t < i := lt_of_le_of_ne hl fun he =>
        hm (he ▸ Nat.nth_mem_of_infinite hinf t)
      exact Or.inr ((hk t ht i hlt hr).trans (between_middle hinf hlt hr).2.symm)

end MetaMathlibExt
