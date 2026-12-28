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
public import MathlibExt.NumberTheory.MallowsRepresentationDefs

/-!
# The Mallows representation from the Stern–Brocot representation

The parity automaton records which endpoints of a Stern–Brocot gap have odd numerators.
Between consecutive odd positions, one or two Stern–Brocot steps form one Mallows step.

## Main results

* `MetaMathlibExt.mallowsT_mallowsQ_sternBrocotRep` identifies the two paths after
  this grouping for irrational inputs in the open unit interval.

## References

Takanori Hida, *The Mallows Representation of the Irrational Numbers*,
INTEGERS 25 (2025), Article A78, Theorem 2.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **The letter rule of $T$.** For a truth value $b$ and letters $a, a'$ of
$\{O_L, E_R, O_R, E_L\}$, the letter $\tau(b, a, a') \in \{L, M, R\}$ is defined as follows. If
$b$ is true, it is $L$ when $a = O_L$ and $R$ otherwise. If $b$ is false, it is $M$ when
$a \ne a'$, $L$ when $a = a' = O_R$, and $R$ when $a = a' \ne O_R$.

If $o(1) < o(2) < \cdots$ are the positions of the letters $O_L$ and $O_R$ in a sequence $x$,
then $T_i(x) = \tau(b, x_{o(i)}, x_{o(i+1)})$, where $b$ is true exactly when
$o(i + 1) = o(i) + 1$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 3 (definition of `T_i`). -/
def mallowsTLetter (adj : Bool) (a b : MallowsParityLetter) : MallowsLetter :=
  if adj then (if a = .OL then .L else .R)
  else if a = b then (if a = .OR then .L else .R) else .M

/-- **The map $T$.** Let $x = \langle x_1, x_2, \dots \rangle$ be a sequence over
$\{O_L, E_R, O_R, E_L\}$ and let $o(1) < o(2) < \cdots$ be the positions $j$ with
$x_j \in \{O_L, O_R\}$. The sequence $T(x) = \langle T_1(x), T_2(x), \dots \rangle$ over
$\{L, M, R\}$ is defined as follows. If $o(i + 1) = o(i) + 1$, then $T_i(x)$ is $L$ when
$x_{o(i)} = O_L$ and $R$ otherwise. If $o(i + 1) \ne o(i) + 1$, then $T_i(x)$ is $M$ when
$x_{o(i)} \ne x_{o(i + 1)}$, $L$ when $x_{o(i)} = x_{o(i + 1)} = O_R$, and $R$ when
$x_{o(i)} = x_{o(i + 1)} \ne O_R$.

If there are only finitely many such positions, $o(i)$ is taken to be $1$ for every $i$ larger
than their number.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Section 3. -/
noncomputable def mallowsT (x : ℕ → MallowsParityLetter) (i : ℕ) : MallowsLetter :=
  mallowsTLetter (decide (mallowsOddIndex x (i + 1) = mallowsOddIndex x i + 1))
    (x (mallowsOddIndex x i)) (x (mallowsOddIndex x (i + 1)))

end

private abbrev OddPosition (x : ℕ → SternBrocotLetter) (j : ℕ) : Prop :=
  mallowsQ x j = .OL ∨ mallowsQ x j = .OR

private lemma odd_after_even (x : ℕ → SternBrocotLetter) {j : ℕ}
    (h : ¬ OddPosition x j) : OddPosition x (j + 1) := by
  cases hq : mallowsQ x j <;> cases hx : x j <;>
    simp_all [OddPosition, mallowsQ, mallowsQStep]

private lemma odd_positions_infinite (x : ℕ → SternBrocotLetter) :
    {j | OddPosition x j}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun j => ?_
  by_cases h : OddPosition x (j + 1)
  · exact ⟨j + 1, h, by omega⟩
  · exact ⟨j + 2, odd_after_even x h, by omega⟩

private lemma oddIndex_succ (x : ℕ → SternBrocotLetter) (i : ℕ) :
    mallowsOddIndex (mallowsQ x) (i + 1) =
      if OddPosition x (mallowsOddIndex (mallowsQ x) i + 1)
      then mallowsOddIndex (mallowsQ x) i + 1 else mallowsOddIndex (mallowsQ x) i + 2 := by
  set j := mallowsOddIndex (mallowsQ x) i
  have hinf := odd_positions_infinite x
  have hj : OddPosition x j := Nat.nth_mem_of_infinite hinf i
  have hc : Nat.count (OddPosition x) j = i := Nat.count_nth_of_infinite hinf i
  have hc₁ : Nat.count (OddPosition x) (j + 1) = i + 1 := by
    rw [Nat.count_succ, ite_eq_left hj, hc]
  change Nat.nth (OddPosition x) (i + 1) =
    if OddPosition x (j + 1) then j + 1 else j + 2
  split_ifs with h
  · rw [← hc₁]
    exact Nat.nth_count h
  · have hc₂ : Nat.count (OddPosition x) (j + 2) = i + 1 := by
      rw [Nat.count_succ, ite_eq_right h, Nat.add_zero, hc₁]
    rw [← hc₂]
    exact Nat.nth_count (odd_after_even x h)

private abbrev Gap := (ℕ × ℕ) × (ℕ × ℕ)

-- Both even parity letters have two odd endpoints.
private def GapParity (g : Gap) : MallowsParityLetter → Prop
  | .OL => g.1.1 % 2 = 0 ∧ g.2.1 % 2 = 1
  | .OR => g.1.1 % 2 = 1 ∧ g.2.1 % 2 = 0
  | .ER | .EL => g.1.1 % 2 = 1 ∧ g.2.1 % 2 = 1

private lemma gapParity_child {g : Gap} {p : MallowsParityLetter}
    (h : GapParity g p) (c : SternBrocotLetter) :
    GapParity (sternBrocotChild g c) (mallowsQStep p c) := by
  cases p <;> cases c <;>
    simp only [GapParity, mallowsQStep, sternBrocotChild, gapMediant] at h ⊢ <;> omega

private lemma gapParity_on_path (α : ℝ) (j : ℕ) :
    GapParity (sternBrocotInterval α j) (mallowsQ (sternBrocotRep α) j) := by
  induction j with
  | zero => exact ⟨rfl, rfl⟩
  | succ j ih => exact gapParity_child ih (sternBrocotRep α j)

private lemma sternBrocot_bounds {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hirr : Irrational α)
    (j : ℕ) :
    let g := sternBrocotInterval α j
    0 < g.1.2 ∧ 0 < g.2.2 ∧ natPairToReal g.1 < α ∧ α < natPairToReal g.2 := by
  induction j with
  | zero => simpa [sternBrocotInterval, natPairToReal] using hα
  | succ j ih =>
    obtain ⟨ha, hb, hlo, hhi⟩ := ih
    let g := sternBrocotInterval α j
    have hm : 0 < (gapMediant g).2 := by
      change 0 < g.1.2 + g.2.2
      exact Nat.add_pos_left ha _
    rw [sternBrocotInterval, sternBrocotChoose]
    split_ifs with h
    · exact ⟨ha, hm, hlo, h⟩
    · have hne : α ≠ natPairToReal (gapMediant g) :=
        hirr.ne_rational (gapMediant g).1 (gapMediant g).2
      exact ⟨hm, hb, lt_of_le_of_ne (le_of_not_gt h) hne.symm, hhi⟩

private lemma mediant_le {g : Gap} {α : ℝ} (ha : 0 < g.1.2) (hb : 0 < g.2.2)
    (hl : natPairToReal g.1 ≤ α) (hr : natPairToReal g.2 ≤ α) :
    natPairToReal (gapMediant g) ≤ α := by
  have ha' : (0 : ℝ) < g.1.2 := by exact_mod_cast ha
  have hb' : (0 : ℝ) < g.2.2 := by exact_mod_cast hb
  have hl' := (div_le_iff₀ ha').mp hl
  have hr' := (div_le_iff₀ hb').mp hr
  simp only [gapMediant, natPairToReal, Nat.cast_add]
  exact (div_le_iff₀ (add_pos ha' hb')).mpr (by linarith)

private lemma mallows_step {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (hirr : Irrational α) (i : ℕ) :
    let q := mallowsQ (sternBrocotRep α)
    let g := sternBrocotInterval α (mallowsOddIndex q i)
    mallowsT q i = mallowsChoose α g ∧
      sternBrocotInterval α (mallowsOddIndex q (i + 1)) =
        mallowsChild g (mallowsChoose α g) := by
  let x := sternBrocotRep α
  change mallowsT (mallowsQ x) i = _ ∧ _
  rw [mallowsT, oddIndex_succ]
  set j := mallowsOddIndex (mallowsQ x) i
  set g := sternBrocotInterval α j
  have hq₁ : mallowsQ x (j + 1) = mallowsQStep (mallowsQ x j) (sternBrocotChoose α g) := rfl
  have hq₂ : mallowsQ x (j + 2) = mallowsQStep (mallowsQ x (j + 1))
      (sternBrocotChoose α (sternBrocotInterval α (j + 1))) := rfl
  have hg₁ : sternBrocotInterval α (j + 1) = sternBrocotChild g (sternBrocotChoose α g) := rfl
  have hg₂ : sternBrocotInterval α (j + 2) = sternBrocotChild (sternBrocotInterval α (j + 1))
      (sternBrocotChoose α (sternBrocotInterval α (j + 1))) := rfl
  have hp : GapParity g (mallowsQ x j) := gapParity_on_path α j
  have hodd : OddPosition x j := Nat.nth_mem_of_infinite (odd_positions_infinite x) i
  rcases hodd with hq | hq
  · have he : g.1.1 % 2 = 0 := (hq ▸ hp).1
    have hi : mallowsInsert g.1 g.2 =
        (gapMediant g, gapMediant (sternBrocotChild g .R)) := by
      simp [mallowsInsert, he, sternBrocotChild, gapMediant, two_mul, add_assoc]
    by_cases hm : α < natPairToReal (gapMediant g)
    · have hc : sternBrocotChoose α g = .L := ite_eq_left hm
      simp only [hq, hc, mallowsQStep] at hq₁
      rw [hc] at hg₁
      simp only [mallowsChoose, hi, ite_eq_left hm]
      simp [OddPosition, hq, hq₁, hg₁, mallowsTLetter, hi, mallowsChild, sternBrocotChild]
    · have hc : sternBrocotChoose α g = .R := ite_eq_right hm
      simp only [hq, hc, mallowsQStep] at hq₁
      rw [hc] at hg₁
      rw [hg₁] at hq₂ hg₂
      by_cases hs : α < natPairToReal (gapMediant (sternBrocotChild g .R))
      · have hd : sternBrocotChoose α (sternBrocotChild g .R) = .L := ite_eq_left hs
        simp only [hq₁, hd, mallowsQStep] at hq₂
        rw [hd] at hg₂
        simp only [mallowsChoose, hi, ite_eq_right hm, ite_eq_left hs]
        simp [OddPosition, hq, hq₁, hq₂, hg₂, mallowsTLetter, hi, mallowsChild, sternBrocotChild]
      · have hd : sternBrocotChoose α (sternBrocotChild g .R) = .R := ite_eq_right hs
        simp only [hq₁, hd, mallowsQStep] at hq₂
        rw [hd] at hg₂
        simp only [mallowsChoose, hi, ite_eq_right hm, ite_eq_right hs]
        simp [OddPosition, hq, hq₁, hq₂, hg₂, mallowsTLetter, hi, mallowsChild, sternBrocotChild]
  · have ho : g.1.1 % 2 = 1 := (hq ▸ hp).1
    have hi : mallowsInsert g.1 g.2 =
        (gapMediant (sternBrocotChild g .L), gapMediant g) := by
      simp [mallowsInsert, ho, sternBrocotChild, gapMediant, two_mul, add_assoc]
    by_cases hm : α < natPairToReal (gapMediant g)
    · have hc : sternBrocotChoose α g = .L := ite_eq_left hm
      simp only [hq, hc, mallowsQStep] at hq₁
      rw [hc] at hg₁
      rw [hg₁] at hq₂ hg₂
      by_cases hs : α < natPairToReal (gapMediant (sternBrocotChild g .L))
      · have hd : sternBrocotChoose α (sternBrocotChild g .L) = .L := ite_eq_left hs
        simp only [hq₁, hd, mallowsQStep] at hq₂
        rw [hd] at hg₂
        simp only [mallowsChoose, hi, ite_eq_left hs]
        simp [OddPosition, hq, hq₁, hq₂, hg₂, mallowsTLetter, hi, mallowsChild, sternBrocotChild]
      · have hd : sternBrocotChoose α (sternBrocotChild g .L) = .R := ite_eq_right hs
        simp only [hq₁, hd, mallowsQStep] at hq₂
        rw [hd] at hg₂
        simp only [mallowsChoose, hi, ite_eq_right hs, ite_eq_left hm]
        simp [OddPosition, hq, hq₁, hq₂, hg₂, mallowsTLetter, hi, mallowsChild, sternBrocotChild]
    · have hc : sternBrocotChoose α g = .R := ite_eq_right hm
      simp only [hq, hc, mallowsQStep] at hq₁
      rw [hc] at hg₁
      obtain ⟨ha, _, hlo, _⟩ := sternBrocot_bounds hα hirr j
      have hden : 0 < (gapMediant g).2 := Nat.add_pos_left ha _
      have hs : ¬ α < natPairToReal (gapMediant (sternBrocotChild g .L)) :=
        not_lt_of_ge (mediant_le (g := sternBrocotChild g .L) ha hden hlo.le (le_of_not_gt hm))
      simp only [mallowsChoose, hi, ite_eq_right hs, ite_eq_right hm]
      simp [OddPosition, hq, hq₁, hg₁, mallowsTLetter, hi, mallowsChild, sternBrocotChild]

@[expose] public section

/-- **The Mallows representation from the Stern–Brocot representation.** For every irrational
number $\alpha$ with $0 < \alpha < 1$, the Mallows representation $M(\alpha)$ is obtained from the
Stern–Brocot representation $\mathrm{SB}(\alpha)$ by applying the map $Q$, which gives a sequence
over $\{O_L, E_R, O_R, E_L\}$, and then the map $T$, which gives a sequence over $\{L, M, R\}$:
$T(Q(\mathrm{SB}(\alpha))) = M(\alpha)$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Theorem 2 (`integers-2025-A78-thm-2`). -/
public theorem mallowsT_mallowsQ_sternBrocotRep (α : ℝ) (hα : α ∈ Set.Ioo 0 1)
    (hirr : Irrational α) :
    mallowsT (mallowsQ (sternBrocotRep α)) = mallowsRep α
    := by
  let q := mallowsQ (sternBrocotRep α)
  have hg (i : ℕ) :
      sternBrocotInterval α (mallowsOddIndex q i) = mallowsInterval α i := by
    induction i with
    | zero =>
      have hz : mallowsOddIndex q 0 = 0 := Nat.nth_zero_of_zero (Or.inl rfl)
      rw [hz]
      rfl
    | succ i ih =>
      rw [(mallows_step hα hirr i).2, ih, mallowsInterval]
  funext i
  calc
    mallowsT q i = mallowsChoose α (sternBrocotInterval α (mallowsOddIndex q i)) :=
      (mallows_step hα hirr i).1
    _ = mallowsRep α i := congrArg (mallowsChoose α) (hg i)

end

end MetaMathlibExt
