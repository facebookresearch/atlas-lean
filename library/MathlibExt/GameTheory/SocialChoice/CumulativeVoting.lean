/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Seat guarantees with indivisible cumulative votes

The two groups are just two finite sets of voters. Every token can be given to any candidate,
including one who already has another token from the same ballot. A guarantee must survive
all ways of resolving ties for the last seat.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes on p. 230 and Exercise 13.8 on p. 231. The notes
state the proportional floor and the exercise asks for a proof. The integral budget conditions,
strict threshold and worst-case tie convention below are worked out here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.CumulativeVoting

open Finset

variable {C : Type*} [DecidableEq C]

/-- **Integer vote totals for a group of ballots.**
For natural $m,L$, each of $m$ voters has $L$ distinct tokens and assigns each token to one
candidate in a common candidate set. A candidate's score from the group is the number of
voter-token pairs assigned to that candidate, including repeated choices on a ballot.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes on p. 230, describe the vote budget and score rule;
Exercise 13.8, p. 231, asks about representation. This token encoding is defined here. -/
def tally {m L : ℕ} (f : Fin m × Fin L → C) (c : C) : ℕ :=
  (univ.filter fun x => f x = c).card

/-- **A permissible committee at a tied cutoff.**
For a natural seat count $k$ and candidate scores in an ordered set, a finite committee
has exactly $k$ members and every member scores at least as much as each nonmember.
No priority is imposed between two candidates on equal scores.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes on p. 230, rank by total score, and Exercise 13.8,
p. 231, asks about the first $k$ places. Allowing every tied cutoff is our convention. -/
def Top {S : Type*} [LE S] (k : ℕ) (score : C → S) (W : Finset C) : Prop :=
  W.card = k ∧ ∀ x ∈ W, ∀ y ∉ W, score y ≤ score x

/-- **Guaranteed inclusion under cumulative voting.**
For natural $m,n,L,k$, there are $m$ group voters and $n$ other voters, each with $L$ whole
votes. A fixed finite set of desired candidates is guaranteed when the group has a legal
allocation such that against every allocation by the others, every top-$k$ committee for the
combined scores contains the entire desired set, even under unfavorable ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes on p. 230 and Exercise 13.8 on p. 231, state and
ask to prove a proportional representation claim. This quantification is defined here. -/
def Guarantees (m n L k : ℕ) (T : Finset C) : Prop :=
  ∃ f : Fin m × Fin L → C, ∀ (g : Fin n × Fin L → C) (W : Finset C),
    Top k (fun c => tally f c + tally g c) W → T ⊆ W

omit [DecidableEq C] in
private lemma chooseTop {S : Type*} [LinearOrder S] (score : C → S) (R : Finset C) (k : ℕ)
    (hk : k ≤ R.card) :
    ∃ W ⊆ R, W.card = k ∧ ∀ x ∈ W, ∀ y ∈ R, y ∉ W → score y ≤ score x := by
  classical
  induction k generalizing R with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨a, ha, hmax⟩ := R.exists_max_image score (card_pos.mp (by omega))
    obtain ⟨W, hs, hc, ht⟩ := ih (R.erase a) (by rw [card_erase_of_mem ha]; omega)
    have hn : a ∉ W := fun h => (mem_erase.mp (hs h)).1 rfl
    refine ⟨insert a W, insert_subset ha (hs.trans (erase_subset ..)), ?_, ?_⟩
    · rw [card_insert_of_notMem hn, hc]
    · intro x hx y hy hyw
      rcases mem_insert.mp hx with rfl | hx
      · exact hmax _ hy
      · exact ht x hx y (mem_erase.mpr ⟨fun h => hyw (mem_insert.mpr (.inl h)), hy⟩)
          (fun h => hyw (mem_insert_of_mem h))

private lemma budget {m L : ℕ} (f : Fin m × Fin L → C) (U : Finset C) :
    (∑ c ∈ U, tally f c) ≤ m * L := by
  simpa [tally, sum_card_fiberwise_eq_card_filter] using
    (card_filter_le (univ : Finset (Fin m × Fin L)) (fun i => f i ∈ U))

-- Reserve q separate token positions for each desired candidate. The remaining positions also
-- have to be spent and can be assigned anywhere inside the same nonempty set.
private lemma allocate {m L q : ℕ} (T : Finset C) (hT : T.Nonempty) (h : T.card * q ≤ m * L) :
    ∃ f : Fin m × Fin L → C, (∀ x, f x ∈ T) ∧ ∀ c ∈ T, q ≤ tally f c := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := T × Fin q) (β := Fin m × Fin L) (by simpa using h)
  obtain ⟨a, ha⟩ := hT
  let F : Fin m × Fin L → T := Function.extend e Prod.fst (fun _ => ⟨a, ha⟩)
  refine ⟨fun x => (F x).val, fun x => (F x).property, fun c hc => ?_⟩
  let t : T := ⟨c, hc⟩
  have eq (j : Fin q) : F (e (t, j)) = t := e.injective.extend_apply ..
  have inj : Function.Injective (fun j : Fin q => e (t, j)) :=
    fun _ _ he => congrArg Prod.snd (e.injective he)
  have le := card_le_card_of_injOn (s := (univ : Finset (Fin q)))
    (t := univ.filter fun x => (F x).val = c) (fun j => e (t, j))
    (fun j _ => mem_filter.mpr ⟨mem_univ _, congrArg Subtype.val (eq j)⟩) inj.injOn
  simpa [tally] using le

private lemma no_tokens {m L : ℕ} {T : Finset C} {f : Fin m × Fin L → C}
    (hf : ∀ x, f x ∈ T) {z : C} (hz : z ∉ T) : tally f z = 0 := by
  unfold tally; rw [filter_false_of_mem (p := fun x => f x = z) (fun x _ he => hz (he ▸ hf x)),
    card_empty]

private lemma enough {m n L k : ℕ} {T : Finset C} (ht : T.Nonempty)
    (h : n * L < (k + 1 - T.card) * (m * L / T.card)) : Guarantees m n L k T := by
  let q := m * L / T.card
  obtain ⟨f, hf, hmin⟩ := allocate T ht (Nat.mul_div_le (m * L) T.card)
  refine ⟨f, fun g W hw z hz => ?_⟩
  by_contra hout
  have small : (W ∩ T).card < T.card := card_lt_card ((ssubset_iff_of_subset
    inter_subset_right).mpr ⟨z, hz, fun hh => hout (mem_inter.mp hh).1⟩)
  have cnt : k + 1 - T.card ≤ (W \ T).card := by
    have := card_sdiff_add_card_inter W T; have := hw.1; omega
  have lower (x) (hx : x ∈ W \ T) : q ≤ tally g x := by
    have hh : tally f z + tally g z ≤ tally f x + tally g x := hw.2 x (mem_sdiff.mp hx).1 z hout
    rw [no_tokens hf (mem_sdiff.mp hx).2, zero_add] at hh
    exact (hmin z hz).trans ((Nat.le_add_right ..).trans hh)
  have hs := sum_le_sum lower
  have hb := budget g (W \ T)
  simp only [sum_const, nsmul_eq_mul] at hs
  exact (not_lt_of_ge ((Nat.mul_le_mul_right q cnt).trans (hs.trans hb))) h

private lemma deny [Fintype C] {m n L k : ℕ} {T : Finset C} (ht : T.Nonempty)
    (hs : T.card ≤ k) (hk : k < Fintype.card C)
    (h : (k + 1 - T.card) * (m * L / T.card) ≤ n * L) : ¬ Guarantees m n L k T := by
  rintro ⟨f, guarant⟩
  let q := m * L / T.card
  obtain ⟨z, hz, hzmin⟩ := T.exists_min_image (tally f) ht
  have hzq : tally f z ≤ q := by
    apply Nat.le_div_iff_mul_le (card_pos.mpr ht) |>.mpr
    have hh := sum_le_sum hzmin
    simpa [sum_const, nsmul_eq_mul, Nat.mul_comm] using hh.trans (budget f T)
  have hav : k + 1 - T.card ≤ (univ \ T).card := by
    rw [card_sdiff_of_subset (subset_univ T), card_univ]; omega
  obtain ⟨U, hu, huCard⟩ := exists_subset_card_eq hav
  have une : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨g, hg, hgmin⟩ := allocate (m := n) (L := L) U une (q := q) (by rw [huCard]; exact h)
  have disj : Disjoint (T.erase z) U := disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp (hu hy)).2 (mem_of_mem_erase hx)
  have hzu : z ∉ U := fun hx => (mem_sdiff.mp (hu hx)).2 hz
  let sc := fun c => tally f c + tally g c
  have zsc : sc z = tally f z := by simp [sc, no_tokens hg hzu]
  let R := (univ.erase z).filter (fun x => sc z ≤ sc x)
  have large : T.erase z ∪ U ⊆ R := by
    intro x hx; apply mem_filter.mpr
    rcases mem_union.mp hx with ht' | hu'
    · exact ⟨mem_erase.mpr ⟨(mem_erase.mp ht').1, mem_univ _⟩, by
        rw [zsc]; exact (hzmin _ (mem_of_mem_erase ht')).trans (Nat.le_add_right ..)⟩
    · exact ⟨mem_erase.mpr ⟨fun he => hzu (he ▸ hu'), mem_univ _⟩, by
        rw [zsc]; exact hzq.trans ((hgmin x hu').trans (Nat.le_add_left ..))⟩
  have le := card_le_card large
  rw [card_union_of_disjoint disj, card_erase_of_mem hz, huCard] at le
  obtain ⟨W, hW, hcard, htop⟩ := chooseTop sc R k (by have := card_pos.mpr ht; omega)
  have hzW : z ∉ W := fun hh => (mem_erase.mp (mem_filter.mp (hW hh)).1).1 rfl
  apply hzW (guarant g W ⟨hcard, ?_⟩ hz)
  intro x hx y hy
  by_cases hyR : y ∈ R
  · exact htop x hx y hyR hy
  · have hzx := (mem_filter.mp (hW hx)).2
    by_cases he : y = z
    · simpa [he] using hzx
    · have hlt : ¬ sc z ≤ sc y := fun hle => hyR (mem_filter.mpr ⟨mem_erase.mpr
          ⟨he, mem_univ _⟩, hle⟩)
      exact (lt_of_not_ge hlt).le.trans hzx

/-- **Sharp threshold for a prescribed set of seats.**
Fix a finite candidate set with more than $k$ candidates, two groups of $m$ and $n$ voters,
and $L$ indivisible votes per voter, with all counts natural. Let a specified set of $t$
candidates satisfy $1\le t\le k$. The group can guarantee every member of that set in every
valid top-$k$ committee exactly when $nL<(k+1-t)\lfloor mL/t\rfloor$. Here the difference
is $\max(k+1-t,0)$ in natural arithmetic. Equality does not suffice under arbitrary
tie-breaking. Every token must be cast, and multiple tokens per candidate are allowed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes on p. 230 and Exercise 13.8 on p. 231, state and
ask to prove the proportional floor. This sharp integer criterion and converse are proved here. -/
theorem guarantees_iff [Fintype C] {m n L k : ℕ} (T : Finset C) (ht : T.Nonempty)
    (hs : T.card ≤ k) (hk : k < Fintype.card C) : Guarantees m n L k T ↔
    n * L < (k + 1 - T.card) * (m * L / T.card) := by
  exact ⟨fun hg => lt_of_not_ge fun h => deny ht hs hk h hg, enough ht⟩

/-- **Proportional representation with one vote per seat per voter.**
In a finite nonempty slate, fill $k$ seats with $k$ no greater than the number of candidates.
Give each of $m+n>0$ voters exactly $k$ whole votes. A group of $m$ can ensure inclusion of any
specified set of at most $\lfloor km/(m + n)\rfloor$ candidates, no matter how the other $n$
voters allocate their tokens and how score ties are settled. All counts are natural numbers.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes on p. 230 and Exercise 13.8, p. 231, state and
ask for the floor guarantee. The whole-vote budget of $k$ per voter is a sufficient convention
here, not a budget specified in the exercise; this tie-robust version is proved here. -/
theorem proportional_floor [Fintype C] [Nonempty C] {m n k : ℕ} (T : Finset C)
    (hn : 0 < m + n) (hk : k ≤ Fintype.card C) (ht : T.card ≤ k * m / (m + n)) :
    Guarantees m n k k T ∧ ∀ (f : Fin m × Fin k → C) (g : Fin n × Fin k → C),
      ∃ W, Top k (fun c => tally f c + tally g c) W := by
  classical
  constructor
  · rcases T.eq_empty_or_nonempty with rfl | hT
    · exact ⟨fun _ => Classical.choice ‹Nonempty C›, fun _ _ _ => empty_subset _⟩
    have hnum := (Nat.le_div_iff_mul_le hn).mp ht
    have htk : T.card ≤ k := by
      by_contra! h'
      nlinarith [Nat.mul_le_mul_right (m + n) h', Nat.mul_le_mul_left k (show m ≤ m + n by omega)]
    have hq : m + n ≤ m * k / T.card :=
      (Nat.le_div_iff_mul_le (card_pos.mpr hT)).mpr (by nlinarith)
    apply enough hT
    have eq : k + 1 - T.card + T.card = k + 1 := by omega
    have strict : n * k < (k + 1 - T.card) * (m + n) := by
      nlinarith [congrArg (fun x : ℕ => x * (m + n)) eq]
    exact strict.trans_le (Nat.mul_le_mul_left _ hq)
  · intro f g; obtain ⟨W, _, hc, htop⟩ := chooseTop (fun c => tally f c + tally g c) univ k
      (by simpa using hk)
    exact ⟨W, hc, fun x hx y hy => htop x hx y (mem_univ y) hy⟩

/-- **The proportional floor with divisible vote credit.**
Suppose a nonempty finite candidate slate has $k$ seats available. Among $m+n>0$ voters each
has one unit of credit divisible into rational amounts. Let $t>0$ desired candidates satisfy
$t\le\lfloor km/(m+n)\rfloor$. Giving each desired candidate $1/t$ per group voter is a legal
ballot and ensures all $t$ are in every top-$k$ committee. The other $n$ voters may use any
nonnegative rational allocations summing to one on each ballot. All counts are natural.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, notes on p. 230 and Exercise 13.8 on p. 231, state and
ask for the proportional floor. The divisible-credit model, uniform ballot and guarantee
under every resolution of score ties are formalized and proved here. -/
theorem divisible_floor [Fintype C] {m n k : ℕ} (T : Finset C) (ht : T.Nonempty)
    (hn : 0 < m + n) (hk : k ≤ Fintype.card C) (hs : T.card ≤ k * m / (m + n)) :
    let ballot := fun c : C => if c ∈ T then (1 : ℚ) / T.card else 0
    (∑ c, ballot c) = 1 ∧ ∀ (g : Fin n → C → ℚ), (∀ i c, 0 ≤ g i c) → (∀ i, ∑ c, g i c = 1) →
      (∃ W, Top k (fun c => m * ballot c + ∑ i, g i c) W) ∧
      ∀ W, Top k (fun c => m * ballot c + ∑ i, g i c) W → T ⊆ W := by
  intro ballot
  have hpos := card_pos.mpr ht
  have htq : 0 < (T.card : ℚ) := by exact_mod_cast hpos
  have num := (Nat.le_div_iff_mul_le hn).mp hs
  constructor
  · simp [ballot, htq.ne']
  · intro g hg hgSum
    obtain ⟨S, _, hc, htop⟩ := chooseTop (fun c => m * ballot c + ∑ i, g i c) univ k
      (by simpa using hk)
    refine ⟨⟨S, hc, fun x hx y hy => htop x hx y (mem_univ y) hy⟩, ?_⟩
    intro W hW z hz
    by_contra hzw
    let R := W \ T
    have small : (W ∩ T).card < T.card := card_lt_card ((ssubset_iff_of_subset
      inter_subset_right).mpr ⟨z, hz, fun hx => hzw (mem_inter.mp hx).1⟩)
    have cnt : k < R.card + T.card := by
      have := card_sdiff_add_card_inter W T; have := hW.1; dsimp [R]; omega
    have hm : 0 < m := by
      by_contra! h
      have hk0 : k * m = 0 := by simp [show m = 0 by omega]
      have hp := Nat.mul_pos hpos hn; omega
    have strict : n * T.card < R.card * m := by nlinarith [Nat.mul_lt_mul_of_pos_right cnt hm]
    have per (x) (hx : x ∈ R) : (m : ℚ) ≤ (∑ i, g i x) * T.card := by
      apply (div_le_iff₀ htq).mp
      have h := hW.2 x (mem_sdiff.mp hx).1 z hzw
      change m * ballot z + ∑ i, g i z ≤ m * ballot x + ∑ i, g i x at h
      simp [ballot, hz, (mem_sdiff.mp hx).2, div_eq_mul_inv] at h ⊢
      linarith [sum_nonneg (fun i (_ : i ∈ univ) => hg i z)]
    have sumBound : ∑ x ∈ R, ∑ i, g i x ≤ (n : ℚ) := by
      rw [sum_comm]
      calc ∑ i, ∑ x ∈ R, g i x ≤ ∑ i : Fin n, ∑ x, g i x :=
            sum_le_sum fun i _ =>
              sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun x _ _ => hg i x)
        _ = _ := by simp [hgSum]
    have low := sum_le_sum per
    rw [sum_const, nsmul_eq_mul, ← sum_mul] at low
    exact (not_lt_of_ge (low.trans (mul_le_mul_of_nonneg_right sumBound htq.le)))
      (by exact_mod_cast strict)

end MathlibExt.GameTheory.SocialChoice.CumulativeVoting
