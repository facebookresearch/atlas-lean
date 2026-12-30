/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Financing a sale under transferee-dependent voting sunsets -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.SunsetShareSale

/-- **Voting lead after a sale to two types of buyers.** A controlling holder starts
with $h$ high-vote shares and $c$ ordinary votes. All other voters have $o$ votes and
are treated as one opposing bloc. Selling $x$ shares to outsiders converts those shares
to one vote each; selling $y$ shares to permitted transferees preserves $g$ votes each.
Both types join the opposing bloc. Share quantities may be fractional. The lead is
retained votes minus the new opposing votes, not the retained percentage of the old total.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, concerns share voting.
The transfer-sensitive vote convention and lead are defined here. -/
def lead (g h c o x y : ℝ) := g * (h - x - y) + c - (o + x + g * y)

/-- **A buyer's cash premium must cover the votes preserved on transfer.** Let $g>1$ and
let $S=gh+c-o-m>0$ be the existing lead above required margin $m≥0$. Suppose available
shares cover $S/(g+1)$ and permitted transferees pay $b>a>0$ rather than the outsider
price $a$. At sale volume $t$, retention of control is feasible precisely on
$[0,S/(g+1)]$. The best proceeds there are $at+(b-a)\min(t,(S-(g+1)t)/(g-1))$.
Over all volumes the maximum is $S\max(a/(g+1),b/(2g))$. All maximizers exhaust the
voting slack and sell only to buyers at the higher cash per unit of lost lead; at equality
any mixture exhausting slack works. The price premium alone does not decide the outlet.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 12.3.3, p. 208, describes votes held
by stockholders. The conversion-dependent financing frontier is derived here. -/
theorem frontier (g h c o m a b : ℝ) (votes : 1 < g) (margin : 0 ≤ m) (outside : 0 < a)
    (premium : a < b) (slack : 0 < g * h + c - o - m) (shares : (g * h + c - o - m) / (g + 1) ≤ h) :
    let S := g * h + c - o - m; let A := a / (g + 1); let B := b / (2 * g); let best := max A B
    let ok := fun x y : ℝ => 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ h ∧ m ≤ lead g h c o x y
    let Y := fun t : ℝ => min t ((S - (g + 1) * t) / (g - 1))
    (∀ t, (∃ x y, ok x y ∧ x + y=t) ↔ t ∈ Set.Icc 0 (S / (g + 1))) ∧
      (∀ t ∈ Set.Icc 0 (S / (g + 1)), IsGreatest {z | ∃ x y, ok x y ∧ x + y=t ∧ a * x + b * y=z}
        (a * t + (b - a) * Y t)) ∧ IsGreatest {z | ∃ x y, ok x y ∧ a * x + b * y=z} (S * best) ∧
      (∀ x y, ok x y → (a * x + b * y=S * best ↔ lead g h c o x y=m ∧
        (A < B → x=0) ∧ (B < A → y=0))) ∧ (∀ x y, ok x y → 0 ≤ lead g h c o x y) := by
  intro S A B best ok Y
  have gp : 0 < g + 1 := by linarith
  have tp : 0 < 2 * g := by linarith
  have loss := sub_pos.mpr votes
  have eqA : A * (g + 1)=a := div_mul_cancel₀ _ gp.ne'
  have eqB : B * (2 * g)=b := div_mul_cancel₀ _ tp.ne'
  have cost x y : m ≤ lead g h c o x y ↔ (g + 1) * x + (2 * g) * y ≤ S := by
    dsimp [lead, S]; constructor <;> intro z <;> linarith only [z]
  have vol x y (f : ok x y) : x + y ∈ Set.Icc 0 (S / (g + 1)) := by
    refine ⟨add_nonneg f.1 f.2.1, (le_div_iff₀ gp).2 ?_⟩
    nlinarith only [(cost _ _).1 f.2.2.2, mul_nonneg loss.le f.2.1]
  have fit t (ht : t ∈ Set.Icc 0 (S / (g + 1))) : ok (t - Y t) (Y t) := by
    have lim := (le_div_iff₀ gp).1 ht.2
    have yn : 0 ≤ Y t := le_min ht.1 (div_nonneg (by linarith only [lim]) loss.le)
    refine ⟨sub_nonneg.mpr (min_le_left ..), yn, by linarith only [ht.2.trans shares],
      (cost _ _).2 ?_⟩
    have cap := (le_div_iff₀ loss).1 (min_le_right t ((S - (g + 1) * t) / (g - 1)))
    change Y t * (g - 1) ≤ _ at cap; linarith only [cap]
  have bound x y (f : ok x y) : y ≤ Y (x + y) := by
    apply le_min (by linarith only [f.1]); apply (le_div_iff₀ loss).2
    linarith only [(cost _ _).1 f.2.2.2]
  have bestPos : 0 < best := (div_pos outside gp).trans_le (le_max_left ..)
  have diss x y : S * best - (a * x + b * y)=best * (S - ((g + 1) * x + 2 * g * y))+
      (best - A) * ((g + 1) * x) + (best - B) * (2 * g * y) := by
    linear_combination x * eqA + y * eqB
  have cert x y (f : ok x y) : a * x + b * y ≤ S * best ∧
      (a * x + b * y=S * best ↔ lead g h c o x y=m ∧ (A < B → x=0) ∧ (B < A → y=0)) := by
    have rem := sub_nonneg.mpr ((cost _ _).1 f.2.2.2)
    have e := diss x y; have a0 := sub_nonneg.mpr (le_max_left A B)
    have b0 := sub_nonneg.mpr (le_max_right A B)
    change 0 ≤ best - A at a0; change 0 ≤ best - B at b0
    have sa := mul_nonneg a0 (mul_nonneg gp.le f.1)
    have sb := mul_nonneg b0 (mul_nonneg tp.le f.2.1)
    have sl := mul_nonneg bestPos.le rem; refine ⟨by linarith only [sa, sb, sl, e],⟨?_, ?_⟩⟩
    · intro att; have empty : S - ((g + 1) * x + 2 * g * y)=0 := by
        by_contra ne
        nlinarith only [sa, sb, e, att, mul_pos bestPos (lt_of_le_of_ne rem (Ne.symm ne))]
      refine ⟨by dsimp [lead, S] at empty ⊢; linarith only [empty], ?_, ?_⟩
      · intro l; by_contra nx; have pos := lt_of_le_of_ne f.1 (Ne.symm nx)
        have g : 0 < best - A := sub_pos.mpr (l.trans_le (le_max_right ..))
        nlinarith only [sb, sl, e, att, mul_pos g (mul_pos gp pos)]
      · intro l; by_contra ny; have pos := lt_of_le_of_ne f.2.1 (Ne.symm ny)
        have g : 0 < best - B := sub_pos.mpr (l.trans_le (le_max_left ..))
        nlinarith only [sa, sl, e, att, mul_pos g (mul_pos tp pos)]
    · rintro ⟨cash, p, q⟩
      have z : S - ((g + 1) * x + 2 * g * y)=0 := by
        dsimp [lead, S] at cash ⊢; linarith only [cash]
      rw [z, mul_zero] at e; rcases lt_trichotomy A B with l|l|l
      · rw [p l, show best=B from max_eq_right l.le] at e ⊢; linarith only [e]
      · rw [show best=B from max_eq_right l.le] at e ⊢; rw [l] at e; linarith only [e]
      · rw [q l, show best=A from max_eq_left l.le] at e ⊢; linarith only [e]
  refine ⟨?_, ?_,⟨?_, by rintro _ ⟨x, y, f, rfl⟩; exact (cert _ _ f).1⟩,
    fun x y f => (cert x y f).2,
    fun x y f => margin.trans f.2.2.2⟩
  · intro t; exact ⟨fun ⟨x, y, f, e⟩ => e ▸ vol x y f, fun ht => ⟨_, _, fit t ht, by ring⟩⟩
  · intro t ht; refine ⟨⟨_, _, fit t ht, by ring, by ring⟩, ?_⟩; rintro _ ⟨x, y, f, rfl, rfl⟩
    linarith only [mul_le_mul_of_nonneg_left (bound x y f) (sub_nonneg.mpr premium.le)]
  · rcases le_total A B with l|l
    · have s := div_mul_cancel₀ S tp.ne'; have qty : S / (2 * g) ≤ S / (g + 1) :=
        (div_le_div_iff₀ tp gp).2 (by nlinarith only [mul_nonneg slack.le loss.le])
      refine ⟨0, _,⟨le_rfl, div_nonneg slack.le tp.le, by linarith only [qty, shares],
        (cost _ _).2 (by linarith only [s])⟩, ?_⟩
      rw [show best=B from max_eq_right l]; dsimp [B]; ring
    · have s := div_mul_cancel₀ S gp.ne'
      refine ⟨_, 0,⟨div_nonneg slack.le gp.le, le_rfl, by linarith only [shares],
        (cost _ _).2 (by linarith only [s])⟩, ?_⟩
      rw [show best=A from max_eq_left l]; dsimp [A]; ring

end MathlibExt.GameTheory.SunsetShareSale
