/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Quit guarantees and the payout order in a rotating savings club -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.RotatingSavingsBond

/-- **Remaining shortfall of a rotating-club member.** There are $n$ payment dates,
numbered from zero, with contribution $c$ at each. The member receives a publicly fixed
prize $P$ once, at date $k<n$. At date $t$, discount subsequent periods by $0<d<1$. This
shortfall is the discounted cost of keeping every remaining promise, less any prize
still due. At quitting the member instead incurs an immediately collectible charge $B$;
there is no additional refund, carrying cost or outside income in the comparison. At
$t=n$ the account is closed. Natural differences count nonnegative remaining periods.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.2, p. 205, discusses comparisons with
leaving an agreement. The rotating contribution schedule is defined here. -/
def shortfall (n k t : ℕ) (d c P : ℝ) :=
  c * (1 - d ^ (n - t)) / (1 - d) - (if t ≤ k then d ^ (k - t) * P else 0)

/-- **Two dates suffice to determine the quit charge.** Assume $n>0$, $0<d<1$, and
nonnegative contribution and prize. At payout position $k<n$ the smallest nonnegative
charge sufficient at every possible quit date is the larger of (i) the full contribution
annuity less the discounted prize and (ii) the contribution annuity remaining just
after the prize. The latter is zero for the last recipient. Each term is the actual
shortfall at its stated date. As a position moves later the first requirement rises
weakly while the second falls weakly. Consequently the positions supportable by any
fixed bond form an interval of integers, possibly empty. Under these terms ties permit
continuation; no claim about participation before entering the contract is required.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §12.2, p. 205, tests incentives to leave an
allocation. The two-date reduction and consecutive payout positions are derived here. -/
theorem quitCharge (n : ℕ) (live : 0 < n) (d c P : ℝ) (disc : d ∈ Set.Ioo 0 1)
    (cost : 0 ≤ c) (prize : 0 ≤ P) :
    let A := fun k => c * (1 - d ^ n) / (1 - d) - d ^ k * P
    let Z := fun k => c * (1 - d ^ (n - (k + 1))) / (1 - d)
    let T := fun k => max (A k) (Z k)
    let safe := fun k B => 0 ≤ B ∧ ∀ t ≤ n, shortfall n k t d c P ≤ B
    (∀ k < n, shortfall n k 0 d c P=A k ∧ shortfall n k (k + 1) d c P=Z k ∧
      (∀ B, safe k B ↔ T k ≤ B) ∧ IsLeast {B | safe k B} (T k)) ∧
      (∀ i j, i ≤ j → A i ≤ A j ∧ Z j ≤ Z i) ∧
      (∀ B i j k, i ≤ j → j ≤ k → k < n → safe i B → safe k B → safe j B) ∧
      (∃ k < n, IsLeast {B | ∃ j < n, safe j B} (T k)) := by
  intro A Z T safe
  have den : 0 < 1 - d := sub_pos.mpr disc.2
  have dec {a b : ℕ} (ab : a ≤ b) : d ^ b ≤ d ^ a := pow_le_pow_of_le_one disc.1.le disc.2.le ab
  have ann {a b : ℕ} (ab : a ≤ b) : c * (1 - d ^ a) / (1 - d) ≤ c * (1 - d ^ b) / (1 - d) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left (dec ab) _) cost) den.le
  have nz k : 0 ≤ Z k := by
    have h := ann (Nat.zero_le (n - (k + 1))); dsimp [Z]; simpa using h
  have front k : shortfall n k 0 d c P=A k := by simp [shortfall, A]
  have back k : shortfall n k (k + 1) d c P=Z k := by simp [shortfall, Z]
  have test k (kn : k < n) B : safe k B ↔ T k ≤ B := by
    constructor
    · rintro ⟨_, ok⟩; exact max_le (front k ▸ ok 0 (Nat.zero_le _)) (back k ▸ ok (k + 1) kn)
    · intro h; refine ⟨(nz k).trans ((le_max_right ..).trans h), ?_⟩; intro t _
      dsimp [shortfall]; split_ifs with pre
      · have charge := ann (Nat.sub_le n t); have time := dec (Nat.sub_le k t)
        exact (sub_le_sub charge (mul_le_mul_of_nonneg_right time prize)).trans
          ((le_max_left ..).trans h)
      · have charge := ann (show n - t ≤ n - (k + 1) by omega)
        rw [sub_zero]; exact charge.trans ((le_max_right ..).trans h)
  have order i j (h : i ≤ j) : A i ≤ A j ∧ Z j ≤ Z i := by
    refine ⟨sub_le_sub_left (mul_le_mul_of_nonneg_right (dec h) prize) _, ann (by omega)⟩
  refine ⟨fun k kn => ⟨front k, back k, test k kn,⟨(test k kn _).2 le_rfl,
    fun _ ok => (test k kn _).1 ok⟩⟩, order, ?_, ?_⟩
  · intro B i j k ij jk kn li rk; apply (test j (by omega) B).2
    have a := (test i (by omega) B).1 li; have b := (test k kn B).1 rk
    exact max_le ((order j k jk).1.trans ((le_max_left ..).trans b))
      ((order i j ij).2.trans ((le_max_right ..).trans a))
  · obtain ⟨k, mem, low⟩ := Finset.exists_min_image (Finset.range n) T
      (Finset.nonempty_range_iff.mpr live.ne')
    have kn := Finset.mem_range.mp mem
    refine ⟨k, kn,⟨⟨k, kn, (test k kn _).2 le_rfl⟩, ?_⟩⟩
    rintro _ ⟨j, jn, ok⟩; exact (low j (Finset.mem_range.mpr jn)).trans ((test j jn _).1 ok)

end MathlibExt.GameTheory.RotatingSavingsBond
