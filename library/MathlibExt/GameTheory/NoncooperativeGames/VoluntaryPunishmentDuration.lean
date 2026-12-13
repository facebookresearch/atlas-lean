/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Designing the unique credible duration of a voluntary suspension -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.VoluntaryPunishmentDuration

/-- **Strict credibility with a right to leave.** Cooperation gives one each round,
suspension gives zero, and the discount factor is one half. The normalized value of
$j$ remaining suspension rounds followed by cooperation is $2^{-j}$. Defecting now
pays $d$ this round and triggers $k$ suspension rounds. In any suspension state,
including the decision to resume with zero rounds remaining, one may instead quit
for permanent normalized value $v$. Strict credibility requires that cooperation
beats the deviation and that continuing beats quitting at every remaining date.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.5, p. 131, defines a grim
response. This finite protocol with an exit option is defined here. -/
def credible (d v : ℝ) (k : ℕ) :=
  (d + (1 / 2 : ℝ) ^ k) / 2<1 ∧ ∀ j ≤ k, v<(1 / 2 : ℝ) ^ j

/-- **An inverse design window selects exactly one positive suspension duration.**
For positive intended length $n$, write $p=2^{-n}$. Exactly length $n$ is strictly
credible if and only if the quit value lies in $[p/2,p)$ and the immediate deviation
reward lies in $[2-2p,2-p)$. The lower endpoints exclude the neighboring lengths by
indifference; the upper endpoints are excluded because credibility is strict. One may
choose both parameters in the interior: every shorter suspension then strictly invites
defection, while every longer one makes quitting strictly preferable on entry. Quitting
also beats a never-ending suspension. Thus the unique selected length need not be one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.5, p. 131, concerns permanent
punishment. Selection of a unique finite duration under voluntary stay is proved here. -/
theorem select (n : ℕ) (pos : 0 < n) :
    let V := fun k : ℕ => (1 / 2 : ℝ) ^ k; let p := V n
    (∀ d v, (∀ k, credible d v k ↔ k=n) ↔ v ∈ Set.Ico (p / 2) p ∧
      d ∈ Set.Ico (2 - 2 * p) (2 - p)) ∧
      ∃ d v : ℝ, 0<v ∧ 1<d ∧ (∀ k, credible d v k ↔ k=n) ∧
        (∀ k<n, 1<(d + V k) / 2) ∧ (∀ k, n<k → V k<v) := by
  intro V p
  have anti {i j : ℕ} (ij : i≤j) : V j ≤ V i :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) ij
  have pn : 0<p := by dsimp [p, V]; positivity
  have next : V (n + 1)=p / 2 := by dsimp [p, V]; rw [pow_succ]; ring
  have prev : V (n - 1)=2 * p := by
    have e : V (n - 1 + 1)=V (n - 1) / 2 := by dsimp [V]; rw [pow_succ]; ring
    rw [show n - 1 + 1=n by omega] at e; dsimp only [p]; linarith only [e]
  have cap : p ≤ 1 / 2 := by
    have a := anti (show 1≤n by omega); change p ≤ (1 / 2 : ℝ) ^ 1 at a
    simpa only [pow_one] using a
  have rule d v k : credible d v k ↔ (d + V k) / 2<1 ∧ v<V k := by
    constructor
    · rintro ⟨h, ok⟩; exact ⟨h, ok k le_rfl⟩
    · rintro ⟨h, ok⟩; exact ⟨h, fun j hj => ok.trans_le (anti hj)⟩
  have window d v : (∀ k, credible d v k ↔ k=n) ↔
      v ∈ Set.Ico (p / 2) p ∧ d ∈ Set.Ico (2 - 2 * p) (2 - p) := by
    constructor
    · intro onlyN; obtain ⟨det, stay⟩ := (rule _ _ _).1 ((onlyN n).2 rfl)
      change (d + p) / 2<1 at det; change v<p at stay
      have a : p / 2 ≤ v := by
        by_contra! under; have ok := (rule d v (n + 1)).2 (by rw [next]; constructor <;> linarith)
        have eq := (onlyN _).1 ok; omega
      have b : 2 - 2 * p ≤ d := by
        by_contra! under; have ok := (rule d v (n - 1)).2 (by rw [prev]; constructor <;> linarith)
        have eq := (onlyN _).1 ok; omega
      exact ⟨⟨a, stay⟩, b, by linarith⟩
    · rintro ⟨⟨vlo, vhi⟩, dlo, dhi⟩ k; rw [rule]; constructor
      · rintro ⟨det, stay⟩; rcases lt_trichotomy k n with l|e|r
        · have v1 := anti (show k ≤ n - 1 by omega); rw [prev] at v1
          linarith only [det, v1, dlo]
        · exact e
        · have v2 := anti (show n + 1 ≤ k by omega); rw [next] at v2
          linarith only [stay, v2, vlo]
      · rintro rfl; change (_ + p) / 2<1 ∧ _; exact ⟨by linarith only [dhi], vhi⟩
  refine ⟨window, 2 - 3 * p / 2, 3 * p / 4, by linarith only [pn],
    by linarith only [cap], ?_, ?_, ?_⟩
  · apply (window _ _).2; exact ⟨⟨by linarith only [pn], by linarith only [pn]⟩,
      by linarith only [pn], by linarith only [pn]⟩
  · intro k l; have h := anti (show k≤n - 1 by omega); rw [prev] at h; linarith only [h, pn]
  · intro k l; have h := anti (show n + 1≤k by omega); rw [next] at h; linarith only [h, pn]

end MathlibExt.GameTheory.VoluntaryPunishmentDuration
