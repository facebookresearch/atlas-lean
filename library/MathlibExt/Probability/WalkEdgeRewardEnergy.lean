/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# A second-moment identity for backward edge-reward recursions on finite walks

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36; §3.5.4, Lemma 3.27, p. 68. Vadhan describes
transition rows and uses variance to control sampling. The recursion identity and the
zero-energy criterion are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.WalkEdgeRewardEnergy
open Finset
variable {I : Type*} [Fintype I]

/-- **Backward reward recursion.** The stage index counts down, allowing time-dependent
weights $P$ and edge rewards $r$; $g$ is the terminal payoff. At zero steps the pair is
$(g_i,g_i^2)$. At each further step it is the $P$-weighted sum over successors $j$ of
$r+m_1(j)$ and of $r^2+2r\,m_1(j)+m_2(j)$, where $(m_1,m_2)$ is the pair one step closer to
the end. Motivation, not formalized here: for stochastic rows these are meant as the mean and
raw second moment of the total reward (edge rewards plus terminal payoff) of the walk.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36; §3.5.4, Lemma 3.27, p. 68. The source gives the
row action for walks. These recursions are defined here. -/
noncomputable def moments (P r : ℕ → I → I → ℝ) (g : I → ℝ) : ℕ → I → ℝ × ℝ
  | 0,i => (g i,(g i)^2)
  | n+1,i => (∑ j,P n i j*(r n i j+(moments P r g n j).1),
      ∑ j,P n i j*((r n i j)^2+2*r n i j*(moments P r g n j).1+(moments P r g n j).2))

/-- **Innovation energy recursion.** At zero steps the energy is zero. At each further step
it is the $P$-weighted sum over successors $j$ of $(r+m_1(j)-m_1(i))^2$ plus the energy
remaining from $j$, where $m_1$ is the first component of `moments`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36; §3.5.4, Lemma 3.27, p. 68. Vadhan uses variance
in a sampling bound. This recursion is defined here. -/
noncomputable def energy (P r : ℕ → I → I → ℝ) (g : I → ℝ) : ℕ → I → ℝ
  | 0,_ => 0
  | n+1,i => ∑ j,P n i j*((r n i j+(moments P r g n j).1-(moments P r g (n+1) i).1)^2+
      energy P r g n j)

/-- **Second component minus squared first equals the energy, and when it vanishes.** For
finite states, nonnegative rows of sum one and arbitrary real payoffs, the second component
of `moments` minus the square of the first equals `energy` at every horizon and state. At a
positive horizon the energy is zero iff every successor $j$ of positive weight satisfies
$r+m_1(j)=m_1(i)$ and has zero energy one step closer to the end. Zero-weight successors
impose neither condition. Motivation, not formalized here: read as the variance of the total
reward, this is the law of total variance applied once per step.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition rows, pp. 35–36; §3.5.4, Lemma 3.27, p. 68. The textbook gives
finite walk evolution and a variance-based tail bound. The recursion identity and the
zero-energy criterion are proved here. -/
theorem account (P r : ℕ → I → I → ℝ) (g : I → ℝ) (pos : ∀ n i j, 0 ≤ P n i j)
    (norm : ∀ n i, (∑ j, P n i j) = 1) :
    (∀ n i,(moments P r g n i).2-(moments P r g n i).1^2=energy P r g n i) ∧
      ∀ n i,energy P r g (n+1) i=0 ↔ ∀ j,0<P n i j →
        r n i j+(moments P r g n j).1=(moments P r g (n+1) i).1 ∧ energy P r g n j=0 := by
  have nn n i : 0 ≤ energy P r g n i := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      exact sum_nonneg fun j _ ↦ mul_nonneg (pos n i j) (add_nonneg (sq_nonneg _) (ih j))
  constructor
  · intro n i; induction n generalizing i with
    | zero => simp [moments,energy]
    | succ n ih =>
      let m := (moments P r g (n+1) i).1
      have avg : (∑ j,P n i j*(r n i j+(moments P r g n j).1))=m := rfl
      have term j : P n i j*((r n i j+(moments P r g n j).1-m)^2+energy P r g n j)=
          P n i j*((r n i j)^2+2*r n i j*(moments P r g n j).1+(moments P r g n j).2)-
          (P n i j*(r n i j+(moments P r g n j).1))*(2*m)+P n i j*m^2 := by rw [← ih]; ring
      change _ - m^2=∑ j,P n i j*((r n i j+(moments P r g n j).1-m)^2+energy P r g n j)
      simp_rw [term,sum_add_distrib,sum_sub_distrib,← sum_mul,avg,norm]
      change (∑ j,P n i j*((r n i j)^2+2*r n i j*(moments P r g n j).1+(moments P r g n j).2))-m^2=_
      ring
  · intro n i; simp only [energy]; constructor
    · intro h j hj
      have z := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (pos n i j)
        (add_nonneg (sq_nonneg _) (nn n j)))).mp h j (mem_univ _)
      have e := (mul_eq_zero.mp z).resolve_left hj.ne'
      constructor <;> nlinarith [nn n j,
        sq_nonneg (r n i j+(moments P r g n j).1-(moments P r g (n+1) i).1)]
    · intro h; apply sum_eq_zero; intro j _; by_cases e : P n i j=0
      · simp [e]
      · obtain ⟨a,b⟩ := h j (lt_of_le_of_ne (pos n i j) (Ne.symm e)); rw [a,b]; ring

end MathlibExt.Probability.WalkEdgeRewardEnergy
