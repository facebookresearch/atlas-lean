/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Complexity.LagStreakFirstReversal
import Mathlib.Tactic

/-!
# Strategic jurors under unanimity

Each of $n \ge 3$ jurors, for example language models used as judges, sees one private signal of
accuracy $p \in (1/2, 1)$ about whether a defendant is guilty, with prior $1/2$, then votes, and
wants a right verdict (payoff $1$, otherwise $0$); the defendant is convicted only if every juror
votes guilty. Is voting one's own signal an equilibrium, and how often is an innocent convicted?

* `gain_eq`: for a juror who wants a right verdict under unanimity, the gain of a guilty vote counts
  only the event that every other juror votes guilty.
* `convictionProb_eq`: $n$ jurors convict with probability $c^n$ when each votes guilty with
  probability $c$ in the state.
* `isSymmetricEquilibrium_sincere_iff`: for $n \ge 2$ and $p \in (1/2, 1)$, sincere voting is a
  symmetric equilibrium exactly when $n = 2$.
* `isSymmetricEquilibrium_iff`: for $n \ge 3$ and $p \in (1/2, 1)$, the symmetric equilibria are
  exactly the profile in which nobody votes guilty and the responsive profile, in which a juror
  with the signal innocent votes guilty with the probability $(p - k (1 - p)) / (k p - (1 - p))$,
  $k = (p / (1 - p))^{1/(n - 1)}$.
* `convictionProb_responsive_false`: for $n \ge 3$ and $p \in (1/2, 1)$, in the responsive
  symmetric equilibrium that probability lies in $(0, 1)$ and an innocent is convicted with
  probability $((2p - 1) / (k p - (1 - p)))^n$.

**Reading.** For $n \ge 3$ jurors with signals of accuracy $p \in (1/2, 1)$, prior $1/2$, who each
want a right verdict under unanimity, only the event that all the other jurors vote guilty counts in
the gain of a guilty vote, and in the responsive symmetric equilibrium a juror who sees the signal
innocent votes guilty with a positive probability. With $p = 4/5$ and $n = 3$, it votes
guilty with probability $2/7$, and an innocent is convicted with probability $27/343$, about ten
times the $1/125$ of sincere voting; a guilty defendant is convicted with probability $216/343$
against $64/125$.

## References

* D. Austen-Smith and J. S. Banks, *Information aggregation, rationality, and the Condorcet jury
  theorem*, American Political Science Review 90 (1996).
* T. Feddersen and W. Pesendorfer, *Convicting the innocent: the inferiority of unanimous jury
  verdicts under strategic voting*, American Political Science Review 92 (1998).
-/

@[expose] public section

namespace MathlibExt.GameTheory.StrategicJury

open Finset MathlibExt.Probability

/-- **The law of the signal and the vote of one juror who votes guilty with probability $\sigma(s)$
after the signal $s$.** In the state $\omega$, the juror sees the signal $s$ with probability $p$ if
$s = \omega$ and $1 - p$ otherwise, and then votes guilty with probability $\sigma(s)$; the value at
a pair $(s, v)$ is the probability of that signal and that vote. This reading is for $p$ and
$\sigma(s)$ in $[0, 1]$; for other real values it is only the product of the two weights.

Source: introduced here as notation. -/
def pairProb (p : ℝ) (σ : Bool → ℝ) (ω : Bool) (a : Bool × Bool) : ℝ :=
  bitWeight p (a.1 == ω) * (if a.2 then σ a.1 else 1 - σ a.1)

/-- **The probability that a juror who votes guilty with probability $\sigma(s)$ after the signal
$s$ votes guilty in the state $\omega$.** It is $\sum_s P(s \mid \omega)\,\sigma(s)$, with
$P(s \mid \omega) = p$ for $s = \omega$ and $1 - p$ otherwise, for $p$ and $\sigma(s)$ in $[0, 1]$;
for other real values it is this weighted sum.

Source: introduced here as notation. -/
def voteProb (p : ℝ) (σ : Bool → ℝ) (ω : Bool) : ℝ :=
  ∑ s, bitWeight p (s == ω) * σ s

/-- **The verdict under unanimity.** A defendant is convicted, the value $\mathsf{true}$, exactly
when the juror's own vote $v$ and the votes of all the other jurors are guilty.

Source: introduced here as notation. -/
def verdict {m : ℕ} (v : Bool) (x : Fin m → Bool × Bool) : Bool :=
  v && decide (∀ j, (x j).2 = true)

/-- **The gain of a guilty vote over an innocent vote, for a juror who sees the signal $s$ and wants
a right verdict, when the $m$ other jurors vote guilty with probability $\sigma(s')$ after their
signals $s'$, under unanimity.** The value is the sum, over the state and over the signals and votes
of the others, of the joint probability with the juror's signal $s$ times the difference between the
payoff of the verdict after a guilty vote and after an innocent vote, the payoff being $1$ for a
right verdict and $0$ otherwise. The prior is $1/2$, and the signals are independent given the
state. For $p$ or $\sigma(s')$ outside $[0, 1]$ it is the same sum with these products as weights.

Source: in substance, the comparison of the two votes of a juror is that of D. Austen-Smith and J.
S. Banks, *Information aggregation, rationality, and the Condorcet jury theorem*, American Political
Science Review 90 (1996) and T. Feddersen and W. Pesendorfer, *Convicting the innocent: the
inferiority of unanimous jury verdicts under strategic voting*, American Political Science Review 92
(1998). Written here as a finite sum. -/
noncomputable def gain (p : ℝ) (σ : Bool → ℝ) (m : ℕ) (s : Bool) : ℝ :=
  ∑ ω : Bool, ∑ x : Fin m → Bool × Bool,
    1 / 2 * bitWeight p (s == ω) * (∏ j, pairProb p σ ω (x j)) *
      ((if verdict true x = ω then 1 else 0) - (if verdict false x = ω then 1 else 0))

/-- **The probability that $n$ jurors who vote guilty with probability $\sigma(s)$ after the signal
$s$ convict under unanimity, in the state $\omega$.** The value is the sum, over the signals and
votes of the jurors, of their joint probability in the state $\omega$ when every vote is guilty. For
$p$ or $\sigma(s)$ outside $[0, 1]$ it is the same sum with these products as weights.

Source: introduced here as notation. -/
noncomputable def convictionProb (p : ℝ) (σ : Bool → ℝ) (n : ℕ) (ω : Bool) : ℝ :=
  ∑ x : Fin n → Bool × Bool, (∏ j, pairProb p σ ω (x j)) * (if ∀ j, (x j).2 = true then 1 else 0)

/-- **A symmetric equilibrium of the unanimous jury.** A profile in which every one of the $n$
jurors votes guilty with probability $\sigma(s)$ after the signal $s$ is a symmetric equilibrium
when every $\sigma(s)$ lies in $[0, 1]$, and a juror who sees $s$, wants a right verdict and faces
$n - 1$ others with the same rule votes guilty for sure when the gain of a guilty vote is positive
and votes innocent for sure when it is negative.

Source: in substance, the symmetric equilibria of D. Austen-Smith and J. S. Banks, *Information
aggregation, rationality, and the Condorcet jury theorem*, American Political Science Review 90
(1996), and T. Feddersen and W. Pesendorfer, *Convicting the innocent: the inferiority of unanimous
jury verdicts under strategic voting*, American Political Science Review 92 (1998); written here
through the gain of a guilty vote. -/
def IsSymmetricEquilibrium (p : ℝ) (n : ℕ) (σ : Bool → ℝ) : Prop :=
  ∀ s, σ s ∈ Set.Icc (0 : ℝ) 1 ∧ (0 < gain p σ (n - 1) s → σ s = 1) ∧
    (gain p σ (n - 1) s < 0 → σ s = 0)

/-- **The sincere rule.** A juror votes guilty exactly after the signal guilty.

Source: introduced here as notation. -/
def sincere : Bool → ℝ := fun s => if s then 1 else 0

/-- **The root $k = (p / (1 - p))^{1/(n - 1)}$** of the likelihood ratio of one signal, for $n$
jurors. For $p = 1$ the quotient is read as $0$, and for $n \le 1$ the exponent is $0$.

Source: introduced here as notation. -/
noncomputable def ratioRoot (p : ℝ) (n : ℕ) : ℝ :=
  (p / (1 - p)) ^ (((n - 1 : ℕ) : ℝ)⁻¹)

/-- **The weight of a guilty vote after the signal innocent in the responsive symmetric profile.**
For $n$ jurors with signals of accuracy $p$ and $k = (p / (1 - p))^{1/(n - 1)}$, it is
$(p - k (1 - p)) / (k p - (1 - p))$, with $x / 0 = 0$. For $n \ge 3$ and $1/2 < p < 1$ it lies in
$(0, 1)$ and stands for a probability; for other values it is this formula.

Source: in substance, the mixing probability of the responsive equilibrium of T. Feddersen and
W. Pesendorfer, *Convicting the innocent: the inferiority of unanimous jury verdicts under strategic
voting*, American Political Science Review 92 (1998), for the threshold of doubt $1/2$. -/
noncomputable def mixProb (p : ℝ) (n : ℕ) : ℝ :=
  (p - ratioRoot p n * (1 - p)) / (ratioRoot p n * p - (1 - p))

/-- **The responsive symmetric profile.** A juror votes guilty after the signal guilty, and votes
guilty with the weight $(p - k (1 - p)) / (k p - (1 - p))$, $k = (p / (1 - p))^{1/(n - 1)}$, after
the signal innocent, a probability for $n \ge 3$ and $1/2 < p < 1$.

Source: introduced here as notation. -/
noncomputable def responsive (p : ℝ) (n : ℕ) : Bool → ℝ := fun s => if s then 1 else mixProb p n

/-! ### Helper lemmas -/

-- Summing the law of the others' signals and votes over the event that all vote guilty
-- gives the probability of a guilty vote to the power of their number.
private lemma sum_prod_pairProb_all (p : ℝ) (σ : Bool → ℝ) (ω : Bool) (m : ℕ) :
    ∑ x : Fin m → Bool × Bool, (∏ j, pairProb p σ ω (x j)) *
      (if ∀ j, (x j).2 = true then 1 else 0) = voteProb p σ ω ^ m := by
  have h : ∀ x : Fin m → Bool × Bool, (∏ j, pairProb p σ ω (x j)) *
      (if ∀ j, (x j).2 = true then 1 else 0) =
      ∏ j, (pairProb p σ ω (x j) * if (x j).2 = true then 1 else 0) := by
    intro x
    rw [prod_mul_distrib, prod_boole]
    simp
  simp_rw [h]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (a : Bool × Bool) =>
    pairProb p σ ω a * if a.2 = true then 1 else 0)]
  rw [prod_const, card_univ, Fintype.card_fin]
  congr 1
  simp [Fintype.sum_prod_type, voteProb, pairProb]

-- The probability of a guilty vote by another juror in the state guilty.
private lemma voteProb_true (p : ℝ) (σ : Bool → ℝ) :
    voteProb p σ true = p * σ true + (1 - p) * σ false := by
  simp [voteProb, bitWeight]

-- The probability of a guilty vote by another juror in the state innocent.
private lemma voteProb_false (p : ℝ) (σ : Bool → ℝ) :
    voteProb p σ false = (1 - p) * σ true + p * σ false := by
  simp [voteProb, bitWeight]

/-! ### Documented results -/

/-- **For a juror who wants a right verdict under unanimity, only the event that every other juror
votes guilty counts.** A defendant is guilty ($\mathsf{true}$) or innocent ($\mathsf{false}$) with
probability $1/2$ each. Each of $n$ jurors sees one private signal, equal to the state with
probability $p$, independently of the others given the state, and then votes guilty or innocent; the
defendant is convicted only if every juror votes guilty. Every juror wants a right verdict: its
payoff is $1$ for a right verdict and $0$ otherwise. In a symmetric profile every juror votes guilty
with probability $\sigma(s)$ after the signal $s$. With $m$ other jurors and the probabilities $a$
and $b$ of a guilty vote by another juror in the states guilty and innocent, the gain of a guilty
vote over an innocent vote is $\frac{1}{2} (p a^m - (1 - p) b^m)$ after the signal guilty and
$\frac{1}{2} ((1 - p) a^m - p b^m)$ after the signal innocent. As identities between the weighted
sums, both formulas hold for all real $p$ and $\sigma(s)$.

Source: in substance, the pivotal reasoning of D. Austen-Smith and J. S. Banks, *Information
aggregation, rationality, and the Condorcet jury theorem*, American Political Science Review 90
(1996) and T. Feddersen and W. Pesendorfer, *Convicting the innocent: the inferiority of unanimous
jury verdicts under strategic voting*, American Political Science Review 92 (1998). Derived here:
the formulas from the finite sum. -/
theorem gain_eq (p : ℝ) (σ : Bool → ℝ) (m : ℕ) :
    gain p σ m true = 1 / 2 * (p * voteProb p σ true ^ m - (1 - p) * voteProb p σ false ^ m) ∧
      gain p σ m false =
        1 / 2 * ((1 - p) * voteProb p σ true ^ m - p * voteProb p σ false ^ m) := by
  have hT : ∀ x : Fin m → Bool × Bool, ((if verdict true x = true then (1 : ℝ) else 0) -
      (if verdict false x = true then 1 else 0)) = if ∀ j, (x j).2 = true then 1 else 0 := by
    intro x
    by_cases h : ∀ j, (x j).2 = true <;> simp [verdict, h]
  have hF : ∀ x : Fin m → Bool × Bool, ((if verdict true x = false then (1 : ℝ) else 0) -
      (if verdict false x = false then 1 else 0)) = -(if ∀ j, (x j).2 = true then 1 else 0) := by
    intro x
    by_cases h : ∀ j, (x j).2 = true <;> simp [verdict, h]
  have e : ∀ ω : Bool, ∀ c : ℝ, ∑ x : Fin m → Bool × Bool,
      c * (∏ j, pairProb p σ ω (x j)) * (if ∀ j, (x j).2 = true then 1 else 0) =
      c * voteProb p σ ω ^ m := by
    intro ω c
    rw [← sum_prod_pairProb_all p σ ω m, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have e' : ∀ ω : Bool, ∀ c : ℝ, ∑ x : Fin m → Bool × Bool,
      c * (∏ j, pairProb p σ ω (x j)) * -(if ∀ j, (x j).2 = true then 1 else 0) =
      -(c * voteProb p σ ω ^ m) := by
    intro ω c
    rw [← e ω c, ← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by ring
  constructor <;>
  · unfold gain
    rw [Fintype.sum_bool]
    simp_rw [hT, hF]
    rw [e, e']
    simp [bitWeight]
    ring

/-- **Under unanimity, $n$ jurors who vote guilty with probability $\sigma(s)$ after the signal $s$
convict with probability $c^n$ in a state in which one juror votes guilty with probability $c$.**
The jurors' signals are independent given the state, each equal to the state with probability $p$.
As an identity between the weighted sums, the formula holds for all real $p$ and $\sigma(s)$.

Source: derived here. -/
theorem convictionProb_eq (p : ℝ) (σ : Bool → ℝ) (n : ℕ) (ω : Bool) :
    convictionProb p σ n ω = voteProb p σ ω ^ n :=
  sum_prod_pairProb_all p σ ω n

-- The root k = (p / (1 - p)) ^ (1 / (n - 1)): its power n - 1, and 1 < k ≤ p / (1 - p).
private lemma ratioRoot_facts {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) {n : ℕ} (hn : 2 ≤ n) :
    ratioRoot p n ^ (n - 1) = p / (1 - p) ∧ 1 < ratioRoot p n ∧ ratioRoot p n ≤ p / (1 - p) := by
  have hq : 0 < 1 - p := by linarith
  have hr : 1 < p / (1 - p) := by rw [one_lt_div hq]; linarith
  have hm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  refine ⟨Real.rpow_inv_natCast_pow (by linarith) (by omega), Real.one_lt_rpow hr (inv_pos.2 hm),
    ?_⟩
  calc ratioRoot p n ≤ (p / (1 - p)) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hr.le
          (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ n - 1)))
    _ = p / (1 - p) := Real.rpow_one _

-- For at least three jurors the root is strictly below p / (1 - p).
private lemma ratioRoot_lt {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) {n : ℕ} (hn : 3 ≤ n) :
    ratioRoot p n < p / (1 - p) := by
  have hq : 0 < 1 - p := by linarith
  have hr : 1 < p / (1 - p) := by rw [one_lt_div hq]; linarith
  calc ratioRoot p n < (p / (1 - p)) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hr
          (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < n - 1)))
    _ = p / (1 - p) := Real.rpow_one _

-- The mixing probability: the denominator is positive, the two vote probabilities have the
-- ratio k, the vote probability in the state innocent, and 0 ≤ mixProb < 1.
private lemma mixProb_facts {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) {n : ℕ} (hn : 2 ≤ n) :
    0 < ratioRoot p n * p - (1 - p) ∧
      p + (1 - p) * mixProb p n = ratioRoot p n * ((1 - p) + p * mixProb p n) ∧
      (1 - p) + p * mixProb p n = (2 * p - 1) / (ratioRoot p n * p - (1 - p)) ∧
      0 ≤ mixProb p n ∧ mixProb p n < 1 := by
  obtain ⟨-, hk1, hkr⟩ := ratioRoot_facts hp hp1 hn
  simp only [mixProb]
  have hq : 0 < 1 - p := by linarith
  have hD : 0 < ratioRoot p n * p - (1 - p) := by nlinarith
  have hkr' : ratioRoot p n * (1 - p) ≤ p := by rwa [le_div_iff₀ hq] at hkr
  have hσ : (p - ratioRoot p n * (1 - p)) / (ratioRoot p n * p - (1 - p)) *
      (ratioRoot p n * p - (1 - p)) = p - ratioRoot p n * (1 - p) := div_mul_cancel₀ _ hD.ne'
  refine ⟨hD, ?_, ?_, div_nonneg (by linarith) hD.le, ?_⟩
  · linear_combination (-1 : ℝ) * hσ
  · rw [eq_div_iff hD.ne']
    linear_combination p * hσ
  · rw [div_lt_one hD]
    nlinarith

-- The gain of a guilty vote when the others vote with the sincere rule.
private lemma gain_sincere_false (p : ℝ) (m : ℕ) :
    gain p sincere m false = 1 / 2 * ((1 - p) * p ^ m - p * (1 - p) ^ m) := by
  rw [(gain_eq p sincere m).2, voteProb_true, voteProb_false]
  simp [sincere]

/-- **For $n \ge 2$ jurors with signals of accuracy $p \in (1/2, 1)$ who each want a right verdict
under unanimity, sincere voting is a symmetric equilibrium exactly when $n = 2$.** A defendant is
guilty ($\mathsf{true}$) or innocent ($\mathsf{false}$) with probability $1/2$ each. Each of $n$
jurors sees one private signal, equal to the state with probability $p$, independently of the others
given the state, and then votes guilty or innocent; the defendant is convicted only if every juror
votes guilty. Every juror wants a right verdict: its payoff is $1$ for a right verdict and $0$
otherwise. In a symmetric profile every juror votes guilty with probability $\sigma(s)$ after the
signal $s$. Let $1/2 < p < 1$ and $n \ge 2$. Then the sincere rule is a symmetric equilibrium if and
only if $n = 2$.

Source: in substance, D. Austen-Smith and J. S. Banks, *Information aggregation, rationality, and
the Condorcet jury theorem*, American Political Science Review 90 (1996). Derived here: the
statement in this form. -/
theorem isSymmetricEquilibrium_sincere_iff {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) {n : ℕ}
    (hn : 2 ≤ n) : IsSymmetricEquilibrium p n sincere ↔ n = 2 := by
  have hq : 0 < 1 - p := by linarith
  constructor
  · intro h
    by_contra hne
    obtain ⟨k, hk⟩ : ∃ k, n - 1 = k + 2 := ⟨n - 3, by omega⟩
    have hpos : 0 < gain p sincere (n - 1) false := by
      rw [gain_sincere_false, hk]
      have hlt : (1 - p) ^ (k + 1) < p ^ (k + 1) :=
        pow_lt_pow_left₀ (by linarith) hq.le (by omega)
      have e1 : (1 - p) * p ^ (k + 2) - p * (1 - p) ^ (k + 2) =
          p * (1 - p) * (p ^ (k + 1) - (1 - p) ^ (k + 1)) := by ring
      rw [e1]
      have := mul_pos (mul_pos (by linarith : (0 : ℝ) < p) hq) (sub_pos.2 hlt)
      linarith
    have h1 := (h false).2.1 hpos
    simp [sincere] at h1
  · rintro rfl
    intro s
    cases s
    · refine ⟨by simp [sincere], fun h => ?_, fun _ => by simp [sincere]⟩
      rw [gain_sincere_false] at h
      norm_num at h
      nlinarith
    · refine ⟨by simp [sincere], fun _ => by simp [sincere], fun h => ?_⟩
      rw [(gain_eq p sincere _).1, voteProb_true, voteProb_false] at h
      norm_num [sincere] at h
      nlinarith

/-- **For $n \ge 3$ jurors with signals of accuracy $p \in (1/2, 1)$ who each want a right verdict
under unanimity, the symmetric equilibria are exactly the profile in which nobody votes guilty and
the responsive profile.** A defendant is guilty ($\mathsf{true}$) or innocent ($\mathsf{false}$)
with probability $1/2$ each. Each of $n$ jurors sees one private signal, equal to the state with
probability $p$, independently of the others given the state, and then votes guilty or innocent; the
defendant is convicted only if every juror votes guilty. Every juror wants a right verdict: its
payoff is $1$ for a right verdict and $0$ otherwise. In a symmetric profile every juror votes guilty
with probability $\sigma(s)$ after the signal $s$. Let $1/2 < p < 1$ and $n \ge 3$. A symmetric
profile is an equilibrium if and only if either no juror ever votes guilty, or every juror votes
guilty after the signal guilty and votes guilty with the probability
$(p - k (1 - p)) / (k p - (1 - p))$, $k = (p / (1 - p))^{1/(n - 1)}$, after the signal innocent.

Source: in substance, the responsive equilibrium, and that it is the only responsive symmetric
equilibrium, are in T. Feddersen and W. Pesendorfer, *Convicting the innocent: the inferiority of
unanimous jury verdicts under strategic voting*, American Political Science Review 92 (1998).
Derived here: the list of all symmetric equilibria in this model, the profile in which nobody votes
guilty included. -/
theorem isSymmetricEquilibrium_iff {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) {n : ℕ} (hn : 3 ≤ n)
    (σ : Bool → ℝ) :
    IsSymmetricEquilibrium p n σ ↔ σ = (fun _ => 0) ∨ σ = responsive p n := by
  have hq : 0 < 1 - p := by linarith
  have hp0 : 0 < p := by linarith
  have hm0 : n - 1 ≠ 0 := by omega
  constructor
  · intro h
    obtain ⟨hT0, hT1⟩ := (h true).1
    obtain ⟨hF0, hF1⟩ := (h false).1
    by_cases hz : σ true = 0 ∧ σ false = 0
    · left
      funext s
      cases s
      · exact hz.2
      · exact hz.1
    right
    have hvT := voteProb_true p σ
    have hvF := voteProb_false p σ
    have ha : 0 < voteProb p σ true := by
      rw [hvT]
      by_contra hle
      rw [not_lt] at hle
      apply hz
      constructor <;> nlinarith
    have hb : 0 < voteProb p σ false := by
      rw [hvF]
      by_contra hle
      rw [not_lt] at hle
      apply hz
      constructor <;> nlinarith
    obtain ⟨hgT, hgF⟩ := gain_eq p σ (n - 1)
    have hA := pow_pos ha (n - 1)
    have hB := pow_pos hb (n - 1)
    have hdiff : gain p σ (n - 1) false < gain p σ (n - 1) true := by
      rw [hgT, hgF]
      nlinarith
    rcases lt_trichotomy (gain p σ (n - 1) false) 0 with hneg | hzero | hposF
    · -- a juror with the innocent signal votes innocent, so the others vote sincerely
      have hF := (h false).2.2 hneg
      exfalso
      have hTpos : 0 < σ true := by
        rcases eq_or_lt_of_le hT0 with h0 | h0
        · exact absurd ⟨h0.symm, hF⟩ hz
        · exact h0
      have hgTpos : 0 < gain p σ (n - 1) true := by
        rw [hgT, hvT, hvF, hF]
        simp only [mul_zero, add_zero, mul_pow]
        have hlt : (1 - p) ^ (n - 1) < p ^ (n - 1) := pow_lt_pow_left₀ (by linarith) hq.le hm0
        have hs := pow_pos hTpos (n - 1)
        have hXY := mul_lt_mul_of_pos_right hlt hs
        have hY : 0 < (1 - p) ^ (n - 1) * σ true ^ (n - 1) := mul_pos (pow_pos hq _) hs
        have h1 := mul_lt_mul_of_pos_right (by linarith : 1 - p < p) hY
        have h2 := mul_lt_mul_of_pos_left hXY hp0
        linarith
      have hT := (h true).2.1 hgTpos
      have hs : σ = sincere := by
        funext s
        cases s
        · simp [sincere, hF]
        · simp [sincere, hT]
      obtain ⟨k, hk⟩ : ∃ k, n - 1 = k + 2 := ⟨n - 3, by omega⟩
      have hpos : 0 < gain p σ (n - 1) false := by
        rw [hs, gain_sincere_false, hk]
        have hlt : (1 - p) ^ (k + 1) < p ^ (k + 1) :=
          pow_lt_pow_left₀ (by linarith) hq.le (by omega)
        have e1 : (1 - p) * p ^ (k + 2) - p * (1 - p) ^ (k + 2) =
            p * (1 - p) * (p ^ (k + 1) - (1 - p) ^ (k + 1)) := by ring
        rw [e1]
        have := mul_pos (mul_pos hp0 hq) (sub_pos.2 hlt)
        linarith
      linarith
    · -- a juror with the innocent signal is indifferent: the vote probabilities have ratio k
      have hT := (h true).2.1 (by linarith)
      have heq : (1 - p) * voteProb p σ true ^ (n - 1) = p * voteProb p σ false ^ (n - 1) := by
        rw [hgF] at hzero
        linarith
      have hab : voteProb p σ true / voteProb p σ false = ratioRoot p n := by
        have hpow : (voteProb p σ true / voteProb p σ false) ^ (n - 1) = p / (1 - p) := by
          rw [div_pow, div_eq_div_iff hB.ne' hq.ne']
          linarith
        unfold ratioRoot
        rw [← hpow]
        exact (Real.pow_rpow_inv_natCast (div_nonneg ha.le hb.le) hm0).symm
      obtain ⟨hD, -, -, -, -⟩ := mixProb_facts hp hp1 (by omega : 2 ≤ n)
      have hlin : voteProb p σ true = ratioRoot p n * voteProb p σ false := by
        rw [← hab]
        field_simp
      rw [hvT, hvF, hT] at hlin
      funext s
      cases s
      · simp only [responsive, Bool.false_eq_true, ite_false, mixProb]
        rw [eq_div_iff hD.ne']
        linarith
      · simp [responsive, hT]
    · -- a juror with the innocent signal votes guilty: then everybody does, a contradiction
      have hF := (h false).2.1 hposF
      have hT := (h true).2.1 (by linarith)
      have hneg : gain p σ (n - 1) false < 0 := by
        rw [hgF, hvT, hvF, hT, hF]
        norm_num
        linarith
      linarith
  · rintro (rfl | rfl)
    · intro s
      have h0 : gain p (fun _ => 0) (n - 1) s = 0 := by
        obtain ⟨hgT, hgF⟩ := gain_eq p (fun _ => 0) (n - 1)
        have hv : voteProb p (fun _ => 0) true = 0 ∧ voteProb p (fun _ => 0) false = 0 := by
          simp [voteProb]
        cases s
        · rw [hgF, hv.1, hv.2, zero_pow hm0]
          ring
        · rw [hgT, hv.1, hv.2, zero_pow hm0]
          ring
      exact ⟨by simp, fun h => by linarith, fun _ => rfl⟩
    · intro s
      obtain ⟨hD, hlin, hvF', h0, h1⟩ := mixProb_facts hp hp1 (by omega : 2 ≤ n)
      obtain ⟨hpow, hk1, -⟩ := ratioRoot_facts hp hp1 (by omega : 2 ≤ n)
      have hvT : voteProb p (responsive p n) true = p + (1 - p) * mixProb p n := by
        rw [voteProb_true]
        simp [responsive]
      have hvF : voteProb p (responsive p n) false = (1 - p) + p * mixProb p n := by
        rw [voteProb_false]
        simp [responsive]
      obtain ⟨hgT, hgF⟩ := gain_eq p (responsive p n) (n - 1)
      have hab : voteProb p (responsive p n) true =
          ratioRoot p n * voteProb p (responsive p n) false := by
        rw [hvT, hvF, hlin]
      have hbpos : 0 < voteProb p (responsive p n) false := by
        rw [hvF]
        nlinarith
      have hB := pow_pos hbpos (n - 1)
      have hgF0 : gain p (responsive p n) (n - 1) false = 0 := by
        rw [hgF, hab, mul_pow, hpow]
        field_simp
        ring
      have hgTpos : 0 < gain p (responsive p n) (n - 1) true := by
        rw [hgT, hab, mul_pow, hpow]
        have e : p * (p / (1 - p) * voteProb p (responsive p n) false ^ (n - 1)) -
            (1 - p) * voteProb p (responsive p n) false ^ (n - 1) =
            (p * (p / (1 - p)) - (1 - p)) * voteProb p (responsive p n) false ^ (n - 1) := by
          ring
        rw [e]
        have hr : 1 < p / (1 - p) := by rw [one_lt_div hq]; linarith
        have : 0 < p * (p / (1 - p)) - (1 - p) := by nlinarith
        positivity
      cases s
      · refine ⟨⟨by simpa [responsive] using h0, by simpa [responsive] using h1.le⟩,
          fun h => by linarith, fun h => by linarith⟩
      · exact ⟨by simp [responsive], fun _ => by simp [responsive], fun h => by linarith⟩

/-- **For $n \ge 3$ jurors with signals of accuracy $p \in (1/2, 1)$ who each want a right verdict
under unanimity, in the responsive symmetric equilibrium a juror who sees the signal innocent votes
guilty with a probability in $(0, 1)$, and an innocent defendant is convicted with probability
$((2p - 1) / (k p - (1 - p)))^n$, $k = (p / (1 - p))^{1/(n - 1)}$.** A defendant is guilty
($\mathsf{true}$) or innocent ($\mathsf{false}$) with probability $1/2$ each. Each of $n$ jurors
sees one private signal, equal to the state with probability $p$, independently of the others given
the state, and then votes guilty or innocent; the defendant is convicted only if every juror votes
guilty. Every juror wants a right verdict: its payoff is $1$ for a right verdict and $0$ otherwise.
In a symmetric profile every juror votes guilty with probability $\sigma(s)$ after the signal $s$.
Let $1/2 < p < 1$ and $n \ge 3$. In the profile in which every juror votes guilty after the signal
guilty and with probability $\sigma^* = (p - k (1 - p)) / (k p - (1 - p))$ after the signal
innocent, $0 < \sigma^* < 1$, and an innocent defendant is convicted with probability
$((2p - 1) / (k p - (1 - p)))^n$.

Source: in substance, T. Feddersen and W. Pesendorfer, *Convicting the innocent: the inferiority of
unanimous jury verdicts under strategic voting*, American Political Science Review 92 (1998).
Derived here: the exact formula for every $n \ge 3$. -/
theorem convictionProb_responsive_false {p : ℝ} (hp : 1 / 2 < p) (hp1 : p < 1) {n : ℕ}
    (hn : 3 ≤ n) :
    0 < mixProb p n ∧ mixProb p n < 1 ∧
      convictionProb p (responsive p n) n false =
        ((2 * p - 1) / (ratioRoot p n * p - (1 - p))) ^ n := by
  obtain ⟨hD, -, hvF', -, h1⟩ := mixProb_facts hp hp1 (by omega : 2 ≤ n)
  have hq : 0 < 1 - p := by linarith
  have hkr := ratioRoot_lt hp hp1 hn
  have hkr' : ratioRoot p n * (1 - p) < p := by rwa [lt_div_iff₀ hq] at hkr
  refine ⟨div_pos (by linarith) hD, h1, ?_⟩
  rw [convictionProb_eq, voteProb_false, ← hvF']
  simp [responsive]

end MathlibExt.GameTheory.StrategicJury

end
