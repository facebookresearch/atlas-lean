/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-!
# Maximum multiplicative gain in one-guess success

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1)–(3), p. 206. The exercise asks for the prediction interpretation of average
conditional min-entropy and related elementary bounds. For a secret equal to the input, the
bound by the column-maximum sum and its attainment at the uniform prior are credited to
C. Braun, K. Chatzikokolakis and C. Palamidessi, *Quantitative notions of leakage for one-try
attacks*, MFPS 2009, §5, Proposition 5.1 (not read; unverified). The extension to a secret
correlated with the input, the attaining refinement at a fixed rational marginal, and the
equality conditions are proved here for finite rational tables.
-/

@[expose] public section
namespace InformationTheory.ChannelGuessingCapacity
open Finset

/-- **Largest single-cell mass.** On a nonempty finite set, choose the value of the largest
entry of a rational vector. For a normalized nonnegative probability vector this is the best
success of a single guess before receiving an observation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1), p. 206, asks to express average min-entropy via prediction. We use masses
instead of negative logarithms to handle empty cells. -/
noncomputable def peak {X : Type*} [Fintype X] [Nonempty X] (v : X → ℚ) := univ.sup' univ_nonempty v

private lemma below {X : Type*} [Fintype X] [Nonempty X] (v : X → ℚ) (x : X) : v x ≤ peak v :=
  le_sup' _ (mem_univ x)
private lemma bound {X : Type*} [Fintype X] [Nonempty X] (v : X → ℚ) {c : ℚ} (h : ∀ x, v x ≤ c) :
    peak v ≤ c := sup'_le _ _ (fun x _ ↦ h x)
private lemma winner {X : Type*} [Fintype X] [Nonempty X] (v : X → ℚ) : ∃ x, v x = peak v := by
  obtain ⟨x,_,h⟩ := exists_mem_eq_sup' univ_nonempty v; exact ⟨x,h.symm⟩

/-- **Column maximum sum of a channel.** For finitely many outputs $y$ and a finite nonempty
input set, sum the largest transition mass in each output column. Each column can attain its
maximum at a different input; a zero column contributes zero. For a stochastic channel this
quantity governs the worst multiplicative improvement in correct-guess probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7, p. 206, defines a guessing quantity for one joint law.
C. Braun, K. Chatzikokolakis and C. Palamidessi, *Quantitative notions of leakage for one-try
attacks*, MFPS 2009, §5, Proposition 5.1 (not read; unverified),
gives this sum as the largest ratio of posterior to prior guessing probability when the secret
is the input. -/
noncomputable def factor {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] (W : X → Y → ℚ) :=
  ∑ y, peak (fun x ↦ W x y)

/-- **Before and after an observation.** For a finite message $s$, intermediate input $x$ and
output $y$, take the joint mass $p(s,x)$ and channel $W(x,y)$. The pair gives the best success
before and after seeing $y$, respectively. The channel depends on $x$ only. These are scores
of the unnormalized table as well, so a zero-probability observation needs no division.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1), p. 206, asks about the optimal predictor for one conditional law. The
finite channel factorization here makes the intermediate input explicit. -/
noncomputable def scores {S X Y : Type*} [Fintype S] [Nonempty S] [Fintype X] [Fintype Y]
    (p : S → X → ℚ) (W : X → Y → ℚ) :=
  (peak (fun s ↦ ∑ x, p s x), ∑ y, peak (fun s ↦ ∑ x, p s x * W x y))

/-- **Actual decoders attain the two scores.** On a finite nonempty secret space and finite
input and output spaces, one constant guess and a deterministic output-dependent guess attain
the two displayed optima. Every alternative constant or output-dependent guess scores at most
as well. There is no strict choice required when a column has ties.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1), p. 206, asks for a guessing interpretation. We give both finite decision
rules for the factored tables used here. -/
theorem decoders {S X Y : Type*} [Fintype S] [Nonempty S] [Fintype X] [Fintype Y]
    (p : S → X → ℚ) (W : X → Y → ℚ) :
    (∃ (s : S) (d : Y → S), (∑ x, p s x) = (scores p W).1 ∧
      (∑ y, ∑ x, p (d y) x * W x y) = (scores p W).2) ∧
      ∀ (s : S) (d : Y → S), (∑ x, p s x) ≤ (scores p W).1 ∧
        (∑ y, ∑ x, p (d y) x * W x y) ≤ (scores p W).2 := by
  obtain ⟨s,hs⟩ := winner (fun s ↦ ∑ x, p s x)
  choose d hd using fun y ↦ winner (fun s ↦ ∑ x, p s x*W x y)
  exact ⟨⟨s,d,hs,sum_congr rfl (fun y _ ↦ hd y)⟩,fun s d ↦
    ⟨below _ s,sum_le_sum fun y _ ↦ below _ (d y)⟩⟩

/-- **Universal gain bound.** Suppose the secret and intermediate input sets are finite and
nonempty, the output alphabet is finite, and all joint and transition masses are nonnegative.
The posterior guessing score cannot exceed its prior score times the column maximum sum.
Normalization is unnecessary for this homogeneous inequality; in particular it applies to any
Markov chain from the secret through the input into the observed output.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1)–(3), p. 206, asks about guessing and entropy bounds.
C. Braun, K. Chatzikokolakis and C. Palamidessi, *Quantitative notions of leakage for one-try
attacks*, MFPS 2009, §5, Proposition 5.1 (not read; unverified),
states this bound when the secret is the input. The extension to a secret correlated with the
input is derived here. -/
theorem gain_bound {S X Y : Type*} [Fintype S] [Nonempty S] [Fintype X] [Nonempty X] [Fintype Y]
    (p : S → X → ℚ) (W : X → Y → ℚ) (hp : ∀ s x, 0 ≤ p s x) (hW : ∀ x y, 0 ≤ W x y) :
    (scores p W).2 ≤ (scores p W).1 * factor W := by
  dsimp only [scores,factor]; rw [mul_sum]; apply sum_le_sum; intro y _; apply bound; intro s
  calc
    _ ≤ ∑ x, p s x * peak (fun a ↦ W a y) := sum_le_sum fun x _ ↦
      mul_le_mul_of_nonneg_left (below _ x) (hp s x)
    _ = _ := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (below (fun s ↦ ∑ x, p s x) s)
      ((hW (Classical.arbitrary X) y).trans (below _ _))

/-- **Attainment with a prescribed rational input marginal.** On finite nonempty inputs,
prescribe a positive integer count $n_x$ at every input and let $D$ be their sum. Split input
$x$ into $n_x$ distinct equiprobable secret labels, all of which project back to $x$. This
keeps the input marginal $n_x/D$ unchanged, including skewed marginals. Before observing the
channel the best single-guess probability is $1/D$; afterwards it is the channel factor
divided by $D$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1), p. 206, asks about guessing for a given law.
C. Braun, K. Chatzikokolakis and C. Palamidessi, *Quantitative notions of leakage for one-try
attacks*, MFPS 2009, §5, Proposition 5.1 (not read; unverified),
states attainment at the uniform prior when the secret is the input. Attainment at a fixed
rational marginal by splitting inputs into labels is proved here. -/
theorem split_input {X Y : Type*} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Y]
    (W : X → Y → ℚ) (n : X → ℕ) (hn : ∀ x, 0 < n x) :
    let S := (x : X) × Fin (n x)
    let D : ℚ := ∑ x, (n x : ℚ)
    let p (s : S) (x : X) := if s.1 = x then D⁻¹ else 0
    let _ : Nonempty S := ⟨⟨Classical.arbitrary X,0,hn _⟩⟩
    (∀ x, (∑ s, p s x) = n x / D) ∧
    (scores p W).1 = D⁻¹ ∧ (scores p W).2 = factor W / D := by
  classical
  intro S D p inst; have dp : 0 < D := by
    exact sum_pos (fun x _ ↦ by exact_mod_cast hn x) univ_nonempty
  have rsum (s : S) : ∑ x, p s x = D⁻¹ := by simp [p]
  have obs (s : S) (y : Y) : ∑ x, p s x * W x y = D⁻¹ * W s.1 y := by simp [p,ite_mul]
  have pk : peak (fun s ↦ ∑ x, p s x) = D⁻¹ := by
    apply le_antisymm (bound _ (fun s ↦ (rsum s).le))
    exact (rsum (Classical.arbitrary S)).symm.le.trans
      (below _ (Classical.arbitrary S))
  have col (y : Y) : peak (fun s ↦ ∑ x, p s x*W x y) = D⁻¹ * peak (fun x ↦ W x y) := by
    refine le_antisymm (bound _ fun s ↦ ?_) ?_
    · rw [obs]; exact mul_le_mul_of_nonneg_left (below _ _) (inv_nonneg.mpr dp.le)
    · obtain ⟨x,hx⟩ := winner (fun x ↦ W x y); let s : S := ⟨x,0,hn x⟩
      exact (by rw [obs s y,hx] : D⁻¹ * peak (fun x ↦ W x y) = ∑ z, p s z * W z y).le.trans
        (below _ s)
  refine ⟨fun x ↦ ?_,pk,?_⟩
  · rw [Fintype.sum_sigma, sum_eq_single x]
    · simp [p, div_eq_mul_inv]
    · intro y _ hy; simp [p,hy]
    · simp
  · dsimp only [scores]; simp_rw [col]; rw [← mul_sum]; exact mul_comm ..


/-- **Output processing and its exact equality condition.** For a finite nonempty input set
and finite intermediate and final observation sets, route each intermediate observation $y$
through a nonnegative stochastic table $T(y,z)$. The column-maximum sum cannot increase.
It stays equal precisely when, for each final observation $z$, one input simultaneously
maximizes every original column $y$ with $T(y,z)>0$. No requirement is imposed when a
final column receives zero weight. The first channel may be any rational table; in its
probabilistic interpretation it too is nonnegative and row-normalized.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1), p. 206, asks for a prediction interpretation. The exact equality criterion
for a stochastic coarsening is proved here. -/
theorem processing {X Y Z : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Fintype Z]
    (W : X → Y → ℚ) (T : Y → Z → ℚ) (pos : ∀ y z, 0 ≤ T y z) (norm : ∀ y, ∑ z, T y z = 1) :
    let C (x : X) (z : Z) := ∑ y, W x y * T y z
    factor C ≤ factor W ∧ (factor C = factor W ↔
      ∀ z, ∃ x, ∀ y, 0 < T y z → W x y = peak (fun i ↦ W i y)) := by
  intro C; classical
  let m (y : Y) := peak (fun x ↦ W x y)
  let M (z : Z) := ∑ y, m y*T y z
  have total : ∑ z, M z = factor W := by
    dsimp [M]; rw [sum_comm]; simp only [← mul_sum,norm,mul_one]; rfl
  have b z : peak (fun i ↦ C i z) ≤ M z := bound _ (fun i ↦ sum_le_sum fun y _ ↦
    mul_le_mul_of_nonneg_right (below _ i) (pos y z))
  refine ⟨(sum_le_sum (fun z _ ↦ b z)).trans_eq total,?_⟩
  constructor
  · intro h z; obtain ⟨x,hx⟩ := winner (fun i ↦ C i z); refine ⟨x,?_⟩
    have zero : ∑ z, (M z - peak (fun i ↦ C i z)) = 0 := by
      rw [sum_sub_distrib,total,← h]; exact sub_self _
    have H := single_le_sum (f := fun z ↦ M z - peak (fun i ↦ C i z))
      (fun i _ ↦ sub_nonneg.mpr (b i)) (mem_univ z)
    rw [zero] at H; have eq : C x z = M z := hx.trans (le_antisymm (b z) (sub_nonpos.mp H))
    have E : ∑ y, (m y - W x y)*T y z = 0 := by
      simp only [sub_mul,sum_sub_distrib]; change M z - C x z = 0; rw [eq,sub_self]
    intro y hy; have le := single_le_sum (f := fun j ↦ (m j-W x j)*T j z)
      (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (below _ x)) (pos i z)) (mem_univ y)
    rw [E] at le; refine le_antisymm (below _ x) ?_
    by_contra! h; exact (not_lt_of_ge le) (mul_pos (sub_pos.mpr h) hy)
  · intro common; rw [← total]; apply sum_congr rfl; intro z _; apply le_antisymm (b z)
    obtain ⟨x,hx⟩ := common z; apply le_trans _ (below (fun i ↦ C i z) x)
    apply sum_le_sum; intro y _; rcases eq_or_lt_of_le (pos y z) with h|h
    · simp [← h]
    · rw [hx y h]

/-- **Independent parallel observations multiply the factors.** Two finite channels with
nonnegative transition masses, finite outputs and nonempty finite input alphabets are used
independently on a pair of inputs. Their product channel's column-maximum sum equals the
product of the two original factors. This is an equality before taking any logarithm or
optimizing over priors; it is not an assertion for arbitrary correlated noise.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7, p. 206, addresses guessing from observations. The independent-channel product
formula for the sharp gain factor is local. -/
theorem parallel {X Y U V : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Fintype U] [Nonempty U]
    [Fintype V] (W : X → Y → ℚ) (T : U → V → ℚ) (hw : ∀ x y, 0 ≤ W x y) (ht : ∀ u v, 0 ≤ T u v) :
    factor (fun (a : X × U) (b : Y × V) ↦ W a.1 b.1*T a.2 b.2) = factor W * factor T := by
  have E y v : peak (fun a : X × U ↦ W a.1 y*T a.2 v) =
      peak (fun x ↦ W x y)*peak (fun u ↦ T u v) := by
    refine le_antisymm (bound _ ?_) ?_
    · intro a; exact mul_le_mul (below _ _) (below _ _) (ht _ _)
        ((hw (Classical.arbitrary X) y).trans (below _ _))
    · obtain ⟨x,hx⟩ := winner (fun x ↦ W x y); obtain ⟨u,hu⟩ := winner (fun u ↦ T u v)
      rw [← hx,← hu]; exact below _ (x,u)
  simp only [factor,Fintype.sum_prod_type,E,sum_mul_sum]

/-- **Two successive observations on the same input.** After observing $y$ from a finite
channel $W$, let the second stochastic experiment use any finite nonnegative table $T_y$
on the original input. The pair $(y,z)$ can increase the guessing factor by at most the
largest factor of the possible second channels. More precisely, weight each factor by the
column maximum of the corresponding first observation. Finite nonempty input and finite
observation alphabets suffice; normalization is needed only for the probability interpretation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1), p. 206, interprets average min-entropy by guessing. The
observation-dependent second-channel bound is derived here. -/
theorem successive {X Y Z : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Fintype Z]
    (W : X → Y → ℚ) (T : Y → X → Z → ℚ) (hw : ∀ x y, 0 ≤ W x y) (ht : ∀ y x z, 0 ≤ T y x z)
    (c : ℚ) (hc : ∀ y, factor (T y) ≤ c) :
    let B := ∑ y, peak (fun x ↦ W x y) * factor (T y)
    factor (fun x (b : Y × Z) ↦ W x b.1 * T b.1 x b.2) ≤ B ∧ B ≤ factor W*c := by
  intro B; have nn y : 0 ≤ peak (fun x ↦ W x y) := (hw (Classical.arbitrary X) y).trans (below _ _)
  constructor
  · dsimp only [factor,B]; rw [Fintype.sum_prod_type]; apply sum_le_sum; intro y _
    rw [mul_sum]; apply sum_le_sum; intro z _; apply bound; intro x
    exact mul_le_mul (below _ x) (below _ x) (ht y x z) (nn y)
  · dsimp only [B,factor]; rw [sum_mul]
    exact sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hc y) (nn y)


/-- **Range and the no-gain case.** For a nonnegative row-stochastic finite channel with a
nonempty input set, its column-maximum sum lies between one and the smaller alphabet size.
It equals one precisely when all inputs give the same output law.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.4, Problem 6.7(1)–(3), p. 206, asks about guessing from side information. The exact no-gain
condition here concerns a channel over all possible correlated secrets. -/
theorem range_iff {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] (W : X → Y → ℚ)
    (hw : ∀ i y, 0 ≤ W i y) (norm : ∀ i, ∑ y, W i y = 1) :
    1 ≤ factor W ∧ factor W ≤ min (Fintype.card X : ℚ) (Fintype.card Y) ∧
    (factor W = 1 ↔ ∀ i j y, W i y = W j y) := by
  let x := Classical.arbitrary X
  let m (y : Y) := peak (fun i ↦ W i y)
  have lb i (y : Y) : W i y ≤ m y := below _ i
  refine ⟨(norm x).symm.le.trans (sum_le_sum fun y _ ↦ lb x y),le_min ?_ ?_,?_⟩
  · calc
      _ ≤ ∑ y, ∑ i, W i y := sum_le_sum fun y _ ↦ bound _ fun i ↦
        single_le_sum (f := fun j ↦ W j y) (fun j _ ↦ hw j y) (mem_univ i)
      _ = _ := by rw [sum_comm]; simp [norm]
  · calc
      _ ≤ ∑ _ : Y, (1:ℚ) := sum_le_sum fun y _ ↦ bound _ fun i ↦
        (single_le_sum (f := W i) (fun j _ ↦ hw i j) (mem_univ y)).trans_eq (norm i)
      _ = _ := by simp
  · constructor
    · intro h; have E (i y) : W i y = m y := by
        have S : (∑ z, (m z - W i z)) = 0 := by rw [sum_sub_distrib,norm]; exact sub_eq_zero.mpr h
        have H := single_le_sum (f := fun z ↦ m z - W i z) (fun z _ ↦ sub_nonneg.mpr (lb i z))
          (mem_univ y)
        rw [S] at H; exact le_antisymm (lb i y) (sub_nonpos.mp H)
      exact fun i j y ↦ (E i y).trans (E j y).symm
    · intro h; have E y : m y = W x y := le_antisymm (bound _ fun i ↦ (h i x y).le) (lb x y)
      change ∑ y, m y = 1; simp_rw [E]; exact norm x

end InformationTheory.ChannelGuessingCapacity
