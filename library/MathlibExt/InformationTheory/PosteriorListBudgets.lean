/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-!
# Optimal posterior lists under an average size constraint

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.3 and Proposition 5.5(2), pp. 133–134; §5.5, Problem 5.3, p. 160. Vadhan uses a
worst-case list bound for fixed encodings and asks about unique decoding in a specified
random-error regime. This alternative finite Bayesian problem has a mean-size budget. Its exact
optimum, randomized ties and equality cases are the Neyman–Pearson lemma on the finite space
$X\times Y$, with alternative $p$, null $p_Y(y)/|X|$ and level $B/|X|$: J. Neyman and
E. S. Pearson, *On the problem of the most efficient tests of statistical hypotheses*, Phil.
Trans. R. Soc. Lond. A 231 (1933), 289–337 (not read; unverified).
-/

@[expose] public section
namespace InformationTheory.PosteriorListBudgets
open Finset

/-- **Mean list size.** For a finite joint table of message and received-symbol probabilities,
let $u(x,y)$ be the inclusion probability of message $x$ in the list returned upon observing
$y$. Its average size weights each inclusion by the marginal mass of $y$. The bound is an
expectation, not a cardinality restriction on each individual list.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.3, p. 133, bounds list size at each received word. The average-size constraint
is an alternative treated here. -/
noncomputable def size {X Y : Type*} [Fintype X] [Fintype Y] (p u : X × Y → ℝ) :=
  ∑ a, (∑ x, p (x, a.2)) * u a

/-- **Probability of successful inclusion.** Weight each candidate's probability of inclusion
by the joint mass of the message and observation. For genuine probabilities, this is the
chance the transmitted message is in the returned list. No independence among the entries
of a random list is required.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3, p. 160, asks for high-probability unique recovery in a binary random-error
regime. The present inclusion objective uses any finite joint table. -/
noncomputable def success {X Y : Type*} [Fintype X] [Fintype Y] (p u : X × Y → ℝ) := ∑ a, p a * u a

/-- **Posterior-threshold list with randomized ties.** For a finite message alphabet and a
fixed observation, divide the joint mass by the observation marginal. Include scores above
$t$, omit scores below $t$, and include tied scores with probability $s$. Equivalently flip
one coin of bias $s$ to choose between the strict and inclusive deterministic lists. A
zero-mass observation has zero posterior by the totalized division convention.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Proposition 5.5(2), p. 134, characterizes a fixed-radius list bound by ball occupancies.
These posterior levels instead optimize average success. -/
noncomputable def threshold {X Y : Type*} [Fintype X] (p : X × Y → ℝ) (t s : ℝ) (a : X × Y) :=
  let r := p a / (∑ x, p (x,a.2))
  if t < r then 1 else if t = r then s else 0

private noncomputable def split (r t s : ℝ) := if t < r then 1 else if t = r then s else 0

private theorem cut {A : Type*} [Fintype A] [Nonempty A] (r w : A → ℝ) (hw : ∀ i, 0 ≤ w i)
    (B : ℝ) (hB : 0 ≤ B) (hm : B ≤ ∑ i, w i) :
    ∃ a s, s ∈ Set.Icc (0 : ℝ) 1 ∧ (∑ i, w i * split (r i) (r a) s) = B := by
  classical
  let T (t : ℝ) := ∑ i ∈ univ.filter (fun j ↦ t ≤ r j), w i
  let S := univ.filter fun a ↦ B ≤ T (r a)
  obtain ⟨lo,_,hlo⟩ := univ.exists_min_image r univ_nonempty
  have low : lo ∈ S := by
    have E : (univ.filter fun j ↦ r lo ≤ r j) = univ := by ext j; simp [hlo]
    simpa [S,T,E] using hm
  obtain ⟨a,ha,maximal⟩ := S.exists_max_image r ⟨lo,low⟩
  let F := univ.filter fun j ↦ r a < r j
  let G := univ.filter fun j ↦ r a = r j
  let f := ∑ i ∈ F, w i; let g := ∑ i ∈ G, w i
  have high : f ≤ B := by
    rcases F.eq_empty_or_nonempty with z | ne
    · simpa [f,z] using hB
    obtain ⟨b,hb,hmin⟩ := F.exists_min_image r ne
    have ab : r a < r b := (mem_filter.mp hb).2
    have E : (univ.filter fun j ↦ r b ≤ r j) = F := by
      ext i; simp only [F,mem_filter,mem_univ,true_and]; constructor
      · exact fun h ↦ ab.trans_le h
      · exact fun h ↦ hmin i (mem_filter.mpr ⟨mem_univ _,h⟩)
    by_contra! h
    have mem : b ∈ S := by simpa [S,T,E] using h.le
    exact ab.not_ge (maximal b mem)
  have parts : T (r a) = f+g := by
    dsimp [T,f,g,F,G]; simp_rw [sum_filter]; rw [← sum_add_distrib]; apply sum_congr rfl
    intro i _; rcases lt_trichotomy (r a) (r i) with h | h | h
    · simp [h,h.le,h.ne]
    · simp [h]
    · simp [h.not_gt,h.not_ge,h.ne.symm]
  have cover : B ≤ f+g := by rw [← parts]; exact (mem_filter.mp ha).2
  have sum_split (s : ℝ) : (∑ i, w i * split (r i) (r a) s) = f+s*g := by
    dsimp only [f,g,F,G]; rw [mul_sum]; simp_rw [sum_filter]; rw [← sum_add_distrib]
    apply sum_congr rfl; intro i _; by_cases h : r a < r i <;> by_cases e : r a = r i <;>
      simp_all [split,mul_comm]
  by_cases z : g=0
  · exact ⟨a,0,by norm_num, by rw [sum_split,z]; linarith⟩
  have pos : 0 < g := lt_of_le_of_ne (sum_nonneg (fun i _ ↦ hw i)) (Ne.symm z)
  exact ⟨a,(B-f)/g,⟨div_nonneg (sub_nonneg.mpr high) pos.le,
    (div_le_one pos).mpr (by linarith)⟩,by rw [sum_split,div_mul_cancel₀ _ z]; ring⟩

private theorem penalized (r t u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (r-t)*u ≤ max (r-t) 0 := by
  by_cases h : t ≤ r
  · rw [max_eq_left (sub_nonneg.mpr h)]
    simpa using mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr h)
  · rw [max_eq_right (by linarith)]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.1

private theorem equality (r t s : ℝ) : (r-t)*split r t s = max (r-t) 0 := by
  rcases lt_trichotomy t r with h | rfl | h
  · simp [split,h,max_eq_left (sub_nonneg.mpr h.le)]
  · simp [split]
  · simp [split,h.not_gt,h.ne.symm,max_eq_right (sub_nonpos.mpr h.le)]

private theorem density {X Y : Type*} [Fintype X] (p : X × Y → ℝ) (hp : ∀ a, 0 ≤ p a)
    (a : X × Y) : (∑ x, p (x,a.2)) * (p a / ∑ x, p (x,a.2)) = p a := by
  have h : p a ≤ ∑ x, p (x,a.2) := by
    exact single_le_sum (f := fun x ↦ p (x,a.2)) (fun i _ ↦ hp _) (mem_univ a.1)
  by_cases z : (∑ x, p (x,a.2)) = 0
  · rw [z]; simp; linarith [hp a]
  · field_simp

/-- **Linear upper bound at any nonnegative price.** On finite nonempty alphabets, let $p$
be a normalized nonnegative joint law. At an average list budget $B$, the success of every
policy with inclusion probabilities in $[0,1]$ is at most $tB$ plus the sum over all entries
of the positive part of $p(x,y)-t p_Y(y)$, for every nonnegative price $t$. The inequality
is valid even for unnormalized nonnegative joint masses and allows null observation rows.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Proposition 5.5(2), p. 134, concerns a worst-case list bound for a fixed code. The
average-budget inequality here uses the joint law rather than a ball size. -/
theorem upper {X Y : Type*} [Fintype X] [Fintype Y] (p u : X × Y → ℝ)
    (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1) (t B : ℝ) (ht : 0 ≤ t) (budget : size p u ≤ B) :
    success p u ≤ t*B + ∑ a, max (p a - t*(∑ x, p (x,a.2))) 0 := by
  calc
    _ = t * size p u + ∑ a, (p a - t*(∑ x, p (x,a.2)))*u a := by
      rw [success,size,mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro i _; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left budget ht) (sum_le_sum fun a _ ↦
      penalized (p a) (t*(∑ x, p (x,a.2))) (u a) (hu a))

/-- **Exact optimum under an average list budget.** Let the message and observation sets be
finite and nonempty and the joint law normalized and nonnegative. For each real budget from
zero to the number of messages, some nonnegative posterior threshold $t$ and tie probability
$s\in[0,1]$ attain the budget exactly. This list achieves the upper bound at $t$, so no other
random list of that mean size or less improves its success.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.3, p. 160, asks about unique random-error decoding under distance and rate
hypotheses. This statement is the Neyman–Pearson lemma on $X\times Y$, with alternative $p$, null
$p_Y(y)/|X|$ and level $B/|X|$; the threshold $t$ is the lemma's constant divided by $|X|$:
J. Neyman and E. S. Pearson, *On the problem of the most efficient tests of statistical
hypotheses*, Phil. Trans. R. Soc. Lond. A 231 (1933), 289–337 (not read; unverified). -/
theorem optimum {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (p : X × Y → ℝ) (hp : ∀ a, 0 ≤ p a) (norm : ∑ a, p a = 1) (B : ℝ)
    (hB : B ∈ Set.Icc (0 : ℝ) (Fintype.card X)) :
    ∃ t s : ℝ, 0 ≤ t ∧ s ∈ Set.Icc (0 : ℝ) 1 ∧
      size p (threshold p t s) = B ∧ success p (threshold p t s) =
        t*B + ∑ a, max (p a - t*(∑ x, p (x,a.2))) 0 ∧
      ∀ u, (∀ a, u a ∈ Set.Icc (0 : ℝ) 1) → size p u ≤ B →
        success p u ≤ success p (threshold p t s) := by
  let w (a : X × Y) := ∑ x, p (x,a.2)
  let r (a : X × Y) := p a / w a
  have pos a : 0 ≤ w a := sum_nonneg fun x _ ↦ hp _
  have W : ∑ a, w a = Fintype.card X := by
    have N : (∑ y, ∑ x, p (x,y)) = 1 := by rw [sum_comm,← Fintype.sum_prod_type]; exact norm
    simp [w,Fintype.sum_prod_type,N]
  obtain ⟨a,s,hs,cost⟩ := cut r w pos B hB.1 (hB.2.trans_eq W.symm)
  let t := r a
  have ht : 0 ≤ t := div_nonneg (hp a) (pos a)
  have E (i) : (p i - t*w i)*threshold p t s i = max (p i - t*w i) 0 := by
    have F : w i * (r i - t) = p i - t*w i := by rw [mul_sub,density p hp i]; ring
    change (p i - t*w i)*split (r i) t s = _
    rw [← F,mul_assoc,equality,mul_max_of_nonneg _ _ (pos i),mul_zero]
  have val : success p (threshold p t s) = t*B + ∑ i, max (p i - t*w i) 0 := by
    change size p (threshold p t s) = B at cost
    rw [← cost,success,size,mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro i _
    rw [← E]; ring
  exact ⟨t,s,ht,hs,cost,val,fun u h ub ↦ (upper p u h t B ht ub).trans_eq val.symm⟩


/-- **Two deterministic lists implement threshold randomization.** Given a finite joint
law and a cutoff $t$, form the strict and inclusive posterior lists separately for each
observation. Choosing the inclusive decoder with probability $s\in[0,1]$ and the strict
one otherwise yields exactly the threshold policy, simultaneously for every message. The
formulas give both its mean size and its chance of including the true message.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.3, p. 133, uses lists bounded for each word. The mixture on the posterior
boundary is proved for the present average-size problem. -/
theorem lottery {X Y : Type*} [Fintype X] [Fintype Y] (p : X × Y → ℝ) (t s : ℝ) :
    let policy (v : ℝ) := threshold p t v
    (∀ a, policy s a = (1-s)*policy 0 a + s*policy 1 a) ∧
    size p (policy s) = (1-s)*size p (policy 0) + s*size p (policy 1) ∧
    success p (policy s) = (1-s)*success p (policy 0) + s*success p (policy 1) := by
  intro f
  have mix a : f s a = (1-s)*f 0 a + s*f 1 a := by
    dsimp [f,threshold]; split_ifs <;> ring
  have E (w : X × Y → ℝ) : (∑ a, w a * f s a) =
      (1-s)*(∑ a, w a * f 0 a) + s*(∑ a, w a * f 1 a) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro a _; rw [mix]; ring
  exact ⟨mix,E _,E p⟩

private lemma slack {X Y : Type*} [Fintype X] [Fintype Y] (p u : X × Y → ℝ)
    (t B : ℝ) : let z (a : X × Y) := p a - t*(∑ x, p (x,a.2))
    t*B + (∑ a, max (z a) 0) - success p u =
      t*(B - size p u) + ∑ a, (max (z a) 0 - z a * u a) := by
  intro z; rw [mul_sub,size,success,mul_sum,sum_sub_distrib]
  have E : (∑ a, p a * u a) = (∑ a, t*((∑ x, p (x,a.2))*u a)) + ∑ a, z a * u a := by
    rw [← sum_add_distrib]; apply sum_congr rfl; intro a _; dsimp [z]; ring
  rw [E]; ring

/-- **Equality certificate for an arbitrary decoder.** On a finite joint table, assume a
policy has feasible inclusion probabilities and mean size at most $B$. At a fixed price
$t≥0$, it meets the linear upper bound exactly if and only if unused budget has zero price,
all entries with $p(x,y)>t p_Y(y)$ are included with probability one, and all entries below
that threshold are excluded. Equal-scoring entries are unrestricted by this test.

Sources: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Proposition 5.5(2), p. 134, tests list cardinality at each word. These equality conditions
are those of the Neyman–Pearson argument at price $t$, with alternative $p$, null $p_Y(y)/|X|$
and constant $t|X|$: J. Neyman and E. S. Pearson, *On the problem of the most efficient tests
of statistical hypotheses*, Phil. Trans. R. Soc. Lond. A 231 (1933), 289–337 (not read;
unverified). -/
theorem equality_iff {X Y : Type*} [Fintype X] [Fintype Y] (p u : X × Y → ℝ)
    (hu : ∀ a, u a ∈ Set.Icc (0 : ℝ) 1) (t B : ℝ) (ht : 0 ≤ t) (budget : size p u ≤ B) :
    let z (a : X × Y) := p a - t*(∑ x, p (x,a.2))
    success p u = t*B + ∑ a, max (z a) 0 ↔
      t*(B-size p u) = 0 ∧ ∀ a, (0 < z a → u a = 1) ∧ (z a < 0 → u a = 0) := by
  intro z
  have S : t*B + (∑ a, max (z a) 0) - success p u = _ := slack p u t B
  let d a := max (z a) 0 - z a*u a
  have D a : 0 ≤ d a := sub_nonneg.mpr (by
    simpa only [sub_zero] using penalized (z a) 0 (u a) (hu a))
  have cost := mul_nonneg ht (sub_nonneg.mpr budget)
  change _ = t*(B-size p u) + ∑ a, d a at S
  constructor
  · intro h; have T : (∑ a, d a) = 0 := by linarith [sum_nonneg (s := univ) (fun i _ ↦ D i)]
    refine ⟨by linarith,fun i ↦ ?_⟩
    have H := single_le_sum (f := d) (fun j _ ↦ D j) (mem_univ i)
    rw [T] at H; have eq := le_antisymm H (D i); dsimp only [d] at eq
    constructor
    · intro pos; rw [max_eq_left pos.le] at eq; apply mul_left_cancel₀ pos.ne'
      rw [mul_one]; linarith
    · intro neg; rw [max_eq_right neg.le,zero_sub,neg_eq_zero] at eq
      exact (mul_eq_zero.mp eq).resolve_left neg.ne
  · rintro ⟨h,H⟩; have zero (i) : d i = 0 := by
      obtain hi | hi | hi := lt_trichotomy (z i) 0
      · simp [d,max_eq_right hi.le,(H i).2 hi]
      · simp [d,hi]
      · simp [d,max_eq_left hi.le,(H i).1 hi]
    simp only [zero,sum_const_zero,h,add_zero] at S; linarith


/-- **The optimal price controls every other budget.** For a normalized finite joint law on
nonempty alphabets and a feasible budget $B$, one attainable success value $v$ and one
nonnegative price $t$ bound the score at *any* budget $B'$ by $v+t(B'-B)$. In particular the
exact frontier has a supporting line even at a tied posterior or an endpoint of the range.
The attaining policy is feasible, not just a formal upper-bound witness.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Definition 5.3, p. 133, uses a fixed list bound. The supporting line for changing average
budgets follows here from the exact threshold law. -/
theorem supporting_line {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    (p : X × Y → ℝ) (hp : ∀ a, 0 ≤ p a) (norm : ∑ a, p a = 1) (B : ℝ)
    (hB : B ∈ Set.Icc (0 : ℝ) (Fintype.card X)) :
    ∃ u t, (∀ a, u a ∈ Set.Icc (0 : ℝ) 1) ∧ size p u = B ∧ 0 ≤ t ∧
      ∀ v B', (∀ a, v a ∈ Set.Icc (0 : ℝ) 1) → size p v ≤ B' →
        success p v ≤ success p u + t*(B'-B) := by
  obtain ⟨t,s,ht,hs,cost,val,_⟩ := optimum p hp norm B hB
  refine ⟨threshold p t s,t,fun a ↦ ?_,cost,ht,fun v B' use b ↦ ?_⟩
  · dsimp [threshold]; split_ifs <;> first | exact hs | norm_num
  · have H := upper p v use t B' ht b; rw [val]; linarith

end InformationTheory.PosteriorListBudgets
