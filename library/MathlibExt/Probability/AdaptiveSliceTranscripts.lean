/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Adaptive transcripts for fixed-weight Boolean oracles

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Algorithm 2.24 and Proposition 2.25, pp. 24–25. The source contrasts independent samples
with a worst-case lower bound for deterministic quarter-accurate estimation. The fixed-weight
prior experiment here differs: probes are distinct, and the hypergeometric count and attainable
weighted risk are derived here.
-/

@[expose] public section
namespace ProbabilityTheory.AdaptiveSliceTranscripts
open Finset

/-- **A response word or a finite Boolean oracle.** A length-$n$ word assigns a bit to each
of the $n$ indices, with one empty word at length zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Algorithm 2.24 and Proposition 2.25, pp. 24–25, concern queries to an oracle. Boolean
oracles on an arbitrary number of sites are used here. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- **Number of marked sites.** Sum the indicators of true bits of a word, without any
independence assumptions on its coordinates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Proposition 2.25, pp. 24–25, compares averages of bounded oracles. Here a Boolean average
on a nonempty domain is determined by its integer weight. -/
def weight {n : ℕ} (x : Word n) : ℕ := ∑ i, if x i then 1 else 0

/-- **Adaptive choice among as-yet-unread sites.** With $m + t$ sites and $t$ queries left,
each node selects a rank among the remaining sites. After deleting that site, the next
node can differ for the two possible answers. Exactly $m$ sites remain at every leaf.
There is no requirement that all runs read the same subset.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Proposition 2.25, pp. 24–25, permits adaptive queries in a deterministic worst-case
bound. This model retains the unqueried sites and never repeats a query. -/
inductive Plan (m : ℕ) : ℕ → Type
  | stop : Plan m 0
  | ask {t : ℕ} (i : Fin (m + t + 1)) (child : Bool → Plan m t) : Plan m (t + 1)

/-- **Split a table into observed and residual coordinates.** Executing an adaptive plan
with $t$ queries and $m$ residual bits is a bijection from full Boolean tables to arbitrary
ordered answer words and arbitrary residual words. Its inverse inserts deleted sites while
replaying the branches specified by the answer word.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Proposition 2.25, pp. 24–25, fixes a deterministic transcript and varies the unread
oracle values. The bijection for all transcripts is constructed here. -/
noncomputable def split {m t : ℕ} (P : Plan m t) : Word (m + t) ≃ Word t × Word m := by
  induction P with
  | stop =>
    exact ⟨fun x ↦ (Fin.elim0,x),Prod.snd,fun _ ↦ rfl,
      fun ⟨z,_⟩ ↦ Prod.ext (Subsingleton.elim _ _) rfl⟩
  | @ask t i child ih =>
    let e := Fin.insertNthEquiv (fun _ : Fin (m + t + 1) ↦ Bool) i
    let c := Fin.consEquiv (fun _ : Fin (t + 1) ↦ Bool)
    exact ⟨fun x ↦ let b := (e.symm x).1; let p := ih b (e.symm x).2; (c (b,p.1),p.2),
      fun (z,w) ↦ let b := (c.symm z).1; e (b,(ih b).symm ((c.symm z).2,w)),by
        intro x; obtain ⟨⟨b,z⟩,rfl⟩ := e.surjective x; simp,
      by intro ⟨z,w⟩; obtain ⟨⟨b,r⟩,rfl⟩ := c.surjective z; simp⟩

/-- **Conservation of marks through adaptive deletion.** For every table on $m + t$ sites and
every deterministic plan making $t$ distinct queries, its weight is the sum of the transcript
weight and the weight of its residual table. The claim is pointwise, not only in expectation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Algorithm 2.24, p. 24, estimates an oracle mean by random samples. This pathwise identity
uses deletion without replacement. -/
theorem conserve {m t : ℕ} (P : Plan m t) (x : Word (m + t)) :
    weight x = weight ((split P x).1) + weight ((split P x).2) := by
  induction P with
  | stop =>
    change weight x = weight (Fin.elim0 : Word 0) + weight x
    simp only [weight,Finset.univ_eq_empty,Finset.sum_empty,zero_add]
  | @ask t i c ih =>
    let y j := x (i.succAbove j)
    have H := ih (x i) y
    change weight x = weight (Fin.cons (x i) ((split (c (x i)) y).1)) +
      weight ((split (c (x i)) y).2)
    unfold weight at H ⊢
    have L := Fin.sum_univ_succAbove (fun j ↦ if x j then 1 else 0 : Fin (m + t + 1) → ℕ) i
    have R := Fin.sum_univ_succ (fun j ↦
      if (Fin.cons (α := fun _ ↦ Bool) (x i) ((split (c (x i)) y).1) j) then 1 else 0
        : Fin (t + 1) → ℕ)
    apply L.trans; rw [R]; simp only [Fin.cons_zero,Fin.cons_succ]
    change (if x i then 1 else 0) + (∑ j, if y j then 1 else 0) = _
    rw [H, Nat.add_assoc]

private lemma slice_size (n K : ℕ) :
    (univ.filter (fun x : Word n ↦ weight x = K)).card = n.choose K := by
  classical
  let e : Word n ≃ Finset (Fin n) :=
    ⟨fun x ↦ univ.filter (fun i ↦ x i),fun S i ↦ decide (i ∈ S),
      by intro x; ext i; simp,by intro S; ext i; simp⟩
  have c : (univ.filter (fun x : Word n ↦ weight x = K)).card =
      (univ.powersetCard K : Finset (Finset (Fin n))).card := by
    apply card_equiv e; intro x; simp [e,weight,sum_boole]
  simpa using c

/-- **Fixed-transcript multiplicity on an oracle slice.** Fix a deterministic plan with
$t$ distinct queries on $m + t$ Boolean sites. Among tables with exactly $K$ marks, the number
producing the particular answer word $z$ is $\binom{m}{K-|z|}$ when $|z|\le K$, and zero
otherwise. The binomial coefficient is zero when too many remaining marks are required.
In particular the expression depends on the answers only through their number of true bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Proposition 2.25, pp. 24–25, argues by consistent completions for deterministic
averaging. The exact slice counts and hypergeometric experiment below are proved here. -/
theorem fiber {m t : ℕ} (P : Plan m t) (K : ℕ) (z : Word t) :
    (univ.filter fun x ↦ weight x = K ∧ (split P x).1 = z).card =
      if weight z ≤ K then m.choose (K - weight z) else 0 := by
  classical
  let W := univ.filter fun x : Word m ↦ weight z + weight x = K
  have eq : (univ.filter fun x ↦ weight x = K ∧ (split P x).1 = z).card = ({z} ×ˢ W).card := by
    apply card_equiv (split P); intro x
    simp only [mem_filter,mem_univ,true_and,mem_product,mem_singleton,W]
    rw [conserve P x]; constructor <;> rintro ⟨h,e⟩
    · exact ⟨e,by rwa [← e]⟩
    · exact ⟨by rwa [h],h⟩
  rw [eq,card_product,card_singleton,one_mul]; by_cases hz : weight z ≤ K
  · simp only [hz,ite_true]; convert slice_size m (K - weight z) using 2
    ext w; simp [W]; omega
  · simp only [hz,ite_false]; apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
    intro w; simp [W]; omega


/-- **Completions of a particular response word.** With $m$ unqueried sites, a total of
$K$ marks and $j$ observed marks, the number of remaining possibilities is zero when $j>K$
and otherwise is the ordinary binomial coefficient for $K-j$ further marks on $m$ sites.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Proposition 2.25, pp. 24–25, considers oracle completions. The fixed-weight likelihood
counts are defined here. -/
def ways (m K j : ℕ) := if j ≤ K then m.choose (K-j) else 0

private lemma aggregate {m t : ℕ} (P : Plan m t) (K : ℕ) (g : Word t → ℝ) :
    (∑ x ∈ univ.filter (fun x : Word (m + t) ↦ weight x = K), g ((split P x).1)) =
      ∑ z, (ways m K (weight z) : ℝ) * g z := by
  classical
  let S := univ.filter (fun x : Word (m + t) ↦ weight x = K)
  let tr (x) := (split P x).1
  rw [← sum_fiberwise S tr (fun x ↦ g (tr x))]; apply sum_congr rfl; intro z _
  have E : (∑ x ∈ S.filter (fun x ↦ tr x = z), g (tr x)) =
      ∑ _x ∈ S.filter (fun x ↦ tr x = z), g z :=
        sum_congr rfl (fun x hx ↦ congrArg g (mem_filter.mp hx).2)
  rw [E]; simp only [sum_const,nsmul_eq_mul,S,filter_filter,tr,fiber,ways]

private lemma grouped (t : ℕ) (g : ℕ → ℝ) : (∑ z : Word t, g (weight z)) =
    ∑ j ∈ range (t + 1), (t.choose j : ℝ)*g j := by
  let w (z : Word t) : Fin (t + 1) := ⟨weight z,Nat.lt_succ_of_le (by
    simp only [weight,sum_boole]; exact (card_le_univ _).trans_eq (Fintype.card_fin t))⟩
  rw [← Fin.sum_univ_eq_sum_range]; have H := sum_fiberwise univ w (fun z ↦ g (weight z))
  rw [← H]; apply sum_congr rfl; intro j _
  have eq : (univ.filter fun x ↦ w x = j) = univ.filter fun z ↦ weight z = j.val := by
    ext x; simp [w,Fin.ext_iff]
  rw [eq]; calc
    _ = ∑ _z ∈ univ.filter (fun z : Word t ↦ weight z = j.val), g j :=
      sum_congr rfl (fun z hz ↦ congrArg g (mem_filter.mp hz).2)
    _ = _ := by simp [slice_size]

/-- **Weighted two-slice error of a transcript decision rule.** A rule assigns the probability
of saying “second” to each ordered answer word. Every table on the first weight slice is
charged $A$ times that probability and every table on the second is charged $B$ times its
complement. For nonempty slices of sizes $C_0,C_1$ and prior probabilities $p,1-p$, choose
$A=p/C_0$ and $B=(1-p)/C_1$ to obtain the error probability.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Algorithm 2.24 and Proposition 2.25, pp. 24–25, contrast sampling and deterministic
approximation. This two-slice testing problem uses known slice weights and arbitrary prior costs.
-/
noncomputable def risk {m t : ℕ} (P : Plan m t) (K L : ℕ) (A B : ℝ) (d : Word t → ℝ) :=
  A * (∑ x ∈ univ.filter (fun x : Word (m + t) ↦ weight x = K), d ((split P x).1)) +
  B * (∑ x ∈ univ.filter (fun x : Word (m + t) ↦ weight x = L), (1 - d ((split P x).1)))

/-- **Exact optimal weighted risk; adaptivity cannot improve it.** Take a population of $m + t$
Boolean sites, two proposed mark counts $K,L$, and any nonnegative per-table costs $A,B$.
For every plan reading $t$ distinct sites, the best risk among all randomized terminal rules
is the sum over $j$ of $\binom tj\min(Ac_K(j),Bc_L(j))$, where $c_K(j)$ counts the residual
completions. One deterministic rule based on $j$ alone achieves it for every plan. This is a
prior-weighted result, not a worst-case bound on arbitrary real-valued functions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Proposition 2.25, pp. 24–25, gives a worst-case deterministic lower bound at tolerance
one quarter. The different fixed-slice optimum and the attainable likelihood test are proved
here. -/
theorem optimal {m t : ℕ} (P : Plan m t) (K L : ℕ) (A B : ℝ) :
    let a (j : ℕ) := A * ways m K j
    let b (j : ℕ) := B * ways m L j
    let opt := ∑ j ∈ range (t + 1), (t.choose j : ℝ) * min (a j) (b j)
    (∀ d, (∀ z, 0 ≤ d z ∧ d z ≤ 1) → opt ≤ risk P K L A B d) ∧
      risk P K L A B (fun z ↦ if a (weight z) < b (weight z) then 1 else 0) = opt := by
  intro a b opt
  have O : opt = ∑ z : Word t, min (a (weight z)) (b (weight z)) := (grouped t _).symm
  have R (d : Word t → ℝ) : risk P K L A B d =
      ∑ z, (a (weight z)*d z + b (weight z)*(1-d z)) := by
    unfold risk
    rw [aggregate P K d, aggregate P L (fun z ↦ 1 - d z),mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro z _; dsimp [a,b]; ring
  rw [O]; constructor
  · intro d hd; rw [R]; apply sum_le_sum; intro z _
    rcases le_total (a (weight z)) (b (weight z)) with h | h
    · rw [min_eq_left h]; nlinarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hd z).2)]
    · rw [min_eq_right h]; nlinarith only [mul_nonneg (sub_nonneg.mpr h) (hd z).1]
  · rw [R]; apply sum_congr rfl; intro z _; split_ifs with h
    · simp [min_eq_left h.le]
    · simp [min_eq_right (le_of_not_gt h)]

/-- **Exact threshold for distinguishing two slices with certainty.** Suppose $K\le L\le m + t$.
An adaptive plan with $t$ distinct probes sees disjoint transcript sets for the two uniform
slices exactly when $K + m<L$. Equivalently more than $N-(L-K)$ probes are necessary and
sufficient on $N=m + t$ sites. Equality in that query threshold still allows a common transcript.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Proposition 2.25, pp. 24–25, uses indistinguishable completions. This integer threshold
for two specified populations is proved here. -/
theorem separated {m t : ℕ} (P : Plan m t) {K L : ℕ} (hKL : K ≤ L) (hL : L ≤ m + t) :
    (¬∃ x y : Word (m + t), weight x = K ∧ weight y = L ∧ (split P x).1 = (split P y).1) ↔
      K + m < L := by
  have possible (K : ℕ) (z : Word t) : (∃ x, weight x = K ∧ (split P x).1 = z) ↔
      weight z ≤ K ∧ K ≤ weight z + m := by
    have eq : (univ.filter fun x ↦ weight x = K ∧ (split P x).1 = z).Nonempty ↔
        ∃ x, weight x = K ∧ (split P x).1 = z := by simp [Finset.Nonempty]
    rw [← eq,← card_pos,fiber]; split_ifs with hz
    · by_cases hm : K - weight z ≤ m
      · exact iff_of_true (Nat.choose_pos hm) ⟨hz,by omega⟩
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; omega
    · omega
  constructor
  · contrapose!; intro h
    let j := L-m
    have hj : j ≤ t := by dsimp [j]; omega
    have exist : (univ.filter fun z : Word t ↦ weight z = j).Nonempty := by
      rw [← card_pos,slice_size]; exact Nat.choose_pos hj
    obtain ⟨z,hz⟩ := exist; have W := (mem_filter.mp hz).2
    obtain ⟨x,X,Y⟩ := (possible K z).mpr ⟨by dsimp [j] at W; omega,by dsimp [j] at W; omega⟩
    obtain ⟨y,U,V⟩ := (possible L z).mpr ⟨by dsimp [j] at W; omega,by dsimp [j] at W; omega⟩
    exact ⟨x,y,X,U,Y.trans V.symm⟩
  · rintro h ⟨x,y,hx,hy,e⟩
    have H := (possible K ((split P x).1)).mp ⟨x,hx,rfl⟩
    have J := (possible L ((split P x).1)).mp ⟨y,hy,e.symm⟩; omega


/-- **Randomized plans share the same lower bound.** Choose a plan using any independent
finite seed law. On each seed the adaptive choices may change and the terminal rule may be
randomized. For fixed slice weights and per-table costs, this mixture cannot beat the same
weighted overlap of the two hypergeometric experiments. Using the minimum-cost decision on
every seed attains that value, even if the plans differ.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Algorithm 2.24, p. 24, samples oracle sites independently. The result here instead
permits a random choice of adaptive without-replacement plan independent of the unknown input. -/
theorem mixed {m t : ℕ} {S : Type*} [Fintype S] (P : S → Plan m t) (K L : ℕ) (A B : ℝ)
    (p : S → ℝ) (hp : ∀ s, 0 ≤ p s) (one : ∑ s, p s = 1) :
    let a j := A * ways m K j
    let b j := B * ways m L j
    let O := ∑ j ∈ range (t + 1), (t.choose j : ℝ)*min (a j) (b j)
    (∀ D : S → Word t → ℝ, (∀ s z, 0 ≤ D s z ∧ D s z ≤ 1) →
      O ≤ ∑ s, p s * risk (P s) K L A B (D s)) ∧
    (∑ s, p s * risk (P s) K L A B (fun z ↦ if a (weight z) < b (weight z) then 1 else 0)) = O := by
  intro a b O
  have eq : (∑ s, p s * O) = O := by rw [← sum_mul,one,one_mul]
  constructor
  · intro D hD; rw [← eq]; apply sum_le_sum; intro s _
    exact mul_le_mul_of_nonneg_left ((optimal (P s) K L A B).1 (D s) (hD s)) (hp s)
  · apply Eq.trans _ eq; apply sum_congr rfl; intro s _; rw [(optimal (P s) K L A B).2]

/-- **Lower bound for approximate means on separated slices.** On a population of
$N=m + t$ sites, take mark counts $K,L$, a real tolerance $ε$ with $K/N+2ε<L/N$ (where
$K/N$ and $L/N$ are read as $0$ when $N=0$), and nonnegative per-table costs $A,B$. For any
adaptive plan reading $t$ distinct sites and any real-valued estimate from its transcript,
charge $A$ for each table of weight $K$ and $B$ for each table of weight $L$ whose estimate
misses the true mean by *strictly* more than $ε$. This total is at least the optimal
two-slice classification risk with costs $A,B$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Algorithm 2.24 and Proposition 2.25, pp. 24–25, address bounded oracle means. This finite
weighted-error lower bound is derived for two fixed Boolean slices. -/
theorem estimation {m t K L : ℕ} (P : Plan m t) (est : Word t → ℝ) {ε A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (gap : (K : ℝ) / (m + t) + 2 * ε < (L : ℝ) / (m + t)) :
    (∑ j ∈ range (t + 1), (t.choose j : ℝ)*min (A*ways m K j) (B*ways m L j)) ≤
      A * (∑ x ∈ univ.filter (fun x : Word (m + t) ↦ weight x = K),
        if ε < |est ((split P x).1) - (K:ℝ)/(m + t)| then 1 else 0) +
      B * (∑ x ∈ univ.filter (fun x : Word (m + t) ↦ weight x = L),
        if ε < |est ((split P x).1) - (L:ℝ)/(m + t)| then 1 else 0) := by
  let a := (K:ℝ)/(m + t); let b := (L:ℝ)/(m + t)
  let D (z : Word t) : ℝ := if a + ε < est z then 1 else 0
  have h := (optimal P K L A B).1 D (fun z ↦ by dsimp [D]; split_ifs <;> norm_num)
  apply h.trans; unfold risk; apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ hA; apply sum_le_sum; intro x _
    change (if a + ε < est _ then 1 else 0 : ℝ) ≤ if ε < |est _ - a| then 1 else 0
    split_ifs <;> norm_num; linarith [le_abs_self (est ((split P x).1)-a)]
  · apply mul_le_mul_of_nonneg_left _ hB; apply sum_le_sum; intro x _
    change (1 - (if a + ε < est _ then 1 else 0) : ℝ) ≤ if ε < |est _ - b| then 1 else 0
    change a+2*ε < b at gap
    split_ifs <;> norm_num; linarith [neg_le_abs (est ((split P x).1)-b)]

end ProbabilityTheory.AdaptiveSliceTranscripts
