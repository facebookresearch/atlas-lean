/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Permutation
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finset.Dedup
import Mathlib.Tactic

/-!
# Stationarity of the whole recency order

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.48, p. 35, and the matrix evolution on pp. 36–37. Vadhan treats graph hitting
and random-walk matrix evolution. The stationary law of the weighted permutation process and its
verification are derived here, not statements of the regular-graph mixing bound.
-/

public section

namespace MathlibExt.Probability.RecencyOrder

open Finset

variable {A : Type*} [DecidableEq A] (p : A → ℝ)

/-- **Size-biased permutation mass.** For positive real request weights, multiply the
weight of each successive key divided by the total weight of that key and the remaining
suffix. The empty order has weight one. Normalization below sums over permutations of a
fixed duplicate-free finite list; the input key weights need not sum to one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–38 supplies finite-walk context only. This product for weighted recency orders is
derived here. -/
@[expose] noncomputable def prob : List A → ℝ
  | [] => 1
  | a :: s => p a / (p a + (s.map p).sum) * prob s

/-- **Move a requested key to the front.** On a finite duplicate-free list with decidable key
equality containing $a$, remove its old occurrence and prepend $a$. The filtering formula
also specifies the auxiliary update on partial lists used in the trajectory argument.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 36 describes row transitions, not this list update. -/
@[expose] def move (a : A) (s : List A) := a :: s.filter (· != a)

/-- **Finite state set.** For a finite reference list with decidable key equality, enumerate
all its permutations without duplicate states. A duplicate-free list of all keys thus gives
whole orders, not merely lists of requests already seen.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–36 supplies the finite state-space context; this permutation state space is
specified here. -/
@[expose] def orders (s : List A) := s.permutations'.toFinset

private lemma mem_orders {s t : List A} : t ∈ orders s ↔ t.Perm s := by simp [orders]
omit [DecidableEq A] in
private lemma nd {s : List A} (h : s.Nodup) : s.permutations'.Nodup :=
  (List.permutations_perm_permutations' s).nodup_iff.mp (List.nodup_permutations s h)
private lemma mapped {u v : List A} (e : u.Perm v) : orders u = orders v := by
  ext x; simp only [mem_orders]; exact ⟨fun h ↦ h.trans e, fun h ↦ h.trans e.symm⟩

omit [DecidableEq A] in
private lemma succInsert (a : A) (s y : List A) (h : y ∈ List.permutations'Aux a s) :
    y.Perm (a :: s) := by
  induction s generalizing y with
  | nil => simpa [List.permutations'Aux] using h
  | cons b s ih =>
    simp only [List.permutations'Aux, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨v, hv, rfl⟩
    · exact .refl _
    exact ((ih _ hv).cons b).trans (List.Perm.swap ..)

private lemma filterInsert (a : A) (s y : List A) (ha : a ∉ s) (h : y ∈ List.permutations'Aux a s) :
    y.filter (· != a) = s := by
  induction s generalizing y with
  | nil => simp [List.permutations'Aux] at h; simp [h]
  | cons b s ih =>
    simp only [List.mem_cons, not_or] at ha
    simp only [List.permutations'Aux, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨v, hv, rfl⟩
    · have e : (b::s).filter (· != a) = b::s := List.filter_eq_self.mpr (by
        intro x hx; simp only [bne_iff_ne, ne_eq]; intro he; subst x
        exact (List.mem_cons.mp hx).elim ha.1 ha.2)
      simpa using e
    · simp [Ne.symm ha.1, ih _ ha.2 hv]

omit [DecidableEq A] in
private lemma totalNonneg (hp : ∀ a, 0 < p a) (s : List A) : 0 ≤ (s.map p).sum := by
  induction s with | nil => simp | cons a s ih => simpa using add_nonneg (hp a).le ih

-- Sum the masses of all positions where the missing key could have been inserted.
omit [DecidableEq A] in
private lemma insertSum (hp : ∀ a, 0 < p a) (a : A) (s : List A) :
    ((List.permutations'Aux a s).map (prob p)).sum = prob p s := by
  induction s with
  | nil => simp [List.permutations'Aux, prob,(hp a).ne']
  | cons b s ih =>
    let z := (s.map p).sum
    have eq (y : List A) (hy : y ∈ List.permutations'Aux a s) :
        prob p (b::y) = (p b / (p b + (p a + z))) * prob p y := by
      rw [prob,((succInsert _ _ _ hy).map p).sum_eq]; rfl
    rw [List.permutations'Aux, List.map_cons, List.map_map, List.sum_cons]
    simp only [Function.comp_def]
    rw [List.map_congr_left (fun y hy ↦ eq y hy), List.sum_map_mul_left, ih]
    simp only [prob, List.map_cons, List.sum_cons]; change
      p a / (p a + (p b + z)) * (p b / (p b + z) * prob p s) +
        p b / (p b + (p a + z)) * prob p s = _
    have hz : 0 ≤ z := totalNonneg p hp s
    have h₁ := add_pos_of_pos_of_nonneg (hp b) hz; have h₂ := add_pos (hp a) h₁
    rw [show p b + (p a + z) = p a + (p b + z) by ring]; change _ = p b / (p b + z) * prob p s
    field_simp

private lemma flat {B D : Type*} (s : List B) (f : B → List D) (g : D → ℝ) :
    ((s.flatMap f).map g).sum = (s.map fun x ↦ ((f x).map g).sum).sum := by
  induction s with | nil => rfl | cons a s ih => simp [ih]

private lemma forget (hp : ∀ a, 0 < p a) (a : A) (s : List A) (h : (a::s).Nodup) (F : List A → ℝ) :
    (∑ y ∈ orders (a::s), prob p y * F (y.filter (· != a))) = ∑ y ∈ orders s, prob p y * F y := by
  rw [orders, List.sum_toFinset _ (nd h), orders, List.sum_toFinset _ (nd (s := s) h.tail)]
  rw [List.permutations', flat]; congr 1; apply List.map_congr_left; intro x hx
  have ha : a ∉ x := fun ha ↦
     (List.nodup_cons.mp h).1 ((List.mem_permutations'.mp hx).mem_iff.mp ha)
  have cut y hy := congrArg F (filterInsert a x y ha hy)
  rw [List.map_congr_left (fun y hy ↦ congrArg (prob p y * ·) (cut y hy)),
    List.sum_map_mul_right, insertSum p hp]

/-- **Normalization of the size-biased law.** For positive weights on keys with decidable
equality, all permutations of any duplicate-free finite list have strictly positive mass and
the masses sum to one, even if the list is empty. This is sampling without replacement, not
independent requests conditioned to be all different.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–38 gives the probability context; normalization here follows by summing all
predecessor insertion positions, not from a spectral result. -/
theorem normalized (hp : ∀ a, 0 < p a) (s : List A) (hs : s.Nodup) :
    (∀ y ∈ orders s, 0 < prob p y) ∧ ∑ y ∈ orders s, prob p y = 1 := by
  have pos (y : List A) : 0 < prob p y := by
    induction y with | nil => simp [prob] | cons a t ih =>
      exact mul_pos (div_pos (hp a) (add_pos_of_pos_of_nonneg (hp a) (totalNonneg p hp t))) ih
  refine ⟨fun y _ ↦ pos y, ?_⟩; induction s with
  | nil => simp [orders, List.permutations', prob]
  | cons a s ih => simpa using (forget p hp a s hs (fun _ ↦ 1)).trans (by simpa using ih hs.tail)

variable [Fintype A]

/-- **Request transition probability.** For finite keys with decidable equality and nonnegative
request weights summing to one, sum the probabilities of keys whose move-to-front update sends
$x$ to $y$. For a whole permutation each update is again a whole permutation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 36 uses the row-origin convention. This request-driven row matrix is constructed here.
-/
@[expose] noncomputable def transition (x y : List A) := ∑ a, if move a x = y then p a else 0

private lemma stays {x : List A} (hx : x ∈ orders (univ : Finset A).toList) (a : A) :
    move a x ∈ orders (univ : Finset A).toList := by
  have h := mem_orders.mp hx; have hn := h.nodup_iff.mpr univ.nodup_toList
  apply mem_orders.mpr; apply List.Perm.trans _ h
  rw [move, ← hn.erase_eq_filter]; exact (List.perm_cons_erase (h.mem_iff.mpr (by simp))).symm

/-- **Stationarity on whole permutations.** For a finite key type with decidable equality and
strictly positive request probabilities summing to one, each transition row on whole orders
sums to one and the size-biased mass vector is invariant. A request for the current first key
is allowed; invariance is not detailed balance.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–38 supplies finite row-walk context, not this stationary law. The proof sums all
insertion preimages of the specified new first key. -/
theorem stationary (hp : ∀ a, 0 < p a) (h1 : ∑ a, p a = 1) :
    let Q := orders (univ : Finset A).toList
    (∀ x ∈ Q, ∑ y ∈ Q, transition p x y = 1) ∧
    ∀ y ∈ Q, ∑ x ∈ Q, prob p x * transition p x y = prob p y := by
  intro Q; constructor
  · intro x hx; unfold transition; rw [sum_comm]; simp [stays hx, h1, Q]
  · intro y hy; have perm := mem_orders.mp hy
    cases y with
    | nil =>
      have empty : (univ : Finset A).toList = [] := (List.Perm.nil_eq perm).symm
      have hz : (univ : Finset A) = ∅ := by simpa using congrArg List.toFinset empty
      simp [hz] at h1
    | cons a s =>
      have eq x : transition p x (a::s) = (if x.filter (· != a) = s then p a else 0) := by
        rw [transition, sum_eq_single a]
        · simp [move]
        · intro b _ hb; simp [move, hb]
        · simp
      have all := (perm.map p).sum_eq
      rw [← List.sum_toFinset _ univ.nodup_toList, Finset.toList_toFinset, h1] at all
      have hn := perm.nodup_iff.mpr univ.nodup_toList
      have e := forget p hp a s hn (fun z ↦ if z = s then 1 else 0)
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq',
        ite_eq_left (mem_orders.mpr (.refl s))] at e
      change (∑ x ∈ orders _, prob p x * transition p x (a::s)) = _
      rw [← mapped perm]; simp_rw [eq, mul_ite, mul_zero]
      have pull x : (if x.filter (· != a) = s then prob p x * p a else 0) =
          (if x.filter (· != a) = s then prob p x else 0) * p a := by split_ifs <;> simp
      simp_rw [pull, ← sum_mul]; rw [e, prob]; simp only [List.map_cons, List.sum_cons] at all
      rw [all, div_one, mul_comm]

/-- **Play a request history.** For keys with decidable equality, give the finite history
newest first, so the tail is applied before the head. On a whole initial order this is a
trajectory of the request walk; starting at the empty list instead records only seen keys.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–36 provides walk context. The order convention and this deterministic history map
are specified here. -/
@[expose] def play : List A → List A → List A
  | [], x => x
  | a::r, x => move a (play r x)

omit [Fintype A] in
/-- **Exact unseen suffix.** With decidable key equality, for every finite newest-first
request history $r$ and initial order $x$, the final list consists of the seen-key recency
list followed by the initial list restricted to unrequested keys, in its original order.
Thus playing from an empty list is generally not a whole permutation before coverage.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 35 defines finite-time visiting events. The deterministic seen/unseen decomposition is
derived here for this walk. -/
theorem suffix (r x : List A) : play r x = play r [] ++ x.filter (fun a ↦ decide (a ∉ r)) := by
  induction r with
  | nil => simp [play]
  | cons a r ih =>
    rw [play, ih]; simp only [play, move, List.filter_append, List.filter_filter,
      decide_not, List.mem_cons, not_or, Bool.decide_and]
    congr 2

/-- **Finite-word expectation.** For finitely many keys with decidable equality, real weights
$p$, a length $n$, an initial list $x$ and an observable $F$, this is the weighted sum, over all
chronological words $w$ of $n$ keys, of $\prod_i p(w_i)$ times $F$ of `play` applied to the
reversed (newest-first) word and $x$. When the weights are nonnegative and sum to one, it is the
expectation of $F$ of the list reached from $x$ after $n$ independent requests drawn with
probabilities $p$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 p. 36 gives a row-walk interpretation; the independent request word law and recency update
used in this expectation are defined here. -/
@[expose] noncomputable def expect (n : ℕ) (x : List A) (F : List A → ℝ) : ℝ :=
  ∑ w : Fin n → A, (∏ i, p (w i)) * F (play (List.ofFn w).reverse x)

private lemma step (n : ℕ) (x : List A) (F : List A → ℝ) : expect p (n + 1) x F =
    ∑ a, p a * expect p n (move a x) F := by
  have append (r : List A) (a : A) : play (r ++ [a]) x = play r (move a x) := by
    induction r with | nil => rfl | cons k r ih => simp [play, ih]
  rw [expect, ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ A)).sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl; intro a _; rw [expect, mul_sum]; apply sum_congr rfl; intro w _
  change (∏ i, p (Fin.cons (α := fun _ ↦ A) a w i)) *
    F (play (List.ofFn (Fin.cons (α := fun _ ↦ A) a w)).reverse x) = _
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, List.ofFn_succ, List.reverse_cons,
    append, mul_assoc]

private lemma invariant (hp : ∀ a, 0 < p a) (h1 : ∑ a, p a = 1) (F : List A → ℝ) (n : ℕ) :
    let Q := orders (univ : Finset A).toList
    (∑ x ∈ Q, prob p x * expect p n x F) = ∑ x ∈ Q, prob p x * F x := by
  intro Q
  have one (g : List A → ℝ) : (∑ x ∈ Q, prob p x * ∑ a, p a * g (move a x)) =
      ∑ y ∈ Q, prob p y * g y := by
    have rep x (hx : x ∈ Q) : ∑ a, p a * g (move a x) = ∑ y ∈ Q, transition p x y * g y := by
      simp only [transition, sum_mul, ite_mul, zero_mul]; rw [sum_comm]; simp [Q, stays hx]
    calc _ = ∑ x ∈ Q, prob p x * ∑ y ∈ Q, transition p x y * g y :=
           sum_congr rfl fun x hx ↦ by rw [rep x hx]
         _ = _ := by simp only [mul_sum, ← mul_assoc]; rw [sum_comm]; simp_rw [← sum_mul];
                     exact sum_congr rfl fun y hy ↦ by rw [(stationary p hp h1).2 y hy]
  induction n with
  | zero => simp [expect, play]
  | succ n ih => simp_rw [step]; exact (one (fun x ↦ expect p n x F)).trans ih

private lemma missing (h1 : ∑ a, p a = 1) (a : A) (n : ℕ) :
    (∑ w : Fin n → A, if a ∉ List.ofFn w then ∏ i, p (w i) else 0) = (1 - p a) ^ n := by
  have e (w : Fin n → A) : (if a ∉ List.ofFn w then ∏ i, p (w i) else 0) =
      ∏ i, if w i ≠ a then p (w i) else 0 := by rw [Fintype.prod_ite_zero]; simp [List.mem_ofFn]
  simp_rw [e]; rw [← Fintype.prod_sum (fun (_ : Fin n) k ↦ if k ≠ a then p k else 0)]
  have eq : (∑ k, if k ≠ a then p k else 0) = 1 - p a := by
    have h := sum_erase_add univ p (mem_univ a); rw [h1] at h
    rw [← eq_sub_of_add_eq h, ← sum_filter]; congr 1; ext; simp [ne_comm]
  simp only [eq, prod_const, card_univ, Fintype.card_fin]

private lemma compare (hp : ∀ a, 0 < p a) (h1 : ∑ a, p a = 1) (n : ℕ) (x y : List A)
    (B : Finset (List A)) : let F (u : List A) : ℝ := if u ∈ B then 1 else 0
    |expect p n x F - expect p n y F| ≤ ∑ a, (1 - p a) ^ n := by
  intro F; let mass (w : Fin n → A) := ∏ i, p (w i)
  have nn w : 0 ≤ mass w := prod_nonneg fun i _ ↦ (hp _).le
  simp only [expect, ← sum_sub_distrib, ← mul_sub]; apply (abs_sum_le_sum_abs ..).trans
  calc _ ≤ ∑ w : Fin n → A, ∑ a, if a ∉ List.ofFn w then mass w else 0 := by
         apply sum_le_sum; intro w _; rw [abs_mul, abs_of_nonneg (nn w)]
         by_cases covered : ∀ a, a ∈ List.ofFn w
         · have same (u : List A) :
               play (List.ofFn w).reverse u = play (List.ofFn w).reverse [] := by
             rw [suffix]; simp [covered]
           simp [same x, same y, covered]
         · obtain ⟨a, ha⟩ := not_forall.mp covered
           have up : |F (play (List.ofFn w).reverse x) - F (play (List.ofFn w).reverse y)| ≤ 1 := by
             dsimp [F]; split_ifs <;> norm_num
           apply (mul_le_of_le_one_right (nn w) up).trans
           have e := single_le_sum (s := univ) (f := fun j ↦ if j ∉ List.ofFn w then mass w else 0)
             (fun j _ ↦ by split_ifs <;> first | exact nn w | exact le_rfl) (mem_univ a)
           simpa only [ite_eq_left ha] using e
       _ = _ := by rw [sum_comm]; simp only [mass, missing p h1]

/-- **Finite-horizon mixing for every terminal event.** On a finite key type with decidable
equality and positive request probabilities summing to one, let $x$ be any initial list (it may
be empty, partial or contain repeated keys) and $B$ any finite set of whole orders, that is,
permutations of all keys. Then the probability that the list after $n$ independent requests
with common law $p$ from $x$ lies in $B$ differs from its size-biased stationary mass, the
sum of `prob p y` over $y\in B$, by at
most $\sum_a(1-p_a)^n$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–38 discusses finite-time visitation and row transitions. This coupling bound and
its size-biased stationary target are proved here. -/
theorem mixing (hp : ∀ a, 0 < p a) (h1 : ∑ a, p a = 1) (n : ℕ) (x : List A)
    (B : Finset (List A)) (hB : B ⊆ orders (univ : Finset A).toList) :
    |expect p n x (fun u ↦ if u ∈ B then 1 else 0) - ∑ y ∈ B, prob p y| ≤ ∑ a, (1 - p a) ^ n := by
  let F (u : List A) : ℝ := if u ∈ B then 1 else 0; let Q := orders (univ : Finset A).toList
  have law := normalized p hp _ (univ : Finset A).nodup_toList
  have inv := invariant p hp h1 F n
  simp only [F, mul_ite, mul_one, mul_zero, sum_ite_mem, inter_eq_right.mpr hB] at inv
  rw [← inv]; change |expect p n x F - ∑ y ∈ Q, prob p y * expect p n y F| ≤ _
  have const : expect p n x F = ∑ y ∈ Q, prob p y * expect p n x F := by
    rw [← sum_mul, law.2, one_mul]
  conv_lhs => enter [1, 1]; rw [const]
  rw [← sum_sub_distrib]; simp_rw [← mul_sub]; apply (abs_sum_le_sum_abs ..).trans
  have bnd := sum_le_sum (s := Q) fun y hy ↦
    mul_le_mul_of_nonneg_left (compare p hp h1 n x y B) (law.1 y hy).le
  simp only [abs_mul]; have remove y (hy : y ∈ Q) := abs_of_nonneg (law.1 y hy).le
  have norm : ∑ y ∈ Q, prob p y = 1 := law.2
  simp only [← sum_mul, norm, one_mul] at bnd
  exact (sum_congr rfl (fun y hy ↦ congrArg (· * _) (remove y hy))).le.trans bnd

/-- **Convergence to the size-biased law.** On a finite key type with decidable equality and
positive request probabilities summing to one, let $x$ be any initial list (it may be empty,
partial or contain repeated keys) and $B$ any finite set of whole orders, that is, permutations
of all keys. Then, as $n\to\infty$, the probability that the list after $n$ independent
requests with common law $p$ from $x$ lies in $B$ tends to its size-biased stationary mass,
the sum of `prob p y` over $y\in B$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2 pp. 35–38 supplies walk context; this finite-key mixing limit follows here from the
vanishing unseen-key bound. -/
theorem limit (hp : ∀ a, 0 < p a) (h1 : ∑ a, p a = 1) (x : List A)
    (B : Finset (List A)) (hB : B ⊆ orders (univ : Finset A).toList) :
    Filter.Tendsto (fun n ↦ expect p n x (fun u ↦ if u ∈ B then 1 else 0)) Filter.atTop
      (nhds (∑ y ∈ B, prob p y)) := by
  have rate a := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (h1 ▸
    single_le_sum (fun i _ ↦ (hp i).le) (mem_univ a))) (sub_lt_self 1 (hp a))
  apply tendsto_iff_dist_tendsto_zero.mpr; simp only [Real.dist_eq]
  exact squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ mixing p hp h1 n x B hB)
    (by simpa using tendsto_finsetSum univ (fun i _ ↦ rate i))

end MathlibExt.Probability.RecencyOrder
