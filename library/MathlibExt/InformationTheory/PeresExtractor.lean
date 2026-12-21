/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.Distributions.Bernoulli
public import MathlibExt.Probability.IIDRepeatProbability
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation
import Mathlib.Data.Fintype.Vector
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Von Neumann and Peres extraction from independent biased bits

The von Neumann rule reads disjoint pairs. An unequal pair emits its second bit, an equal
pair emits nothing, and an unpaired final bit is ignored. Peres recursively uses both the
inequality flags and the bits from equal pairs. At every finite depth, conditioning on the
output length gives a uniform binary word. At each fixed depth the mean output per input bit
has a limit as the input block grows; these rates increase to the binary entropy in bits.

## References

* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of 16
August 2024, pp. 166–171: the pair rule, the Peres recursion from depth one, even-block fairness
(Lemma 9.5), and the rate recursion (9.1). The depth-zero convention and the all-block-length
convergence of expected rates are established here.
  <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
-/

@[expose] public section

namespace InformationTheory.CoinExtraction

open ProbabilityTheory Real Set Filter
open scoped ENNReal Topology

/-- **Peres pair streams.** In input order, record the second bit of each unequal pair, the
inequality flag of every pair, and the second bit of each equal pair. Ignore an unpaired final
bit.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §9.4. -/
def splitPairs : List Bool → List Bool × List Bool × List Bool
  | a :: b :: xs =>
    let (y, u, v) := splitPairs xs
    if a = b then (y, false :: u, b :: v) else (b :: y, true :: u, v)
  | _ => ([], [], [])

/-- **Finite-block Peres extractor.** Depth zero emits the empty word. At depth $t+1$ emit the
direct output, followed by the depth-$t$ outputs for the inequality flags and the equal-pair bits,
in that order.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of 16 August 2024, §9.4, p. 169, defines the recursion starting at depth one, with the direct,
flag and equal-pair outputs in that order. The empty output at depth zero is this definition’s
convention.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
def peres : ℕ → List Bool → List Bool
  | 0, _ => []
  | t + 1, xs =>
    let (y, u, v) := splitPairs xs
    y ++ peres t u ++ peres t v

/-- **Von Neumann extractor.** Read disjoint pairs; $01$ emits $1$, $10$ emits $0$, and
$00,11$ emit nothing. Ignore a trailing unpaired bit.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, Chapter 9, pp. 166–167. -/
def vonNeumann (xs : List Bool) : List Bool := (splitPairs xs).1

/-- **Depth one is the von Neumann rule.**

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §9.4. -/
@[simp] theorem peres_one_eq_vonNeumann (xs : List Bool) : peres 1 xs = vonNeumann xs := by
  obtain ⟨y, u, v, he⟩ : ∃ y u v, splitPairs xs = (y, u, v) := ⟨_, _, _, rfl⟩
  simp [peres, vonNeumann, he]

private theorem fst_pair (a b : Bool) (xs : List Bool) : (splitPairs (a :: b :: xs)).1 =
    if a = b then (splitPairs xs).1 else b :: (splitPairs xs).1 := by
  obtain ⟨y, u, v, he⟩ : ∃ y u v, splitPairs xs = (y, u, v) := ⟨_, _, _, rfl⟩
  by_cases h : a = b <;> simp [splitPairs, he, h]

/-- **Von Neumann prefix property.** If one input word is a prefix of another, its extracted
word is a prefix of the longer word’s output.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §§9.1 and 9.4. -/
theorem vonNeumann_prefix {xs ys : List Bool} (h : xs <+: ys) :
    vonNeumann xs <+: vonNeumann ys := by
  obtain ⟨zs, rfl⟩ := h
  simp only [vonNeumann]
  induction xs using splitPairs.induct with
  | case1 b xs y u v he ih => simpa only [List.cons_append, fst_pair, ite_true] using ih
  | case2 a b xs y u v he hab ih =>
    simp only [List.cons_append, fst_pair, ite_eq_right hab, List.cons_prefix_cons, true_and]
    exact ih
  | case3 xs h =>
    cases xs with
    | nil => exact List.nil_prefix
    | cons a xs => cases xs with
      | nil => exact List.nil_prefix
      | cons b xs => exact (h a b xs rfl).elim

/-! ### Fairness conditional on the entire output length -/

private abbrev W := List Bool

private def remBit : W → W
  | _ :: _ :: xs => remBit xs
  | xs => xs

private def joinPairs : W → W → W → W → W
  | _, [], _, r => r
  | b :: y, true :: u, v, r => (!b) :: b :: joinPairs y u v r
  | y, false :: u, b :: v, r => b :: b :: joinPairs y u v r
  | _, _, _, r => r

private theorem join_spec (y u v r : W) (h₁ : y.length = u.count true)
    (h₀ : v.length = u.count false) (hr : r.length ≤ 1) :
    let xs := joinPairs y u v r
    splitPairs xs = (y, u, v) ∧ remBit xs = r ∧
      (∀ b, xs.count b = u.count true + 2 * v.count b + r.count b) := by
  induction u generalizing y v with
  | nil =>
    simp_all only [List.count_nil, List.length_eq_zero_iff]
    subst y; subst v
    cases r with
    | nil => simp [joinPairs, remBit, splitPairs]
    | cons b r =>
      cases r <;> simp_all [joinPairs, remBit, splitPairs]
  | cons flag u ih =>
    cases flag with
    | false =>
      cases v with
      | nil => simp at h₀
      | cons b v =>
        have e1 : y.length = u.count true := by simpa [List.count_cons] using h₁
        have e0 : v.length = u.count false := by simpa using h₀
        obtain ⟨hs, hrem, hc⟩ := ih y v e1 e0
        cases b <;> simp [joinPairs, splitPairs, hs, remBit, hrem, List.count_cons, hc] <;> omega
    | true =>
      cases y with
      | nil => simp at h₁
      | cons b y =>
        have e1 : y.length = u.count true := by simpa using h₁
        have e0 : v.length = u.count false := by simpa [List.count_cons] using h₀
        obtain ⟨hs, hrem, hc⟩ := ih y v e1 e0
        cases b <;> simp [joinPairs, splitPairs, hs, remBit, hrem, List.count_cons, hc] <;> omega

private theorem parse_spec (xs : W) :
    let (y, u, v) := splitPairs xs
    y.length = u.count true ∧ v.length = u.count false ∧ (remBit xs).length ≤ 1 ∧
      joinPairs y u v (remBit xs) = xs := by
  induction xs using splitPairs.induct with
  | case1 b xs y u v he ih =>
    rw [he] at ih
    obtain ⟨hy, hv, hr, hj⟩ := ih
    cases b <;> simp [splitPairs, he, remBit, hy, hv, hr, joinPairs, hj]
  | case2 a b xs y u v he hne ih =>
    rw [he] at ih
    obtain ⟨hy, hv, hr, hj⟩ := ih
    cases a <;> cases b <;> simp_all [splitPairs, remBit, joinPairs]
  | case3 xs h =>
    cases xs with
    | nil => decide
    | cons a xs =>
      cases xs with
      | nil => simp [splitPairs, remBit, joinPairs]
      | cons b xs => exact (h a b xs rfl).elim

private def flip : W → W → W
  | a :: m, b :: x => (a ^^ b) :: flip m x
  | _, x => x

private theorem flip_len (m x : W) : (flip m x).length = x.length := by
  induction m generalizing x with
  | nil => rfl
  | cons a m ih => cases x <;> simp [flip, ih]

private theorem flip_twice (m x : W) : flip m (flip m x) = x := by
  induction m generalizing x with
  | nil => rfl
  | cons a m ih => cases x with
    | nil => rfl
    | cons b x => cases a <;> cases b <;> simp [flip, ih]

private theorem flip_append (m x y : W) :
    flip m (x ++ y) = flip m x ++ flip (m.drop x.length) y := by
  induction x generalizing m with
  | nil => cases m <;> rfl
  | cons a x ih => cases m <;> simp [flip, ih]

private theorem exists_flip (a b : W) (h : a.length = b.length) : ∃ m, flip m a = b := by
  induction a generalizing b with
  | nil => cases b with
    | nil => exact ⟨[], rfl⟩
    | cons b bs => simp at h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      obtain ⟨m, hm⟩ := ih b (by simpa using h)
      exact ⟨(x ^^ y) :: m, by cases x <;> cases y <;> simp [flip, hm]⟩

-- Lift an output XOR mask through the direct, inequality-flag and equal-pair streams.
-- The lengths of the first two outputs determine where to split the mask.
private def liftMask : ℕ → W → W → W
  | 0, _, xs => xs
  | t + 1, m, xs =>
    let (y, u, v) := splitPairs xs
    joinPairs (flip m y) (liftMask t (m.drop y.length) u)
      (liftMask t (m.drop (y.length + (peres t u).length)) v) (remBit xs)

private theorem lift_spec (t : ℕ) (m xs : W) :
    (liftMask t m xs).Perm xs ∧ peres t (liftMask t m xs) = flip m (peres t xs) ∧
      liftMask t m (liftMask t m xs) = xs := by
  induction t generalizing m xs with
  | zero => cases m <;> simp [liftMask, peres, flip]
  | succ t ih =>
    obtain ⟨y, u, v, he⟩ : ∃ y u v, splitPairs xs = (y, u, v) :=
      ⟨(splitPairs xs).1, (splitPairs xs).2.1, (splitPairs xs).2.2, rfl⟩
    have hp := parse_spec xs
    rw [he] at hp
    obtain ⟨hy, hv, hr, hj⟩ := hp
    let mu := m.drop y.length
    let mv := m.drop (y.length + (peres t u).length)
    let U := liftMask t mu u
    let V := liftMask t mv v
    obtain ⟨pu, ou, iu⟩ := ih mu u
    obtain ⟨pv, ov, iv⟩ := ih mv v
    have js := join_spec (flip m y) U V (remBit xs)
      (by rw [flip_len, hy, ← pu.count_eq true])
      (by rw [show V.length = v.length from pv.length_eq, hv, ← pu.count_eq false]) hr
    obtain ⟨hs, hrem, hc⟩ := js
    have j0 := (join_spec y u v (remBit xs) hy hv hr).2.2
    rw [hj] at j0
    have hdef : liftMask (t + 1) m xs = joinPairs (flip m y) U V (remBit xs) := by
      simp only [liftMask, he, U, V, mu, mv]
    rw [hdef]
    refine ⟨List.perm_iff_count.mpr (fun b ↦ ?_), ?_, ?_⟩
    · rw [hc, j0 b, show U.count true = _ from pu.count_eq true,
        show V.count b = _ from pv.count_eq b]
    · simp only [peres, hs, he, show peres t U = _ from ou, show peres t V = _ from ov,
        flip_append, List.length_append, mu, mv]
    · rw [liftMask, hs]
      simp only [hrem, flip_len, flip_twice, show peres t U = _ from ou]
      change joinPairs y (liftMask t mu U) (liftMask t mv V) (remBit xs) = xs
      rw [show liftMask t mu U = _ from iu, show liftMask t mv V = _ from iv, hj]

private def maskEquiv (t n : ℕ) (m : W) : Equiv.Perm (List.Vector Bool n) where
  toFun x := ⟨liftMask t m x.val, (lift_spec t m x.val).1.length_eq.trans x.property⟩
  invFun x := ⟨liftMask t m x.val, (lift_spec t m x.val).1.length_eq.trans x.property⟩
  left_inv x := Subtype.ext (lift_spec t m x.val).2.2
  right_inv x := Subtype.ext (lift_spec t m x.val).2.2

private theorem mask_output_iff {t n : ℕ} (m : W) (x : List.Vector Bool n) (a : W) :
    peres t x.val = a ↔ peres t ((maskEquiv t n m) x).val = flip m a := by
  change _ ↔ peres t (liftMask t m x.val) = _
  rw [(lift_spec t m x.val).2.1]
  exact (Function.Involutive.injective (flip_twice m)).eq_iff.symm

private theorem peres_map_apply_eq_of_length_eq {n : ℕ} (p : PMF (List.Vector Bool n))
    (hex : ∀ x y : List.Vector Bool n, x.val.Perm y.val → p x = p y)
    (t : ℕ) (a b : List Bool) (hab : a.length = b.length) :
    (p.map (fun x ↦ peres t x.val)) a = (p.map (fun x ↦ peres t x.val)) b := by
  classical
  obtain ⟨m, rfl⟩ := exists_flip a b hab
  simp only [PMF.map_apply]
  conv_rhs => rw [← (maskEquiv t n m).tsum_eq]
  apply tsum_congr
  intro x
  have hmass : p ((maskEquiv t n m) x) = p x := hex _ _ (lift_spec t m x.val).1
  have hi := mask_output_iff (t := t) m x a
  by_cases h : peres t x.val = a
  · rw [ite_eq_left h.symm, ite_eq_left (hi.mp h).symm, hmass]
  · rw [ite_eq_right (Ne.symm h), ite_eq_right (Ne.symm (mt hi.mpr h))]

open scoped ENNReal

private theorem peres_map_apply_eq_length_mass_div {n : ℕ} (p : PMF (List.Vector Bool n))
    (hex : ∀ x y : List.Vector Bool n, x.val.Perm y.val → p x = p y)
    (t : ℕ) (a : List Bool) :
    let q := p.map (fun x ↦ peres t x.val)
    q a = (q.map List.length) a.length / (2 : ℝ≥0∞) ^ a.length := by
  classical
  intro q
  let k := a.length
  have equal (v : List.Vector Bool k) : q v.val = q a :=
    peres_map_apply_eq_of_length_eq p hex t _ _ v.property
  have hc : Fintype.card (List.Vector Bool k) = 2 ^ k := by
    rw [Fintype.card_congr (Equiv.vectorEquivFin _ _), Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
  have hm : (q.map List.length) k = q a * 2 ^ k := by
    calc (q.map List.length) k = ∑' v : List.Vector Bool k, q v.val := by
           rw [PMF.map_apply]
           refine Eq.trans ?_ (tsum_subtype {x : List Bool | x.length = k} (⇑q)).symm
           exact tsum_congr fun x ↦ by simp [Set.indicator_apply, eq_comm]
         _ = ∑ v : List.Vector Bool k, q a := by
           rw [tsum_fintype]; exact Finset.sum_congr rfl fun v _ ↦ equal v
         _ = q a * 2 ^ k := by simp [hc, nsmul_eq_mul, mul_comm]
  change q a = (q.map List.length) k / 2 ^ k
  rw [hm, ENNReal.mul_div_cancel_right (by positivity) (by finiteness)]

/-- **Fair output conditional on length.** For an exchangeable input word of length $n$,
condition on an attainable output length $k$. At every depth $t$, each of the $2^k$ words of
length $k$ has conditional probability $2^{-k}$.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §9.4, Lemma 9.5, for even input length; the
odd-length case, discarding the final unpaired bit, is proved here. -/
theorem peres_conditional_uniform {n : ℕ} (p : PMF (List.Vector Bool n))
    (hex : ∀ x y : List.Vector Bool n, x.val.Perm y.val → p x = p y) (t k : ℕ) :
    let q := p.map (fun x ↦ peres t x.val)
    let E := {x : List Bool | x.length = k}
    ∀ (hE : ∃ x ∈ E, x ∈ q.support) (a : List Bool), a.length = k →
      (q.filter E hE) a = ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  classical
  intro q E hE a ha
  have hsum : (∑' x, E.indicator (⇑q) x) = (q.map List.length) k := by
    rw [PMF.map_apply]
    exact tsum_congr fun x ↦ by simp [E, Set.indicator_apply, eq_comm]
  have hk : (q.map List.length) k ≠ 0 := by
    obtain ⟨x, hx, hpos⟩ := hE
    apply ((q.map List.length).mem_support_iff _).mp
    exact (q.support_map List.length) ▸ ⟨x, hpos, hx⟩
  have heq := peres_map_apply_eq_length_mass_div p hex t a
  change q a = _ at heq
  rw [ha] at heq
  rw [PMF.filter_apply, Set.indicator_of_mem (show a ∈ E from ha), hsum, heq,
    div_eq_mul_inv, mul_right_comm,
    ENNReal.mul_inv_cancel hk ((q.map List.length).apply_ne_top _), one_mul]

private noncomputable def iidVector {X : Type*} [Fintype X] (p : PMF X) (n : ℕ) :
    PMF (List.Vector X n) :=
  (p.iidTuple n).map (Equiv.vectorEquivFin X n).symm

private theorem iidVector_map_val {X : Type*} [Fintype X] (p : PMF X) (n : ℕ) :
    (iidVector p n).map List.Vector.toList = (p.iidTuple n).map List.ofFn := by
  rw [iidVector, PMF.map_comp]
  congr 1
  funext x
  exact List.Vector.toList_ofFn x

private theorem iidVector_apply {X : Type*} [Fintype X] (p : PMF X) (n : ℕ) (v : List.Vector X n) :
    iidVector p n v = (v.val.map p).prod := by
  classical
  let e := Equiv.vectorEquivFin X n
  have hm : iidVector p n v = (p.iidTuple n) (e v) := by
    rw [iidVector, PMF.map_apply]
    have he (x : Fin n → X) : v = e.symm x ↔ e v = x := e.eq_symm_apply
    simp only [show (Equiv.vectorEquivFin X n) = e from rfl, he, tsum_ite_eq']
  rw [hm, PMF.iidTuple_apply, ← Fin.prod_ofFn]
  change (List.ofFn ((⇑p) ∘ e v)).prod = (v.toList.map p).prod
  rw [← List.map_ofFn]
  have h : List.ofFn (e v) = v.toList := by
    rw [← List.Vector.toList_ofFn]
    exact congrArg List.Vector.toList (e.symm_apply_apply v)
  rw [h]

private theorem iidVector_exchangeable {X : Type*} [Fintype X] (p : PMF X) (n : ℕ)
    (x y : List.Vector X n) (h : x.val.Perm y.val) : iidVector p n x = iidVector p n y := by
  rw [iidVector_apply, iidVector_apply]
  exact (h.map p).prod_eq

private theorem iid_output_law (p : PMF Bool) (n t : ℕ) :
    (iidVector p n).map (fun x ↦ peres t x.val) =
      (p.iidTuple n).map (fun x ↦ peres t (List.ofFn x)) := by
  change (iidVector p n).map (peres t ∘ List.Vector.toList) =
    (p.iidTuple n).map (peres t ∘ List.ofFn)
  rw [← PMF.map_comp List.Vector.toList (iidVector p n), iidVector_map_val, PMF.map_comp]

/-- **Fair extraction from independent bits.** For $n$ iid input bits with any common law,
conditional on an attainable length $k$, the entire depth-$t$ output word is uniform on the
$2^k$ possibilities.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §9.4, Lemma 9.5, for even input length; the
odd-length case, discarding the final unpaired bit, is proved here. -/
theorem peres_iid_conditional_uniform (p : PMF Bool) (n t k : ℕ) :
    let q := (p.iidTuple n).map (fun x ↦ peres t (List.ofFn x))
    let E := {a : List Bool | a.length = k}
    ∀ (hE : ∃ a ∈ E, a ∈ q.support) (a : List Bool), a.length = k →
      (q.filter E hE) a = ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  simpa only [iid_output_law] using peres_conditional_uniform
    (iidVector p n) (iidVector_exchangeable p n) t k

noncomputable section

/-! ### Analysis of the rate recursion -/

private def entropyBits (p : ℝ) := binEntropy p / log 2

private def rateStep (f : ℝ → ℝ) (p : ℝ) : ℝ :=
  p * (1 - p) + f (2 * p * (1 - p)) / 2 +
    (p ^ 2 + (1 - p) ^ 2) / 2 * f (p ^ 2 / (p ^ 2 + (1 - p) ^ 2))

private def rate : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 0
  | t + 1 => rateStep (rate t)

private lemma denom_pos (p : ℝ) : 0 < p ^ 2 + (1 - p) ^ 2 := by
  nlinarith [sq_nonneg (p - 1 / 2)]

private lemma children_mem {p : ℝ} (hp : p ∈ Icc 0 1) :
    2 * p * (1 - p) ∈ Icc 0 1 ∧ p ^ 2 / (p ^ 2 + (1 - p) ^ 2) ∈ Icc 0 1 := by
  obtain ⟨h₀, h₁⟩ := hp
  exact ⟨⟨by positivity, by nlinarith [denom_pos p]⟩,
    div_nonneg (sq_nonneg _) (denom_pos p).le,
    (div_le_one (denom_pos p)).2 (by nlinarith [sq_nonneg (1 - p)])⟩

private theorem rateStep_entropyBits {p : ℝ} (hp : p ∈ Icc 0 1) :
    rateStep entropyBits p = entropyBits p := by
  obtain ⟨h₀, h₁⟩ := hp
  rcases h₀.eq_or_lt with rfl | h₀
  · norm_num [rateStep, entropyBits]
  rcases h₁.eq_or_lt with rfl | h₁
  · norm_num [rateStep, entropyBits]
  have hq := sub_pos.mpr h₁
  have hd := (denom_pos p).ne'
  have hA : 1 - 2 * p * (1 - p) = p ^ 2 + (1 - p) ^ 2 := by ring
  have hB : 1 - p ^ 2 / (p ^ 2 + (1 - p) ^ 2) = (1 - p) ^ 2 / (p ^ 2 + (1 - p) ^ 2) := by
    field_simp; ring
  simp only [rateStep, entropyBits, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    negMulLog_def, hA, hB, log_mul (by positivity : (2 : ℝ) * p ≠ 0) hq.ne',
    log_mul (by norm_num : (2 : ℝ) ≠ 0) h₀.ne', log_div (pow_ne_zero 2 h₀.ne') hd,
    log_div (pow_ne_zero 2 hq.ne') hd, log_pow]
  field_simp [hd, (log_pos one_lt_two).ne']; ring

private lemma step_mono {f g : ℝ → ℝ} (h : ∀ x ∈ Icc 0 1, f x ≤ g x) {p : ℝ}
    (hp : p ∈ Icc 0 1) : rateStep f p ≤ rateStep g p := by
  obtain ⟨ha, hb⟩ := children_mem hp
  unfold rateStep
  gcongr <;> first | exact h _ ha | exact h _ hb

private theorem monotone_rate {p : ℝ} (hp : p ∈ Icc 0 1) : Monotone (fun t ↦ rate t p) := by
  apply monotone_nat_of_le_succ; intro t
  induction t generalizing p with
  | zero => simpa [rate, rateStep] using mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
  | succ t ih => exact step_mono (fun x hx ↦ ih hx) hp

private lemma rate_le {p : ℝ} (hp : p ∈ Icc 0 1) (t : ℕ) : rate t p ≤ entropyBits p := by
  induction t generalizing p with
  | zero => exact div_nonneg (binEntropy_nonneg hp.1 hp.2) (log_pos one_lt_two).le
  | succ t ih => exact (step_mono (fun x hx ↦ ih hx) hp).trans_eq (rateStep_entropyBits hp)

private lemma rate_continuous (t : ℕ) : Continuous (rate t) := by
  induction t with
  | zero => exact continuous_const
  | succ t ih => unfold rate rateStep; fun_prop (disch := exact fun x ↦ (denom_pos x).ne')

-- The upper semicontinuous limiting entropy gap has a maximum on the unit interval.
-- Both endpoints have gap zero; at an interior maximum the two recursive weights sum to < 1.
private theorem tendsto_rate {p : ℝ} (hp : p ∈ Icc 0 1) :
    Tendsto (fun t ↦ rate t p) atTop (𝓝 (entropyBits p)) := by
  let g (t : ℕ) (x : ℝ) := entropyBits x - rate t x
  let G (x : ℝ) := ⨅ t, g t x
  have hbd x (hx : x ∈ Icc 0 1) : BddBelow (range fun t ↦ g t x) :=
    ⟨0, forall_mem_range.mpr fun t ↦ sub_nonneg.mpr (rate_le hx t)⟩
  have hlim x (hx : x ∈ Icc 0 1) : Tendsto (fun t ↦ g t x) atTop (𝓝 (G x)) :=
    tendsto_atTop_ciInf (fun _ _ h ↦ sub_le_sub_left (monotone_rate hx h) _) (hbd x hx)
  have hnn x (hx : x ∈ Icc 0 1) : 0 ≤ G x := le_ciInf fun t ↦ sub_nonneg.mpr (rate_le hx t)
  have hupper x (hx : x ∈ Icc 0 1) : G x ≤ entropyBits x := by
    simpa [g, rate] using (ciInf_le (hbd x hx) 0)
  have hsc : UpperSemicontinuousOn G (Icc 0 1) := by
    refine upperSemicontinuousOn_ciInf hbd fun t ↦ ?_
    exact ContinuousOn.upperSemicontinuousOn <|
      ((binEntropy_continuous.div_const _).sub (rate_continuous t)).continuousOn
  obtain ⟨a, ha, hmax⟩ := hsc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) isCompact_Icc
  suffices h : G a ≤ 0 by
    have hzero := le_antisymm ((isMaxOn_iff.mp hmax) p hp |>.trans h) (hnn p hp)
    simpa [g, hzero] using (tendsto_const_nhds (x := entropyBits p)).sub (hlim p hp)
  by_contra! hpos
  have hH := hpos.trans_le (hupper a ha)
  have ha₀ : 0 < a := ha.1.lt_of_ne fun he ↦ by simp [← he, entropyBits] at hH
  have ha₁ : a < 1 := ha.2.lt_of_ne fun he ↦ by simp [he, entropyBits] at hH
  let z := 2 * a * (1 - a)
  let d := a ^ 2 + (1 - a) ^ 2
  let y := a ^ 2 / d
  have hc := children_mem ha
  have hrec (t : ℕ) : g (t + 1) a = g t z / 2 + d / 2 * g t y := by
    change entropyBits a - rateStep (rate t) a = _
    rw [← rateStep_entropyBits ha]; unfold rateStep g z y d; ring
  have heq : G a = G z / 2 + d / 2 * G y := by
    apply tendsto_nhds_unique ((hlim a ha).comp (tendsto_add_atTop_nat 1))
    exact (((hlim z hc.1).div_const 2).add ((hlim y hc.2).const_mul (d / 2))).congr
      fun t ↦ (hrec t).symm
  have hmZ := isMaxOn_iff.mp hmax z hc.1
  have hmY := isMaxOn_iff.mp hmax y hc.2
  have hlt : d < 1 := by dsimp [d]; nlinarith [mul_pos ha₀ (sub_pos.mpr ha₁)]
  nlinarith [mul_le_mul_of_nonneg_left hmY (show 0 ≤ d / 2 by dsimp [d]; positivity),
    mul_pos (sub_pos.mpr hlt) hpos]

/-! ### Expected output length for finite independent inputs -/

open Finset

private def iidExpectation (p : ℝ) : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n + 1, f => iidExpectation p n (fun xs ↦ (1 - p) * f (false :: xs) + p * f (true :: xs))

private theorem iidExpectation_eq_expect (p : unitInterval) (n : ℕ) (f : List Bool → ℝ) :
    iidExpectation p n f = ((bernoulliMeasure true false p).toPMF.iidTuple n).expect
      (fun x ↦ f (List.ofFn x)) := by
  let b := (bernoulliMeasure true false p).toPMF
  have hT : (b true).toReal = p := by
    change (bernoulliMeasure true false p).real {true} = _
    simp
  have hF : (b false).toReal = 1 - (p : ℝ) := by
    change (bernoulliMeasure true false p).real {false} = _
    simp
  change _ = (b.iidTuple n).expect _
  simp only [PMF.expect_eq_sum, PMF.iidTuple_apply, ENNReal.toReal_prod]
  induction n generalizing f with
  | zero => simp [iidExpectation]
  | succ n ih =>
    let g (x : Fin (n + 1) → Bool) := (∏ i, (b (x i)).toReal) * f (List.ofFn x)
    change _ = ∑ x, g x
    rw [iidExpectation, ih, ← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Bool)).sum_comp g]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro x _
    simp only [g, Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      List.ofFn_succ, hT, hF]
    ring

private abbrev E := iidExpectation

private lemma e_const (p a : ℝ) (n : ℕ) : E p n (fun _ ↦ a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [E, iidExpectation, show (1 - p) * a + p * a = a by ring] using ih

private lemma e_lin (p : ℝ) (n : ℕ) (a b : ℝ) (f g : List Bool → ℝ) :
    E p n (fun x ↦ a * f x + b * g x) = a * E p n f + b * E p n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [E, iidExpectation]
    rw [← ih]; congr 1; funext xs; ring

private def binomialAverage (s : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | m + 1, f => binomialAverage s m (fun k ↦ (1 - s) * f k + s * f (k + 1))

private abbrev q (p : ℝ) := 2 * p * (1 - p)
private abbrev s (p : ℝ) := p ^ 2 + (1 - p) ^ 2
private abbrev z (p : ℝ) := p ^ 2 / s p
private lemma spos (p : ℝ) : 0 < s p := denom_pos p

private abbrev yLen (xs : List Bool) : ℝ := (splitPairs xs).1.length
private abbrev flags (xs : List Bool) := (splitPairs xs).2.1
private abbrev equalBits (xs : List Bool) := (splitPairs xs).2.2

private lemma pairForm (a b : Bool) (xs : List Bool) : splitPairs (a :: b :: xs) =
    if a = b then ((splitPairs xs).1, false :: flags xs, b :: equalBits xs)
    else (b :: (splitPairs xs).1, true :: flags xs, equalBits xs) := by
  rcases h : splitPairs xs with ⟨y, u, v⟩
  split <;> simp_all [splitPairs, flags, equalBits]

private lemma e_pair (p : ℝ) (m r : ℕ) (f : List Bool → ℝ) :
    E p (2 * (m + 1) + r) f = E p (2 * m + r) (fun xs ↦
      (1 - p) * ((1 - p) * f (false :: false :: xs) + p * f (true :: false :: xs)) +
      p * ((1 - p) * f (false :: true :: xs) + p * f (true :: true :: xs))) := by
  rw [show 2 * (m + 1) + r = (2 * m + r) + 1 + 1 by omega]; rfl

private lemma e_y (p : ℝ) (m r : ℕ) (hr : r ≤ 1) : E p (2 * m + r) yLen = m * q p := by
  induction m with
  | zero => interval_cases r <;> simp [E, iidExpectation, yLen, splitPairs]
  | succ m ih =>
    rw [e_pair]
    have h (xs) :
        (1 - p) * ((1 - p) * yLen (false :: false :: xs) + p * yLen (true :: false :: xs)) +
          p * ((1 - p) * yLen (false :: true :: xs) + p * yLen (true :: true :: xs)) =
        1 * yLen xs + q p * 1 := by
      simp [yLen, pairForm, q]; ring
    simp_rw [h]; rw [e_lin, e_const, ih, Nat.cast_succ]; ring

private lemma e_u (p : ℝ) (m r : ℕ) (hr : r ≤ 1) (f : List Bool → ℝ) :
    E p (2 * m + r) (fun xs ↦ f (flags xs)) = E (q p) m f := by
  induction m generalizing f with
  | zero => interval_cases r <;> simp [E, iidExpectation, flags, splitPairs]; ring
  | succ m ih =>
    rw [e_pair]
    change _ = E (q p) m (fun xs ↦ (1 - q p) * f (false :: xs) + q p * f (true :: xs))
    rw [← ih]; congr 1; funext xs; simp [flags, pairForm, q]; ring

private lemma e_v (p : ℝ) (m r : ℕ) (hr : r ≤ 1) (f : List Bool → ℝ) :
    E p (2 * m + r) (fun xs ↦ f (equalBits xs)) =
      binomialAverage (s p) m (fun k ↦ E (z p) k f) := by
  induction m generalizing f with
  | zero =>
    interval_cases r <;> simp [E, iidExpectation, binomialAverage, equalBits, splitPairs]; ring
  | succ m ih =>
    rw [e_pair, binomialAverage]
    let g (xs : List Bool) := (1 - z p) * f (false :: xs) + z p * f (true :: xs)
    calc
      _ = E p (2 * m + r) (fun xs ↦ (1 - s p) * f (equalBits xs) + s p * g (equalBits xs)) := by
        congr 1; funext xs
        simp only [equalBits, pairForm, Bool.false_eq_true, Bool.true_eq_false,
          ite_false, ite_true, g]
        dsimp only [z, s]; field_simp [(spos p).ne']; ring
      _ = _ := by
        rw [ih (fun xs ↦ (1 - s p) * f xs + s p * g xs)]
        congr 1; funext k; exact e_lin _ k _ _ f g

private def expectedLength (t : ℕ) (p : ℝ) (n : ℕ) := E p n (fun xs ↦ (peres t xs).length)

-- Among m pairs, all m flags recurse, but only the random number of equal pairs
-- contributes to the last recursive call. The trailing unpaired bit does not enter.
private theorem expectedLength_pairs (t : ℕ) (p : ℝ) (m r : ℕ) (hr : r ≤ 1) :
    expectedLength (t + 1) p (2 * m + r) = m * q p + expectedLength t (q p) m +
      binomialAverage (s p) m (fun k ↦ expectedLength t (z p) k) := by
  have h (xs : List Bool) : ((peres (t + 1) xs).length : ℝ) =
      1 * (1 * yLen xs + 1 * ((peres t (flags xs)).length : ℝ)) +
        1 * ((peres t (equalBits xs)).length : ℝ) := by
    simp [peres, yLen, flags, equalBits, add_assoc]
  unfold expectedLength; simp_rw [h]
  rw [e_lin, e_lin, e_y p m r hr, e_u p m r hr (fun xs ↦ ((peres t xs).length : ℝ)),
    e_v p m r hr (fun xs ↦ ((peres t xs).length : ℝ))]; ring

private lemma branch_mem (p : ℝ) (hp : p ∈ Set.Icc 0 1) :
    q p ∈ Set.Icc 0 1 ∧ s p ∈ Set.Icc 0 1 ∧ z p ∈ Set.Icc 0 1 := by
  obtain ⟨hq, hz⟩ := children_mem hp
  refine ⟨hq, ⟨(spos p).le, ?_⟩, hz⟩
  linarith [hq.1, show q p + s p = 1 by dsimp [q, s]; ring]

private lemma rate_mem (t : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) : rate t p ∈ Set.Icc 0 1 := by
  induction t generalizing p with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ t ih =>
    obtain ⟨hq, hs, hz⟩ := branch_mem p hp
    have hu := ih _ hq
    have hv := ih _ hz
    have hqs : q p + s p = 1 := by dsimp [q, s]; ring
    change 0 ≤ p * (1 - p) + rate t (q p) / 2 + s p / 2 * rate t (z p) ∧ _
    constructor
    · nlinarith [hq.1, hu.1, mul_nonneg hs.1 hv.1, (rfl : q p = 2 * p * (1 - p))]
    · change p * (1 - p) + rate t (q p) / 2 + s p / 2 * rate t (z p) ≤ 1
      nlinarith [hu.2, mul_le_mul_of_nonneg_left hv.2 hs.1, (rfl : q p = 2 * p * (1 - p))]

private lemma bin_sandwich (s : ℝ) (hs : s ∈ Set.Icc 0 1) (a : ℝ) (m : ℕ)
    (f : ℕ → ℝ) (b c : ℝ) (h : ∀ k : ℕ, k * a + b ≤ f k ∧ f k ≤ k * a + c) :
    (m : ℝ) * s * a + b ≤ binomialAverage s m f ∧ binomialAverage s m f ≤ (m : ℝ) * s * a + c := by
  induction m generalizing b c f with
  | zero => simpa [binomialAverage] using h 0
  | succ m ih =>
    let g (k : ℕ) := (1 - s) * f k + s * f (k + 1)
    have hg (k : ℕ) : k * a + (b + s * a) ≤ g k ∧ g k ≤ k * a + (c + s * a) := by
      obtain ⟨h₁, h₂⟩ := h k; obtain ⟨h₃, h₄⟩ := h (k + 1)
      rw [Nat.cast_succ] at h₃ h₄
      dsimp [g]; constructor
      · nlinarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hs.2),
          mul_le_mul_of_nonneg_left h₃ hs.1]
      · nlinarith [mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hs.2),
          mul_le_mul_of_nonneg_left h₄ hs.1]
    obtain ⟨hl, hu⟩ := ih g _ _ hg
    change _ ≤ binomialAverage s m g ∧ binomialAverage s m g ≤ _
    rw [Nat.cast_succ]; constructor <;> linarith

-- Uniform in block length and bias: at most one unpaired input is lost at each node.
private theorem expectedLength_bounds (t : ℕ) (p : ℝ) (hp : p ∈ Set.Icc 0 1) (n : ℕ) :
    n * rate t p - 3 ^ t ≤ expectedLength t p n ∧ expectedLength t p n ≤ n * rate t p := by
  induction t generalizing p n with
  | zero => simp [expectedLength, peres, rate, e_const]
  | succ t ih =>
    let m := n / 2; let r := n % 2
    have hn : 2 * m + r = n := Nat.div_add_mod n 2
    have hr : r ≤ 1 := by dsimp [r]; omega
    have hrr : (r : ℝ) ≤ 1 := by exact_mod_cast hr
    obtain ⟨hq, hs, hz⟩ := branch_mem p hp
    obtain ⟨hl, hu⟩ := ih (q p) hq m
    have hv := bin_sandwich (s p) hs (rate t (z p)) m (expectedLength t (z p)) (-(3 ^ t)) 0
      (fun k ↦ by simpa only [← sub_eq_add_neg, add_zero] using ih (z p) hz k)
    have hrec : (2 : ℝ) * rate (t + 1) p = q p + rate t (q p) + s p * rate t (z p) := by
      simp only [rate, rateStep, q, s, z]; ring
    have hprod := congrArg (fun a : ℝ ↦ (m : ℝ) * a) hrec
    have hnreal : (n : ℝ) = 2 * (m : ℝ) + r := by exact_mod_cast hn.symm
    have he := expectedLength_pairs t p m r hr
    rw [hn] at he
    change expectedLength (t + 1) p n = m * q p + expectedLength t (q p) m +
      binomialAverage (s p) m (expectedLength t (z p)) at he
    have hRate := rate_mem (t + 1) p hp
    have hx : (1 : ℝ) ≤ 3 ^ t := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)
    rw [he, hnreal, pow_succ]
    constructor
    · nlinarith [hv.1, mul_le_mul hrr hRate.2 hRate.1 zero_le_one]
    · nlinarith [hv.2, mul_nonneg (Nat.cast_nonneg (α := ℝ) r) hRate.1]

private theorem tendsto_expectedLength_div (t : ℕ) {p : ℝ} (hp : p ∈ Set.Icc 0 1) :
    Tendsto (fun n : ℕ ↦ expectedLength t p n / n) atTop (𝓝 (rate t p)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat ((3 : ℝ) ^ t))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hl, hu⟩ := expectedLength_bounds t p hp n
  rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hn').2 (by linarith))),
    le_div_iff₀ hn', neg_mul, sub_mul, div_mul_cancel₀ _ hn'.ne']
  linarith

private theorem zero_expected (p : ℝ) (n : ℕ) : expectedLength 0 p n = 0 := by
  have hz : iidExpectation p n (fun _ ↦ 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simpa only [iidExpectation, mul_zero, add_zero] using ih
  simpa only [expectedLength, peres, List.length_nil, Nat.cast_zero] using hz

private theorem expectedLength_one (p : ℝ) (n : ℕ) :
    expectedLength 1 p n = ((n / 2 : ℕ) : ℝ) * (2 * p * (1 - p)) := by
  have hz (s : ℝ) (m : ℕ) : binomialAverage s m (fun _ ↦ 0) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simpa only [binomialAverage, mul_zero, add_zero] using ih
  simpa only [Nat.div_add_mod, zero_expected, hz, add_zero] using
    expectedLength_pairs 0 p (n / 2) (n % 2) (by omega)

/-- **Mean extracted length.** For $n$ independent Bernoulli bits with probability $\theta$ of
$1$, this is the expected number of bits emitted at depth $t$.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §§9.1 and 9.4. -/
def peresMeanLength (t : ℕ) (θ : unitInterval) (n : ℕ) : ℝ :=
  ((bernoulliMeasure true false θ).toPMF.iidTuple n).expect
    (fun x ↦ ((peres t (List.ofFn x)).length : ℝ))

private theorem meanLength_eq (t : ℕ) (θ : unitInterval) (n : ℕ) :
    peresMeanLength t θ n = expectedLength t θ n :=
  (iidExpectation_eq_expect θ n (fun xs ↦ ((peres t xs).length : ℝ))).symm

/-- **Exact von Neumann expected length.** A length-$n$ iid Bernoulli input of bias $θ$
has expected output length $\lfloor n/2\rfloor\,2θ(1-θ)$.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, Chapter 9, pp. 166–167, for the pair rule and its
mean output length. -/
theorem vonNeumann_mean_length (θ : unitInterval) (n : ℕ) :
    peresMeanLength 1 θ n = ((n / 2 : ℕ) : ℝ) * (2 * θ * (1 - θ)) := by
  rw [meanLength_eq, expectedLength_one]

/-- **Peres extraction rate.** At fixed recursion depth $t$, take the limit superior of the
expected number of output bits per input bit over growing iid Bernoulli input blocks of bias $θ$.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §§9.1 and 9.4. -/
def peresRate (t : ℕ) (θ : unitInterval) : ℝ :=
  limsup (fun n : ℕ ↦ peresMeanLength t θ n / n) atTop

private theorem tendsto_mean_aux (t : ℕ) (θ : unitInterval) :
    Tendsto (fun n : ℕ ↦ peresMeanLength t θ n / n) atTop (𝓝 (rate t θ)) := by
  simpa only [meanLength_eq] using tendsto_expectedLength_div t θ.2

private theorem peresRate_eq (t : ℕ) (θ : unitInterval) : peresRate t θ = rate t θ :=
  (tendsto_mean_aux t θ).limsup_eq

/-- **Fixed-depth mean rate.** As the block length grows, the expected depth-$t$ output length
per input bit converges to the extraction rate for every Bernoulli bias $θ∈[0,1]$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of 16 August 2024, §9.4, p. 171, derives (9.1) from normalized random lengths on even blocks.
The fixed-depth limit of normalized expected lengths along all block sizes, including
deterministic biases, is proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
theorem tendsto_peresMeanLength_div (t : ℕ) (θ : unitInterval) :
    Tendsto (fun n : ℕ ↦ peresMeanLength t θ n / n) atTop (𝓝 (peresRate t θ)) := by
  rw [peresRate_eq]; exact tendsto_mean_aux t θ

/-- **Von Neumann rate.** At depth one the extraction rate for an iid Bernoulli source of
bias $θ$ is $θ(1-θ)$ bits per input bit.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §9.1, p. 167. -/
theorem vonNeumann_rate (θ : unitInterval) : peresRate 1 θ = (θ : ℝ) * (1 - θ) := by
  simp [peresRate_eq, rate, rateStep]

/-- **Monotonicity in recursion depth.** For every Bernoulli bias $θ$, increasing the depth
does not decrease the extraction rate.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §9.4, (9.1) and the following rate discussion, p.
171. -/
theorem monotone_peresRate (θ : unitInterval) : Monotone (fun t ↦ peresRate t θ) := by
  simpa only [peresRate_eq] using monotone_rate θ.2

/-- **Peres achieves binary entropy.** For an iid Bernoulli source with bias $θ∈[0,1]$,
the depth-$t$ extraction rate tends to $H₂(θ)$ bits per input bit as $t→∞$. Each depth's rate
uses the limit over input block length first.

Source: Y. Polyanskiy and Y. Wu,
[*Information Theory: From Coding to Learning*](https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf),
prepublication version of August 16, 2024, §9.4, (9.1) and the following rate discussion, p.
171. -/
theorem tendsto_peresRate_entropy (θ : unitInterval) :
    Tendsto (fun t ↦ peresRate t θ) atTop (𝓝 (Real.binEntropy θ / Real.log 2)) := by
  simpa only [peresRate_eq, entropyBits] using tendsto_rate θ.2

end
end InformationTheory.CoinExtraction
