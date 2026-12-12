/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Tuple.Sort
public import MathlibExt.Probability.ProbabilityMassFunction.ExpectationBind
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import MathlibExt.LinearAlgebra.Matrix.Charpoly.Newton
import all MathlibExt.LinearAlgebra.Matrix.MajorizationPermutations
import Mathlib.Tactic

/-!
# Comparing coalescing balls in bins

In every generation the particles make fresh iid bin choices, conditional on the past. All particles
with the same choice merge. When it starts with no more particles, a more concentrated bin law gives
a surviving population that is no larger in the stochastic order. For a fixed law this orders both
the coalescence-time tails and their sums. Conversely, one-round coalescence probabilities for
sample sizes up to the number of bins determine the probabilities up to relabeling, including the
multiplicity of zero.

The comparison proof works with the real polynomial for the expectation of an increasing
reward of the occupied count. A partial derivative marks one draw as already assigned to a
particular bin. Starting from the empty set, marking a rarer bin gives no smaller expected
reward. After sorting the weights, summation
by parts along the segment between two laws turns these derivative comparisons into the
majorization inequality.
-/

noncomputable section
open Finset PMF Filter
open scoped ENNReal Topology
namespace ProbabilityTheory.Occupancy

private abbrev size {d : ℕ} (s : Finset (Fin d)) : Fin (d + 1) :=
  ⟨s.card, by simpa using Nat.lt_succ_of_le s.card_le_univ⟩

/-- **One round of coalescence.** Starting with a set of already occupied bins, make $k$
independent draws with law $p$ and return the number of occupied bins. An empty initial set is
one generation of the coalescing-particle model.

Source: I. Adler, H.-S. Ahn, R. M. Karp and S. M. Ross, *Coalescing Times for IID Random
Variables with Applications to Population Biology*, [§1, pp. 155–156](https://adler.ieor.berkeley.edu/ilans_pubs/Coalescence_2003.pdf#page=1),
for the empty-set transition; a previously occupied set is also accepted here. -/
@[expose] public def countLaw {d : ℕ} (p : PMF (Fin d)) : ℕ → Finset (Fin d) → PMF (Fin (d + 1))
  | 0, s => PMF.pure ⟨s.card, by simpa using Nat.lt_succ_of_le s.card_le_univ⟩
  | k + 1, s => p.bind fun i ↦ countLaw p k (insert i s)

/-- **Population law after successive rounds.** Each probability vector specifies one round of
allocations, fresh and iid conditional on the past, with the occupied count becoming the number of
particles in the next round. Its initial count is between $0$ and $d$, where $d$ is the number of
bins; an empty schedule leaves that count unchanged.

Source: Adler, Ahn, Karp and Ross, [§1, pp. 155–156](https://adler.ieor.berkeley.edu/ilans_pubs/Coalescence_2003.pdf#page=1),
for a fixed bin law used at each round. The round-dependent schedule is defined here. -/
@[expose] public def population {d : ℕ} : List (PMF (Fin d)) → Fin (d + 1) → PMF (Fin (d + 1))
  | [], k => PMF.pure k
  | p :: ps, k => (countLaw p k ∅).bind (population ps)

private abbrev realP {d : ℕ} (p : PMF (Fin d)) (i : Fin d) := (p i).toReal
private lemma realSum {d : ℕ} (p : PMF (Fin d)) : ∑ i, realP p i = 1 := by
  have h := PMF.expect_const p 1
  rw [PMF.expect_eq_sum] at h
  simpa using h

private def value {d : ℕ} (w : Fin d → ℝ) (f : Fin (d + 1) → ℝ) : ℕ → Finset (Fin d) → ℝ
  | 0, s => f (size s)
  | k + 1, s => ∑ i, w i * value w f k (insert i s)

private lemma count_expect {d : ℕ} (p : PMF (Fin d)) (f : Fin (d + 1) → ℝ)
    (k : ℕ) (s : Finset (Fin d)) :
    (countLaw p k s).expect f = value (realP p) f k s := by
  induction k generalizing s with
  | zero =>
    simp [countLaw, value, PMF.expect_eq_sum, PMF.pure_apply, apply_ite ENNReal.toReal, ite_mul]
  | succ n ih =>
    rw [countLaw, PMF.expect_bind, PMF.expect_eq_sum, value]
    simp only [ih]

private lemma growing {d : ℕ} {w : Fin d → ℝ} (hw : 0 ≤ w) {f : Fin (d + 1) → ℝ} (hf : Monotone f)
    (k : ℕ) : Monotone (value w f k) := by
  induction k with
  | zero => exact fun s t h ↦ hf (show size s ≤ size t from card_le_card h)
  | succ k ih =>
    exact fun s t h ↦ sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (ih (insert_subset_insert _ h)) (hw i)

private lemma monotone_draws {d : ℕ} (p : PMF (Fin d)) {f : Fin (d + 1) → ℝ} (hf : Monotone f)
    (s : Finset (Fin d)) : Monotone (fun k ↦ value (realP p) f k s) := by
  apply monotone_nat_of_le_succ
  intro k
  calc value (realP p) f k s = ∑ i, realP p i * value (realP p) f k s := by
          rw [← sum_mul, realSum, one_mul]
       _ ≤ _ := sum_le_sum fun i _ ↦
         mul_le_mul_of_nonneg_left (growing (fun _ ↦ ENNReal.toReal_nonneg) hf k
           (subset_insert i s)) ENNReal.toReal_nonneg

-- Starting with a rarer bin already occupied is no worse for an increasing reward: it
-- leaves the commoner bin available to be newly discovered.
private lemma rare {d : ℕ} {w : Fin d → ℝ} (hw : 0 ≤ w) {f : Fin (d + 1) → ℝ} (hf : Monotone f)
    {a b : Fin d} (hab : a ≠ b) (le : w a ≤ w b) (k : ℕ) (s : Finset (Fin d))
    (ha : a ∉ s) (hb : b ∉ s) : value w f k (insert b s) ≤ value w f k (insert a s) := by
  induction k generalizing s with
  | zero =>
    apply le_of_eq
    apply congrArg f
    apply Fin.ext
    simp [card_insert_of_notMem, ha, hb]
  | succ k ih =>
    let u := (univ : Finset (Fin d)).erase a |>.erase b
    have split (g : Fin d → ℝ) : ∑ i, g i = g a + g b + ∑ i ∈ u, g i := by
      have h := sum_erase_add (univ : Finset (Fin d)) g (mem_univ a)
      have h' := sum_erase_add (univ.erase a) g (show b ∈ univ.erase a by simp [Ne.symm hab])
      dsimp [u]
      linarith
    simp only [value]
    rw [split, split (fun i ↦ w i * value w f k (insert i (insert a s)))]
    have A := ih s ha hb
    have C := growing hw hf k (subset_insert a (insert b s))
    have D : w a * value w f k (insert a (insert b s)) + w b * value w f k (insert b s) ≤
        w a * value w f k (insert a s) + w b * value w f k (insert a (insert b s)) := by
      nlinarith [mul_nonneg (hw a) (sub_nonneg.2 A), mul_nonneg (sub_nonneg.2 le) (sub_nonneg.2 C)]
    simp only [insert_idem]
    rw [insert_comm b a]
    apply add_le_add D
    apply sum_le_sum
    intro i hi
    have h := mem_erase.1 hi
    have h' := mem_erase.1 h.2
    rw [insert_comm i b, insert_comm i a]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    exact ih _ (by simp [Ne.symm h'.1, ha]) (by simp [Ne.symm h.1, hb])

private lemma differential {d : ℕ} (p v : Fin d → ℝ) (f : Fin (d + 1) → ℝ)
    (k : ℕ) (s : Finset (Fin d)) (t : ℝ) :
    HasDerivAt (fun t ↦ value (fun i ↦ p i + t * v i) f (k + 1) s)
      ((k + 1 : ℕ) * ∑ i, v i * value (fun i ↦ p i + t * v i) f k (insert i s)) t := by
  let w t i := p i + t * v i
  have dw (i) : HasDerivAt (fun t ↦ w t i) (v i) t := by
    simpa [w] using ((hasDerivAt_id t).mul_const (v i)).const_add (p i)
  induction k generalizing s with
  | zero =>
    convert HasDerivAt.fun_sum (u := univ)
      (fun i _ ↦ (dw i).mul_const (f (size (insert i s)))) using 1 <;> simp [value, w]
  | succ k ih =>
    have h := HasDerivAt.fun_sum (u := univ) (fun i _ ↦ (dw i).mul (ih (insert i s)))
    change HasDerivAt (fun t ↦ ∑ i, w t i * value (w t) f (k + 1) (insert i s)) _ t
    convert h using 1
    let A := ∑ i, v i * value (w t) f (k + 1) (insert i s)
    have sw : ∑ i, w t i * (∑ j, v j * value (w t) f k (insert j (insert i s))) = A := by
      dsimp [A]
      simp only [value, Finset.mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      rw [insert_comm i j]
      ring
    change ((k + 2 : ℕ) : ℝ) * A = ∑ i, (v i * value (w t) f (k + 1) (insert i s) + w t i * _)
    rw [sum_add_distrib]
    change _ = A + _
    have factor : ∀ i,
        w t i * (((k + 1 : ℕ) : ℝ) * ∑ j, v j * value (w t) f k (insert j (insert i s))) =
        ((k + 1 : ℕ) : ℝ) * (w t i * ∑ j, v j * value (w t) f k (insert j (insert i s))) :=
      fun i ↦ by ring
    change _ = A + ∑ i,
      w t i * (((k + 1 : ℕ) : ℝ) * ∑ j, v j * value (w t) f k (insert j (insert i s)))
    simp_rw [factor]
    rw [← mul_sum, sw]
    push_cast
    ring

private lemma abel {d : ℕ} (v g : Fin d → ℝ) (h : ∀ r, ∑ i : Fin d with i.val < r, v i ≤ 0)
    (hz : ∑ i, v i = 0) (hg : Monotone g) : 0 ≤ ∑ i, v i * g i := by
  let z : Fin d → ℝ := fun _ => 0
  have hp (r : ℕ) : (∑ i ∈ MathlibExt.LinearAlgebra.Matrix.MajorizationWanted.initial d r, v i) ≤
      ∑ i ∈ MathlibExt.LinearAlgebra.Matrix.MajorizationWanted.initial d r, z i := by
    change (∑ i : Fin d with i.val < r, v i) ≤ ∑ _i : Fin d with _i.val < r, (0 : ℝ)
    rw [Finset.sum_const_zero]
    exact h r
  have t := MathlibExt.LinearAlgebra.Matrix.MajorizationWanted.sum_mul_le_of_initial
    (a := fun i => -g i) (x := v) (y := z) (fun _ _ hij => neg_le_neg (hg hij))
    (by simpa [z] using hz) hp
  simpa [z, neg_mul, Finset.sum_neg_distrib, mul_comm] using t

private lemma compare_sorted {d : ℕ} {p q : Fin d → ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ap : Antitone p) (aq : Antitone q) (hs : ∑ i, q i = ∑ i, p i)
    (hr : ∀ r : ℕ, ∑ i : Fin d with i.val < r, q i ≤ ∑ i : Fin d with i.val < r, p i)
    {f : Fin (d + 1) → ℝ} (hf : Monotone f) (k : ℕ) : value p f k ∅ ≤ value q f k ∅ := by
  cases k with
  | zero => exact le_rfl
  | succ k =>
    let v i := q i - p i
    let w (t : ℝ) i := p i + t * v i
    have H t := differential p v f k ∅ t
    have hpath t i : w t i = (1 - t) * p i + t * q i := by
      dsimp [w, v]
      ring
    have mon : MonotoneOn (fun t ↦ value (w t) f (k + 1) ∅) (Set.Icc 0 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun t _ ↦ (H t).continuousAt.continuousWithinAt) (fun t _ ↦ (H t).hasDerivWithinAt)
      intro t ht
      have ht := interior_subset ht
      apply mul_nonneg (by positivity)
      apply abel
      · intro r
        simpa [v, sum_sub_distrib] using sub_nonpos.2 (hr r)
      · simp [v, sum_sub_distrib, hs]
      · intro i j hij
        rcases eq_or_ne i j with rfl | hn
        · rfl
        · apply rare (a := j) (b := i) (w := w t) _ hf hn.symm _ k ∅ <;> try simp
          · intro l
            rw [hpath]
            exact add_nonneg (mul_nonneg (sub_nonneg.2 ht.2) (hp l)) (mul_nonneg ht.1 (hq l))
          · rw [hpath, hpath]
            exact add_le_add (mul_le_mul_of_nonneg_left (ap hij) (sub_nonneg.2 ht.2))
              (mul_le_mul_of_nonneg_left (aq hij) ht.1)
    simpa [w, v] using mon (Set.left_mem_Icc.2 zero_le_one)
      (Set.right_mem_Icc.2 zero_le_one) zero_le_one

private lemma rename {d : ℕ} (w : Fin d → ℝ) (e : Equiv.Perm (Fin d)) (f : Fin (d + 1) → ℝ)
    (k : ℕ) (s : Finset (Fin d)) : value (w ∘ e) f k s = value w f k (s.map e.toEmbedding) := by
  induction k generalizing s with
  | zero =>
    apply congrArg f
    apply Fin.ext
    simp
  | succ k ih =>
    simp only [value, Function.comp_apply, ih, map_insert, Equiv.coe_toEmbedding]
    exact Equiv.sum_comp e (fun i ↦ w i * value w f k (insert i (s.map e.toEmbedding)))

/-- **Concentration order on bin laws.** The mass of the $r$ most likely bins under $p$ is at
least that under $q$, for every $r$. Bin labels are sorted separately and can be arbitrary.

Source: Adler, Ahn, Karp and Ross, [§5, p. 164](https://adler.ieor.berkeley.edu/ilans_pubs/Coalescence_2003.pdf#page=10). -/
@[expose] public def Majorizes {d : ℕ} (p q : PMF (Fin d)) : Prop :=
  ∀ r : ℕ, ∑ i : Fin d with i.val < r, (q (Tuple.sortDesc (fun j ↦ (q j).toReal) i)).toReal ≤
    ∑ i : Fin d with i.val < r, (p (Tuple.sortDesc (fun j ↦ (p j).toReal) i)).toReal

/-- **Ordering the number of occupied bins.** With both occupied sets initially empty and no more
draws under $p$ than under $q$, if $p$ majorizes $q$, every increasing real reward of the number
of occupied bins has smaller or equal expectation under $p$ than under $q$.

Source: Adler, Ahn, Karp and Ross, [§5, (8), Theorem 7 and its proof, pp.
164–165](https://adler.ieor.berkeley.edu/ilans_pubs/Coalescence_2003.pdf#page=10), couple the
successive occupied counts for fixed laws, including unequal initial counts, and give the
derivative criterion for Schur concavity. Anceaume, Busnel, Schulte-Geers and Sericola,
[equation (3) and Theorem 1, pp. 3–5](https://arxiv.org/pdf/1504.03878#page=3), compare the time
to collect a given number of distinct types for positive weights. Collecting fewer than that
number in a fixed number of draws is the complementary occupancy event. -/
public theorem countLaw_expect_le {d : ℕ} {p q : PMF (Fin d)} (h : Majorizes p q) {j k : ℕ}
    (hjk : j ≤ k) {f : Fin (d + 1) → ℝ} (hf : Monotone f) :
    (countLaw p j ∅).expect f ≤ (countLaw q k ∅).expect f := by
  rw [count_expect, count_expect]
  apply le_trans _ (monotone_draws q hf ∅ hjk)
  let a := Tuple.sortDesc (realP p)
  let b := Tuple.sortDesc (realP q)
  have eqp := rename (realP p) a f j ∅
  have eqq := rename (realP q) b f j ∅
  simp only [map_empty] at eqp eqq
  dsimp only at ⊢
  rw [← eqp, ← eqq]
  apply compare_sorted (p := realP p ∘ a) (q := realP q ∘ b)
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (Tuple.antitone_sortDesc (realP p)) (Tuple.antitone_sortDesc (realP q)) _ h hf
  rw [show ∑ i, (realP q ∘ b) i = ∑ i, realP q i from Equiv.sum_comp b (realP q),
    show ∑ i, (realP p ∘ a) i = ∑ i, realP p i from Equiv.sum_comp a (realP p), realSum, realSum]

private lemma population_mono {d : ℕ} (ps : List (PMF (Fin d)))
    {f : Fin (d + 1) → ℝ} (hf : Monotone f) :
    Monotone (fun j ↦ (population ps j).expect f) := by
  induction ps with
  | nil =>
    simpa [population, PMF.expect_eq_sum, PMF.pure_apply, apply_ite ENNReal.toReal, ite_mul] using
      hf
  | cons p ps ih =>
    intro i j hij
    simp only [population, PMF.expect_bind]
    exact countLaw_expect_le (p := p) (q := p) (fun _ ↦ le_rfl) hij ih

/-- **Ordering an entire schedule of coalescing rounds.** Every round makes fresh iid choices,
conditional on the past. Suppose that $p_i$ majorizes $q_i$ at each round and that the first
experiment starts with no more particles than the second. Both initial counts are in $0,\ldots,d$
for $d$ bins. At the end, every increasing reward of the particle count has no greater expectation
in the first experiment.

Source: Adler, Ahn, Karp and Ross, [§5, (8), Theorem 7 and its proof, pp.
164–165](https://adler.ieor.berkeley.edu/ilans_pubs/Coalescence_2003.pdf#page=10), couple the
successive occupied counts for fixed laws, including unequal initial counts, and give the
derivative criterion for Schur concavity. The schedule may change the law at each round; the
increasing-reward comparison here includes zero masses. -/
public theorem population_expect_le {d : ℕ} {ps qs : List (PMF (Fin d))}
    (h : List.Forall₂ Majorizes ps qs) {j k : Fin (d + 1)} (hjk : j ≤ k)
    {f : Fin (d + 1) → ℝ} (hf : Monotone f) :
    (population ps j).expect f ≤ (population qs k).expect f := by
  induction h generalizing j k with
  | nil =>
    simpa [population, PMF.expect_eq_sum, PMF.pure_apply, apply_ite ENNReal.toReal, ite_mul] using
      hf hjk
  | @cons p q ps qs h _ ih =>
    rw [population, population, PMF.expect_bind, PMF.expect_bind]
    exact le_trans (PMF.expect_le_expect (fun i ↦ ih (j := i) (k := i) le_rfl))
      (countLaw_expect_le h hjk (population_mono qs hf))

/-- **Comparison from arbitrary counts before the first allocation.** Every round makes fresh iid
choices, conditional on the past. A nonempty schedule may start with any two natural particle
counts, the first no greater than the second. If the bin laws are ordered by majorization at each
round, the expected increasing terminal reward is no greater for the first schedule. The first round
reduces either count to at most the number of bins; subsequent rounds act on that bounded state
space.

Source: Adler, Ahn, Karp and Ross, [§5, (8), Theorem 7 and its proof, pp.
164–165](https://adler.ieor.berkeley.edu/ilans_pubs/Coalescence_2003.pdf#page=10), couple the
successive occupied counts for fixed laws, including unequal initial counts, and give the
derivative criterion for Schur concavity. The schedule may change the law at each round; the
increasing-reward comparison here includes zero masses. -/
public theorem nonempty_schedule_expect_le {d : ℕ} {p q : PMF (Fin d)} {ps qs : List (PMF (Fin d))}
    (h : Majorizes p q) (hs : List.Forall₂ Majorizes ps qs) {j k : ℕ} (hj : j ≤ k)
    {f : Fin (d + 1) → ℝ} (hf : Monotone f) :
    ((countLaw p j ∅).bind (population ps)).expect f ≤
      ((countLaw q k ∅).bind (population qs)).expect f := by
  rw [PMF.expect_bind, PMF.expect_bind]
  exact le_trans
    (PMF.expect_le_expect (fun i ↦ population_expect_le hs (j := i) (k := i) le_rfl hf))
    (countLaw_expect_le h hj (population_mono qs hf))

/-- **Every bin law majorizes the uniform law.** For each number of bins, the largest masses of
any law account for at least the corresponding share of the total under equal allocation.

Source: Adler, Ahn, Karp and Ross, [§5, Corollary 1, p. 165](https://adler.ieor.berkeley.edu/ilans_pubs/Coalescence_2003.pdf#page=11),
uses this extremal property of the uniform vector. -/
public theorem majorizes_uniform {d : ℕ} [NeZero d] (p : PMF (Fin d)) :
    Majorizes p (PMF.uniformFintype _) := by
  intro r
  let w := realP p ∘ Tuple.sortDesc (realP p)
  let S := (univ : Finset (Fin d)).filter (fun i ↦ i.val < r)
  have hs : ∑ i, w i = 1 := (Equiv.sum_comp _ _).trans (realSum p)
  have he : Sᶜ.card + S.card = d := by simp
  have cross : (S.card : ℝ) * (∑ i ∈ Sᶜ, w i) ≤ (Sᶜ.card : ℝ) * (∑ i ∈ S, w i) := by
    calc (S.card : ℝ) * (∑ i ∈ Sᶜ, w i) = ∑ j ∈ S, ∑ i ∈ Sᶜ, w i := by simp
         _ ≤ ∑ j ∈ S, ∑ _i ∈ Sᶜ, w j := by
          apply sum_le_sum
          intro j hj
          apply sum_le_sum
          intro i hi
          apply Tuple.antitone_sortDesc (realP p)
          have a : j.val < r := (mem_filter.1 hj).2
          have b : ¬i.val < r := by simpa [S] using hi
          exact Nat.le_of_lt (lt_of_lt_of_le a (le_of_not_gt b))
         _ = _ := by simp [mul_sum]
  have hsum := (sum_add_sum_compl S w).trans hs
  have he' : (Sᶜ.card : ℝ) + S.card = d := by exact_mod_cast he
  simp only [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  change ∑ _i ∈ S, (d : ℝ)⁻¹ ≤ ∑ i ∈ S, w i
  rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv,
    div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d))]
  rw [← he']
  nlinarith [congrArg (fun x : ℝ ↦ S.card * x) hsum]

private def above {d : ℕ} (r : ℕ) (i : Fin (d + 1)) : ℝ := if r < i.val then 1 else 0

private lemma above_mono {d : ℕ} (r : ℕ) : Monotone (above (d := d) r) := by
  intro i j hij
  have hval : i.val ≤ j.val := hij
  unfold above
  split_ifs <;> norm_num
  omega

/-- **Coalescence-time survival probability.** The probability that more than one particle
remains at the end of the given rounds, each with fresh iid choices conditional on the past,
equivalently that absorption at at most one particle has
not yet occurred. The initial count is in $0,\ldots,d$; zero and one are already coalesced.

Source: Adler, Ahn, Karp and Ross, [§1, pp. 155–156](https://adler.ieor.berkeley.edu/ilans_pubs/Coalescence_2003.pdf#page=1),
for the positive initial count and constant bin law. -/
@[expose] public def survival {d : ℕ} (ps : List (PMF (Fin d))) (k : Fin (d + 1)) : ℝ :=
  (population ps k).expect (fun j ↦ if 1 < j.val then 1 else 0)

/-- **Schur concavity of the coalescence-time tail.** Every round makes fresh iid choices,
conditional on the past. At a fixed horizon, a more concentrated bin law gives no greater chance of
retaining multiple particles, when the more concentrated experiment starts with no more particles.
Both initial counts are between zero and the number of bins.

Source: Adler, Ahn, Karp and Ross, [§5, (8), Theorem 7 and its proof, pp.
164–165](https://adler.ieor.berkeley.edu/ilans_pubs/Coalescence_2003.pdf#page=10), couple the
successive occupied counts for fixed laws, including unequal initial counts, and give the
derivative criterion for Schur concavity. -/
public theorem survival_replicate_le {d : ℕ} {p q : PMF (Fin d)} (h : Majorizes p q)
    {j k : Fin (d + 1)} (hjk : j ≤ k) (t : ℕ) :
    survival (List.replicate t p) j ≤ survival (List.replicate t q) k := by
  apply population_expect_le _ hjk (above_mono 1)
  induction t with
  | zero => exact .nil
  | succ t ih => simpa [List.replicate_succ] using List.Forall₂.cons h ih

private lemma value_of_multiple {d : ℕ} (p : PMF (Fin d)) (k : ℕ)
    (s : Finset (Fin d)) (hs : 1 < s.card) :
    value (realP p) (above 1) k s = 1 := by
  induction k generalizing s with
  | zero => simp [value, above, hs]
  | succ k ih =>
    simp only [value]
    simp_rw [fun i ↦ ih (insert i s) (hs.trans_le (card_le_card (subset_insert i s)))]
    simpa using realSum p

private lemma singleton_value {d : ℕ} (p : PMF (Fin d)) (k : ℕ) (a : Fin d) :
    value (realP p) (above 1) k {a} = 1 - realP p a ^ k := by
  induction k with
  | zero => simp [value, above]
  | succ k ih =>
    have split (g : Fin d → ℝ) : ∑ i, g i = ∑ i ∈ univ.erase a, g i + g a :=
      (sum_erase_add _ _ (mem_univ _)).symm
    rw [value, split]
    rw [show insert a ({a} : Finset _) = {a} by simp, ih]
    have other : ∑ i ∈ univ.erase a, realP p i * value (realP p) (above 1) k (insert i {a}) =
        ∑ i ∈ univ.erase a, realP p i := by
      apply sum_congr rfl
      intro i hi
      rw [value_of_multiple, mul_one]
      simp [card_insert_of_notMem, (mem_erase.1 hi).1]
    rw [other, pow_succ]
    have H := split (realP p)
    rw [realSum] at H
    linarith

/-- **One-round survival is the complement of a power sum.** With $k+1$ particles the
probability of complete coalescence in one round is $\sum_i p_i^{k+1}$. This includes zero-mass
bins.

Source: Anceaume et al., [equation (5) and the following one-type term, p.
3](https://arxiv.org/pdf/1504.03878#page=3), give the power sum for a single occupied bin. The
empty bins are permitted here. -/
public theorem countLaw_survival_eq {d : ℕ} (p : PMF (Fin d)) (k : ℕ) :
    (countLaw p (k + 1) ∅).expect (fun j ↦ if 1 < j.val then 1 else 0) =
      1 - ∑ i, (p i).toReal ^ (k + 1) := by
  change (countLaw p _ _).expect (above 1) = _
  rw [count_expect, value]
  simp only [insert_empty_eq, singleton_value, mul_sub, mul_one, sum_sub_distrib, realSum, pow_succ]
  congr 1
  apply sum_congr rfl
  intro i _
  ring


private def stay {d : ℕ} (p : PMF (Fin d)) := 1 - ∑ i, realP p i ^ (d + 1)

private lemma above_nonneg {d : ℕ} : 0 ≤ above (d := d) 1 := fun _ ↦ by
  unfold above
  split <;> norm_num

private lemma stay_bounds {d : ℕ} (p : PMF (Fin d)) : 0 ≤ stay p ∧ stay p < 1 := by
  constructor
  · exact (PMF.expect_nonneg (p := countLaw p (d + 1) ∅) above_nonneg).trans_eq
      (countLaw_survival_eq p d)
  · have hpos : ∃ i, 0 < realP p i := by
      by_contra! h
      have hz : ∀ i, realP p i = 0 := fun i ↦ le_antisymm (h i) ENNReal.toReal_nonneg
      have hsum := realSum p
      simp [hz] at hsum
    obtain ⟨i, hi⟩ := hpos
    have pos : 0 < ∑ j, realP p j ^ (d + 1) :=
      sum_pos' (fun _ _ ↦ pow_nonneg ENNReal.toReal_nonneg _) ⟨i, mem_univ _, pow_pos hi _⟩
    unfold stay
    linarith

private lemma one_step {d : ℕ} (p : PMF (Fin d)) (k : Fin (d + 1)) :
    (countLaw p k ∅).expect (above 1) ≤ stay p * above 1 k := by
  by_cases hk : 1 < k.val
  · rw [show above 1 k = 1 from ite_eq_left hk, mul_one]
    exact (countLaw_expect_le (p := p) (q := p) (fun _ ↦ le_rfl) k.isLt.le (above_mono 1)).trans_eq
      (countLaw_survival_eq p d)
  · rw [show above 1 k = 0 from ite_eq_right hk, mul_zero]
    have H := countLaw_survival_eq p 0
    simp only [zero_add, pow_one] at H
    change (countLaw p 1 ∅).expect (above 1) = 1 - ∑ i, realP p i at H
    rw [realSum, sub_self] at H
    exact (countLaw_expect_le (p := p) (q := p) (fun _ ↦ le_rfl)
      (Nat.le_of_not_gt hk) (above_mono 1)).trans_eq H

private lemma decay {d : ℕ} (p : PMF (Fin d)) (t : ℕ) (k : Fin (d + 1)) :
    survival (List.replicate t p) k ≤ stay p ^ t * above 1 k := by
  induction t generalizing k with
  | zero =>
    change (PMF.pure k).expect (above 1) ≤ _
    simp [PMF.expect_eq_sum, PMF.pure_apply, apply_ite ENNReal.toReal, ite_mul]
  | succ t ih =>
    rw [survival, List.replicate_succ, population, PMF.expect_bind]
    change (countLaw p k ∅).expect (survival _) ≤ _
    calc _ ≤ (countLaw p k ∅).expect (fun i ↦ stay p ^ t * above 1 i) := PMF.expect_le_expect ih
         _ = _ := PMF.expect_const_mul ..
         _ ≤ _ := by
           rw [pow_succ, mul_assoc]
           exact mul_le_mul_of_nonneg_left (one_step p k) (pow_nonneg (stay_bounds p).1 _)

/-- **Summable coalescence-time tails.** Every round makes fresh iid choices, conditional on the
past. For every fixed law on finitely many bins and every initial count up to the number of bins,
the survival probabilities form a summable series, even when some bins are never chosen.

Source: Adler, Ahn, Karp and Ross, [§1, pp. 155–156](https://adler.ieor.berkeley.edu/ilans_pubs/Coalescence_2003.pdf#page=1),
for the model. Summability is proved here. -/
public theorem summable_survival {d : ℕ} (p : PMF (Fin d)) (k : Fin (d + 1)) :
    Summable (fun t : ℕ ↦ survival (List.replicate t p) k) := by
  apply Summable.of_nonneg_of_le (fun _ ↦ PMF.expect_nonneg above_nonneg) _
    ((summable_geometric_of_lt_one (stay_bounds p).1 (stay_bounds p).2).mul_right (above 1 k))
  exact fun t ↦ decay p t k

/-- **Comparing mean coalescence times.** Every round makes fresh iid choices, conditional on the
past. The mean number of rounds to reach at most one particle, expressed as the sum of survival
probabilities, is no greater with a more concentrated bin law and no more particles initially. In
particular, uniform allocation maximizes the mean among laws on the same bins. Both initial counts
range from zero to the number of bins.

Source: Adler et al., [§5, Corollary 1, p.
165](https://adler.ieor.berkeley.edu/ilans_pubs/Coalescence_2003.pdf#page=11), obtain the mean
comparison and the uniform maximum. -/
public theorem mean_coalescence_le {d : ℕ} {p q : PMF (Fin d)} (h : Majorizes p q)
    {j k : Fin (d + 1)} (hj : j ≤ k) : (∑' t : ℕ, survival (List.replicate t p) j) ≤
      ∑' t : ℕ, survival (List.replicate t q) k :=
  (summable_survival p j).tsum_le_tsum (survival_replicate_le h hj) (summable_survival q k)

open Matrix Polynomial in
private lemma weights_from_sums {d : ℕ} (u v : Fin d → ℝ)
    (H : ∀ k < d, ∑ i, u i ^ (k + 1) = ∑ i, v i ^ (k + 1)) :
    univ.val.map u = univ.val.map v := by
  let A := Matrix.diagonal u
  let B := Matrix.diagonal v
  have rev (i : ℕ) (hi : i ≤ d) : A.charpolyRev.coeff i = B.charpolyRev.coeff i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      cases i with
      | zero =>
        simp [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpolyRev]
      | succ k =>
        apply mul_right_cancel₀ (show (k : ℝ) + 1 ≠ 0 by positivity)
        rw [Matrix.coeff_charpolyRev_succ_mul_eq_neg_sum,
          Matrix.coeff_charpolyRev_succ_mul_eq_neg_sum]
        congr 1
        apply sum_congr rfl
        intro a ha
        have h := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
        rw [ih a.1 (by omega) (by omega)]
        congr 1
        simpa [A, B, Matrix.diagonal_pow, Matrix.trace_diagonal] using H a.2 (by omega)
  have ch : A.charpoly = B.charpoly := by
    ext i
    by_cases hi : i ≤ d
    · have eq := rev (revAt d i) (by rw [revAt_le hi]; omega)
      simpa only [← Matrix.reverse_charpoly, Polynomial.coeff_reverse,
        Matrix.charpoly_natDegree_eq_dim,
        Fintype.card_fin, revAt_invol] using eq
    · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt] <;>
        simpa using Nat.lt_of_not_ge hi
  have roots (w : Fin d → ℝ) : (Matrix.diagonal w).charpoly.roots = univ.val.map w := by
    rw [charpoly_diagonal]
    convert Polynomial.roots_multiset_prod_X_sub_C (univ.val.map w) using 1
    simp [Finset.prod, Function.comp_def]
  exact (roots u).symm.trans ((congrArg Polynomial.roots ch).trans (roots v))

/-- **Identifying bin probabilities from complete coalescence.** For a known number $d$ of bins,
observe the probability that all particles land in one bin for each sample size $2,\ldots,d$.
These probabilities, or their complements, identify the full multiset of bin masses. For more
than two particles, a collision of just one pair is not the event. Zero and repeated masses
are allowed.

Source: Anceaume et al., [equation (5) and the following one-type term, p.
3](https://arxiv.org/pdf/1504.03878#page=3), give the power sum for a single occupied bin. With
the number of bins known, normalization and Newton’s identities recover all the masses, with
multiplicities. -/
public theorem masses_eq_iff_countLaw_survival {d : ℕ} (p q : PMF (Fin d)) :
    univ.val.map (fun i ↦ (p i).toReal) = univ.val.map (fun i ↦ (q i).toReal) ↔
      ∀ k : ℕ, 0 < k → k < d →
        (countLaw p (k + 1) ∅).expect (fun j ↦ if 1 < j.val then 1 else 0) =
        (countLaw q (k + 1) ∅).expect (fun j ↦ if 1 < j.val then 1 else 0) := by
  simp only [countLaw_survival_eq, sub_right_inj]
  constructor
  · intro h k _ _
    have he := congrArg (fun m : Multiset ℝ ↦ (m.map (fun x ↦ x ^ (k + 1))).sum) h
    simpa [Finset.sum, Function.comp_def] using he
  · intro h
    apply weights_from_sums
    intro k hk
    cases k with
    | zero => simpa only [zero_add, pow_one] using (realSum p).trans (realSum q).symm
    | succ k => exact h _ (Nat.succ_pos _) hk

end ProbabilityTheory.Occupancy
