/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Correlation polynomials, pattern avoidance and Conway's waiting-time odds

Guibas and Odlyzko, as presented by Odlyzko (1985): let `A` be a word of length `k ≥ 1` over an
alphabet of `q ≥ 2` letters and `f(n)` the number of words of length `n` with no occurrence of `A`
as a contiguous factor. The autocorrelation of `A` records the borders of `A`: the lengths
`1 ≤ r ≤ k` whose length-`r` prefix equals the length-`r` suffix (`r = k` always counts). As a
polynomial, `AA_z = ∑_{r border} z^{r-1}`. For two words `A` and `B`, the suffix–prefix overlap
polynomial `corr A B z` sums `z^{r-1}` over the `r ≤ min(|A|, |B|)` for which the length-`r`
suffix of `A` equals the length-`r` prefix of `B`. With `F(z) = ∑_n f(n) z^{-n}`,

  `F(z) = z AA_z / (1 + (z - q) AA_z)`.

Stated for formal power series in `x = z⁻¹`, multiplying numerator and denominator by `x^k` gives
`F · (x^k + (1 - q x) c(x)) = c(x)` with `c(x) = ∑_{r border} x^{k-r}`. Consequences for i.i.d.
uniform letters: the expected waiting time until `A` first appears is `∑_{r border} q^r`; and for
two words `A`, `B` over a two-letter alphabet, neither a factor of the other, Conway's odds that
`B` appears before `A` are `(AA_2 - AB_2) : (BB_2 - BA_2)`.

Sources: A. M. Odlyzko, "Enumeration of strings", in *Combinatorial Algorithms on Words*
(A. Apostolico and Z. Galil, eds.), NATO ASI Series F12, Springer, 1985, 205–228, presenting
L. J. Guibas and A. M. Odlyzko, "String overlaps, pattern matching, and nontransitive games",
Journal of Combinatorial Theory, Series A 30 (1981) 183–208, doi:10.1016/0097-3165(81)90005-4;
L. J. Guibas and A. M. Odlyzko, "Periods in strings", Journal of Combinatorial Theory, Series A
30 (1981) 19–42; Y. Peres, lecture notes for Math 523A, University of Washington, Lecture 6
(2009), Section 1.1; and J. B. Miller, "Penney's game odds from no-arbitrage", arXiv:1904.09888
(2019), Section 3.
-/
module

public import CSLibExt.Algorithms.Lean.StringMatching.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Pi

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

namespace Domains.Biology.ComputationalBiology.StringCorrelation

open MeasureTheory

section PublicDefs

variable {α : Type*} [DecidableEq α]

/-- **Suffix–prefix overlap set.** The lengths `1 ≤ r ≤ min(|A|, |B|)` for which the length-`r`
suffix of `A` equals the length-`r` prefix of `B`. For `A = B ≠ []` these are the borders of `A`,
including `r = |A|`; `corrSet [] []` is empty. In the cases used here, the autocorrelation of a
nonempty word and two words neither of which is a factor of the other, they are the positions of
Odlyzko's correlation `AB` (1985, Section 3), counted by overlap length; for other pairs that
correlation also has a position for each occurrence of `B` inside `A` that ends before the last
letter of `A`. -/
def corrSet (A B : List α) : Finset ℕ :=
  (Finset.Icc 1 (min A.length B.length)).filter fun r => A.drop (A.length - r) = B.take r

/-- **Suffix–prefix overlap polynomial.** `∑_{r ∈ corrSet A B} z^{r-1}`, evaluated at `z`. In the
cases used here, the autocorrelation of a nonempty word and two words neither of which is a factor
of the other, it is Odlyzko's correlation `AB_z` (1985, Section 3), but not for arbitrary pairs:
for `A = ab` and `B = a`, Section 3 gives `AB_2 = 2`, counting the occurrence of `B` at the start
of `A`, while `corr A B 2 = 0`. -/
def corr (A B : List α) (z : ℚ) : ℚ :=
  ∑ r ∈ corrSet A B, z ^ (r - 1)

variable [Fintype α]

open Classical in
/-- `f(n)`: the number of words `w : Fin n → α` such that there is no offset `k` with
`MatchAt A (List.ofFn w) k`. -/
noncomputable def avoidCount (A : List α) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Fin n → α =>
    ¬ ∃ k, Cslib.Algorithms.Lean.StringMatching.MatchAt A (List.ofFn w) k).card

/-- The polynomial `c(x) = ∑ x^{|A| - r}`, summed over `r ∈ corrSet A A`: the lengths
`1 ≤ r ≤ |A|` for which the length-`r` suffix of `A` equals its length-`r` prefix (`r = |A|`
included when `A` is nonempty), as a power series over `ℤ`. -/
noncomputable def corrSeries (A : List α) : PowerSeries ℤ :=
  ∑ r ∈ corrSet A A, PowerSeries.X ^ (A.length - r)

/-- **Uniform letter law.** Every letter has mass `1 / |α|` under `ν`. For a probability measure
`ν`, as in the theorems below, this says that `ν` is the uniform law on the finite alphabet `α`. -/
def IsUniformLetterLaw [MeasurableSpace α] (ν : Measure α) : Prop :=
  ∀ a : α, ν {a} = (Fintype.card α : ENNReal)⁻¹

/-- The law of an infinite i.i.d. text `ℕ → α` with letter law `ν`. -/
noncomputable def textLaw [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] :
    Measure (ℕ → α) :=
  Measure.infinitePi fun _ : ℕ => ν

/-- The **waiting time** `T_A(ω)`: the least `n ≥ |A|` such that letters `n - |A|, …, n - 1` of
`ω` spell `A`, and `⊤` if there is none. -/
noncomputable def waitingTime (A : List α) (ω : ℕ → α) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : A.length ≤ n ∧ (List.range A.length).map (fun i => ω (n - A.length + i)) = A),
    (n : ℕ∞)

end PublicDefs

/-! ### List factor and suffix helpers -/

private lemma drop_append_add {α : Type*} (s t : List α) (d : ℕ) :
    (s ++ t).drop (s.length + d) = t.drop d := by
  rw [List.drop_append]
  have h1 : s.drop (s.length + d) = [] := List.drop_eq_nil_of_le (by omega)
  have h2 : s.length + d - s.length = d := by omega
  rw [h1, h2, List.nil_append]

private lemma isSuffix_of_isInfix_not_dropLast {α : Type*} {A l : List α}
    (h1 : A <:+: l) (h2 : ¬ A <:+: l.dropLast) : A <:+ l := by
  rcases h1 with ⟨s, t, rfl⟩
  cases t with
  | nil => exact ⟨s, by simp⟩
  | cons x xs =>
    exfalso
    apply h2
    have hdl : (s ++ A ++ x :: xs).dropLast = s ++ A ++ (x :: xs).dropLast :=
      List.dropLast_append_of_ne_nil (List.cons_ne_nil x xs)
    rw [hdl]
    exact ⟨s, (x :: xs).dropLast, rfl⟩

private lemma not_both_isSuffix {α : Type*} {A B l : List α}
    (hA : A <:+ l) (hB : B <:+ l) (hAB : ¬ A <:+: B) (hBA : ¬ B <:+: A) : False := by
  rcases hA with ⟨sA, hsA⟩
  rcases hB with ⟨sB, hsB⟩
  have hlenA : sA.length + A.length = l.length := by
    rw [← List.length_append, hsA]
  have hlenB : sB.length + B.length = l.length := by
    rw [← List.length_append, hsB]
  by_cases hle : A.length ≤ B.length
  · apply hAB
    have hdrop : l.drop (l.length - A.length) = A := by
      rw [← hsA, List.length_append]
      have : sA.length + A.length - A.length = sA.length := by omega
      rw [this, List.drop_left]
    have hdropB : l.drop (l.length - A.length) = B.drop (B.length - A.length) := by
      rw [← hsB, List.length_append]
      have : sB.length + B.length - A.length = sB.length + (B.length - A.length) := by omega
      rw [this, drop_append_add]
    have heq : B.drop (B.length - A.length) = A := hdropB.symm.trans hdrop
    have htd := List.take_append_drop (B.length - A.length) B
    rw [heq] at htd
    exact ⟨B.take (B.length - A.length), [], by rw [List.append_nil, htd]⟩
  · apply hBA
    have hdrop : l.drop (l.length - B.length) = B := by
      rw [← hsB, List.length_append]
      have : sB.length + B.length - B.length = sB.length := by omega
      rw [this, List.drop_left]
    have hdropA : l.drop (l.length - B.length) = A.drop (A.length - B.length) := by
      rw [← hsA, List.length_append]
      have : sA.length + A.length - B.length = sA.length + (A.length - B.length) := by omega
      rw [this, drop_append_add]
    have heq : A.drop (A.length - B.length) = B := hdropA.symm.trans hdrop
    have htd := List.take_append_drop (A.length - B.length) A
    rw [heq] at htd
    exact ⟨A.take (A.length - B.length), [], by rw [List.append_nil, htd]⟩

private lemma isInfix_of_dropLast {α : Type*} {A l : List α} (h : A <:+: l.dropLast) :
    A <:+: l :=
  h.trans (List.dropLast_prefix l).isInfix

private lemma isInfix_of_take {α : Type*} {A l : List α} {m : ℕ} (h : A <:+: l.take m) :
    A <:+: l :=
  h.trans (List.take_prefix m l).isInfix

private lemma ofFn_snoc {α : Type*} {n : ℕ} (w : Fin n → α) (a : α) :
    List.ofFn (Fin.snoc (α := fun _ => α) w a) = List.ofFn w ++ [a] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi1 : i < n + 1 := by simpa using h1
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hi
    · have hcast : (⟨i, hi1⟩ : Fin (n + 1)) = (⟨i, hi⟩ : Fin n).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
    · have hlast : (⟨i, hi1⟩ : Fin (n + 1)) = Fin.last n := by
        ext; dsimp; omega
      rw [hlast, Fin.snoc_last]
      simp only [List.getElem_singleton]

private lemma ofFn_dropLast {α : Type*} {n : ℕ} (w : Fin (n + 1) → α) :
    (List.ofFn w).dropLast = List.ofFn (fun i : Fin n => w i.castSucc) := by
  have hw : w = Fin.snoc (α := fun _ => α) (fun i : Fin n => w i.castSucc) (w (Fin.last n)) := by
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j
      simp
  conv_lhs => rw [hw, ofFn_snoc]
  simp

private lemma take_ofFn_prefix {α : Type*} {n r : ℕ} (v : Fin (n + r) → α) :
    (List.ofFn v).take n = List.ofFn (fun i : Fin n => v ⟨i.1, by omega⟩) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

private lemma length_le_of_isInfix {α : Type*} {A l : List α} (h : A <:+: l) :
    A.length ≤ l.length := by
  rcases h with ⟨s, t, rfl⟩
  simp only [List.length_append]
  omega

private lemma suffix_append_overlap {α : Type*} {X Y w : List α} {r : ℕ}
    (hrX : r ≤ X.length) (hrY : r ≤ Y.length)
    (hsuf : X <:+ w ++ Y.take r) :
    X.drop (X.length - r) = Y.take r := by
  rcases hsuf with ⟨s, hs⟩
  have hlen : s.length + X.length = w.length + r := by
    have := congrArg List.length hs
    simp only [List.length_append, List.length_take, Nat.min_eq_left hrY] at this
    exact this
  have hdrop := congrArg (List.drop w.length) hs
  rw [List.drop_left] at hdrop
  have hw_eq : w.length = s.length + (X.length - r) := by omega
  rw [hw_eq, drop_append_add] at hdrop
  exact hdrop

private lemma lt_length_of_suffix_append_not_infix {α : Type*} {B A w : List α} {r : ℕ}
    (hBA : ¬ B <:+: A) (hrA : r ≤ A.length) (hsuf : B <:+ w ++ A.take r) :
    r < B.length := by
  by_contra hge
  push Not at hge
  rcases hsuf with ⟨s, hs⟩
  have hlen : s.length + B.length = w.length + r := by
    have := congrArg List.length hs
    simp only [List.length_append, List.length_take, Nat.min_eq_left hrA] at this
    exact this
  have hdrop := congrArg (List.drop (w.length + (r - B.length))) hs
  have hs1 : w.length + (r - B.length) = s.length := by omega
  rw [drop_append_add, hs1, List.drop_left] at hdrop
  have hB_eq : (A.take r).drop (r - B.length) = B := hdrop.symm
  apply hBA
  have htd := List.take_append_drop (r - B.length) (A.take r)
  rw [hB_eq] at htd
  have hinf : B <:+: A.take r :=
    ⟨(A.take r).take (r - B.length), [], by rw [List.append_nil, htd]⟩
  exact isInfix_of_take hinf

private lemma drop_of_suffix_eq {α : Type*} {X Y l : List α} {n r : ℕ}
    (hlen_l : l.length = n + r) (hrX : r ≤ X.length)
    (hsuf : X <:+ l) (hov : X.drop (X.length - r) = Y.take r) :
    l.drop n = Y.take r := by
  rcases hsuf with ⟨s, hs⟩
  have hlen : s.length + X.length = n + r := by
    have := congrArg List.length hs
    rw [List.length_append, hlen_l] at this
    exact this
  have hn_eq : n = s.length + (X.length - r) := by omega
  rw [← hs, hn_eq, drop_append_add, hov]

/-! ### ENNReal infinite-sum helpers -/

private lemma tsum_finset_sum_ennreal {ι : Type*} (s : Finset ι) (f : ι → ℕ → ENNReal) :
    (∑' n : ℕ, ∑ r ∈ s, f r n) = ∑ r ∈ s, ∑' n : ℕ, f r n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [tsum_add, ih]

private lemma ennreal_mul_div_pow_add (q : ENNReal) (hq0 : q ≠ 0) (hqtop : q ≠ ⊤)
    (a : ENNReal) (n r : ℕ) :
    a / q ^ n = q ^ r * (a / q ^ (n + r)) := by
  have h1 : q ^ r ≠ 0 := pow_ne_zero r hq0
  have h2 : q ^ r ≠ ⊤ := ENNReal.pow_ne_top hqtop
  rw [pow_add, mul_comm (q ^ n) (q ^ r), div_eq_mul_inv, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl h1) (Or.inl h2), ← mul_assoc, mul_comm (q ^ r) a, mul_assoc a,
    ← mul_assoc (q ^ r), ENNReal.mul_inv_cancel h1 h2, one_mul]

private lemma natCast_lt_enat_iff (n : ℕ) (x : ℕ∞) :
    (n : ℕ∞) < x ↔ ((n + 1 : ℕ) : ℕ∞) ≤ x := by
  cases x with
  | top => simp
  | coe a => exact_mod_cast Nat.add_one_le_iff.symm

/-! ### First-occurrence counts and one-word Guibas–Odlyzko bijections -/

section OneWord

variable {α : Type*} [Fintype α]

open Classical in
private noncomputable def goodSet (A : List α) (n : ℕ) : Finset (Fin n → α) :=
  Finset.univ.filter fun w : Fin n → α => ¬ A <:+: List.ofFn w

open Classical in
private noncomputable def firstSet (A : List α) (n : ℕ) : Finset (Fin n → α) :=
  Finset.univ.filter fun w : Fin n → α => A <:+: List.ofFn w ∧ ¬ A <:+: (List.ofFn w).dropLast

private noncomputable def firstCount (A : List α) (n : ℕ) : ℕ :=
  (firstSet A n).card

private lemma avoidCount_eq_card_goodSet (A : List α) (n : ℕ) :
    avoidCount A n = (goodSet A n).card := by
  classical
  simp only [avoidCount, goodSet, Cslib.Algorithms.Lean.StringMatching.exists_matchAt_iff_isInfix]

private lemma avoidCount_zero (A : List α) (hA : A ≠ []) : avoidCount A 0 = 1 := by
  classical
  have hnot : ¬ A <:+: ([] : List α) := by
    intro h
    have := length_le_of_isInfix h
    simp only [List.length_nil, Nat.le_zero, List.length_eq_zero_iff] at this
    exact hA this
  rw [avoidCount_eq_card_goodSet]
  simp [goodSet, hnot]

private lemma firstCount_eq_zero_of_lt (A : List α) {n : ℕ} (hn : n < A.length) :
    firstCount A n = 0 := by
  classical
  unfold firstCount firstSet
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ h
  have := length_le_of_isInfix h.1
  simp only [List.length_ofFn] at this
  omega

private lemma card_mul_avoidCount (A : List α) (n : ℕ) :
    Fintype.card α * avoidCount A n = avoidCount A (n + 1) + firstCount A (n + 1) := by
  classical
  let extSet : Finset (Fin (n + 1) → α) :=
    Finset.univ.filter fun w : Fin (n + 1) → α => ¬ A <:+: (List.ofFn w).dropLast
  have hcard_ext : extSet.card = Fintype.card α * avoidCount A n := by
    have hbij : extSet.card = ((Finset.univ : Finset α) ×ˢ goodSet A n).card := by
      refine Finset.card_bij (fun w _ => (Fin.snocEquiv (fun _ : Fin (n + 1) => α)).symm w)
        ?_ ?_ ?_
      · intro w hw
        simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [Finset.mem_product, Finset.mem_univ, true_and, goodSet, Finset.mem_filter,
          Fin.snocEquiv_symm_apply]
        rw [ofFn_dropLast] at hw
        exact hw
      · intro w₁ _ w₂ _ heq
        exact (Fin.snocEquiv (fun _ : Fin (n + 1) => α)).symm.injective heq
      · intro p hp
        simp only [Finset.mem_product, Finset.mem_univ, true_and, goodSet, Finset.mem_filter] at hp
        refine ⟨Fin.snocEquiv (fun _ : Fin (n + 1) => α) p, ?_, by simp⟩
        simp only [extSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.snocEquiv_apply,
          ofFn_snoc]
        rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
        simpa using hp
    rw [hbij, Finset.card_product, Finset.card_univ, avoidCount_eq_card_goodSet]
  have hunion : extSet = goodSet A (n + 1) ∪ firstSet A (n + 1) := by
    ext w
    simp only [extSet, goodSet, firstSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · intro h
      by_cases hin : A <:+: List.ofFn w
      · exact Or.inr ⟨hin, h⟩
      · exact Or.inl hin
    · rintro (h | ⟨_, h⟩)
      · exact fun hd => h (isInfix_of_dropLast hd)
      · exact h
  have hdisj : Disjoint (goodSet A (n + 1)) (firstSet A (n + 1)) := by
    rw [Finset.disjoint_left]
    intro w hg hf
    simp only [goodSet, firstSet, Finset.mem_filter, Finset.mem_univ, true_and] at hg hf
    exact hg hf.1
  rw [← hcard_ext, hunion, Finset.card_union_of_disjoint hdisj, avoidCount_eq_card_goodSet,
    firstCount]

variable [DecidableEq α]

private lemma avoidCount_eq_sum_firstCount (A : List α) (hA : A ≠ []) (n : ℕ) :
    avoidCount A n = ∑ r ∈ corrSet A A, firstCount A (n + r) := by
  classical
  have hAlen : 1 ≤ A.length := by
    cases A with
    | nil => contradiction
    | cons _ _ => simp
  let T : Finset (Σ r : ℕ, Fin (n + r) → α) :=
    (corrSet A A).sigma (fun r => firstSet A (n + r))
  have hTcard : T.card = ∑ r ∈ corrSet A A, firstCount A (n + r) := by
    simp [T, firstCount]
  rw [avoidCount_eq_card_goodSet, ← hTcard]
  have hfin : ∀ w : Fin n → α, ¬ A <:+: List.ofFn w →
      ∃ r ∈ corrSet A A, ∃ v ∈ firstSet A (n + r),
        List.ofFn v = (List.ofFn w ++ A).take (n + r) := by
    intro w hw
    let u := List.ofFn w ++ A
    let M : Finset ℕ := (Finset.Icc 1 A.length).filter fun r => A <:+: u.take (n + r)
    have hM_mem : A.length ∈ M := by
      simp only [M, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hAlen, le_rfl⟩, ?_⟩
      have htake : u.take (n + A.length) = u := by
        apply List.take_of_length_le
        simp [u]
      rw [htake]
      exact ⟨List.ofFn w, [], by simp [u]⟩
    set r := M.min' ⟨A.length, hM_mem⟩
    have hr_mem : r ∈ M := Finset.min'_mem M ⟨A.length, hM_mem⟩
    simp only [M, Finset.mem_filter, Finset.mem_Icc] at hr_mem
    rcases hr_mem with ⟨⟨hr1, hrA⟩, hinf⟩
    have htake_len : (u.take (n + r)).length = n + r := by
      simp only [List.length_take, u, List.length_append, List.length_ofFn]
      omega
    have hdl_not : ¬ A <:+: (u.take (n + r)).dropLast := by
      have hdl_eq : (u.take (n + r)).dropLast = u.take (n + r - 1) := by
        rw [List.dropLast_eq_take, htake_len, List.take_take, Nat.min_eq_left (by omega)]
      rw [hdl_eq]
      by_cases hr1' : r = 1
      · have htake_n : u.take (n + r - 1) = List.ofFn w := by
          have : n + r - 1 = n := by omega
          rw [this]
          simp [u]
        rw [htake_n]
        exact hw
      · intro hcontr
        have hpred_mem : r - 1 ∈ M := by
          simp only [M, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have : n + (r - 1) = n + r - 1 := by omega
          rw [this]
          exact hcontr
        have hle := Finset.min'_le M (r - 1) hpred_mem
        omega
    have hsuf : A <:+ u.take (n + r) := isSuffix_of_isInfix_not_dropLast hinf hdl_not
    have htake_split : u.take (n + r) = List.ofFn w ++ A.take r := by
      simp [u, List.take_append]
    rw [htake_split] at hsuf
    have hov : A.drop (A.length - r) = A.take r := suffix_append_overlap hrA hrA hsuf
    have hrcorr : r ∈ corrSet A A := by
      simp only [corrSet, Finset.mem_filter, Finset.mem_Icc, min_self]
      exact ⟨⟨hr1, hrA⟩, hov⟩
    let v : Fin (n + r) → α := fun i => (u.take (n + r))[i.1]'(by rw [htake_len]; exact i.isLt)
    have hv_ofFn : List.ofFn v = u.take (n + r) := by
      apply List.ext_getElem
      · simp [htake_len]
      · intro i hi1 _
        simp [v]
    have hv_mem : v ∈ firstSet A (n + r) := by
      simp only [firstSet, Finset.mem_filter, Finset.mem_univ, true_and, hv_ofFn]
      exact ⟨hinf, hdl_not⟩
    exact ⟨r, hrcorr, v, hv_mem, hv_ofFn⟩
  symm
  refine Finset.card_bij
    (fun (p : Σ r : ℕ, Fin (n + r) → α) _ => (fun i : Fin n => p.2 ⟨i.1, by omega⟩))
    ?_ ?_ ?_
  · intro p hp
    simp only [T, Finset.mem_sigma, corrSet, firstSet, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_univ, true_and, min_self] at hp
    rcases hp with ⟨⟨⟨hr1, _⟩, _⟩, ⟨_, hdl⟩⟩
    simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hin
    apply hdl
    rw [← take_ofFn_prefix p.2] at hin
    have htake_dl : (List.ofFn p.2).take n = ((List.ofFn p.2).dropLast).take n := by
      rw [List.dropLast_eq_take, List.length_ofFn, List.take_take, Nat.min_eq_left (by omega)]
    rw [htake_dl] at hin
    exact isInfix_of_take hin
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [T, Finset.mem_sigma, corrSet, firstSet, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_univ, true_and, min_self] at hp₁ hp₂
    rcases hp₁ with ⟨⟨⟨hr1₁, hrA₁⟩, hov₁⟩, ⟨hinf₁, hdl₁⟩⟩
    rcases hp₂ with ⟨⟨⟨hr1₂, hrA₂⟩, hov₂⟩, ⟨hinf₂, hdl₂⟩⟩
    set w : Fin n → α := fun i => p₁.2 ⟨i.1, by omega⟩
    have hv₁_eq : List.ofFn p₁.2 = List.ofFn w ++ A.take p₁.1 := by
      have hsuf : A <:+ List.ofFn p₁.2 := isSuffix_of_isInfix_not_dropLast hinf₁ hdl₁
      have hdrop : (List.ofFn p₁.2).drop n = A.take p₁.1 :=
        drop_of_suffix_eq (List.length_ofFn) hrA₁ hsuf hov₁
      rw [← List.take_append_drop n (List.ofFn p₁.2), take_ofFn_prefix p₁.2, hdrop]
    have hv₂_eq : List.ofFn p₂.2 = List.ofFn w ++ A.take p₂.1 := by
      have hsuf : A <:+ List.ofFn p₂.2 := isSuffix_of_isInfix_not_dropLast hinf₂ hdl₂
      have hdrop : (List.ofFn p₂.2).drop n = A.take p₂.1 :=
        drop_of_suffix_eq (List.length_ofFn) hrA₂ hsuf hov₂
      have hw₂ : List.ofFn (fun i : Fin n => p₂.2 ⟨i.1, by omega⟩) = List.ofFn w := by
        congr 1
        exact heq.symm
      rw [← List.take_append_drop n (List.ofFn p₂.2), take_ofFn_prefix p₂.2, hw₂, hdrop]
    have hr_eq : p₁.1 = p₂.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · apply hdl₂
        have hpref : List.ofFn p₁.2 = ((List.ofFn p₂.2).dropLast).take (n + p₁.1) := by
          rw [hv₁_eq, List.dropLast_eq_take, List.length_ofFn, List.take_take,
            Nat.min_eq_left (by omega), hv₂_eq, List.take_append, List.length_ofFn]
          have h1 : n + p₁.1 - n = p₁.1 := by omega
          have h2 : (List.ofFn w).take (n + p₁.1) = List.ofFn w :=
            List.take_of_length_le (by simp)
          rw [h1, h2, List.take_take, Nat.min_eq_left (by omega)]
        rw [hpref] at hinf₁
        exact isInfix_of_take hinf₁
      · apply hdl₁
        have hpref : List.ofFn p₂.2 = ((List.ofFn p₁.2).dropLast).take (n + p₂.1) := by
          rw [hv₂_eq, List.dropLast_eq_take, List.length_ofFn, List.take_take,
            Nat.min_eq_left (by omega), hv₁_eq, List.take_append, List.length_ofFn]
          have h1 : n + p₂.1 - n = p₂.1 := by omega
          have h2 : (List.ofFn w).take (n + p₂.1) = List.ofFn w :=
            List.take_of_length_le (by simp)
          rw [h1, h2, List.take_take, Nat.min_eq_left (by omega)]
        rw [hpref] at hinf₂
        exact isInfix_of_take hinf₂
    cases p₁ with
    | mk r₁ v₁ =>
      cases p₂ with
      | mk r₂ v₂ =>
        dsimp at hr_eq hv₁_eq hv₂_eq
        subst hr_eq
        congr 1
        exact List.ofFn_injective (hv₁_eq.trans hv₂_eq.symm)
  · intro w hw
    simp only [goodSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hfin w hw with ⟨r, hrcorr, v, hv_mem, hv_ofFn⟩
    refine ⟨⟨r, v⟩, ?_, ?_⟩
    · simp only [T, Finset.mem_sigma]
      exact ⟨hrcorr, hv_mem⟩
    · apply List.ofFn_injective
      rw [← take_ofFn_prefix v, hv_ofFn, List.take_take, Nat.min_eq_left (by omega)]
      simp

/-! ### Theorem 1: Guibas–Odlyzko avoidance generating function -/

/-- **The avoidance generating function** (Guibas–Odlyzko, in Odlyzko 1985): for a word `A` of
length `k ≥ 1` over any finite alphabet `α` of `q = |α|` letters, the series `G(x) = ∑_n f(n) x^n`
satisfies `G(x) · (x^k + (1 - q x) c(x)) = c(x)`, where `c(x) = ∑ x^{k-r}` (`corrSeries A`),
summed over `r ∈ corrSet A A`: the lengths `1 ≤ r ≤ k` for which the length-`r` suffix of `A`
equals its length-`r` prefix (`r = k` included); with `x = 1 / z` this is
`F(z) = z AA_z / (1 + (z - q) AA_z)`.

Odlyzko (1985) and Guibas–Odlyzko (1981) assume an alphabet of size `q ≥ 2`; the statement for
any finite alphabet `α` is proved here.

Source: Odlyzko (1985), presenting Guibas and Odlyzko (1981). -/
public theorem avoidSeries_mul_eq (A : List α) (hA : A ≠ []) :
    PowerSeries.mk (fun n => (avoidCount A n : ℤ)) *
        (PowerSeries.X ^ A.length + (1 - (Fintype.card α : PowerSeries ℤ) * PowerSeries.X) *
          corrSeries A) = corrSeries A := by
  let G : PowerSeries ℤ := PowerSeries.mk (fun n => (avoidCount A n : ℤ))
  let H : PowerSeries ℤ := PowerSeries.mk (fun n => (firstCount A n : ℤ))
  let q : PowerSeries ℤ := (Fintype.card α : PowerSeries ℤ)
  have hAlen : 1 ≤ A.length := by
    cases A with
    | nil => contradiction
    | cons _ _ => simp
  have h1 : (1 - q * PowerSeries.X) * G + H = 1 := by
    ext m
    rw [map_add, sub_mul, one_mul, map_sub]
    have hqC : q = PowerSeries.C (Fintype.card α : ℤ) := by simp [q]
    have hqXG : PowerSeries.coeff m (q * PowerSeries.X * G) =
        if m = 0 then 0 else (Fintype.card α : ℤ) * PowerSeries.coeff (m - 1) G := by
      rw [hqC, mul_assoc, PowerSeries.coeff_C_mul]
      have hX1 : (PowerSeries.X : PowerSeries ℤ) = PowerSeries.X ^ 1 := (pow_one _).symm
      rw [hX1, PowerSeries.coeff_X_pow_mul']
      split_ifs with h0 h1'
      · omega
      · simp
      · rfl
      · omega
    rw [hqXG]
    cases m with
    | zero =>
      simp only [↓reduceIte, sub_zero, G, H, PowerSeries.coeff_mk]
      rw [avoidCount_zero A hA, firstCount_eq_zero_of_lt A (by omega)]
      simp
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, G, H, PowerSeries.coeff_mk,
        PowerSeries.coeff_one]
      have hrec := card_mul_avoidCount A n
      have hrecZ : (Fintype.card α : ℤ) * (avoidCount A n : ℤ) =
          (avoidCount A (n + 1) : ℤ) + (firstCount A (n + 1) : ℤ) := by
        exact_mod_cast hrec
      omega
  have h2 : PowerSeries.X ^ A.length * G = corrSeries A * H := by
    ext m
    rw [PowerSeries.coeff_X_pow_mul', corrSeries, Finset.sum_mul, map_sum]
    have hsum :
        (∑ r ∈ corrSet A A, PowerSeries.coeff m (PowerSeries.X ^ (A.length - r) * H)) =
          if A.length ≤ m then (avoidCount A (m - A.length) : ℤ) else 0 := by
      have hterm : ∀ r ∈ corrSet A A,
          PowerSeries.coeff m (PowerSeries.X ^ (A.length - r) * H) =
            if A.length - r ≤ m then (firstCount A (m - (A.length - r)) : ℤ) else 0 := by
        intro r _
        rw [PowerSeries.coeff_X_pow_mul']
        simp [H]
      rw [Finset.sum_congr rfl hterm]
      split_ifs with hm
      · have hcast : (avoidCount A (m - A.length) : ℤ) =
            ∑ r ∈ corrSet A A, (firstCount A (m - A.length + r) : ℤ) := by
          rw [avoidCount_eq_sum_firstCount A hA (m - A.length), Nat.cast_sum]
        rw [hcast]
        refine Finset.sum_congr rfl fun r hr => ?_
        simp only [corrSet, Finset.mem_filter, Finset.mem_Icc, min_self] at hr
        have hle : A.length - r ≤ m := by omega
        have heq : m - (A.length - r) = m - A.length + r := by omega
        simp [hle, heq]
      · refine Finset.sum_eq_zero fun r hr => ?_
        simp only [corrSet, Finset.mem_filter, Finset.mem_Icc, min_self] at hr
        split_ifs with hle
        · have hlt : m - (A.length - r) < A.length := by omega
          rw [firstCount_eq_zero_of_lt A hlt]
          simp
        · rfl
    rw [hsum]
    simp [G]
  have hH : H = 1 - (1 - q * PowerSeries.X) * G := by
    calc
      H = (1 - q * PowerSeries.X) * G + H - (1 - q * PowerSeries.X) * G := by ring
      _ = 1 - (1 - q * PowerSeries.X) * G := by rw [h1]
  have h3 : PowerSeries.X ^ A.length * G = corrSeries A * (1 - (1 - q * PowerSeries.X) * G) := by
    rw [h2, hH]
  calc
    G * (PowerSeries.X ^ A.length + (1 - q * PowerSeries.X) * corrSeries A)
        = PowerSeries.X ^ A.length * G + corrSeries A * ((1 - q * PowerSeries.X) * G) := by ring
    _ = corrSeries A * (1 - (1 - q * PowerSeries.X) * G) +
          corrSeries A * ((1 - q * PowerSeries.X) * G) := by rw [h3]
    _ = corrSeries A := by ring

end OneWord

/-! ### Measure-theoretic prefix cylinder helpers -/

private def prefixCyl {α : Type*} {n : ℕ} (w : Fin n → α) : Set (ℕ → α) :=
  {ω | ∀ i : Fin n, ω i.1 = w i}

private lemma prefixCyl_eq_pi {α : Type*} {n : ℕ} (w : Fin n → α) :
    prefixCyl w =
      Set.pi (Finset.range n) (fun i => if h : i < n then {w ⟨i, h⟩} else Set.univ) := by
  ext ω
  simp only [prefixCyl, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  constructor
  · intro h i hi
    simp only [hi, ↓reduceDIte, Set.mem_singleton_iff]
    exact h ⟨i, hi⟩
  · intro h i
    have hi := h i.1 i.isLt
    simp only [i.isLt, ↓reduceDIte, Set.mem_singleton_iff] at hi
    exact hi

private lemma measurableSet_prefixCyl {α : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {n : ℕ} (w : Fin n → α) :
    MeasurableSet (prefixCyl w) := by
  rw [prefixCyl_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun i _ => by
    split_ifs <;> exact MeasurableSet.of_discrete

private lemma pairwiseDisjoint_prefixCyl {α : Type*} {n : ℕ} :
    Set.PairwiseDisjoint (Set.univ : Set (Fin n → α)) (prefixCyl (α := α)) := by
  intro w₁ _ w₂ _ hne
  rw [Function.onFun, Set.disjoint_left]
  intro ω h₁ h₂
  apply hne
  ext i
  exact (h₁ i).symm.trans (h₂ i)

private lemma textLaw_prefixCyl {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (hν : IsUniformLetterLaw ν) {n : ℕ} (w : Fin n → α) :
    textLaw ν (prefixCyl w) = ((Fintype.card α : ENNReal) ^ n)⁻¹ := by
  rw [prefixCyl_eq_pi, textLaw, Measure.infinitePi_pi]
  · have hprod :
        (∏ i ∈ Finset.range n, ν (if h : i < n then {w ⟨i, h⟩} else Set.univ)) =
          ∏ _i ∈ Finset.range n, (Fintype.card α : ENNReal)⁻¹ := by
      refine Finset.prod_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp only [hi, ↓reduceDIte]
      exact hν _
    rw [hprod, Finset.prod_const, Finset.card_range, ENNReal.inv_pow]
  · intro i _
    split_ifs <;> exact MeasurableSet.of_discrete

private lemma textLaw_biUnion_prefixCyl {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (hν : IsUniformLetterLaw ν) {n : ℕ} (S : Finset (Fin n → α)) :
    textLaw ν (⋃ w ∈ S, prefixCyl w) = (S.card : ENNReal) / (Fintype.card α : ENNReal) ^ n := by
  rw [measure_biUnion_finset]
  · simp_rw [textLaw_prefixCyl ν hν, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  · intro w₁ _ w₂ _ hne
    exact pairwiseDisjoint_prefixCyl (Set.mem_univ w₁) (Set.mem_univ w₂) hne
  · intro w _
    exact measurableSet_prefixCyl w

private lemma measurableSet_biUnion_prefixCyl {α : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] {n : ℕ} (S : Finset (Fin n → α)) :
    MeasurableSet (⋃ w ∈ S, prefixCyl w) :=
  Finset.measurableSet_biUnion S fun w _ => measurableSet_prefixCyl w

private lemma infix_prefix_iff_exists_hit {α : Type*} (A : List α) (ω : ℕ → α) (n : ℕ) :
    A <:+: List.ofFn (fun i : Fin n => ω i.1) ↔
      ∃ m ≤ n, A.length ≤ m ∧ (List.range A.length).map (fun i => ω (m - A.length + i)) = A := by
  constructor
  · rintro ⟨s, t, hst⟩
    have hlen : s.length + A.length + t.length = n := by
      have := congrArg List.length hst
      simpa only [List.length_append, List.length_ofFn] using this
    refine ⟨s.length + A.length, by omega, by omega, ?_⟩
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range]
      have hidx : s.length + A.length - A.length + i = s.length + i := by omega
      rw [hidx]
      have hget := congrArg (fun l : List α => l[s.length + i]?) hst
      have hL : (s ++ A ++ t)[s.length + i]? = some A[i] := by
        rw [List.append_assoc, List.getElem?_append_right (by omega)]
        have : s.length + i - s.length = i := by omega
        rw [this, List.getElem?_append_left hi2, List.getElem?_eq_getElem hi2]
      have hR : (List.ofFn (fun j : Fin n => ω j.1))[s.length + i]? = some (ω (s.length + i)) := by
        rw [List.getElem?_eq_getElem (by simp; omega)]
        simp
      rw [hL, hR] at hget
      exact Option.some.inj hget.symm
  · rintro ⟨m, hmn, hAm, hmap⟩
    let l := List.ofFn (fun i : Fin n => ω i.1)
    refine ⟨l.take (m - A.length), l.drop m, ?_⟩
    have hmid : (l.take m).drop (m - A.length) = A := by
      apply List.ext_getElem
      · simp only [List.length_drop, List.length_take, l, List.length_ofFn]
        omega
      · intro i hi1 hi2
        have hi_lt : i < A.length := hi2
        have hget := congrArg (fun xs : List α => xs[i]?) hmap
        rw [List.getElem?_map, List.getElem?_range hi_lt, Option.map_some,
          List.getElem?_eq_getElem hi_lt] at hget
        have hω : ω (m - A.length + i) = A[i] := Option.some.inj hget
        simp only [List.getElem_drop, List.getElem_take, l, List.getElem_ofFn, hω]
    have hsplit : l.take (m - A.length) ++ (l.take m).drop (m - A.length) = l.take m := by
      have htake : l.take (m - A.length) = (l.take m).take (m - A.length) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      rw [htake, List.take_append_drop]
    rw [hmid] at hsplit
    rw [hsplit, List.take_append_drop]

private lemma lt_waitingTime_iff {α : Type*} (A : List α) (ω : ℕ → α) (n : ℕ) :
    (n : ℕ∞) < waitingTime A ω ↔ ¬ A <:+: List.ofFn (fun i : Fin n => ω i.1) := by
  rw [natCast_lt_enat_iff, waitingTime]
  simp only [le_iInf_iff, Nat.cast_le]
  rw [infix_prefix_iff_exists_hit]
  push Not
  constructor
  · intro h m hmn hAm hmap
    have := h m ⟨hAm, hmap⟩
    omega
  · intro h m ⟨hAm, hmap⟩
    by_contra hlt
    exact h m (by omega) hAm hmap

private lemma set_lt_waitingTime_eq {α : Type*} [Fintype α]
    (A : List α) (n : ℕ) :
    {ω : ℕ → α | (n : ℕ∞) < waitingTime A ω} = ⋃ w ∈ goodSet A n, prefixCyl w := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, lt_waitingTime_iff, Set.mem_iUnion, goodSet, Finset.mem_filter,
    Finset.mem_univ, true_and, prefixCyl]
  constructor
  · intro h
    refine ⟨fun i => ω i.1, h, fun _ => rfl⟩
  · rintro ⟨w, hw, hω⟩
    have hfun : (fun i : Fin n => ω i.1) = w := funext hω
    rw [hfun]
    exact hw

private lemma textLaw_lt_waitingTime {α : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (hν : IsUniformLetterLaw ν) (A : List α) (n : ℕ) :
    textLaw ν {ω | (n : ℕ∞) < waitingTime A ω} =
      (avoidCount A n : ENNReal) / (Fintype.card α : ENNReal) ^ n := by
  classical
  rw [set_lt_waitingTime_eq, textLaw_biUnion_prefixCyl ν hν, avoidCount_eq_card_goodSet]

private lemma waitingTime_eq_iff {α : Type*} (A : List α) (hA : A ≠ []) (ω : ℕ → α) (n : ℕ) :
    waitingTime A ω = (n : ℕ∞) ↔
      A <:+: List.ofFn (fun i : Fin n => ω i.1) ∧
        ¬ A <:+: (List.ofFn (fun i : Fin n => ω i.1)).dropLast := by
  have hAlen : 1 ≤ A.length := by
    cases A with
    | nil => contradiction
    | cons _ _ => simp
  cases n with
  | zero =>
    constructor
    · intro h0
      have hge : (1 : ℕ∞) ≤ waitingTime A ω := by
        unfold waitingTime
        simp only [le_iInf_iff]
        intro m ⟨hAm, _⟩
        exact_mod_cast (le_trans hAlen hAm)
      rw [h0] at hge
      exact absurd hge (by decide)
    · rintro ⟨hin, _⟩
      have := length_le_of_isInfix hin
      simp only [List.length_ofFn] at this
      omega
  | succ k =>
    have hle_iff : waitingTime A ω ≤ ((k + 1 : ℕ) : ℕ∞) ↔
        A <:+: List.ofFn (fun i : Fin (k + 1) => ω i.1) := by
      rw [← not_lt, lt_waitingTime_iff, not_not]
    have hgt_iff : (k : ℕ∞) < waitingTime A ω ↔
        ¬ A <:+: (List.ofFn (fun i : Fin (k + 1) => ω i.1)).dropLast := by
      rw [lt_waitingTime_iff, ofFn_dropLast]
      rfl
    constructor
    · intro heq
      refine ⟨hle_iff.mp (le_of_eq heq), hgt_iff.mp ?_⟩
      rw [heq]
      exact_mod_cast Nat.lt_succ_self k
    · rintro ⟨h1, h2⟩
      have hle : waitingTime A ω ≤ ((k + 1 : ℕ) : ℕ∞) := hle_iff.mpr h1
      have hlt : (k : ℕ∞) < waitingTime A ω := hgt_iff.mpr h2
      have hge : ((k + 1 : ℕ) : ℕ∞) ≤ waitingTime A ω := (natCast_lt_enat_iff k _).mp hlt
      exact le_antisymm hle hge

private lemma avoidCount_block_bound {α : Type*} [Fintype α]
    (A : List α) (hA : A ≠ []) (t : ℕ) :
    avoidCount A (t * A.length) ≤ (Fintype.card α ^ A.length - 1) ^ t := by
  classical
  set k := A.length
  let badBlock : Fin k → α := fun j => A[j.1]'j.isLt
  let goodBlocks : Finset (Fin k → α) := Finset.univ.filter (fun v : Fin k → α => v ≠ badBlock)
  have hcard_block : goodBlocks.card = Fintype.card α ^ k - 1 := by
    have h1 : goodBlocks = Finset.univ.erase badBlock := by
      ext v
      simp [goodBlocks]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  let target : Finset (Fin t → (Fin k → α)) := Fintype.piFinset (fun _ : Fin t => goodBlocks)
  have hcard_target : target.card = (Fintype.card α ^ k - 1) ^ t := by
    simp [target, Fintype.card_piFinset, hcard_block]
  rw [avoidCount_eq_card_goodSet, ← hcard_target]
  let f : (Fin (t * k) → α) → (Fin t → (Fin k → α)) :=
    fun w i j => w ⟨i.1 * k + j.1, by
      have hi : i.1 + 1 ≤ t := i.isLt
      have hmul : (i.1 + 1) * k ≤ t * k := Nat.mul_le_mul_right k hi
      linarith [j.isLt]⟩
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro w hw
    simp only [goodSet, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    simp only [target, Finset.mem_coe, Fintype.mem_piFinset, goodBlocks, Finset.mem_filter,
      Finset.mem_univ, true_and]
    intro i heq
    apply hw
    have hof : List.ofFn (f w i) = A := by
      rw [heq]
      apply List.ext_getElem
      · simp [k]
      · intro j hj1 _
        simp [badBlock]
    let l := List.ofFn w
    refine ⟨l.take (i.1 * k), l.drop ((i.1 + 1) * k), ?_⟩
    have hmid : (l.take ((i.1 + 1) * k)).drop (i.1 * k) = A := by
      rw [← hof]
      apply List.ext_getElem
      · have hi : (i.1 + 1) * k ≤ t * k := Nat.mul_le_mul_right k i.isLt
        simp only [List.length_drop, List.length_take, l, List.length_ofFn, Nat.min_eq_left hi]
        rw [add_mul, one_mul]
        omega
      · intro j hj1 hj2
        simp only [List.getElem_drop, List.getElem_take, l, List.getElem_ofFn, f]
    have hsplit : l.take (i.1 * k) ++ (l.take ((i.1 + 1) * k)).drop (i.1 * k) =
        l.take ((i.1 + 1) * k) := by
      have htake : l.take (i.1 * k) = (l.take ((i.1 + 1) * k)).take (i.1 * k) := by
        rw [List.take_take, Nat.min_eq_left (by nlinarith)]
      rw [htake, List.take_append_drop]
    rw [hmid] at hsplit
    rw [hsplit, List.take_append_drop]
  · intro w₁ _ w₂ _ heq
    ext m
    have hk_pos : 0 < k := by
      cases A with
      | nil => contradiction
      | cons _ _ => simp [k]
    have hq_lt : m.1 / k < t := (Nat.div_lt_iff_lt_mul hk_pos).mpr m.isLt
    have hr_lt : m.1 % k < k := Nat.mod_lt m.1 hk_pos
    have hpoint := congrFun (congrFun heq ⟨m.1 / k, hq_lt⟩) ⟨m.1 % k, hr_lt⟩
    dsimp [f] at hpoint
    have hidx : (⟨m.1 / k * k + m.1 % k, by
        have := Nat.div_add_mod m.1 k
        have h1 : m.1 / k * k = k * (m.1 / k) := mul_comm _ _
        omega⟩ : Fin (t * k)) = m := by
      ext
      dsimp
      have := Nat.div_add_mod m.1 k
      have h1 : m.1 / k * k = k * (m.1 / k) := mul_comm _ _
      omega
    simpa [hidx] using hpoint

private lemma tsum_firstCount_div_eq_one {α : Type*} [Fintype α]
    (A : List α) (hA : A ≠ []) (hq : 2 ≤ Fintype.card α) :
    (∑' m : ℕ, (firstCount A m : ENNReal) / (Fintype.card α : ENNReal) ^ m) = 1 := by
  set q : ℕ := Fintype.card α
  set qE : ENNReal := (q : ENNReal)
  have hq0 : qE ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqtop : qE ≠ ⊤ := ENNReal.natCast_ne_top q
  let u : ℕ → ENNReal := fun n => (avoidCount A n : ENNReal) / qE ^ n
  let p : ℕ → ENNReal := fun n => (firstCount A n : ENNReal) / qE ^ n
  have hstep : ∀ n : ℕ, u n = u (n + 1) + p (n + 1) := by
    intro n
    have hrec : (q : ENNReal) * (avoidCount A n : ENNReal) =
        (avoidCount A (n + 1) : ENNReal) + (firstCount A (n + 1) : ENNReal) := by
      exact_mod_cast card_mul_avoidCount A n
    have hpow : qE ^ (n + 1) = qE * qE ^ n := by rw [pow_succ']
    calc
      u n = (qE * (avoidCount A n : ENNReal)) / (qE * qE ^ n) := by
            simp only [u]
            rw [ENNReal.mul_div_mul_left _ _ hq0 hqtop]
      _ = ((avoidCount A (n + 1) : ENNReal) + (firstCount A (n + 1) : ENNReal)) / qE ^ (n + 1) := by
            rw [hrec, hpow]
      _ = u (n + 1) + p (n + 1) := by
            simp only [u, p, ENNReal.add_div]
  have htelesc : ∀ N : ℕ, (∑ m ∈ Finset.range (N + 1), p m) + u N = 1 := by
    intro N
    induction N with
    | zero =>
      have hAlen : 0 < A.length := by
        cases A with
        | nil => contradiction
        | cons _ _ => simp
      simp only [Finset.sum_range_one, p, u, firstCount_eq_zero_of_lt A hAlen,
        avoidCount_zero A hA, Nat.cast_zero, zero_add, Nat.cast_one, pow_zero, div_one]
    | succ N ih =>
      rw [Finset.sum_range_succ, add_assoc, add_comm (p (N + 1)) (u (N + 1)), ← hstep N, ih]
  have hle_one : ∑' m : ℕ, p m ≤ 1 := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    cases N with
    | zero => simp
    | succ N' =>
      calc
        ∑ m ∈ Finset.range (N' + 1), p m
            ≤ (∑ m ∈ Finset.range (N' + 1), p m) + u N' := le_self_add
        _ = 1 := htelesc N'
  have hne_top : ∑' m : ℕ, p m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hle_one
  have htoReal_le : (∑' m : ℕ, p m).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle_one
  have htoReal_ge : 1 ≤ (∑' m : ℕ, p m).toReal := by
    set k := A.length
    have hk_pos : 1 ≤ k := by
      cases A with
      | nil => contradiction
      | cons _ _ => simp [k]
    have hqk_ge : 2 ≤ q ^ k := by
      calc
        2 ≤ q := hq
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk_pos
    let r : ℝ := ((q ^ k - 1 : ℕ) : ℝ) / ((q ^ k : ℕ) : ℝ)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by
      have hpos : (0 : ℝ) < ((q ^ k : ℕ) : ℝ) := by positivity
      rw [div_lt_one hpos]
      have hlt : q ^ k - 1 < q ^ k := by omega
      exact_mod_cast hlt
    have htend : Filter.Tendsto (fun t : ℕ => 1 - r ^ t) Filter.atTop (nhds 1) := by
      have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun t => ?_)
    have hsum_le : ∑ m ∈ Finset.range (t * k + 1), p m ≤ ∑' m : ℕ, p m :=
      sum_le_tsum _
    have hsum_top : ∑ m ∈ Finset.range (t * k + 1), p m ≠ ⊤ :=
      ne_top_of_le_ne_top hne_top hsum_le
    have hu_top : u (t * k) ≠ ⊤ := by
      simp only [u]
      exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (pow_ne_zero _ hq0)
    have hadd_real : (∑ m ∈ Finset.range (t * k + 1), p m).toReal + (u (t * k)).toReal = 1 := by
      have h1 := congrArg ENNReal.toReal (htelesc (t * k))
      rw [ENNReal.toReal_add hsum_top hu_top, ENNReal.toReal_one] at h1
      exact h1
    have hu_le : (u (t * k)).toReal ≤ r ^ t := by
      have hb := avoidCount_block_bound A hA t
      have hu_real : (u (t * k)).toReal = (avoidCount A (t * k) : ℝ) / ((q : ℝ) ^ (t * k)) := by
        simp only [u, qE]
        rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_natCast]
      rw [hu_real]
      have hpow_eq : (q : ℝ) ^ (t * k) = (((q ^ k : ℕ) : ℝ)) ^ t := by
        rw [mul_comm, pow_mul]
        push_cast
        rfl
      rw [hpow_eq, div_pow]
      have hpos : (0 : ℝ) < (((q ^ k : ℕ) : ℝ)) ^ t := by positivity
      refine (div_le_div_iff_of_pos_right hpos).mpr ?_
      exact_mod_cast hb
    have hmono : (∑ m ∈ Finset.range (t * k + 1), p m).toReal ≤ (∑' m : ℕ, p m).toReal :=
      ENNReal.toReal_mono hne_top hsum_le
    linarith
  have htoReal_eq : (∑' m : ℕ, p m).toReal = (1 : ENNReal).toReal := by
    rw [ENNReal.toReal_one]
    exact le_antisymm htoReal_le htoReal_ge
  exact (ENNReal.toReal_eq_toReal_iff' hne_top ENNReal.one_ne_top).mp htoReal_eq

private lemma tsum_shift_eq_of_zero_lt (f : ℕ → ENNReal) {r : ℕ}
    (hz : ∀ m < r, f m = 0) :
    (∑' n : ℕ, f (n + r)) = ∑' m : ℕ, f m := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat]
  apply le_antisymm
  · refine iSup_le fun N => ?_
    refine le_trans ?_ (le_iSup (fun M => ∑ m ∈ Finset.range M, f m) (r + N))
    rw [Finset.sum_range_add,
      Finset.sum_eq_zero (fun m hm => hz m (Finset.mem_range.mp hm)), zero_add]
    have hcomm : ∀ n ∈ Finset.range N, f (n + r) = f (r + n) := fun n _ => by rw [add_comm]
    rw [Finset.sum_congr rfl hcomm]
  · refine iSup_le fun M => ?_
    refine le_trans ?_ (le_iSup (fun N => ∑ n ∈ Finset.range N, f (n + r)) M)
    have hle : ∑ m ∈ Finset.range M, f m ≤ ∑ m ∈ Finset.range (r + M), f m :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_add_left M r))
    rw [Finset.sum_range_add,
      Finset.sum_eq_zero (fun m hm => hz m (Finset.mem_range.mp hm)), zero_add] at hle
    have hcomm : ∀ n ∈ Finset.range M, f (r + n) = f (n + r) := fun n _ => by rw [add_comm]
    rwa [Finset.sum_congr rfl hcomm] at hle

private lemma coe_enat_eq_tsum_indicator (x : ℕ∞) :
    ((x : ℕ∞) : ENNReal) = ∑' n : ℕ, if (n : ℕ∞) < x then (1 : ENNReal) else 0 := by
  cases x with
  | top =>
    have h1 : ∀ n : ℕ, (if (n : ℕ∞) < ⊤ then (1 : ENNReal) else 0) = 1 := fun n => by
      simp
    simp_rw [h1]
    rw [ENNReal.tsum_eq_iSup_nat]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.iSup_natCast.symm
  | coe m =>
    have hsum : (∑' n : ℕ, if (n : ℕ∞) < (m : ℕ∞) then (1 : ENNReal) else 0) =
        ∑ n ∈ Finset.range m, (1 : ENNReal) := by
      rw [tsum_eq_sum (s := Finset.range m)]
      · refine Finset.sum_congr rfl fun n hn => ?_
        have hlt : (n : ℕ∞) < (m : ℕ∞) := by exact_mod_cast Finset.mem_range.mp hn
        simp [hlt]
      · intro n hn
        have hnot : ¬ ((n : ℕ∞) < (m : ℕ∞)) := by
          rw [Nat.cast_lt]
          exact fun h => hn (Finset.mem_range.mpr h)
        simp [hnot]
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rfl

/-! ### Theorem 2: Expected waiting time until a word first appears -/

/-- **Expected waiting time** (Guibas–Odlyzko, in Odlyzko 1985): for i.i.d. letters over an
alphabet of `q = |α| ≥ 2` letters with the discrete measurable structure, each letter having
probability `1 / q` under the probability measure `ν`, and a nonempty word `A`, the expected
waiting time until `A` first appears is `F(q) = q AA_q = ∑ q^r`, summed over `r ∈ corrSet A A`:
the lengths `1 ≤ r ≤ |A|` for which the length-`r` suffix of `A` equals its length-`r` prefix
(`r = |A|` included).

Source: Odlyzko (1985), presenting Guibas and Odlyzko (1981); for every alphabet size, Peres
(2009), Section 1.1. -/
public theorem lintegral_waitingTime {α : Type*} [DecidableEq α] [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (hν : IsUniformLetterLaw ν)
    (hq : 2 ≤ Fintype.card α) (A : List α) (hA : A ≠ []) :
    ∫⁻ ω, ((waitingTime A ω : ℕ∞) : ENNReal) ∂textLaw ν =
      ∑ r ∈ corrSet A A, (Fintype.card α : ENNReal) ^ r := by
  set qE : ENNReal := (Fintype.card α : ENNReal)
  have hq0 : qE ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqtop : qE ≠ ⊤ := ENNReal.natCast_ne_top _
  have hint :
      ∫⁻ ω, ((waitingTime A ω : ℕ∞) : ENNReal) ∂textLaw ν =
        ∑' n : ℕ, textLaw ν {ω | (n : ℕ∞) < waitingTime A ω} := by
    have heq : (fun ω => ((waitingTime A ω : ℕ∞) : ENNReal)) =
        fun ω => ∑' n : ℕ, Set.indicator {ω' | (n : ℕ∞) < waitingTime A ω'} 1 ω := by
      ext ω
      rw [coe_enat_eq_tsum_indicator]
      refine tsum_congr fun n => ?_
      simp [Set.indicator]
    rw [heq, lintegral_tsum]
    · refine tsum_congr fun n => ?_
      rw [lintegral_indicator_one]
      rw [set_lt_waitingTime_eq]
      exact measurableSet_biUnion_prefixCyl _
    · intro n
      refine Measurable.aemeasurable ?_
      refine Measurable.indicator measurable_const ?_
      rw [set_lt_waitingTime_eq]
      exact measurableSet_biUnion_prefixCyl _
  rw [hint]
  simp_rw [textLaw_lt_waitingTime ν hν]
  have hterm : ∀ n : ℕ,
      (avoidCount A n : ENNReal) / qE ^ n =
        ∑ r ∈ corrSet A A, qE ^ r * ((firstCount A (n + r) : ENNReal) / qE ^ (n + r)) := by
    intro n
    rw [avoidCount_eq_sum_firstCount A hA n, Nat.cast_sum, ENNReal.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact ennreal_mul_div_pow_add qE hq0 hqtop _ n r
  rw [tsum_congr hterm, tsum_finset_sum_ennreal]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [ENNReal.tsum_mul_left]
  simp only [corrSet, Finset.mem_filter, Finset.mem_Icc, min_self] at hr
  have hshift :
      (∑' n : ℕ, (firstCount A (n + r) : ENNReal) / qE ^ (n + r)) =
        ∑' m : ℕ, (firstCount A m : ENNReal) / qE ^ m := by
    refine tsum_shift_eq_of_zero_lt (fun m => (firstCount A m : ENNReal) / qE ^ m) fun m hm => ?_
    rw [firstCount_eq_zero_of_lt A (lt_of_lt_of_le hm hr.1.2)]
    simp
  rw [hshift, tsum_firstCount_div_eq_one A hA hq, mul_one]

/-! ### Two-word avoidance bijection and Conway's odds -/

section TwoWords

variable {α : Type*} [DecidableEq α] [Fintype α]

open Classical in
private noncomputable def goodSet₂ (A B : List α) (n : ℕ) : Finset (Fin n → α) :=
  Finset.univ.filter fun w : Fin n → α => ¬ A <:+: List.ofFn w ∧ ¬ B <:+: List.ofFn w

open Classical in
private noncomputable def winSetA (A B : List α) (n : ℕ) : Finset (Fin n → α) :=
  Finset.univ.filter fun w : Fin n → α =>
    A <:+: List.ofFn w ∧ ¬ A <:+: (List.ofFn w).dropLast ∧ ¬ B <:+: (List.ofFn w).dropLast

private noncomputable def avoidCount₂ (A B : List α) (n : ℕ) : ℕ :=
  (goodSet₂ A B n).card

private noncomputable def winCountA (A B : List α) (n : ℕ) : ℕ :=
  (winSetA A B n).card

private lemma avoidCount₂_comm (A B : List α) (n : ℕ) :
    avoidCount₂ A B n = avoidCount₂ B A n := by
  classical
  unfold avoidCount₂ goodSet₂
  congr 1
  ext w
  simp [and_comm]

private lemma winCountA_eq_zero_of_lt (A B : List α) {n : ℕ} (hn : n < A.length) :
    winCountA A B n = 0 := by
  classical
  unfold winCountA winSetA
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro w _ h
  have := length_le_of_isInfix h.1
  simp only [List.length_ofFn] at this
  omega

private lemma avoidCount₂_eq_sum_winCount (A B : List α) (hA : A ≠ [])
    (hAB : ¬ A <:+: B) (hBA : ¬ B <:+: A) (n : ℕ) :
    avoidCount₂ A B n =
      (∑ r ∈ corrSet A A, winCountA A B (n + r)) +
        ∑ r ∈ corrSet B A, winCountA B A (n + r) := by
  classical
  have hAlen : 1 ≤ A.length := by
    cases A with
    | nil => contradiction
    | cons _ _ => simp
  let T₁ : Finset (Σ r : ℕ, Fin (n + r) → α) :=
    (corrSet A A).sigma (fun r => winSetA A B (n + r))
  let T₂ : Finset (Σ r : ℕ, Fin (n + r) → α) :=
    (corrSet B A).sigma (fun r => winSetA B A (n + r))
  let T : Finset ((Σ r : ℕ, Fin (n + r) → α) ⊕ (Σ r : ℕ, Fin (n + r) → α)) :=
    T₁.disjSum T₂
  have hTcard : T.card =
      (∑ r ∈ corrSet A A, winCountA A B (n + r)) +
        ∑ r ∈ corrSet B A, winCountA B A (n + r) := by
    simp [T, T₁, T₂, winCountA]
  rw [avoidCount₂, ← hTcard]
  let proj : (Σ r : ℕ, Fin (n + r) → α) ⊕ (Σ r : ℕ, Fin (n + r) → α) → (Fin n → α) :=
    Sum.elim
      (fun x => fun i : Fin n => x.2 ⟨i.1, by omega⟩)
      (fun x => fun i : Fin n => x.2 ⟨i.1, by omega⟩)
  have hword : ∀ p ∈ T,
      let r := Sum.elim Sigma.fst Sigma.fst p
      let l := Sum.elim (fun x : Σ r : ℕ, Fin (n + r) → α => List.ofFn x.2)
        (fun x : Σ r : ℕ, Fin (n + r) → α => List.ofFn x.2) p
      l = List.ofFn (proj p) ++ A.take r ∧
        1 ≤ r ∧ ¬ A <:+: l.dropLast ∧ ¬ B <:+: l.dropLast ∧ (A <:+: l ∨ B <:+: l) := by
    intro p hp
    cases p with
    | inl x =>
      have hx : x ∈ T₁ := Finset.inl_mem_disjSum.mp hp
      simp only [T₁, Finset.mem_sigma, corrSet, winSetA, Finset.mem_filter,
        Finset.mem_Icc, Finset.mem_univ, true_and, min_self] at hx
      rcases hx with ⟨⟨⟨hr1, hrA⟩, hov⟩, ⟨hinf, hdlA, hdlB⟩⟩
      have hsuf : A <:+ List.ofFn x.2 := isSuffix_of_isInfix_not_dropLast hinf hdlA
      have hdrop : (List.ofFn x.2).drop n = A.take x.1 :=
        drop_of_suffix_eq (List.length_ofFn) hrA hsuf hov
      refine ⟨?_, hr1, hdlA, hdlB, Or.inl hinf⟩
      dsimp [proj]
      rw [← List.take_append_drop n (List.ofFn x.2), take_ofFn_prefix x.2, hdrop]
    | inr x =>
      have hx : x ∈ T₂ := Finset.inr_mem_disjSum.mp hp
      simp only [T₂, Finset.mem_sigma, corrSet, winSetA, Finset.mem_filter,
        Finset.mem_Icc, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨⟨⟨hr1, hmin⟩, hov⟩, ⟨hinf, hdlB, hdlA⟩⟩
      have hrB : x.1 ≤ B.length := le_trans hmin (Nat.min_le_left _ _)
      have hsuf : B <:+ List.ofFn x.2 := isSuffix_of_isInfix_not_dropLast hinf hdlB
      have hdrop : (List.ofFn x.2).drop n = A.take x.1 :=
        drop_of_suffix_eq (List.length_ofFn) hrB hsuf hov
      refine ⟨?_, hr1, hdlA, hdlB, Or.inr hinf⟩
      dsimp [proj]
      rw [← List.take_append_drop n (List.ofFn x.2), take_ofFn_prefix x.2, hdrop]
  symm
  refine Finset.card_bij (fun p _ => proj p) ?_ ?_ ?_
  · intro p hp
    rcases hword p hp with ⟨hl_eq, hr1, hdlA, hdlB, _⟩
    set r := Sum.elim Sigma.fst Sigma.fst p
    set l := Sum.elim (fun x : Σ r : ℕ, Fin (n + r) → α => List.ofFn x.2)
      (fun x : Σ r : ℕ, Fin (n + r) → α => List.ofFn x.2) p
    have hl_len : l.length = n + r := by cases p <;> simp [l, r]
    have htake_dl : List.ofFn (proj p) = l.dropLast.take n := by
      rw [List.dropLast_eq_take, hl_len, List.take_take, Nat.min_eq_left (by omega),
        hl_eq, List.take_append, List.length_ofFn, Nat.sub_self, List.take_zero, List.append_nil,
        List.take_of_length_le (by simp)]
    simp only [goodSet₂, Finset.mem_filter, Finset.mem_univ, true_and, htake_dl]
    exact ⟨fun h => hdlA (isInfix_of_take h), fun h => hdlB (isInfix_of_take h)⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases hword p₁ hp₁ with ⟨hl₁_eq, _, hdlA₁, hdlB₁, hinf₁⟩
    rcases hword p₂ hp₂ with ⟨hl₂_eq, _, hdlA₂, hdlB₂, hinf₂⟩
    set r₁ := Sum.elim Sigma.fst Sigma.fst p₁
    set r₂ := Sum.elim Sigma.fst Sigma.fst p₂
    set l₁ := Sum.elim (fun x : Σ r : ℕ, Fin (n + r) → α => List.ofFn x.2)
      (fun x : Σ r : ℕ, Fin (n + r) → α => List.ofFn x.2) p₁
    set l₂ := Sum.elim (fun x : Σ r : ℕ, Fin (n + r) → α => List.ofFn x.2)
      (fun x : Σ r : ℕ, Fin (n + r) → α => List.ofFn x.2) p₂
    have hl₁_len : l₁.length = n + r₁ := by cases p₁ <;> simp [l₁, r₁]
    have hl₂_len : l₂.length = n + r₂ := by cases p₂ <;> simp [l₂, r₂]
    have hr_eq : r₁ = r₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hpref : l₁ = l₂.dropLast.take (n + r₁) := by
          rw [hl₁_eq, heq, List.dropLast_eq_take, hl₂_len, List.take_take,
            Nat.min_eq_left (by omega), hl₂_eq, List.take_append, List.length_ofFn]
          have h1 : n + r₁ - n = r₁ := by omega
          have h2 : (List.ofFn (proj p₂)).take (n + r₁) = List.ofFn (proj p₂) :=
            List.take_of_length_le (by simp)
          rw [h1, h2, List.take_take, Nat.min_eq_left (by omega)]
        rcases hinf₁ with hA₁ | hB₁
        · rw [hpref] at hA₁; exact hdlA₂ (isInfix_of_take hA₁)
        · rw [hpref] at hB₁; exact hdlB₂ (isInfix_of_take hB₁)
      · have hpref : l₂ = l₁.dropLast.take (n + r₂) := by
          rw [hl₂_eq, ← heq, List.dropLast_eq_take, hl₁_len, List.take_take,
            Nat.min_eq_left (by omega), hl₁_eq, List.take_append, List.length_ofFn]
          have h1 : n + r₂ - n = r₂ := by omega
          have h2 : (List.ofFn (proj p₁)).take (n + r₂) = List.ofFn (proj p₁) :=
            List.take_of_length_le (by simp)
          rw [h1, h2, List.take_take, Nat.min_eq_left (by omega)]
        rcases hinf₂ with hA₂ | hB₂
        · rw [hpref] at hA₂; exact hdlA₁ (isInfix_of_take hA₂)
        · rw [hpref] at hB₂; exact hdlB₁ (isInfix_of_take hB₂)
    have hl_eq : l₁ = l₂ := by rw [hl₁_eq, hl₂_eq, heq, hr_eq]
    cases p₁ with
    | inl x₁ =>
      cases p₂ with
      | inl x₂ =>
        rcases x₁ with ⟨rx₁, vx₁⟩
        rcases x₂ with ⟨rx₂, vx₂⟩
        dsimp [r₁, r₂, l₁, l₂] at hr_eq hl_eq
        subst hr_eq
        congr 2
        exact List.ofFn_injective hl_eq
      | inr x₂ =>
        exfalso
        have hx₁ := Finset.inl_mem_disjSum.mp hp₁
        have hx₂ := Finset.inr_mem_disjSum.mp hp₂
        simp only [T₁, T₂, Finset.mem_sigma, winSetA, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx₁ hx₂
        have hsufA : A <:+ l₁ := isSuffix_of_isInfix_not_dropLast hx₁.2.1 hx₁.2.2.1
        have hsufB : B <:+ l₁ := by
          rw [hl_eq]
          exact isSuffix_of_isInfix_not_dropLast hx₂.2.1 hx₂.2.2.1
        exact not_both_isSuffix hsufA hsufB hAB hBA
    | inr x₁ =>
      cases p₂ with
      | inl x₂ =>
        exfalso
        have hx₁ := Finset.inr_mem_disjSum.mp hp₁
        have hx₂ := Finset.inl_mem_disjSum.mp hp₂
        simp only [T₁, T₂, Finset.mem_sigma, winSetA, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx₁ hx₂
        have hsufB : B <:+ l₁ := isSuffix_of_isInfix_not_dropLast hx₁.2.1 hx₁.2.2.1
        have hsufA : A <:+ l₁ := by
          rw [hl_eq]
          exact isSuffix_of_isInfix_not_dropLast hx₂.2.1 hx₂.2.2.1
        exact not_both_isSuffix hsufA hsufB hAB hBA
      | inr x₂ =>
        rcases x₁ with ⟨rx₁, vx₁⟩
        rcases x₂ with ⟨rx₂, vx₂⟩
        dsimp [r₁, r₂, l₁, l₂] at hr_eq hl_eq
        subst hr_eq
        congr 2
        exact List.ofFn_injective hl_eq
  · intro w hw
    simp only [goodSet₂, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rcases hw with ⟨hwA, hwB⟩
    let u := List.ofFn w ++ A
    let M : Finset ℕ :=
      (Finset.Icc 1 A.length).filter fun r => A <:+: u.take (n + r) ∨ B <:+: u.take (n + r)
    have hM_mem : A.length ∈ M := by
      simp only [M, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hAlen, le_rfl⟩, Or.inl ?_⟩
      have htake : u.take (n + A.length) = u := by
        apply List.take_of_length_le
        simp [u]
      rw [htake]
      exact ⟨List.ofFn w, [], by simp [u]⟩
    set r := M.min' ⟨A.length, hM_mem⟩
    have hr_mem : r ∈ M := Finset.min'_mem M ⟨A.length, hM_mem⟩
    simp only [M, Finset.mem_filter, Finset.mem_Icc] at hr_mem
    rcases hr_mem with ⟨⟨hr1, hrA⟩, hinf⟩
    have htake_len : (u.take (n + r)).length = n + r := by
      simp only [List.length_take, u, List.length_append, List.length_ofFn]
      omega
    have hdl_not : ¬ A <:+: (u.take (n + r)).dropLast ∧ ¬ B <:+: (u.take (n + r)).dropLast := by
      have hdl_eq : (u.take (n + r)).dropLast = u.take (n + r - 1) := by
        rw [List.dropLast_eq_take, htake_len, List.take_take, Nat.min_eq_left (by omega)]
      rw [hdl_eq]
      by_cases hr1' : r = 1
      · have htake_n : u.take (n + r - 1) = List.ofFn w := by
          have : n + r - 1 = n := by omega
          rw [this]
          simp [u]
        rw [htake_n]
        exact ⟨hwA, hwB⟩
      · have hnot : ¬ (A <:+: u.take (n + r - 1) ∨ B <:+: u.take (n + r - 1)) := by
          intro hcontr
          have hpred_mem : r - 1 ∈ M := by
            simp only [M, Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            have : n + (r - 1) = n + r - 1 := by omega
            rw [this]
            exact hcontr
          have hle := Finset.min'_le M (r - 1) hpred_mem
          omega
        exact not_or.mp hnot
    let v : Fin (n + r) → α := fun i => (u.take (n + r))[i.1]'(by rw [htake_len]; exact i.isLt)
    have hv_ofFn : List.ofFn v = u.take (n + r) := by
      apply List.ext_getElem
      · simp [htake_len]
      · intro i hi1 _
        simp [v]
    have htake_split : u.take (n + r) = List.ofFn w ++ A.take r := by
      simp [u, List.take_append]
    have hproj_eq : (fun i : Fin n => v ⟨i.1, by omega⟩) = w := by
      apply List.ofFn_injective
      rw [← take_ofFn_prefix v, hv_ofFn, List.take_take, Nat.min_eq_left (by omega)]
      simp [u]
    rcases hinf with hinfA | hinfB
    · have hsuf : A <:+ List.ofFn w ++ A.take r := by
        rw [← htake_split]
        exact isSuffix_of_isInfix_not_dropLast hinfA hdl_not.1
      have hov : A.drop (A.length - r) = A.take r := suffix_append_overlap hrA hrA hsuf
      refine ⟨Sum.inl ⟨r, v⟩, ?_, hproj_eq⟩
      rw [Finset.inl_mem_disjSum]
      simp only [T₁, Finset.mem_sigma, corrSet, winSetA, Finset.mem_filter,
        Finset.mem_Icc, Finset.mem_univ, true_and, min_self, hv_ofFn]
      exact ⟨⟨⟨hr1, hrA⟩, hov⟩, hinfA, hdl_not.1, hdl_not.2⟩
    · have hsuf : B <:+ List.ofFn w ++ A.take r := by
        rw [← htake_split]
        exact isSuffix_of_isInfix_not_dropLast hinfB hdl_not.2
      have hrB_lt : r < B.length := lt_length_of_suffix_append_not_infix hBA hrA hsuf
      have hrB : r ≤ B.length := le_of_lt hrB_lt
      have hov : B.drop (B.length - r) = A.take r := suffix_append_overlap hrB hrA hsuf
      refine ⟨Sum.inr ⟨r, v⟩, ?_, hproj_eq⟩
      rw [Finset.inr_mem_disjSum]
      simp only [T₂, Finset.mem_sigma, corrSet, winSetA, Finset.mem_filter,
        Finset.mem_Icc, Finset.mem_univ, true_and, hv_ofFn]
      exact ⟨⟨⟨hr1, le_min hrB hrA⟩, hov⟩, hinfB, hdl_not.2, hdl_not.1⟩

private lemma set_waitingTime_lt_eq (A B : List α) (hA : A ≠ [])
    (hAB : ¬ A <:+: B) (hBA : ¬ B <:+: A) :
    {ω : ℕ → α | waitingTime A ω < waitingTime B ω} =
      ⋃ n : ℕ, ⋃ w ∈ winSetA A B n, prefixCyl w := by
  classical
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, winSetA, Finset.mem_filter, Finset.mem_univ,
    true_and, prefixCyl]
  constructor
  · intro hlt
    have hne_top : waitingTime A ω ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨n, hn⟩ : ∃ n : ℕ, waitingTime A ω = (n : ℕ∞) := Option.ne_none_iff_exists'.mp hne_top
    have hltB : (n : ℕ∞) < waitingTime B ω := by rwa [← hn]
    have hA_eq := (waitingTime_eq_iff A hA ω n).mp hn
    have hB_not := (lt_waitingTime_iff B ω n).mp hltB
    refine ⟨n, fun i => ω i.1, ⟨hA_eq.1, hA_eq.2, fun hdl => hB_not (isInfix_of_dropLast hdl)⟩,
      fun _ => rfl⟩
  · rintro ⟨n, w, ⟨hAinf, hAdl, hBdl⟩, hω⟩
    have hfun : (fun i : Fin n => ω i.1) = w := funext hω
    have hA_eq : waitingTime A ω = (n : ℕ∞) := by
      rw [waitingTime_eq_iff A hA ω n, hfun]
      exact ⟨hAinf, hAdl⟩
    have hB_not : ¬ B <:+: List.ofFn w := by
      intro hBinf
      have hsufA : A <:+ List.ofFn w := isSuffix_of_isInfix_not_dropLast hAinf hAdl
      have hsufB : B <:+ List.ofFn w := isSuffix_of_isInfix_not_dropLast hBinf hBdl
      exact not_both_isSuffix hsufA hsufB hAB hBA
    have hltB : (n : ℕ∞) < waitingTime B ω := by
      rw [lt_waitingTime_iff, hfun]
      exact hB_not
    rwa [hA_eq]

private lemma textLaw_waitingTime_lt [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (hν : IsUniformLetterLaw ν)
    (A B : List α) (hA : A ≠ []) (hAB : ¬ A <:+: B) (hBA : ¬ B <:+: A) :
    textLaw ν {ω | waitingTime A ω < waitingTime B ω} =
      ∑' n : ℕ, (winCountA A B n : ENNReal) / (Fintype.card α : ENNReal) ^ n := by
  rw [set_waitingTime_lt_eq A B hA hAB hBA, measure_iUnion]
  · refine tsum_congr fun n => ?_
    rw [textLaw_biUnion_prefixCyl ν hν, winCountA]
  · intro n₁ n₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    simp only [Set.mem_iUnion, winSetA, Finset.mem_filter, Finset.mem_univ, true_and,
      prefixCyl] at h₁ h₂
    rcases h₁ with ⟨w₁, ⟨hA₁, hAdl₁, _⟩, hω₁⟩
    rcases h₂ with ⟨w₂, ⟨hA₂, hAdl₂, _⟩, hω₂⟩
    have h1 : waitingTime A ω = (n₁ : ℕ∞) := by
      rw [waitingTime_eq_iff A hA ω n₁, show (fun i : Fin n₁ => ω i.1) = w₁ from funext hω₁]
      exact ⟨hA₁, hAdl₁⟩
    have h2 : waitingTime A ω = (n₂ : ℕ∞) := by
      rw [waitingTime_eq_iff A hA ω n₂, show (fun i : Fin n₂ => ω i.1) = w₂ from funext hω₂]
      exact ⟨hA₂, hAdl₂⟩
    exact hne (Nat.cast_injective (h1.symm.trans h2))
  · intro n
    exact measurableSet_biUnion_prefixCyl _

end TwoWords

private lemma two_mul_corr_eq_toReal {α : Type*} [DecidableEq α] (X Y : List α) :
    (∑ r ∈ corrSet X Y, (2 : ENNReal) ^ r).toReal = 2 * ((corr X Y 2 : ℚ) : ℝ) := by
  have hne : ∀ r ∈ corrSet X Y, (2 : ENNReal) ^ r ≠ ⊤ := fun r _ =>
    ENNReal.pow_ne_top (by norm_num)
  rw [ENNReal.toReal_sum hne]
  unfold corr
  rw [Rat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  simp only [corrSet, Finset.mem_filter, Finset.mem_Icc] at hr
  have hr1 : 1 ≤ r := hr.1.1
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofNat, Rat.cast_pow, Rat.cast_ofNat, ← pow_succ']
  congr 1
  omega

/-! ### Theorem 3: Conway's odds for Penney's game -/

/-- **Conway's odds for Penney's game** (Guibas–Odlyzko, in Odlyzko 1985): for i.i.d. fair
binary letters (each of the two letters has probability `1 / 2` under the probability measure
`ν`) and two nonempty words `A`, `B` over `Bool`, neither a factor of the other,
`P(T_B < T_A) · (BB_2 - BA_2) = P(T_A < T_B) · (AA_2 - AB_2)`; that is, the odds that `B`
appears before `A` are `(AA_2 - AB_2) : (BB_2 - BA_2)`. Here `XY_2` is `corr X Y 2`, which for
such words is Odlyzko's correlation.

Source: Odlyzko (1985), presenting Guibas and Odlyzko (1981); for words of any lengths, Miller
(2019), Section 3, equations (3)–(4). -/
public theorem conway_odds (ν : Measure Bool) [IsProbabilityMeasure ν]
    (hν : IsUniformLetterLaw ν) (A B : List Bool) (hA : A ≠ []) (hB : B ≠ [])
    (hAB : ¬ A <:+: B) (hBA : ¬ B <:+: A) :
    (textLaw ν {ω | waitingTime B ω < waitingTime A ω}).toReal *
        ((corr B B 2 - corr B A 2 : ℚ) : ℝ) =
      (textLaw ν {ω | waitingTime A ω < waitingTime B ω}).toReal *
        ((corr A A 2 - corr A B 2 : ℚ) : ℝ) := by
  have h20 : (2 : ENNReal) ≠ 0 := by norm_num
  have h2top : (2 : ENNReal) ≠ ⊤ := by norm_num
  have hPA_eq :
      textLaw ν {ω | waitingTime A ω < waitingTime B ω} =
        ∑' n : ℕ, (winCountA A B n : ENNReal) / (2 : ENNReal) ^ n := by
    simpa [Fintype.card_bool] using textLaw_waitingTime_lt ν hν A B hA hAB hBA
  have hPB_eq :
      textLaw ν {ω | waitingTime B ω < waitingTime A ω} =
        ∑' n : ℕ, (winCountA B A n : ENNReal) / (2 : ENNReal) ^ n := by
    simpa [Fintype.card_bool] using textLaw_waitingTime_lt ν hν B A hB hBA hAB
  have htsum_eq : ∀ (X Y : List Bool), X ≠ [] → ¬ X <:+: Y → ¬ Y <:+: X →
      (∑' n : ℕ, (avoidCount₂ X Y n : ENNReal) / (2 : ENNReal) ^ n) =
        (∑ r ∈ corrSet X X, (2 : ENNReal) ^ r) *
            (∑' m : ℕ, (winCountA X Y m : ENNReal) / (2 : ENNReal) ^ m) +
          (∑ r ∈ corrSet Y X, (2 : ENNReal) ^ r) *
            (∑' m : ℕ, (winCountA Y X m : ENNReal) / (2 : ENNReal) ^ m) := by
    intro X Y hX hXY hYX
    have hterm : ∀ n : ℕ,
        (avoidCount₂ X Y n : ENNReal) / (2 : ENNReal) ^ n =
          (∑ r ∈ corrSet X X,
              (2 : ENNReal) ^ r *
                ((winCountA X Y (n + r) : ENNReal) / (2 : ENNReal) ^ (n + r))) +
            ∑ r ∈ corrSet Y X,
              (2 : ENNReal) ^ r *
                ((winCountA Y X (n + r) : ENNReal) / (2 : ENNReal) ^ (n + r)) := by
      intro n
      rw [avoidCount₂_eq_sum_winCount X Y hX hXY hYX n, Nat.cast_add, ENNReal.add_div,
        Nat.cast_sum, Nat.cast_sum, ENNReal.sum_div, ENNReal.sum_div]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => ?_
        exact ennreal_mul_div_pow_add 2 h20 h2top _ n r
      · refine Finset.sum_congr rfl fun r _ => ?_
        exact ennreal_mul_div_pow_add 2 h20 h2top _ n r
    simp_rw [hterm]
    rw [tsum_add, tsum_finset_sum_ennreal, tsum_finset_sum_ennreal, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [ENNReal.tsum_mul_left]
      congr 1
      simp only [corrSet, Finset.mem_filter, Finset.mem_Icc, min_self] at hr
      refine tsum_shift_eq_of_zero_lt (fun m => (winCountA X Y m : ENNReal) / (2 : ENNReal) ^ m)
        fun m hm => ?_
      rw [winCountA_eq_zero_of_lt X Y (lt_of_lt_of_le hm hr.1.2)]
      simp
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [ENNReal.tsum_mul_left]
      congr 1
      simp only [corrSet, Finset.mem_filter, Finset.mem_Icc] at hr
      have hrY : r ≤ Y.length := le_trans hr.1.2 (Nat.min_le_left _ _)
      refine tsum_shift_eq_of_zero_lt (fun m => (winCountA Y X m : ENNReal) / (2 : ENNReal) ^ m)
        fun m hm => ?_
      rw [winCountA_eq_zero_of_lt Y X (lt_of_lt_of_le hm hrY)]
      simp
  have hAB_eq := htsum_eq A B hA hAB hBA
  have hBA_eq := htsum_eq B A hB hBA hAB
  have hsymm :
      (∑' n : ℕ, (avoidCount₂ A B n : ENNReal) / (2 : ENNReal) ^ n) =
        ∑' n : ℕ, (avoidCount₂ B A n : ENNReal) / (2 : ENNReal) ^ n := by
    refine tsum_congr fun n => ?_
    rw [avoidCount₂_comm]
  have heqE :
      (∑ r ∈ corrSet A A, (2 : ENNReal) ^ r) *
          textLaw ν {ω | waitingTime A ω < waitingTime B ω} +
        (∑ r ∈ corrSet B A, (2 : ENNReal) ^ r) *
          textLaw ν {ω | waitingTime B ω < waitingTime A ω} =
      (∑ r ∈ corrSet B B, (2 : ENNReal) ^ r) *
          textLaw ν {ω | waitingTime B ω < waitingTime A ω} +
        (∑ r ∈ corrSet A B, (2 : ENNReal) ^ r) *
          textLaw ν {ω | waitingTime A ω < waitingTime B ω} := by
    rw [hPA_eq, hPB_eq, ← hAB_eq, hsymm, hBA_eq]
  have : IsProbabilityMeasure (textLaw ν) := by
    unfold textLaw
    infer_instance
  have hPA_fin : textLaw ν {ω | waitingTime A ω < waitingTime B ω} ≠ ⊤ :=
    measure_ne_top _ _
  have hPB_fin : textLaw ν {ω | waitingTime B ω < waitingTime A ω} ≠ ⊤ :=
    measure_ne_top _ _
  have hsum_fin : ∀ (X Y : List Bool), (∑ r ∈ corrSet X Y, (2 : ENNReal) ^ r) ≠ ⊤ := fun X Y =>
    ENNReal.sum_ne_top.mpr fun r _ => ENNReal.pow_ne_top h2top
  have hreal := congrArg ENNReal.toReal heqE
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (hsum_fin A A) hPA_fin)
      (ENNReal.mul_ne_top (hsum_fin B A) hPB_fin),
    ENNReal.toReal_add (ENNReal.mul_ne_top (hsum_fin B B) hPB_fin)
      (ENNReal.mul_ne_top (hsum_fin A B) hPA_fin),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    two_mul_corr_eq_toReal A A, two_mul_corr_eq_toReal B A,
    two_mul_corr_eq_toReal B B, two_mul_corr_eq_toReal A B] at hreal
  rw [Rat.cast_sub, Rat.cast_sub]
  linarith

end Domains.Biology.ComputationalBiology.StringCorrelation
