/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.LocalHamiltonianInQMA.Verifier
public import CSLibExt.Computability.Complexity.PolynomialEncoding.RatEncArith

/-!
# Encoded arithmetic for the tests of the 2-local Hamiltonian verifier

The verifier for the 2-local Hamiltonian problem reads a list of weighted Pauli tests off an
instance (`Cslib.Complexity.Classes.QMA.LocalHamiltonian.lhTests`). That definition uses
operations that are not computed step by step on bit strings: deduplication of the touched
qubits, rational arithmetic in lowest terms, and sums over labels $\{0, 1\} \to \mathbb{Z}/2$.
This file gives a second definition of the same list that only uses operations on encoded data,
and proves that the two lists are equal:

* the touched qubits are deduplicated by a left fold; only ranks of qubits are used, and these
  agree with the ranks in the touched qubits;
* each Pauli coefficient of a term is the quarter of a sum of four signed real or imaginary parts
  of entries, read off a fixed recipe of four entry picks per label, and computed with encoded
  rationals that are never reduced;
* the sign and the weight $\lfloor |c| \, 2^R \rfloor$ of a coefficient $c = \pm p/q$ are read off
  $p$ and $q$, since the floor does not depend on the representation;
* the clamped midpoint of the thresholds is computed with encoded rationals, comparisons and
  halving.

The final equality `lhTestsEnc_eq` says that the encoded list of tests with the power $2^R$
supplied as a number is literally the list of tests of the verifier. The number of bias tests is
bounded by the number of terms plus one (`negWeight_div_le`).

Sources: A. Y. Kitaev, A. H. Shen and M. N. Vyalyi, Classical and Quantum Computation, American
Mathematical Society, 2002, Section 14.4; J. Kempe, A. Y. Kitaev and O. Regev, The complexity of
the local Hamiltonian problem, SIAM Journal on Computing 35 (2006), 1070-1097, Section 1.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalHamiltonian.Preprocess

set_option autoImplicit false

open scoped Matrix
open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA Cslib.Complexity.Classes.QMA.EnergyTest
open Cslib.Complexity.Classes.QMA.LocalHamiltonian
open Cslib.Complexity.PolynomialEncoding.RatEncArith

/-! ### Ranks of touched qubits -/

/-- **Insertion step of deduplication.** Append $v$ to a list unless it already occurs. -/
def dedupStep (acc : List ℕ) (v : ℕ) : List ℕ := if v ∈ acc then acc else acc ++ [v]

/-- **Deduplication by a left fold.** The entries of a list, each kept at its first occurrence. -/
def dedupList (l : List ℕ) : List ℕ := l.foldl dedupStep []

/-- **Touched qubits by a left fold.** The deduplicated list of both qubits of every term. -/
def touchedList (terms : List LocalTerm) : List ℕ :=
  dedupList (terms.flatMap fun t => [t.1, t.2.1])

/-- **Rank by a flat map.** The number of entries of $L$ below $k$, counted as the length of the
list of those entries. -/
def rankOf (L : List ℕ) (k : ℕ) : ℕ := (L.flatMap fun v => if v < k then [v] else []).length

/-- **The fold appends a sublist.** Folding the insertion step over $l$ from $c$ gives $c$
followed by a sublist of $l$. -/
theorem foldl_dedupStep_eq : ∀ (l acc : List ℕ),
    ∃ s : List ℕ, s.Sublist l ∧ l.foldl dedupStep acc = acc ++ s
  | [], acc => ⟨[], List.Sublist.slnil, by simp⟩
  | v :: l, acc => by
    obtain ⟨s, hs, he⟩ := foldl_dedupStep_eq l (dedupStep acc v)
    rw [List.foldl_cons, he]
    unfold dedupStep
    split_ifs
    · exact ⟨s, List.Sublist.cons v hs, rfl⟩
    · exact ⟨v :: s, List.Sublist.cons_cons v hs, by simp⟩

-- The fold keeps a list without repetition and collects the entries of both lists.
private theorem foldl_dedupStep_props : ∀ (l acc : List ℕ), acc.Nodup →
    (l.foldl dedupStep acc).Nodup ∧ ∀ v, v ∈ l.foldl dedupStep acc ↔ v ∈ acc ∨ v ∈ l
  | [], acc, h => ⟨h, fun v => by simp⟩
  | w :: l, acc, h => by
    have h' : (dedupStep acc w).Nodup := by
      unfold dedupStep
      split_ifs with hw
      · exact h
      · exact List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨hw, h⟩)
    have hm : ∀ v, v ∈ dedupStep acc w ↔ v ∈ acc ∨ v = w := by
      intro v
      unfold dedupStep
      split_ifs with hw
      · constructor
        · exact Or.inl
        · rintro (hv | rfl)
          exacts [hv, hw]
      · simp
    obtain ⟨h1, h2⟩ := foldl_dedupStep_props l _ h'
    refine ⟨h1, fun v => ?_⟩
    rw [List.foldl_cons, h2, hm, List.mem_cons]
    tauto

/-- **Ranks in the folded deduplication.** Ranks in the deduplication by a left fold agree with
ranks in the deduplication of the list. -/
theorem qubitRank_dedupList (l : List ℕ) (k : ℕ) :
    qubitRank (dedupList l) k = qubitRank l.dedup k := by
  obtain ⟨h1, h2⟩ := foldl_dedupStep_props l [] List.nodup_nil
  have hp : (dedupList l).Perm l.dedup :=
    (List.perm_ext_iff_of_nodup h1 (List.nodup_dedup l)).mpr fun v => by
      rw [List.mem_dedup, h2]
      simp
  unfold qubitRank
  exact (hp.filter _).length_eq

theorem qubitRank_touchedList (terms : List LocalTerm) (k : ℕ) :
    qubitRank (touchedList terms) k = qubitRank (touchedQubits terms) k :=
  qubitRank_dedupList _ k

theorem rankOf_eq (L : List ℕ) (k : ℕ) : rankOf L k = qubitRank L k := by
  unfold rankOf qubitRank
  congr 1
  induction L with
  | nil => rfl
  | cons v L ih => by_cases h : v < k <;> simp [h, ih]

/-! ### Pauli coefficients -/

/-- **Entry pick.** An entry position, whether the imaginary part is read, and whether it is
negated. -/
abbrev EntryPick := ℕ × Bool × Bool

/-- **Entry of an encoded term** at a position, with the default of the term matrix. -/
def entryAt (e : List (RatEnc × RatEnc)) (k : ℕ) : RatEnc × RatEnc :=
  e.getD k ((false, 0, 1), (false, 0, 1))

/-- **Value of an entry pick.** The real or imaginary part of the entry, negated if asked. -/
def pickVal (e : List (RatEnc × RatEnc)) (r : EntryPick) : RatEnc :=
  if r.2.2 then ratEncNeg (if r.2.1 then (entryAt e r.1).2 else (entryAt e r.1).1)
  else if r.2.1 then (entryAt e r.1).2 else (entryAt e r.1).1

/-- **Weight of a label** $(a, b)$: $w = a_0 b_0 + a_1 b_1$. -/
def labelWeight (a b : Fin 2 → ZMod 2) : ℕ := ∑ k, (a k).val * (b k).val

/-- **Entry pick of a label at a row.** For a label $(a, b)$ and a row $y$, the entry
$(y, y + a)$, its imaginary part when $w$ is odd, negated when exactly one of $b \cdot y$ odd and
$w \equiv 1, 2 \pmod 4$ holds. -/
def pickOf (a b y : Fin 2 → ZMod 2) : EntryPick :=
  (qIdx2 (bitPairEquiv y) * 4 + qIdx2 (bitPairEquiv (y + a)),
    decide (labelWeight a b % 4 = 1 ∨ labelWeight a b % 4 = 3),
    xor (decide ((b ⬝ᵥ y).val % 2 = 1))
      (decide (labelWeight a b % 4 = 1 ∨ labelWeight a b % 4 = 2)))

/-- **Recipe of a label.** The entry picks of the four rows $00, 01, 10, 11$. -/
def recipe (a b : Fin 2 → ZMod 2) : EntryPick × EntryPick × EntryPick × EntryPick :=
  (pickOf a b ![0, 0], pickOf a b ![0, 1], pickOf a b ![1, 0], pickOf a b ![1, 1])

/-- **Quarter of an encoded rational.** The denominator times four. -/
def quarterEnc (r : RatEnc) : RatEnc := (r.1, r.2.1, r.2.2 * 4)

/-- **Encoded Pauli coefficient.** A quarter of the sum of the four picked values. -/
def coeffEnc (e : List (RatEnc × RatEnc)) (rc : EntryPick × EntryPick × EntryPick × EntryPick) :
    RatEnc :=
  quarterEnc (ratEncAdd (ratEncAdd (pickVal e rc.1) (pickVal e rc.2.1))
    (ratEncAdd (pickVal e rc.2.2.1) (pickVal e rc.2.2.2)))

-- A sum over labels `Fin 2 → ZMod 2` has four terms.
private theorem sum_four {M : Type*} [AddCommMonoid M] (F : (Fin 2 → ZMod 2) → M) :
    ∑ y, F y = F ![0, 0] + F ![0, 1] + F ![1, 0] + F ![1, 1] := by
  rw [← (finTwoArrowEquiv (ZMod 2)).symm.sum_comp, Fintype.sum_prod_type]
  change ∑ x : Fin 2, ∑ y : Fin 2,
    F ((finTwoArrowEquiv (ZMod 2)).symm ((x : ZMod 2), (y : ZMod 2))) = _
  simp only [Fin.sum_univ_two, finTwoArrowEquiv_symm_apply, add_assoc]
  rfl

-- A sign and a power of `i` are a sign and a choice of part.
private theorem sgn_iPow (v w : ℕ) (x y : ℚ) :
    (-1 : ℚ) ^ v * iPowRe w x y =
      (if xor (decide (v % 2 = 1)) (decide (w % 4 = 1 ∨ w % 4 = 2)) then -1 else 1) *
        (if w % 4 = 1 ∨ w % 4 = 3 then y else x) := by
  rw [← Nat.mod_add_div v 2, pow_add, pow_mul]
  simp only [neg_one_sq, one_pow, mul_one, Nat.add_mul_mod_self_left, Nat.mod_mod]
  have hv : v % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have hw : w % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold iPowRe
  generalize v % 2 = r at hv ⊢
  generalize w % 4 = s at hw ⊢
  interval_cases r <;> interval_cases s <;> simp

theorem toRat_quarterEnc (r : RatEnc) : toRat (quarterEnc r) = toRat r / 4 := by
  unfold toRat quarterEnc
  push_cast
  rw [div_div]

private theorem toRat_pickOf (e : List (RatEnc × RatEnc)) (a b y : Fin 2 → ZMod 2) :
    toRat (pickVal e (pickOf a b y)) = (-1 : ℚ) ^ (b ⬝ᵥ y).val *
      iPowRe (∑ k, (a k).val * (b k).val)
        (termEntryRe e (bitPairEquiv y) (bitPairEquiv (y + a)))
        (termEntryIm e (bitPairEquiv y) (bitPairEquiv (y + a))) := by
  rw [sgn_iPow]
  unfold pickVal pickOf termEntryRe termEntryIm entryAt labelWeight
  dsimp only
  split_ifs <;> simp_all [toRat_ratEncNeg]

/-- **The encoded coefficient is the Pauli coefficient.** For every entry list $e$ and label
$(a, b)$, the encoded coefficient of the recipe of $(a, b)$ encodes the Pauli coefficient of $e$
at $(a, b)$. -/
theorem toRat_coeffEnc (e : List (RatEnc × RatEnc)) (a b : Fin 2 → ZMod 2) :
    toRat (coeffEnc e (recipe a b)) = termPauliCoeff e a b := by
  unfold coeffEnc recipe termPauliCoeff
  rw [toRat_quarterEnc, toRat_ratEncAdd, toRat_ratEncAdd, toRat_ratEncAdd, sum_four]
  simp only [toRat_pickOf, add_assoc]

theorem coeffEnc_den_ne_zero (e : List (RatEnc × RatEnc))
    (rc : EntryPick × EntryPick × EntryPick × EntryPick) : (coeffEnc e rc).2.2 ≠ 0 :=
  mul_ne_zero (ratEncAdd_den_ne_zero _ _) (by norm_num)

/-! ### Signs and weights of encoded rationals -/

private theorem abs_toRat (r : RatEnc) : |toRat r| = r.2.1 / r.2.2 := by
  unfold toRat
  split_ifs <;> simp [abs_div]

private theorem natAbs_num_mul (r : RatEnc) (hq : r.2.2 ≠ 0) :
    (toRat r).num.natAbs * r.2.2 = r.2.1 * (toRat r).den := by
  have hq' : (0 : ℚ) < r.2.2 := by exact_mod_cast Nat.pos_of_ne_zero hq
  have h2 : |toRat r| * (toRat r).den = (toRat r).num.natAbs := by
    have := Rat.mul_den_eq_num (toRat r)
    rw [← abs_of_pos (show (0 : ℚ) < (toRat r).den by exact_mod_cast (toRat r).den_pos),
      ← abs_mul, this]
    simp [Nat.cast_natAbs]
  have : ((toRat r).num.natAbs : ℚ) * r.2.2 = r.2.1 * (toRat r).den := by
    rw [← h2, abs_toRat]
    field_simp
  exact_mod_cast this

/-- **Weights read off an encoding.** For an encoded rational $\pm p/q$ with $q \ne 0$, the
weight $\lfloor |c| \, 2^R \rfloor$ of its value $c$ is $\lfloor p \, 2^R / q \rfloor$. -/
theorem coeffWeight_enc (R : ℕ) (r : RatEnc) (hq : r.2.2 ≠ 0) :
    coeffWeight R (toRat r) = r.2.1 * 2 ^ R / r.2.2 := by
  unfold coeffWeight
  have h := natAbs_num_mul r hq
  have hd := (toRat r).den_pos
  rw [← Nat.mul_div_mul_right _ _ (Nat.pos_of_ne_zero hq),
    ← Nat.mul_div_mul_right (r.2.1 * 2 ^ R) _ hd]
  congr 1
  · calc (toRat r).num.natAbs * 2 ^ R * r.2.2 = (toRat r).num.natAbs * r.2.2 * 2 ^ R := by ring
      _ = r.2.1 * (toRat r).den * 2 ^ R := by rw [h]
      _ = r.2.1 * 2 ^ R * (toRat r).den := by ring
  · ring

/-- **Signs read off an encoding.** For an encoded rational $\pm p/q$ with $q \ne 0$, its value is
negative exactly when the sign bit is set and $p \ne 0$. -/
theorem neg_enc (r : RatEnc) (hq : r.2.2 ≠ 0) :
    decide (toRat r < 0) = (r.1 && !decide (r.2.1 = 0)) := by
  obtain ⟨s, p, q⟩ := r
  simp only at hq
  have hq' : (0 : ℚ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  unfold toRat
  cases s <;> simp only [Bool.false_and, Bool.true_and, ↓reduceIte]
  · simp only [decide_eq_false_iff_not, not_lt]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    positivity
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · simp
    · have : (0 : ℚ) < p := by exact_mod_cast hp
      simp only [hp.ne', decide_false, Bool.not_false, decide_eq_true_eq]
      have : 0 < (p : ℚ) / q := by positivity
      rw [neg_one_mul, neg_div]
      linarith

/-! ### Tests of a term -/

/-- **Encoded test of a coefficient.** The Pauli test with the sign read off an encoded
coefficient and the weight $\min(\lfloor p P / q \rfloor, P)$. -/
def coeffTestEnc (P q₁ q₂ : ℕ) (lab : (Bool × Bool) × (Bool × Bool)) (r : RatEnc) : PauliTest :=
  ((q₁, q₂), lab, r.1 && !decide (r.2.1 = 0), min (r.2.1 * P / r.2.2) P)

theorem coeffTestEnc_eq (R q₁ q₂ : ℕ) (lab : (Bool × Bool) × (Bool × Bool)) (r : RatEnc)
    (hr : r.2.2 ≠ 0) : coeffTestEnc (2 ^ R) q₁ q₂ lab r = coeffTest R q₁ q₂ lab (toRat r) := by
  unfold coeffTestEnc coeffTest
  rw [neg_enc r hr, coeffWeight_enc R r hr]

/-- **Labels with their recipes**, in the order of the sixteen Pauli labels. -/
def labData : List (((Bool × Bool) × (Bool × Bool)) ×
    (EntryPick × EntryPick × EntryPick × EntryPick)) :=
  pauliLabels.map fun lab => (lab, recipe (labelBits lab.1) (labelBits lab.2))

/-- **Encoded tests of a term**, with $P$ in place of $2^R$ and ranks counted in $L$. -/
def termTestsEnc (n P : ℕ) (L : List ℕ) (t : LocalTerm) : List PauliTest :=
  if t.1 = t.2.1 then [] else
    labData.map fun d =>
      coeffTestEnc P (n + rankOf L t.1) (n + rankOf L t.2.1) d.1 (coeffEnc t.2.2 d.2)

theorem termTestsEnc_eq (n R : ℕ) (L L' : List ℕ) (hL : ∀ k, rankOf L' k = qubitRank L k)
    (t : LocalTerm) : termTestsEnc n (2 ^ R) L' t = termTests n R L t := by
  unfold termTestsEnc termTests labData
  split_ifs
  · rfl
  · rw [List.map_map]
    apply List.map_congr_left
    intro lab _
    simp only [Function.comp_apply, hL]
    rw [coeffTestEnc_eq _ _ _ _ _ (coeffEnc_den_ne_zero _ _), toRat_coeffEnc]

/-! ### Bias tests -/

/-- **Half of an encoded rational.** The denominator times two. -/
def halfEnc (r : RatEnc) : RatEnc := (r.1, r.2.1, r.2.2 * 2)

/-- **Encoded minimum** by a comparison. -/
def minEnc (u v : RatEnc) : RatEnc := if ratEncLe u v then u else v

/-- **Encoded maximum** by a comparison. -/
def maxEnc (u v : RatEnc) : RatEnc := if ratEncLe u v then v else u

/-- **Encoded clamped midpoint.** $\max(-1, \min((a + b)/2, T + 1))$ on encoded rationals. -/
def midEnc (T : ℕ) (a b : RatEnc) : RatEnc :=
  maxEnc (true, 1, 1) (minEnc (halfEnc (ratEncAdd a b)) (false, T + 1, 1))

/-- **Negated encoded midpoint.** -/
def negEnc (T : ℕ) (a b : RatEnc) : RatEnc := ratEncNeg (midEnc T a b)

/-- **Sign of the bias tests.** -/
def negSign (T : ℕ) (a b : RatEnc) : Bool :=
  (negEnc T a b).1 && !decide ((negEnc T a b).2.1 = 0)

/-- **Total weight of the bias tests**, with $P$ in place of $2^R$. -/
def negWeight (P T : ℕ) (a b : RatEnc) : ℕ := (negEnc T a b).2.1 * P / (negEnc T a b).2.2

/-- **Encoded bias tests.** As many identity tests of weight $P$ as fit in the total weight, and
one test with the remainder. -/
def biasTestsEnc (n P T : ℕ) (a b : RatEnc) : List PauliTest :=
  (List.range (negWeight P T a b / P)).map (fun _ => biasTest n (negSign T a b) P) ++
    [biasTest n (negSign T a b) (negWeight P T a b % P)]

private theorem toRat_halfEnc (r : RatEnc) : toRat (halfEnc r) = toRat r / 2 := by
  unfold toRat halfEnc
  push_cast
  rw [div_div]

private theorem toRat_minEnc (u v : RatEnc) : toRat (minEnc u v) = min (toRat u) (toRat v) := by
  unfold minEnc
  split_ifs with h
  · rw [ratEncLe_iff] at h
    exact (min_eq_left h).symm
  · rw [ratEncLe_iff] at h
    exact (min_eq_right (not_le.mp h).le).symm

private theorem toRat_maxEnc (u v : RatEnc) : toRat (maxEnc u v) = max (toRat u) (toRat v) := by
  unfold maxEnc
  split_ifs with h
  · rw [ratEncLe_iff] at h
    exact (max_eq_right h).symm
  · rw [ratEncLe_iff] at h
    exact (max_eq_left (not_le.mp h).le).symm

theorem toRat_midEnc (T : ℕ) (a b : RatEnc) : toRat (midEnc T a b) = biasMid T a b := by
  unfold midEnc biasMid
  rw [toRat_maxEnc, toRat_minEnc, toRat_halfEnc, toRat_ratEncAdd]
  norm_num [toRat]

theorem midEnc_den_ne_zero (T : ℕ) (a b : RatEnc) : (midEnc T a b).2.2 ≠ 0 := by
  have h1 : (halfEnc (ratEncAdd a b)).2.2 ≠ 0 :=
    mul_ne_zero (ratEncAdd_den_ne_zero a b) (by norm_num)
  unfold midEnc maxEnc minEnc
  split_ifs <;> simp_all

theorem toRat_negEnc (T : ℕ) (a b : RatEnc) : toRat (negEnc T a b) = -biasMid T a b := by
  rw [negEnc, toRat_ratEncNeg, toRat_midEnc]

theorem biasTestsEnc_eq (n R T : ℕ) (a b : RatEnc) :
    biasTestsEnc n (2 ^ R) T a b = biasTests n R (biasMid T a b) := by
  have hd : (negEnc T a b).2.2 ≠ 0 := midEnc_den_ne_zero T a b
  have hw : negWeight (2 ^ R) T a b = coeffWeight R (-biasMid T a b) := by
    rw [← toRat_negEnc, coeffWeight_enc R _ hd]
    rfl
  have hs : negSign T a b = decide (-biasMid T a b < 0) := by
    rw [← toRat_negEnc, neg_enc _ hd]
    rfl
  unfold biasTestsEnc biasTests
  rw [hw, hs, List.map_const', List.length_range]

/-- **Few bias tests.** The number of full-weight bias tests is at most $T + 1$, for every $P$. -/
theorem negWeight_div_le (P T : ℕ) (a b : RatEnc) : negWeight P T a b / P ≤ T + 1 := by
  have hd : (negEnc T a b).2.2 ≠ 0 := midEnc_den_ne_zero T a b
  have hq : (0 : ℚ) < (negEnc T a b).2.2 := by exact_mod_cast Nat.pos_of_ne_zero hd
  have habs : |toRat (negEnc T a b)| ≤ T + 1 := by
    rw [toRat_negEnc, abs_neg]
    exact abs_biasMid_le T a b
  rw [abs_toRat, div_le_iff₀ hq] at habs
  have hp : (negEnc T a b).2.1 ≤ (T + 1) * (negEnc T a b).2.2 := by exact_mod_cast habs
  apply Nat.div_le_of_le_mul
  unfold negWeight
  apply Nat.div_le_of_le_mul
  calc (negEnc T a b).2.1 * P ≤ (T + 1) * (negEnc T a b).2.2 * P := Nat.mul_le_mul_right _ hp
    _ = (negEnc T a b).2.2 * (P * (T + 1)) := by ring

/-! ### All tests -/

/-- **Encoded tests of an instance**, with $P$ in place of $2^R$. -/
def lhTestsEnc (n P : ℕ) (terms : List LocalTerm) (a b : RatEnc) : List PauliTest :=
  terms.flatMap (termTestsEnc n P (touchedList terms)) ++ biasTestsEnc n P terms.length a b

/-- **The encoded tests are the tests of the verifier.** For every input length $n$, list of
terms and thresholds $a$, $b$, the encoded list of tests with $P = 2^R$, $R = 2n + 7$, is the list
of tests of the verifier. -/
theorem lhTestsEnc_eq (n : ℕ) (terms : List LocalTerm) (a b : RatEnc) :
    lhTestsEnc n (2 ^ weightBits n) terms a b = lhTests n terms a b := by
  unfold lhTestsEnc lhTests
  rw [biasTestsEnc_eq]
  congr 1
  congr 1
  funext t
  exact termTestsEnc_eq _ _ _ _ (fun k => by rw [rankOf_eq, qubitRank_touchedList]) t

/-! ### Label bits -/

-- `Nat.size` is one more than the binary logarithm.
private theorem size_eq_log (m : ℕ) (hm : m ≠ 0) : m.size = Nat.log 2 m + 1 := by
  apply le_antisymm
  · exact Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) m)
  · by_contra h
    have h' : m.size ≤ Nat.log 2 m := by omega
    have := Nat.size_le.mp h'
    have := Nat.pow_log_le_self 2 hm
    omega

/-- **Label bits as a bit length.** $K$ is the number of binary digits of $17 n + 3$. -/
theorem indexBits_eq_size (n : ℕ) : indexBits n = (labelBound n).size :=
  (size_eq_log _ (by unfold labelBound; omega)).symm

end Cslib.Complexity.Classes.QMA.LocalHamiltonian.Preprocess
