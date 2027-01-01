/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.FewReticulation.CoreEnumeration
public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Certified split multiplicities

The number of ordered cores with a prescribed split count is a radix digit of the weighted
enumeration. The radix exceeds the entire set size, so no carry changes a coefficient.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.FewReticulation

namespace NormalForestCensus

/-- Total number of ordered one-reticulation cores. -/
theorem cores_one_card : weight (1 : ℕ) 1 = 2 := by decide +kernel

/-- The base-million histogram of one-reticulation cores. -/
theorem cores_one_digits : weight (1000000 : ℕ) 1 = 2000000 := by decide +kernel

/-- Total number of ordered two-reticulation cores. -/
theorem cores_two_card : weight (1 : ℕ) 2 = 320 := by decide +kernel

/-- The base-million histogram of two-reticulation cores. -/
theorem cores_two_digits : weight (1000000 : ℕ) 2 = 120000168000032000000 := by decide +kernel

end NormalForestCensus

namespace NormalHistogram
open NormalCoreCensus NormalForestCensus

private theorem radix_count {A : Type*} (s : Finset A) (f : A → ℕ) {B : ℕ} (h : s.card < B)
    (b : ℕ) : (s.filter fun a => f a = b).card = (∑ a ∈ s, B ^ f a) / B^b % B := by
  let tail (i : ℕ) := ∑ a ∈ s, if i ≤ f a then B ^ (f a - i) else 0
  have pos : 0 < B := by omega
  have cnt (i : ℕ) : (s.filter fun a => f a = i).card < B := lt_of_le_of_lt
    (Finset.card_filter_le ..) h
  have split (i : ℕ) : tail i = (s.filter fun a => f a = i).card + B * tail (i+1) := by
    change (∑ a ∈ s, _) = _ + B * ∑ a ∈ s, _
    have indicator := Finset.sum_boole (R := ℕ) (fun a => f a = i) s
    simp only [Nat.cast_id] at indicator
    rw [← indicator, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rcases lt_trichotomy (f a) i with lt | eq | gt
    · simp [Nat.not_le_of_gt lt,show ¬i+1 ≤ f a by omega, lt.ne]
    · simp [eq]
    · rw [ite_eq_left (Nat.le_of_lt gt),ite_eq_right (Ne.symm gt.ne),
      ite_eq_left (by omega : i+1 ≤ f a),
        zero_add, show f a - i = (f a - (i+1))+1 by omega,pow_succ']
  have quot (i : ℕ) : (∑ a ∈ s, B ^ f a) / B^i = tail i := by
    induction i with
    | zero => simp [tail]
    | succ i ih =>
      rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, split i, Nat.add_mul_div_left _ _ pos,
        Nat.div_eq_of_lt (cnt i), zero_add]
  rw [quot,split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (cnt b)]

/-- The number of independently admissible *ordered* core shapes having precisely `b` forks. -/
noncomputable def count (k b : ℕ) := Nat.card
  {f : Forest k // Admissible f ∧ ∑ j, componentBranches (f j) = b}

/-- Count a split-count fibre by filtering the proved finite enumeration. -/
theorem count_filter (k b : ℕ) : count k b =
    ((allCores k).filter (fun f => ∑ j, componentBranches (f j) = b)).card := by
  classical
  let S := (allCores k).filter (fun f => ∑ j, componentBranches (f j) = b)
  let e : {f : Forest k // Admissible f ∧ ∑ j, componentBranches (f j) = b} ≃ ↥S :=
    Equiv.subtypeEquivProp (funext fun f => propext (by simp [S,mem_allCores]))
  refine (Nat.card_congr e).trans ?_
  change Nat.card ↥S = S.card
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

/-- A radix evaluation controls every split-count fibre of the actual finite type. -/
theorem read_count {k B : ℕ} (h : weight (1 : ℕ) k < B) (b : ℕ) :
    count k b = weight B k / B^b % B := by
  classical
  have small : (allCores k).card < B := by simpa [← weight_correct] using h
  rw [count_filter, ← weight_correct]
  exact radix_count _ _ small b

/-- Translate a packed integer certificate into coefficientwise multiplicities. -/
theorem by_digits {k B : ℕ} (h : weight (1 : ℕ) k < B) (ds : List ℕ)
    (small : ∀ x ∈ ds, x < B) (val : weight B k = Nat.ofDigits B ds) (b : ℕ) :
    count k b = ds[b]?.getD 0 := by
  have pos : 0 < B := by omega
  rw [read_count h, val, Nat.ofDigits_div_pow_eq_ofDigits_drop b pos ds small]
  have drop (l : List ℕ) (hl : ∀ x ∈ l, x < B) : Nat.ofDigits B l % B = l.head?.getD 0 := by
    cases l with
    | nil => simp
    | cons a l => simp [Nat.ofDigits_cons, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hl a List.mem_cons_self)]
  rw [drop _ (fun x hx => small x (List.mem_of_mem_drop hx))]
  simp

/-- Restore the two child orders at each essential fork to an unordered table. -/
def planeDigits (d : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: cs => (c * 2^d) :: planeDigits (d+1) cs

private theorem get_planeDigits (cs : List ℕ) (d b : ℕ) :
    (planeDigits d cs)[b]?.getD 0 = cs[b]?.getD 0 * 2^(d+b) := by
  induction cs generalizing d b with
  | nil => simp [planeDigits]
  | cons a cs ih =>
    cases b with
    | zero => simp [planeDigits]
    | succ b => simpa only [planeDigits,List.getElem?_cons_succ,
      show d + (b+1) = (d+1)+b by omega] using ih (d+1) b

/-- A checked radix certificate identifies an unordered recurrence table with the exact
branch-count fibre of admissible ordered cores. -/
theorem table_of_certificate {k : ℕ} (small : weight (1 : ℕ) k < 1000000)
    (digits : ∀ v ∈ planeDigits 0 (NormalCoreTable.table k), v < 1000000)
    (val : weight (1000000 : ℕ) k = Nat.ofDigits 1000000 (planeDigits 0 (NormalCoreTable.table k)))
    (b : ℕ) : count k b = (NormalCoreTable.table k)[b]?.getD 0 * 2^b := by
  simpa only [get_planeDigits,Nat.zero_add] using by_digits small _ digits val b

/-- The computed table is the unordered census, with precisely two order choices per fork. -/
theorem count_one (b : ℕ) : count 1 b = (NormalCoreTable.table 1)[b]?.getD 0 * 2^b := by
  apply table_of_certificate
  · rw [cores_one_card]; decide
  · rw [NormalCoreTable.table_one]; simp [planeDigits]
  · rw [cores_one_digits,NormalCoreTable.table_one]; rfl

/-- The three entries for two reticulations count all admissible cores with the indicated
multiplicities; no finite sample of vertex counts enters the proof. -/
theorem count_two (b : ℕ) : count 2 b = (NormalCoreTable.table 2)[b]?.getD 0 * 2^b := by
  apply table_of_certificate
  · rw [cores_two_card]; decide
  · rw [NormalCoreTable.table_two]; simp [planeDigits]
  · rw [cores_two_digits,NormalCoreTable.table_two]; rfl

end NormalHistogram

namespace NormalCoreBlocks
open NormalForestCensus NormalCoreCensus

/-- A component in the three-reticulation finite calculation. -/
abbrev S := Slot 3
/-- Six ordered source components. -/
abbrev T := S × S × S × S × S × S

/-- Lexicographically specify all six parent components. -/
def owner (a b c d e f : S) : Owner 3 :=
  fun m => ![![a,b], ![c,d], ![e,f]] m.1 m.2

private def ownerEquiv : T ≃ Owner 3 where
  toFun := fun ⟨a,b,c,d,e,f⟩ => owner a b c d e f
  invFun o := (o (0,0),o (0,1),o (1,0),o (1,1),o (2,0),o (2,1))
  left_inv := by rintro ⟨a,b,c,d,e,f⟩; rfl
  right_inv o := by funext ⟨i,j⟩; fin_cases i <;> fin_cases j <;> rfl

/-- Self-edges can be discarded before computing transitive closure. -/
def term (x : ℕ) (o : Owner 3) : ℕ :=
  if ∀ m, o m ≠ some m.1 then
    if coherent o then ∏ j, componentValue x (forbidden o) (assigned o j) else 0
  else 0

private theorem term_eq (x : ℕ) (o : Owner 3) : term x o =
    if coherent o then ∏ j, componentValue x (forbidden o) (assigned o j) else 0 := by
  by_cases h : coherent o = true
  · have ok := of_decide_eq_true h
    have noSelf (m : Mark 3) : o m ≠ some m.1 := fun eq => (ok m).1 (NormalReach.mem_row.mpr
      (.single (show dep o m m = true by simp [dep,eq])))
    simp [term,noSelf]
  · simp [term,h]

/-- One block, with three source components fixed. -/
def block (x : ℕ) (a b c : S) := ∑ d : S, ∑ e : S, ∑ f : S, term x (owner a b c d e f)

/-- The block decomposition covers all assignments once, with no normalization assumption. -/
theorem weight_blocks (x : ℕ) : weight x 3 = ∑ a : S, ∑ b : S, ∑ c : S, block x a b c := by
  rw [weight]
  simp_rw [← term_eq x]
  calc ∑ o : Owner 3, term x o = ∑ p : T, term x (ownerEquiv p) :=
        (Fintype.sum_equiv ownerEquiv _ _ (fun _ => rfl)).symm
    _ = _ := by simp only [Fintype.sum_prod_type,block]; rfl

end NormalCoreBlocks

end Domains.Biology.Phylogenetics.FewReticulation
