/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Set.Order
import Mathlib.Order.Fin.Basic
import Mathlib.Order.SuccPred.Archimedean
import Mathlib.Order.SuccPred.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Multiset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
public import MathlibExt.Combinatorics.Enumerative.ParkingFunction

/-!
# Ascents, descents, peaks and ties of parking functions

Cut a word after each position in a prescribed set. A word has descents only at the cuts
exactly when it is weakly increasing within each block. Reversing the blocks in place
gives a word with ascents only at the cuts and preserves the parking condition.
Induction over subsets then gives the equality of the counts for exact sets.
Reversing the whole word instead sends a descent at position `i` to an ascent at `n - i`.
Sorting by preference partitions the parking functions with a given descent set
according to their multiset of entries. For a nonempty allowed descent set, cutting at its
largest element groups the exact-set count and the count with that descent removed into
prefixes of prescribed content, each with a unique nondecreasing suffix.
A word of length `n` with `n - 1` ties is constant, and in the only constant parking function
every car prefers the first spot, so for `n ≥ 1` exactly one peakless parking function of
length `n` has `n - 1` ties.
Prepending the smallest preference and shifting the others gives a bijection for
valleyless-tieless parking functions with prescribed endpoints.
For length `n + 1`, flick at the unique maximum of a valleyless-tieless parking function
whose first preference is zero and whose last preference is not zero. The result is
peakless-tieless with its first preference greater than its last. The inverse flicks
at the unique zero.

## References

* Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
  Alex Moon, John O. Museus, and Eric Redmon, *On Some Discrete Statistics of Parking Functions*,
  Journal of Integer Sequences 27 (2024), Article 24.8.6, pp. 1–34.
  The flick construction is Definition 36 (p. 24); Remark 35 (p. 24) identifies the
  unique maximum; Proposition 37 (pp. 24–25) proves the bijection using the reverse
  flick at the unique minimum. The preceding results use Proposition 6, Corollary 15,
  Theorems 16 and 18 (the descent-set recursion, pp. 15–16), and Lemmas 17, 34, and 42
  of the same paper. Theorem 48 (p. 29) realizes every comparison word of length $n-1$ by
extending its prefix at the last preference; we also allow the empty parking function at $n = 0$.
-/

namespace MetaMathlibExt

set_option quotPrecheck false in
/-- The parking functions of length `n`. -/
local notation "pfSet" n:max =>
  Finset.filter (fun f : Fin n → Fin n => IsParkingFunction n f) Finset.univ

set_option quotPrecheck false in
/-- The nondecreasing parking functions of length `n`. -/
local notation "ndpfSet" n:max =>
  Finset.filter (fun f : Fin n → Fin n => IsParkingFunction n f ∧ Monotone f) Finset.univ

set_option quotPrecheck false in
/-- Descent set (1-based positions) of a word `w : Fin m → Fin n`. -/
local notation "desSet" w:max =>
  Finset.image (fun i => i.val + 1)
    (Finset.filter (fun i => ∃ j, j.val = i.val + 1 ∧ w j < w i) Finset.univ)

set_option quotPrecheck false in
/-- Ascent set (1-based positions) of a word `w : Fin m → Fin n`. -/
local notation "ascSet" w:max =>
  Finset.image (fun i => i.val + 1)
    (Finset.filter (fun i => ∃ j, j.val = i.val + 1 ∧ w i < w j) Finset.univ)

set_option quotPrecheck false in
/-- `w` has no peaks. -/
local notation "NoPeaks" w:max =>
  ∀ i j k, j.val = i.val + 1 → k.val = j.val + 1 → ¬ (w i < w j ∧ w k < w j)

set_option quotPrecheck false in
/-- `w` has no ties. -/
local notation "NoTies" w:max => ∀ i j, j.val = i.val + 1 → w i ≠ w j

set_option quotPrecheck false in
/-- `w` has no valleys. -/
local notation "NoValleys" w:max =>
  ∀ i j k, j.val = i.val + 1 → k.val = j.val + 1 → ¬ (w j < w i ∧ w j < w k)

set_option quotPrecheck false in
/-- The valleyless-tieless parking functions `VTPF_n`. -/
local notation "vtpfSet" n:max =>
  Finset.filter (fun f : Fin n → Fin n => IsParkingFunction n f ∧ (NoTies f) ∧ NoValleys f)
    Finset.univ

namespace parkingFunction_descentSet_card_eq_ascentSet

variable {n : ℕ}

-- Positions belong to the same block when they have passed the same cuts.
private def cuts (I : Finset ℕ) (i : Fin n) : Finset ℕ := I.filter (· ≤ i.val)

private lemma cuts_mono (I : Finset ℕ) : Monotone (cuts (n := n) I) := by
  intro i j hij
  exact Finset.monotone_filter_right _ fun _ _ hk => hk.trans hij

private lemma cuts_eq_iff {I : Finset ℕ} {i j : Fin n} (hij : j.val = i.val + 1) :
    cuts I i = cuts I j ↔ j.val ∉ I := by
  constructor
  · intro h hj
    have hm : j.val ∈ cuts I j := Finset.mem_filter.mpr ⟨hj, le_rfl⟩
    rw [← h] at hm
    have := (Finset.mem_filter.mp hm).2
    omega
  · intro hj
    ext k
    simp only [cuts, Finset.mem_filter]
    constructor
    · rintro ⟨hk, hki⟩
      exact ⟨hk, by omega⟩
    · rintro ⟨hk, hkj⟩
      have : k ≠ j.val := fun h => hj (h ▸ hk)
      exact ⟨hk, by omega⟩

private abbrev Block (I b : Finset ℕ) (n : ℕ) := {i : Fin n // cuts I i = b}

private lemma descents_subset_iff {α : Type*} [LinearOrder α] (f : Fin n → α) (I : Finset ℕ) :
    desSet f ⊆ I ↔ ∀ b, Monotone (fun i : Block I b n => f i) := by
  constructor
  · intro h b
    have connected : Set.OrdConnected {i : Fin n | cuts I i = b} :=
      (Set.ordConnected_singleton (a := b)).preimage_mono (cuts_mono I)
    apply Set.monotoneOn_iff_monotone.mp (monotoneOn_of_le_succ (f := f) connected ?_)
    intro i hi hbi hbj
    cases n with
    | zero => exact i.elim0
    | succ n =>
      obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (by simpa using! hi)
      rw [Fin.orderSucc_castSucc] at hbj ⊢
      apply le_of_not_gt
      intro hd
      have hcut := h (Finset.mem_image.mpr ⟨k.castSucc,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.succ, rfl, hd⟩, rfl⟩)
      exact (cuts_eq_iff (i := k.castSucc) (j := k.succ) rfl).mp (hbi.trans hbj.symm) hcut
  · intro h t ht
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j, hij, hd⟩ := (Finset.mem_filter.mp hi).2
    by_contra hn
    have he := (cuts_eq_iff (I := I) hij).mpr (hij ▸ hn)
    exact hd.not_ge (@h (cuts I j) ⟨i, he⟩ ⟨j, rfl⟩
      (show i.val ≤ j.val by omega))

-- Reverse the order on each fiber and assemble the resulting permutations of positions.
private noncomputable def reverseBlock (I b : Finset ℕ) :
    Block I b n ≃o (Block I b n)ᵒᵈ :=
  let e := Fintype.orderIsoFinOfCardEq (Block I b n) rfl
  e.symm.trans (Fin.revOrderIso.symm.trans e.dual)

private noncomputable def reverseBlocks (I : Finset ℕ) : Equiv.Perm (Fin n) :=
  Equiv.ofFiberEquiv (f := cuts I) (g := cuts I) fun b => (reverseBlock I b).toEquiv

private lemma reverseBlocks_apply (I b : Finset ℕ) (i : Block I b n) :
    reverseBlocks I i = (reverseBlock I b i : Block I b n).val := by
  obtain ⟨i, rfl⟩ := i
  rfl

private lemma descents_subset_iff_ascents_subset (I : Finset ℕ) (f : Fin n → Fin n) :
    desSet f ⊆ I ↔ ascSet (f ∘ reverseBlocks I) ⊆ I := by
  -- Ascents are descents in the dual order on the preferences.
  let g : Fin n → (Fin n)ᵒᵈ := f ∘ reverseBlocks I
  change desSet f ⊆ I ↔ desSet g ⊆ I
  rw [descents_subset_iff, descents_subset_iff]
  constructor
  · intro h b i j hij
    change f (reverseBlocks I j) ≤ f (reverseBlocks I i)
    rw [reverseBlocks_apply, reverseBlocks_apply]
    exact h b ((reverseBlock I b).monotone hij)
  · intro h b i j hij
    let e := reverseBlock (n := n) I b
    have hh := @h b (e.symm j) (e.symm i) (e.symm.monotone hij)
    change f (reverseBlocks I (e.symm i)) ≤ f (reverseBlocks I (e.symm j)) at hh
    rw [reverseBlocks_apply, reverseBlocks_apply] at hh
    exact (e.apply_symm_apply i) ▸ (e.apply_symm_apply j) ▸ hh

private lemma parking_comp_perm (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n) :
    IsParkingFunction n f ↔ IsParkingFunction n (f ∘ σ) := by
  have counts (k : Fin n) : (Finset.univ.filter (fun i => k ≤ (f ∘ σ) i)).card =
      (Finset.univ.filter (fun i => k ≤ f i)).card :=
    Finset.card_equiv σ fun i => by simp
  unfold IsParkingFunction IsPartialParkingFunction
  simp only [counts]

private lemma card_subset (I : Finset ℕ) :
    ((pfSet n).filter (fun f => desSet f ⊆ I)).card =
      ((pfSet n).filter (fun f => ascSet f ⊆ I)).card := by
  apply Finset.card_equiv ((reverseBlocks I).symm.arrowCongr (Equiv.refl (Fin n)))
  intro f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact and_congr (parking_comp_perm _ f) (descents_subset_iff_ascents_subset I f)

end parkingFunction_descentSet_card_eq_ascentSet

open parkingFunction_descentSet_card_eq_ascentSet

open Classical in
/-- **Descent sets and ascent sets of parking functions are equidistributed.** Write a parking
function $f$ of length $n$ as the sequence $(a_1, \dots, a_n)$ with $a_j = f(j-1) + 1$. Its
descent set is the set of $j \in \{1, \dots, n-1\}$ with $a_j > a_{j+1}$, and its ascent set the
set of such $j$ with $a_j < a_{j+1}$. For every $n$ and every $I \subseteq \{1, \dots, n-1\}$, the
number of parking functions of length $n$ with descent set $I$ equals the number of parking
functions of length $n$ with ascent set $I$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Corollary 15
(`jis-2024-24.8.6-cor-15`). -/
public theorem parkingFunction_descentSet_card_eq_ascentSet (n : ℕ) (I : Finset ℕ)
    (hI : I ⊆ Finset.Ico 1 n) :
    ((pfSet n).filter (fun f => desSet f = I)).card =
      ((pfSet n).filter (fun f => ascSet f = I)).card := by
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    let D (J : Finset ℕ) := ((pfSet n).filter (fun f => desSet f = J)).card
    let A (J : Finset ℕ) := ((pfSet n).filter (fun f => ascSet f = J)).card
    have totals : ∑ J ∈ I.powerset, D J = ∑ J ∈ I.powerset, A J := by
      simpa only [D, A, Finset.sum_card_fiberwise_eq_card_filter, Finset.mem_powerset]
        using card_subset (n := n) I
    have smaller : ∑ J ∈ I.ssubsets, D J = ∑ J ∈ I.ssubsets, A J := by
      apply Finset.sum_congr rfl
      intro J hJ
      have hlt := Finset.mem_ssubsets.mp hJ
      exact ih J hlt (hlt.subset.trans hI)
    have hmem : I ∈ I.powerset := Finset.mem_powerset.mpr (Finset.Subset.refl _)
    rw [← Finset.sum_erase_add _ D hmem, ← Finset.sum_erase_add _ A hmem] at totals
    change D I = A I
    unfold Finset.ssubsets at smaller
    omega

namespace parkingFunction_descentSet_card_eq_ascentSet_reflect

private lemma ascSet_rev {n : ℕ} (f : Fin n → Fin n) :
    ascSet (f ∘ Fin.rev) = (desSet f).image (fun i => n - i) := by
  ext k
  simp only [Finset.image_image, Function.comp_apply, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, ⟨j, hij, hlt⟩, rfl⟩
    refine ⟨j.rev, ⟨i.rev, ?_, hlt⟩, ?_⟩ <;> simp only [Fin.val_rev] <;> omega
  · rintro ⟨i, ⟨j, hij, hlt⟩, rfl⟩
    refine ⟨j.rev, ⟨i.rev, ?_, by simpa only [Fin.rev_rev] using hlt⟩, ?_⟩ <;>
      simp only [Fin.val_rev] <;> omega

end parkingFunction_descentSet_card_eq_ascentSet_reflect

open Classical in
/-- **Descent sets versus reflected ascent sets of parking functions.** Write a parking function
$f$ of length $n$ as the sequence $(a_1, \dots, a_n)$ with $a_j = f(j-1) + 1$. Its descent set is
the set of $j \in \{1, \dots, n-1\}$ with $a_j > a_{j+1}$, and its ascent set the set of such $j$
with $a_j < a_{j+1}$. For every $n$ and every $I \subseteq \{1, \dots, n-1\}$, let
$J = \{n - i : i \in I\}$. Then the number of parking functions of length $n$ with descent set
$I$ equals the number of parking functions of length $n$ with ascent set $J$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Proposition 6
(`jis-2024-24.8.6-prop-6`). -/
public theorem parkingFunction_descentSet_card_eq_ascentSet_reflect (n : ℕ)
    (I : Finset ℕ) (hI : I ⊆ Finset.Ico 1 n) :
    ((pfSet n).filter (fun f => desSet f = I)).card =
      ((pfSet n).filter (fun f => ascSet f = I.image (fun i => n - i))).card := by
  apply Finset.card_equiv (Fin.revPerm.arrowCongr (Equiv.refl (Fin n)))
  intro f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine and_congr (parking_comp_perm Fin.revPerm f) ?_
  change desSet f = I ↔ ascSet (f ∘ Fin.rev) = I.image (fun i => n - i)
  rw [parkingFunction_descentSet_card_eq_ascentSet_reflect.ascSet_rev]
  apply (Finset.image_eq_image_iff_of_injOn (s := Finset.Ico 1 n) _ _ hI).symm
  · intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_Ico] at hi hj
    change n - i = n - j at hij
    omega
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨j, hij, _⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_Ico.mpr ⟨by omega, hij ▸ j.isLt⟩

open Classical in
/-- **Reflection symmetry of descent sets of parking functions.** Write a parking function $f$ of
length $n$ as the sequence $(a_1, \dots, a_n)$ with $a_j = f(j-1) + 1$. Its descent set is the set
of $j \in \{1, \dots, n-1\}$ with $a_j > a_{j+1}$. For every $n$ and every
$I \subseteq \{1, \dots, n-1\}$, let $J = \{n - i : i \in I\}$. Then the number of parking
functions of length $n$ with descent set $I$ equals the number with descent set $J$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Theorem 16
(`jis-2024-24.8.6-thm-16`). -/
public theorem parkingFunction_descentSet_card_reflect (n : ℕ) (I : Finset ℕ)
    (hI : I ⊆ Finset.Ico 1 n) :
    ((pfSet n).filter (fun f => desSet f = I)).card =
      ((pfSet n).filter (fun f => desSet f = I.image (fun i => n - i))).card := by
  refine (parkingFunction_descentSet_card_eq_ascentSet_reflect n I hI).trans
    (parkingFunction_descentSet_card_eq_ascentSet n _ ?_).symm
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨hil, hiu⟩ := Finset.mem_Ico.mp (hI hi)
  exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

namespace sum_ndpf_multisetDescent_eq

private lemma content_eq_iff_sorted_eq {n : ℕ} {α : Type*} [LinearOrder α]
    (w β : Fin n → α) (hβ : Monotone β) :
    Finset.univ.val.map w = Finset.univ.val.map β ↔ w ∘ Tuple.sort w = β := by
  rw [Fin.univ_val_map, Fin.univ_val_map, Multiset.coe_eq_coe]
  have hperm := (Tuple.sort w).ofFn_comp_perm w
  constructor
  · intro h
    exact List.ofFn_injective ((hperm.trans h).eq_of_pairwise'
      (Tuple.monotone_sort w).sortedLE_ofFn.pairwise hβ.sortedLE_ofFn.pairwise)
  · rintro rfl
    exact hperm.symm

end sum_ndpf_multisetDescent_eq

open Classical sum_ndpf_multisetDescent_eq in
/-- **Counting parking functions with a given descent set by their content.** The descent set
of a word $w = (w_1, \dots, w_n)$ is $\{i : 1 \le i \le n - 1,\ w_i > w_{i+1}\}$. Let
$n \in \mathbb{N}$ and let $I$ be any finite set of natural numbers (when
$I \not\subseteq \{1, \dots, n - 1\}$, no word has descent set $I$ and both sides are $0$).
Then the number of parking functions of length $n$ with descent set $I$ equals the sum, over the
nondecreasing parking functions $\beta$ of length $n$, of the number of words of length $n$ with
descent set $I$ whose multiset of letters is the multiset of entries of $\beta$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Lemma 17
(`jis-2024-24.8.6-lem-17`).
The source assumes $I \subseteq \{1, \dots, n - 1\}$; the general case for any finite
$I \subset \mathbb{N}$ is derived here. -/
public theorem sum_ndpf_multisetDescent_eq (n : ℕ) (I : Finset ℕ) :
    ∑ β ∈ ndpfSet n, (Finset.univ.filter (fun w : Fin n → Fin n =>
        Finset.univ.val.map w = Finset.univ.val.map β ∧ desSet w = I)).card =
      ((pfSet n).filter (fun f => desSet f = I)).card := by
  let words := Finset.univ.filter (fun w : Fin n → Fin n => desSet w = I)
  calc
    _ = ∑ β ∈ ndpfSet n, (words.filter (fun w => w ∘ Tuple.sort w = β)).card := by
      apply Finset.sum_congr rfl
      intro β hβ
      congr 1
      ext w
      simp only [words, Finset.mem_filter, Finset.mem_univ, true_and,
        content_eq_iff_sorted_eq w β (Finset.mem_filter.mp hβ).2.2]
      exact and_comm
    _ = _ := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      congr 1
      ext w
      simp [words, Tuple.monotone_sort, ← parking_comp_perm, and_comm]


namespace ParkingFunctionDescentSplit

variable {n m : ℕ} {α : Type*}

private abbrev content (f : Fin n → α) : Multiset α := Finset.univ.val.map f

private abbrev suffix (hm : m ≤ n) (f : Fin n → α) : Fin (n - m) → α :=
  f ∘ Fin.cast (Nat.add_sub_of_le hm) ∘ Fin.natAdd m

private abbrev join (hm : m ≤ n) (p : Fin m → α) (q : Fin (n - m) → α) : Fin n → α :=
  Fin.append p q ∘ Fin.cast (Nat.add_sub_of_le hm).symm

private lemma prefix_join (hm : m ≤ n) (p : Fin m → α) (q : Fin (n - m) → α) :
    Fin.take m hm (join hm p q) = p := by
  funext i
  exact Fin.append_left p q i

private lemma suffix_join (hm : m ≤ n) (p : Fin m → α) (q : Fin (n - m) → α) :
    suffix hm (join hm p q) = q := by
  funext i
  exact Fin.append_right p q i

private lemma join_split (hm : m ≤ n) (f : Fin n → α) :
    join hm (Fin.take m hm f) (suffix hm f) = f := by
  have h := Fin.append_castAdd_natAdd
    (m := m) (n := n - m) (f := f ∘ Fin.cast (Nat.add_sub_of_le hm))
  exact funext fun i => congrFun h (Fin.cast (Nat.add_sub_of_le hm).symm i)

private lemma content_join (hm : m ≤ n) (p : Fin m → α) (q : Fin (n - m) → α) :
    content (join hm p q) = content p + content q := by
  simp only [Fin.univ_val_map]
  rw [Multiset.coe_add, ← List.ofFn_fin_append]
  exact congrArg (fun v : List α => (v : Multiset α))
    (List.ofFn_congr (Nat.add_sub_of_le hm) (Fin.append p q)).symm

private lemma mem_descent_set_iff [LinearOrder α] (f : Fin n → α) (t : ℕ) :
    t ∈ desSet f ↔ ∃ i j : Fin n, j.val = i.val + 1 ∧ j.val = t ∧ f j < f i := by
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, ⟨j, hij, hd⟩, rfl⟩
    exact ⟨i, j, hij, hij, hd⟩
  · rintro ⟨i, j, hij, hj, hd⟩
    exact ⟨i, ⟨j, hij, hd⟩, hij.symm.trans hj⟩

private lemma descents_prefix [LinearOrder α] (hm : m ≤ n) (f : Fin n → α) :
    desSet (Fin.take m hm f) = (desSet f).filter (· < m) := by
  ext t
  simp only [Finset.mem_filter, mem_descent_set_iff]
  constructor
  · rintro ⟨i, j, hij, rfl, hd⟩
    exact ⟨⟨Fin.castLE hm i, Fin.castLE hm j, hij, rfl, hd⟩, j.isLt⟩
  · rintro ⟨⟨i, j, hij, rfl, hd⟩, hj⟩
    exact ⟨⟨i.val, by omega⟩, ⟨j.val, hj⟩, hij, rfl, hd⟩

private lemma monotone_suffix_iff [LinearOrder α] (hm : m ≤ n) (f : Fin n → α) :
    Monotone (suffix hm f) ↔ ∀ t ∈ desSet f, t ≤ m := by
  have adj {l : ℕ} (q : Fin l → α) : Monotone q ↔
      ∀ i j : Fin l, j.val = i.val + 1 → q i ≤ q j := by
    refine ⟨fun h i j hij => h (by omega), ?_⟩
    intro h
    cases l with
    | zero => exact fun i => i.elim0
    | succ l => exact Fin.monotone_iff_le_succ.mpr fun i => h i.castSucc i.succ rfl
  rw [adj]
  constructor
  · intro h t ht
    obtain ⟨i, j, hij, hj, hd⟩ := (mem_descent_set_iff f t).mp ht
    by_contra! hmt
    let i' : Fin (n - m) := ⟨i.val - m, by omega⟩
    let j' : Fin (n - m) := ⟨j.val - m, by omega⟩
    have hi' : (Fin.cast (Nat.add_sub_of_le hm) (Fin.natAdd m i')) = i :=
      Fin.ext (by change m + (i.val - m) = i.val; omega)
    have hj' : (Fin.cast (Nat.add_sub_of_le hm) (Fin.natAdd m j')) = j :=
      Fin.ext (by change m + (j.val - m) = j.val; omega)
    have hadj : j'.val = i'.val + 1 := by
      change j.val - m = i.val - m + 1
      omega
    exact hd.not_ge (by simpa only [suffix, Function.comp_apply, hi', hj'] using h i' j' hadj)
  · intro h i j hij
    apply le_of_not_gt
    intro hd
    have ht : m + j.val ∈ desSet f := (mem_descent_set_iff f _).mpr
      ⟨Fin.cast (Nat.add_sub_of_le hm) (Fin.natAdd m i),
        Fin.cast (Nat.add_sub_of_le hm) (Fin.natAdd m j), by
          change m + j.val = m + i.val + 1
          omega, rfl, hd⟩
    have := h _ ht
    omega

-- Only the comparison across the join can add the greatest allowed descent.
private lemma descents_split_iff [LinearOrder α] (hm : m ≤ n) (f : Fin n → α)
    (I : Finset ℕ) (hmem : m ∈ I) (hmax : ∀ t ∈ I, t ≤ m) :
    (desSet f = I ∨ desSet f = I.erase m) ↔
      desSet (Fin.take m hm f) = I.erase m ∧ Monotone (suffix hm f) := by
  rw [descents_prefix, monotone_suffix_iff]
  have hfilt (t : ℕ) : (t ∈ I ∧ t < m) ↔ t ∈ I.erase m := by
    rw [Finset.mem_erase]
    exact ⟨fun h => ⟨by omega, h.1⟩, fun h => ⟨h.2, lt_of_le_of_ne (hmax t h.2) h.1⟩⟩
  constructor
  · rintro (h | h) <;> rw [h]
    · exact ⟨Finset.ext fun t => (Finset.mem_filter.trans (hfilt t)), hmax⟩
    · refine ⟨Finset.filter_eq_self.mpr (fun t ht => ((hfilt t).mpr ht).2), ?_⟩
      exact fun t ht => (lt_of_lt_of_le ((hfilt t).mpr ht).2 le_rfl).le
  · rintro ⟨hprefix, hsuffix⟩
    have hlt (t : ℕ) (ht : t < m) : t ∈ desSet f ↔ t ∈ I := by
      have he := Finset.ext_iff.mp hprefix t
      rw [Finset.mem_filter, Finset.mem_erase] at he
      exact ⟨fun h => (he.mp ⟨h, ht⟩).2, fun h => (he.mpr ⟨ht.ne, h⟩).1⟩
    by_cases hj : m ∈ desSet f
    · left
      ext t
      obtain h | rfl | h := lt_trichotomy t m
      · exact hlt t h
      · exact iff_of_true hj hmem
      · exact iff_of_false (fun ht => h.not_ge (hsuffix t ht)) (fun ht => h.not_ge (hmax t ht))
    · right
      ext t
      constructor
      · intro ht
        have htm : t ≠ m := fun h => hj (h ▸ ht)
        exact (hfilt t).mp ⟨(hlt t (lt_of_le_of_ne (hsuffix t ht) htm)).mp ht,
          lt_of_le_of_ne (hsuffix t ht) htm⟩
      · intro ht
        exact (hlt t ((hfilt t).mpr ht).2).mpr ((hfilt t).mpr ht).1

-- For fixed total content, each admissible prefix determines a unique sorted suffix.
open Classical sum_ndpf_multisetDescent_eq in
private lemma sum_prefix_content_eq_card (β : Fin n → Fin n) (I : Finset ℕ)
    (hm : m ≤ n) (hmem : m ∈ I) (hmax : ∀ t ∈ I, t ≤ m) :
    ∑ X ∈ ((content β).powersetCard m).toFinset,
        (Finset.univ.filter (fun p : Fin m → Fin n =>
          content p = X ∧ desSet p = I.erase m)).card =
      (Finset.univ.filter (fun f : Fin n → Fin n =>
        content f = content β ∧ (desSet f = I ∨ desSet f = I.erase m))).card := by
  let S := Finset.univ.filter (fun f : Fin n → Fin n =>
    content f = content β ∧ (desSet f = I ∨ desSet f = I.erase m))
  let T := ((content β).powersetCard m).toFinset
  have memT (X : Multiset (Fin n)) : X ∈ T ↔ X ≤ content β ∧ X.card = m := by
    simp [T, Multiset.mem_powersetCard]
  change (∑ X ∈ T, _) = S.card
  calc
    _ = ∑ X ∈ T, (S.filter fun f => content (Fin.take m hm f) = X).card := by
      apply Finset.sum_congr rfl
      intro X hX
      obtain ⟨hXle, hXcard⟩ := (memT X).mp hX
      let l := (content β - X).sort
      have hlen : l.length = n - m := by
        rw [Multiset.length_sort, Multiset.card_sub hXle, hXcard]
        simp
      let q : Fin (n - m) → Fin n := l.get ∘ Fin.cast hlen.symm
      have hlist : List.ofFn q = l := by
        rw [List.ofFn_congr hlen.symm q]
        have hget : (fun i : Fin l.length => q (Fin.cast hlen i)) = l.get := by
          funext i
          change l.get (Fin.cast hlen.symm (Fin.cast hlen i)) = l.get i
          rw [Fin.cast_cast]
          rfl
        rw [hget, List.ofFn_get]
      have hq : content q = content β - X := by
        simp only [Fin.univ_val_map, hlist, l, Multiset.sort_eq]
      have hqmono : Monotone q :=
        (Multiset.pairwise_sort (content β - X) (· ≤ ·)).sortedLE.monotone_get.comp
          (fun _ _ h => h)
      symm
      apply Finset.card_nbij' (Fin.take m hm) (fun p => join hm p q)
      · intro f hf
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        exact ⟨hf.2, ((descents_split_iff hm f I hmem hmax).mp hf.1.2).1⟩
      · intro p hp
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        refine ⟨⟨?_, (descents_split_iff hm _ I hmem hmax).mpr ?_⟩, ?_⟩
        · rw [content_join, hp.1, hq, add_comm, Multiset.sub_add_cancel hXle]
        · simpa only [prefix_join, suffix_join] using And.intro hp.2 hqmono
        · simpa only [prefix_join] using hp.1
      · intro f hf
        simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        have hsf : content (suffix hm f) = content β - X := by
          have he : content (Fin.take m hm f) + content (suffix hm f) = content β := by
            rw [← content_join hm, join_split hm, hf.1.1]
          rw [← he, hf.2, add_comm, Multiset.add_sub_cancel_right]
        have hmono := ((descents_split_iff hm f I hmem hmax).mp hf.1.2).2
        have hs : suffix hm f = q := by
          have he := (content_eq_iff_sorted_eq (suffix hm f) q hqmono).mp (hsf.trans hq.symm)
          exact ((content_eq_iff_sorted_eq (suffix hm f) (suffix hm f) hmono).mp rfl).symm.trans he
        exact hs ▸ join_split hm f
      · intro p _
        exact prefix_join hm p q
    _ = _ := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      congr 1
      apply Finset.filter_eq_self.mpr
      intro f hf
      have hfc := (Finset.mem_filter.mp hf).2.1
      apply (memT _).mpr
      refine ⟨?_, by simp⟩
      rw [← hfc, ← join_split hm f, content_join, prefix_join]
      exact Multiset.le_add_right _ _

open Classical in
private lemma card_content_descents_or (β : Fin n → Fin n) (I J : Finset ℕ) (h : I ≠ J) :
    (Finset.univ.filter (fun f : Fin n → Fin n =>
      content f = content β ∧ (desSet f = I ∨ desSet f = J))).card =
      (Finset.univ.filter (fun f : Fin n → Fin n =>
        content f = content β ∧ desSet f = I)).card +
      (Finset.univ.filter (fun f : Fin n → Fin n =>
        content f = content β ∧ desSet f = J)).card := by
  simp_rw [and_or_left]
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun f hf hg =>
    h ((Finset.mem_filter.mp hf).2.2.symm.trans (Finset.mem_filter.mp hg).2.2)

end ParkingFunctionDescentSplit

open Classical ParkingFunctionDescentSplit in
/-- **Recursion for parking functions with a given descent set.** The descent set of a word
$w = (w_1, \dots, w_\ell)$ is $\{i : 1 \le i \le \ell - 1,\ w_i > w_{i+1}\}$, and $d(J; n)$ denotes
the number of parking functions of length $n$ with descent set $J$. Let $n \in \mathbb{N}$, let
$I \subseteq \{1, \dots, n - 1\}$ be nonempty with largest element $m$, and let
$I^- = I \setminus \{m\}$. Then
$$d(I; n) = \sum_{\beta} \sum_{X} d_X(I^-) - d(I^-; n),$$
where $\beta$ runs over the nondecreasing parking functions of length $n$, $X$ runs over the
distinct sub-multisets of size $m$ of the multiset of entries of $\beta$, and $d_X(I^-)$ is the
number of words of length $m$ whose multiset of letters is $X$ and whose descent set is $I^-$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Theorem 18
(`jis-2024-24.8.6-thm-18`). -/
public theorem parkingFunction_descentSet_recursion (n : ℕ) (I : Finset ℕ)
    (hI : I ⊆ Finset.Ico 1 n) (hne : I.Nonempty) :
    (((pfSet n).filter (fun f => desSet f = I)).card : ℤ) =
      ∑ β ∈ ndpfSet n, ∑ X ∈ ((Finset.univ.val.map β).powersetCard (I.max' hne)).toFinset,
        ((Finset.univ.filter (fun w : Fin (I.max' hne) → Fin n =>
          Finset.univ.val.map w = X ∧ desSet w = I.erase (I.max' hne))).card : ℤ) -
      ((pfSet n).filter (fun f => desSet f = I.erase (I.max' hne))).card := by
  classical
  let m := I.max' hne
  have hmem : m ∈ I := Finset.max'_mem I hne
  have hm : m ≤ n := (Finset.mem_Ico.mp (hI hmem)).2.le
  have hmax (t) (ht : t ∈ I) : t ≤ m := Finset.le_max' I t ht
  have hne' : I ≠ I.erase m := fun h => (Finset.notMem_erase m I) (h ▸ hmem)
  symm
  rw [sub_eq_iff_eq_add]
  calc
    _ = ∑ β ∈ ndpfSet n,
        (((Finset.univ.filter (fun f : Fin n → Fin n =>
          content f = content β ∧ desSet f = I)).card : ℤ) +
        ((Finset.univ.filter (fun f : Fin n → Fin n =>
          content f = content β ∧ desSet f = I.erase m)).card : ℤ)) := by
      apply Finset.sum_congr rfl
      intro β _
      rw [← Nat.cast_sum, ← Nat.cast_add]
      exact congrArg (fun x : ℕ => (x : ℤ))
        ((sum_prefix_content_eq_card β I hm hmem hmax).trans (card_content_descents_or β I _ hne'))
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
        sum_ndpf_multisetDescent_eq n I, sum_ndpf_multisetDescent_eq n _]

namespace card_peakless_parkingFunction_max_ties

-- Exactly the `n - 1` positions other than the last have a successor.
private lemma card_filter_exists_succ (n : ℕ) :
    (Finset.univ.filter (fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1)).card = n - 1 := by
  rcases n with _ | m
  · rfl
  · have h : Finset.univ.filter (fun i : Fin (m + 1) => ∃ j : Fin (m + 1), j.val = i.val + 1) =
        Finset.univ.erase (Fin.last m) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        and_true, Fin.ext_iff, Fin.val_last]
      constructor
      · rintro ⟨j, hj⟩
        have := j.isLt
        omega
      · intro hi
        exact ⟨⟨i.val + 1, by omega⟩, rfl⟩
    rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

end card_peakless_parkingFunction_max_ties

open card_peakless_parkingFunction_max_ties in
/-- **Peakless parking functions with $n - 1$ ties.** For every $n \ge 1$, exactly one parking
function $(a_1, \dots, a_n)$ of length $n$ has no peaks (no $i$ with $a_{i-1} < a_i$ and
$a_i > a_{i+1}$) and exactly $n - 1$ ties (indices $i \in \{1, \dots, n - 1\}$ with
$a_i = a_{i+1}$).

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Lemma 42
(`jis-2024-24.8.6-lem-42`). -/
public theorem card_peakless_parkingFunction_max_ties (n : ℕ) (hn : 1 ≤ n) :
    ((pfSet n).filter (fun f => (NoPeaks f) ∧
      (Finset.univ.filter (fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1 ∧ f i = f j)).card =
        n - 1)).card = 1 := by
  -- The unique such parking function is the zero map, the constant word `1 1 ⋯ 1`.
  rw [Finset.card_eq_one]
  refine ⟨fun _ => ⟨0, hn⟩, ?_⟩
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hpf, -, hties⟩
    -- With `n - 1` ties, every position that has a successor is a tie.
    have hall : ∀ i j : Fin n, j.val = i.val + 1 → f i = f j := by
      have hsub : Finset.univ.filter (fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1 ∧ f i = f j)
          ⊆ Finset.univ.filter (fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1) :=
        Finset.monotone_filter_right _ fun i _ ⟨j, hj, _⟩ => ⟨j, hj⟩
      have heq := Finset.eq_of_subset_of_card_le hsub
        (by rw [hties, card_filter_exists_succ])
      intro i j hij
      have hi : i ∈ Finset.univ.filter (fun i : Fin n => ∃ j : Fin n, j.val = i.val + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hij⟩
      rw [← heq] at hi
      obtain ⟨j', hj', hfj'⟩ := (Finset.mem_filter.mp hi).2
      rwa [show j = j' from Fin.ext (hij.trans hj'.symm)]
    -- Hence `f` is constant.
    have hconst : ∀ i : Fin n, f i = f ⟨0, hn⟩ := by
      rintro ⟨i, hi⟩
      induction i with
      | zero => rfl
      | succ i ih => exact (hall ⟨i, by omega⟩ ⟨i + 1, hi⟩ rfl).symm.trans (ih (by omega))
    -- Some car prefers the first spot, so the constant value is `0`.
    have h0 : f ⟨0, hn⟩ = ⟨0, hn⟩ := by
      obtain ⟨i, hi⟩ := Finset.card_pos.mp
        ((isParkingFunction_iff_card_filter_le n f).mp hpf ⟨0, hn⟩)
      rw [← hconst i]
      exact Fin.ext (Nat.le_zero.mp (Finset.mem_filter.mp hi).2)
    funext i
    rw [hconst i, h0]
  · rintro rfl
    refine ⟨?_, fun i j k _ _ h => lt_irrefl _ h.1, ?_⟩
    · rw [isParkingFunction_iff_card_filter_le]
      intro k
      simp only [Fin.le_iff_val_le_val, Nat.zero_le, Finset.filter_true, Finset.card_univ,
        Fintype.card_fin]
      exact k.isLt
    · simpa using card_filter_exists_succ n

namespace valleyless_tieless_prepend_one_bijOn

variable {n : ℕ}

private abbrev prepend (f : Fin n → Fin n) : Fin (n + 1) → Fin (n + 1) :=
  Fin.cons 0 fun i => (f i).succ

-- Above threshold zero, exactly the old cars meet the shifted threshold.
private lemma parking_prepend_iff (f : Fin n → Fin n) :
    IsParkingFunction (n + 1) (prepend f) ↔ IsParkingFunction n f := by
  unfold IsParkingFunction IsPartialParkingFunction
  rw [Fin.forall_fin_succ]
  simp [prepend, Fin.card_filter_univ_succ]

private lemma mem_prepend_iff (f : Fin n → Fin n) :
    prepend f ∈ vtpfSet (n + 1) ↔ f ∈ vtpfSet n := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, parking_prepend_iff]
  simp [prepend, Fin.forall_fin_succ, eq_comm (a := (0 : Fin (n + 1)))]

-- A zero in the interior has two strictly larger neighbors, since neither can tie it.
private lemma tail_ne_zero {g : Fin (n + 1) → Fin (n + 1)}
    (ht : NoTies g) (hv : NoValleys g) (hlast : g (Fin.last n) ≠ 0) (i : Fin n) :
    g i.succ ≠ 0 := by
  by_cases h : i.succ = Fin.last n
  · rwa [h]
  obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last h
  have hadj : j.succ.val = i.succ.val + 1 := by rw [← hj]; rfl
  have hleft := ht i.castSucc i.succ rfl
  have hright := ht i.succ j.succ hadj
  intro hzero
  rw [hzero] at hleft hright
  apply hv i.castSucc i.succ j.succ rfl hadj
  rw [hzero]
  exact ⟨Fin.pos_iff_ne_zero.mpr hleft, Fin.pos_iff_ne_zero.mpr hright.symm⟩

end valleyless_tieless_prepend_one_bijOn

open Classical valleyless_tieless_prepend_one_bijOn in
/-- **Prepending $1$ to valleyless-tieless parking functions.** Identify a parking function $f$
of length $m$ with the word $(f(0) + 1, \dots, f(m-1) + 1)$. A word $(a_1, \dots, a_m)$ has a
tie if $a_k = a_{k+1}$ for some $k$, and a valley if $a_{k-1} > a_k < a_{k+1}$ for some $k$;
write $\mathrm{VTPF}_m$ for the set of parking functions of length $m$ with no ties and no
valleys. For $n \ge 1$, the map $(a_1, \dots, a_n) \mapsto (1, a_1 + 1, \dots, a_n + 1)$ is a
bijection from $\mathrm{VTPF}_n$ onto the set of $(b_1, \dots, b_{n+1}) \in \mathrm{VTPF}_{n+1}$
with $b_1 = 1$ and $b_{n+1} > 1$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Lemma 34
(`jis-2024-24.8.6-lem-34`). -/
public theorem valleyless_tieless_prepend_one_bijOn (n : ℕ) (hn : 1 ≤ n) :
    Set.BijOn (fun f : Fin n → Fin n => (Fin.cons (0 : Fin (n + 1)) (fun i => (f i).succ) :
        Fin (n + 1) → Fin (n + 1)))
      (vtpfSet n : Set (Fin n → Fin n))
      {g | g ∈ vtpfSet (n + 1) ∧ g 0 = 0 ∧ g (Fin.last n) ≠ 0} := by
  change Set.BijOn prepend _ _
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    refine ⟨(mem_prepend_iff f).2 hf, Fin.cons_zero .., ?_⟩
    obtain ⟨i, hi⟩ := Fin.exists_succ_eq_of_ne_zero
      (show Fin.last n ≠ 0 by simpa [Fin.ext_iff] using Nat.ne_of_gt hn)
    rw [← hi]
    exact Fin.succ_ne_zero (f i)
  · intro f _ f' _ h
    funext i
    exact Fin.succ_injective n (by simpa [prepend] using congrFun h i.succ)
  · rintro g ⟨hg, hfirst, hlast⟩
    obtain ⟨_, ht, hv⟩ := (Finset.mem_filter.mp hg).2
    let f (i : Fin n) := (g i.succ).pred (tail_ne_zero ht hv hlast i)
    have hf : prepend f = g := by
      funext i
      cases i using Fin.cases with
      | zero => exact hfirst.symm
      | succ j => exact Fin.succ_pred _ (tail_ne_zero ht hv hlast j)
    exact ⟨f, (mem_prepend_iff f).mp (hf ▸ hg), hf⟩


set_option quotPrecheck false in
local notation "ptpfSet" n:max =>
  Finset.filter (fun f : Fin n → Fin n => IsParkingFunction n f ∧ (NoTies f) ∧ NoPeaks f)
    Finset.univ

namespace ParkingFunctionFlick

variable {n : ℕ} {α : Type*} [LinearOrder α]

-- Reading the edge comparisons as propositions, the ascents form an initial segment.
private lemma antitone_ascents {f : Fin (n + 1) → α} (ht : NoTies f) (hv : NoValleys f) :
    Antitone (fun i : Fin n => f i.castSucc < f i.succ) := by
  cases n with
  | zero => intro i; exact i.elim0
  | succ n =>
    apply Fin.antitone_iff_succ_le.2
    intro i hb
    change f i.succ.castSucc < f i.succ.succ at hb
    change f i.castSucc.castSucc < f i.succ.castSucc
    exact lt_of_le_of_ne (le_of_not_gt fun ha =>
      hv i.castSucc.castSucc i.succ.castSucc i.succ.succ rfl rfl ⟨ha, hb⟩)
      (ht i.castSucc.castSucc i.succ.castSucc rfl)

private lemma peak_of_shape {f : Fin (n + 1) → α} {p : Fin (n + 1)}
    (hl : StrictMonoOn f (Set.Iic p)) (hr : StrictAntiOn f (Set.Ici p)) :
    ∀ j, j ≠ p → f j < f p := by
  intro j hj
  rcases lt_or_gt_of_ne hj with h | h
  · exact hl h.le Set.self_mem_Iic h
  · exact hr Set.self_mem_Ici h.le h

private lemma exists_peak_shape {f : Fin (n + 1) → α} (ht : NoTies f) (hv : NoValleys f) :
    ∃ p : Fin (n + 1), StrictMonoOn f (Set.Iic p) ∧ StrictAntiOn f (Set.Ici p) := by
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hm (i : Fin (n + 1)) : f i ≤ f p := hp i (Finset.mem_univ i)
  have ha := antitone_ascents ht hv
  have up (i : Fin n) (hi : i.val < p.val) : f i.castSucc < f i.succ := by
    let j : Fin n := ⟨p.val - 1, by have := p.isLt; omega⟩
    have hjs : j.succ = p := Fin.ext (by simp [j]; omega)
    have hle : i ≤ j := by change i.val ≤ p.val - 1; omega
    apply ha hle
    apply lt_of_le_of_ne _ (ht j.castSucc j.succ rfl)
    rw [hjs]
    exact hm _
  have down (i : Fin n) (hi : p.val ≤ i.val) : f i.succ < f i.castSucc := by
    let j : Fin n := ⟨p.val, hi.trans_lt i.isLt⟩
    have hjc : j.castSucc = p := Fin.ext rfl
    apply lt_of_le_of_ne (le_of_not_gt fun h => ?_) (ht i.castSucc i.succ rfl).symm
    have hb : f j.castSucc < f j.succ := ha (show j ≤ i from hi) h
    rw [hjc] at hb
    exact hb.not_ge (hm _)
  refine ⟨p, strictMonoOn_of_lt_succ Set.ordConnected_Iic ?_,
    strictAntiOn_of_succ_lt Set.ordConnected_Ici ?_⟩
  · intro i hi _ hip
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (by simpa using! hi)
    rw [Fin.orderSucc_castSucc] at hip ⊢
    exact up j (show j.val + 1 ≤ p.val from hip)
  · intro i hi hpi _
    obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (by simpa using! hi)
    rw [Fin.orderSucc_castSucc]
    exact down j hpi

private lemma noTies_noValleys_of_shape {f : Fin (n + 1) → α} {p : Fin (n + 1)}
    (hl : StrictMonoOn f (Set.Iic p)) (hr : StrictAntiOn f (Set.Ici p)) :
    (NoTies f) ∧ NoValleys f := by
  have adj (i j : Fin (n + 1)) (h : j.val = i.val + 1) : i < j := by
    change i.val < j.val
    omega
  constructor
  · intro i j h
    have hij := adj i j h
    by_cases hi : i < p
    · have hj : j ≤ p := by change i.val < p.val at hi; change j.val ≤ p.val; omega
      exact (hl hi.le hj hij).ne
    · have hi' := le_of_not_gt hi
      exact (hr hi' (hi'.trans hij.le) hij).ne'
  · intro i j k hij hjk hv
    have hij' := adj i j hij
    have hjk' := adj j k hjk
    by_cases h : j ≤ p
    · exact (hl (hij'.le.trans h) h hij').not_gt hv.1
    · have h' := le_of_not_ge h
      exact (hr h' (h'.trans hjk'.le) hjk').not_gt hv.2

-- Modular subtraction reverses each of the two blocks and is its own inverse.
private def flickPerm (p : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) :=
  ⟨(p - ·), (p - ·), sub_sub_self p, sub_sub_self p⟩

-- Each block reverses its order, and the endpoint inequality orders the new seam.
private lemma flick_shape {f : Fin (n + 1) → α} {p : Fin (n + 1)}
    (hl : StrictMonoOn f (Set.Iic p)) (hr : StrictAntiOn f (Set.Ici p))
    (hend : f 0 < f (Fin.last n)) :
    StrictAntiOn (f ∘ flickPerm p) (Set.Iic p) ∧ StrictMonoOn (f ∘ flickPerm p) (Set.Ici p) := by
  have hleft (i : Fin (n + 1)) (hi : i ≤ p) : p - i ≤ p := by
    change (p - i).val ≤ p.val
    rw [Fin.sub_val_of_le hi]
    omega
  have hright (i : Fin (n + 1)) (hi : p < i) : p ≤ p - i := by
    change p.val ≤ (p - i).val
    rw [Fin.coe_sub_iff_lt.mpr hi]
    have := i.isLt
    omega
  constructor
  · intro i hi j hj hij
    change f (p - j) < f (p - i)
    apply hl (hleft j hj) (hleft i hi)
    change (p - j).val < (p - i).val
    rw [Fin.sub_val_of_le hi, Fin.sub_val_of_le hj]
    change i.val < j.val at hij
    change j.val ≤ p.val at hj
    omega
  · intro i hi j _ hij
    change p ≤ i at hi
    change f (p - i) < f (p - j)
    have hj := hi.trans_lt hij
    rcases hi.eq_or_lt with rfl | hi
    · rw [sub_self]
      exact hend.trans_le (hr.antitoneOn (hright j hj) (Fin.le_last _) (Fin.le_last _))
    · apply hr (hright j hj) (hright i hi)
      change (p - j).val < (p - i).val
      rw [Fin.coe_sub_iff_lt.mpr hi, Fin.coe_sub_iff_lt.mpr hj]
      change i.val < j.val at hij
      have := j.isLt
      omega

private lemma last_ne_zero_of_endpoints {f : Fin (n + 1) → α}
    (h : f 0 < f (Fin.last n)) : Fin.last n ≠ 0 := by
  intro he
  rw [he] at h
  exact lt_irrefl _ h

private lemma flickIndex_last_ne_pivot (p : Fin (n + 1)) (h : Fin.last n ≠ 0) :
    p - Fin.last n ≠ p := by
  have hn := (flickPerm p).injective.ne h
  change p - Fin.last n ≠ p - 0 at hn
  simpa only [sub_zero] using hn

private lemma flick_cancel (p : Fin (n + 1)) {β : Type*} (f : Fin (n + 1) → β) :
    (f ∘ flickPerm p) ∘ flickPerm p = f := by
  funext i
  exact congrArg f (sub_sub_self p i)

end ParkingFunctionFlick

open ParkingFunctionFlick parkingFunction_descentSet_card_eq_ascentSet in
/-- **Flicking valleyless-tieless parking functions.** Identify a parking function $f$ of length
$m$ with the word $(f(0) + 1, \dots, f(m-1) + 1)$. A word $(a_1, \dots, a_m)$ has a tie if
$a_k = a_{k+1}$ for some $k$, a peak if $a_{k-1} < a_k > a_{k+1}$ for some $k$, and a valley if
$a_{k-1} > a_k < a_{k+1}$ for some $k$. For $1 \le i \le m$, let
$\mathrm{flick}_i(x_1, \dots, x_m) = (x_i, x_{i-1}, \dots, x_1, x_m, x_{m-1}, \dots, x_{i+1})$,
the block $x_m, \dots, x_{i+1}$ being empty when $i = m$. Let $D$ be the set of parking
functions $(a_1, \dots, a_{n+1})$ with no valleys and no ties such that $a_1 = 1$ and
$a_{n+1} > 1$, and let $\varphi$ send $v \in D$ to $\mathrm{flick}_i(v)$, where $i$ is the
position of the strictly largest entry of $v$. Then $\varphi$ is a bijection from $D$ onto the
set of parking functions $(b_1, \dots, b_{n+1})$ with no peaks and no ties such that
$b_1 > b_{n+1}$.

The paper's domain condition $a_{i+1} > 1$ is a typo for $a_{n+1} > 1$, its domain in the same
display.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6,
Proposition 37 (`jis-2024-24.8.6-prop-37`). -/
public theorem valleyless_tieless_flick_bijOn (n : ℕ) :
    ∃ φ : (Fin (n + 1) → Fin (n + 1)) → Fin (n + 1) → Fin (n + 1),
      (∀ v ∈ vtpfSet (n + 1), v 0 = 0 → v (Fin.last n) ≠ 0 → ∀ p : Fin (n + 1),
        (∀ j, j ≠ p → v j < v p) →
        φ v = fun q => if h : q.val ≤ p.val then v ⟨p.val - q.val, by have := p.isLt; omega⟩
          else v ⟨n + 1 + p.val - q.val, by have := q.isLt; omega⟩) ∧
      Set.BijOn φ {v | v ∈ vtpfSet (n + 1) ∧ v 0 = 0 ∧ v (Fin.last n) ≠ 0}
        {g | g ∈ ptpfSet (n + 1) ∧ g (Fin.last n) < g 0} := by
  classical
  let φ (v : Fin (n + 1) → Fin (n + 1)) :=
    if h : ∃ p, ∀ j, j ≠ p → v j < v p then v ∘ flickPerm h.choose else v
  have φ_eq {v : Fin (n + 1) → Fin (n + 1)} {p : Fin (n + 1)}
      (hp : ∀ j, j ≠ p → v j < v p) : φ v = v ∘ flickPerm p := by
    have h : ∃ p, ∀ j, j ≠ p → v j < v p := ⟨p, hp⟩
    have he : h.choose = p := by
      by_contra hne
      exact (hp _ hne).not_gt (h.choose_spec _ (Ne.symm hne))
    simp [φ, h, he]
  let S : Set (Fin (n + 1) → Fin (n + 1)) :=
    {v | v ∈ vtpfSet (n + 1) ∧ v 0 = 0 ∧ v (Fin.last n) ≠ 0}
  let T : Set (Fin (n + 1) → Fin (n + 1)) :=
    {g | g ∈ ptpfSet (n + 1) ∧ g (Fin.last n) < g 0}
  have forward {v : Fin (n + 1) → Fin (n + 1)} (hv : v ∈ S) :
      ∃ p, φ v = v ∘ flickPerm p ∧ φ v ∈ T ∧ ∀ j, φ v j = 0 ↔ j = p := by
    obtain ⟨hvt, h0, hlast⟩ := hv
    obtain ⟨hpf, ht, hn⟩ := (Finset.mem_filter.mp hvt).2
    obtain ⟨p, hl, hr⟩ := exists_peak_shape ht hn
    have hp := peak_of_shape hl hr
    have hends : v 0 < v (Fin.last n) := by
      rw [h0]
      exact Fin.pos_iff_ne_zero.mpr hlast
    have hlast' := flickIndex_last_ne_pivot p (last_ne_zero_of_endpoints hends)
    have hshape := flick_shape hl hr hends
    have hs := noTies_noValleys_of_shape (α := (Fin (n + 1))ᵒᵈ)
      (f := v ∘ flickPerm p) hshape.1 hshape.2
    have hz : (v ∘ flickPerm p) p = 0 := by
      change v (p - p) = 0
      rw [sub_self, h0]
    have hmin (j) (hj : j ≠ p) : (v ∘ flickPerm p) p < (v ∘ flickPerm p) j :=
      peak_of_shape (α := (Fin (n + 1))ᵒᵈ) hshape.1 hshape.2 j hj
    refine ⟨p, φ_eq hp, ?_⟩
    rw [φ_eq hp]
    refine ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (parking_comp_perm _ _).1 hpf, hs⟩,
      ?_⟩, fun j => ⟨?_, fun he => he ▸ hz⟩⟩
    · change v (p - Fin.last n) < v (p - 0)
      rw [sub_zero]
      exact hp _ hlast'
    · intro hj
      by_contra hne
      exact (hmin j hne).ne (hz.trans hj.symm)
  refine ⟨φ, ?_, ?_⟩
  · intro v _ _ _ p hp
    rw [φ_eq hp]
    funext q
    change v (p - q) = _
    by_cases h : q.val ≤ p.val
    · simp only [h, dite_true]
      exact congrArg v (Fin.ext (Fin.sub_val_of_le h))
    · simp only [h, dite_false]
      exact congrArg v (Fin.ext (Fin.coe_sub_iff_lt.mpr (lt_of_not_ge h)))
  · change Set.BijOn φ S T
    refine ⟨?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨_, _, hm, _⟩ := forward hv
      exact hm
    · intro v hv w hw he
      obtain ⟨p, hp, _, hz⟩ := forward hv
      obtain ⟨q, hq, _, hwz⟩ := forward hw
      have hpq : p = q := (hwz p).1 (he ▸ (hz p).2 rfl)
      rw [hp, hq, ← hpq] at he
      simpa only [flick_cancel] using congrArg (fun f => f ∘ flickPerm p) he
    · intro g hg
      obtain ⟨hgt, hends⟩ := hg
      obtain ⟨hpf, ht, hn⟩ := (Finset.mem_filter.mp hgt).2
      obtain ⟨p, hl, hr⟩ := exists_peak_shape (α := (Fin (n + 1))ᵒᵈ) (f := g) ht hn
      have hmin (j) (hj : j ≠ p) : g p < g j :=
        peak_of_shape (α := (Fin (n + 1))ᵒᵈ) hl hr j hj
      have hz : g p = 0 := by
        obtain ⟨j, hj⟩ := Finset.card_pos.mp ((isParkingFunction_iff_card_filter_le _ _).1 hpf 0)
        have hzero : g j ≤ 0 := (Finset.mem_filter.mp hj).2
        by_contra hne
        have hjp : j ≠ p := fun he => hne (he ▸ le_antisymm hzero (Fin.zero_le _))
        exact (hmin j hjp).not_ge (hzero.trans (Fin.zero_le _))
      let v := g ∘ flickPerm p
      have hshape := flick_shape (α := (Fin (n + 1))ᵒᵈ) hl hr hends
      have hs := noTies_noValleys_of_shape (f := v) hshape.1 hshape.2
      have hv0 : v 0 = 0 := by
        change g (p - 0) = 0
        rw [sub_zero, hz]
      have hvlast : v (Fin.last n) ≠ 0 := by
        change g (p - Fin.last n) ≠ 0
        rw [← hz]
        exact (hmin _ (flickIndex_last_ne_pivot p
          (last_ne_zero_of_endpoints (α := (Fin (n + 1))ᵒᵈ) hends))).ne'
      refine ⟨v, ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (parking_comp_perm _ _).1 hpf, hs⟩,
        hv0, hvlast⟩, ?_⟩
      rw [φ_eq (peak_of_shape (f := v) hshape.1 hshape.2)]
      exact flick_cancel p g

set_option quotPrecheck false in
/-- Statistic encoding of `f : Fin n → Fin n`: `compare a_i a_{i+1}` for `i ∈ [n-1]`. -/
local notation "statEnc" n:max f:max => fun i : Fin (n - 1) =>
  compare (f ⟨i.val, by have := i.isLt; omega⟩) (f ⟨i.val + 1, by have := i.isLt; omega⟩)

/-- For `f : Fin (n + 1) → Fin (n + 1)`, relabel its preferences by an order embedding
`e : Fin (n + 1) ↪o Fin (n + 2)` and append `a : Fin (n + 2)`. The adjacent comparisons
are those of `f`, followed by `compare (e (f (Fin.last n))) a`.

Source: [Cruz et al., *On Some Discrete Statistics of Parking Functions*
(Definition 46, p. 28)][cruz2024parking] defines the comparison word. The formula for
relabeling and appending a preference is derived here. -/
public theorem statEnc_snoc {n : ℕ} (f : Fin (n + 1) → Fin (n + 1))
    (e : Fin (n + 1) ↪o Fin (n + 2)) (a : Fin (n + 2)) :
    statEnc (n + 2) (Fin.snoc (α := fun _ => Fin (n + 2)) (e ∘ f) a) =
      Fin.snoc (n := n) (α := fun _ => Ordering) (statEnc (n + 1) f)
        (compare (e (f (Fin.last n))) a) := by
  let g : Fin (n + 2) → Fin (n + 2) := Fin.snoc (e ∘ f) a
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change compare (g (Fin.last n).castSucc) (g (Fin.last (n + 1))) = _
    simp only [g, Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply]
  · let j₀ : Fin (n + 1) := j.castSucc
    let j₁ : Fin (n + 1) := j.succ
    change compare (g j₀.castSucc) (g j₁.castSucc) = _
    simp only [g, Fin.snoc_castSucc, Function.comp_apply]
    change compare (e (f j₀)) (e (f j₁)) = compare (f j₀) (f j₁)
    cases h : compare (f j₀) (f j₁) with
    | lt => exact compare_lt_iff_lt.2 (e.lt_iff_lt.2 (compare_lt_iff_lt.1 h))
    | eq => exact compare_eq_iff_eq.2 (e.eq_iff_eq.2 (compare_eq_iff_eq.1 h))
    | gt => exact compare_gt_iff_gt.2 (e.lt_iff_lt.2 (compare_gt_iff_gt.1 h))

/-- If `f : Fin n → Fin n` is a parking function, keep its zero-based preferences unchanged
in `Fin (n + 1)` and append any preference `a : Fin (n + 1)`. The resulting sequence is a
parking function of length `n + 1`.

Source: [Cruz et al., *On Some Discrete Statistics of Parking Functions*
(§1, p. 3)][cruz2024parking] gives the sorted-preference criterion. The extension by an
arbitrary preference is derived here from its counting form. -/
public theorem IsParkingFunction.snoc_castSucc_comp {n : ℕ} {f : Fin n → Fin n}
    (hf : IsParkingFunction n f) (a : Fin (n + 1)) :
    IsParkingFunction (n + 1) (Fin.snoc (Fin.castSucc ∘ f) a) := by
  apply (isParkingFunction_iff_card_filter_le _ _).2
  intro k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp [Fin.le_last]
  · refine ((isParkingFunction_iff_card_filter_le _ _).1 hf j).trans ?_
    refine Finset.card_le_card_of_injOn Fin.castSucc ?_ Fin.castSuccEmb.injective.injOn
    intro i hi
    simpa [Fin.snoc_castSucc] using hi

open parkingFunction_descentSet_card_eq_ascentSet valleyless_tieless_prepend_one_bijOn in
/-- If `f : Fin n → Fin n` is a parking function, increase each zero-based preference by
one and append the preference zero. The resulting sequence is a parking function of length
`n + 1`.

Source: [Cruz et al., *On Some Discrete Statistics of Parking Functions*
(§1, p. 3)][cruz2024parking] characterizes parking functions by their sorted preferences.
The extension is derived here by reversing the sequence and applying the prepend-zero criterion. -/
public theorem IsParkingFunction.snoc_succ_comp_zero {n : ℕ} {f : Fin n → Fin n}
    (hf : IsParkingFunction n f) :
    IsParkingFunction (n + 1) (Fin.snoc (Fin.succ ∘ f) 0) := by
  apply (parking_comp_perm Fin.revPerm _).2
  change IsParkingFunction _ (Fin.snoc (Fin.succ ∘ f) 0 ∘ Fin.rev)
  rw [Fin.snoc_comp_rev]
  exact (parking_prepend_iff (f ∘ Fin.rev)).2 ((parking_comp_perm Fin.revPerm f).1 hf)

/-- **Every statistic encoding comes from a parking function.** Write a parking function $f$ of
length $n$ as the sequence $(a_1, \dots, a_n)$ with $a_j = f(j-1) + 1$. Its statistic encoding is
the word $w_1 \cdots w_{n-1}$ over the letters $A$, $D$, $T$ with $w_j = A$ if $a_j < a_{j+1}$
(an ascent), $w_j = D$ if $a_j > a_{j+1}$ (a descent) and $w_j = T$ if $a_j = a_{j+1}$ (a tie).
For every natural number $n$, every word of length $n - 1$ over $A$, $D$, $T$ (the empty word
when $n = 0$) is the statistic encoding of some parking function of length $n$.

Source: Ari Cruz, Pamela E. Harris, Kimberly J. Harry, Jan Kretschmann, Matt McClinton,
Alex Moon, John O. Museus and Eric Redmon, *On Some Discrete Statistics of Parking
Functions*, Journal of Integer Sequences 27 (2024), Article 24.8.6, Theorem 48
(`jis-2024-24.8.6-thm-48`). -/
public theorem exists_parkingFunction_statEnc (n : ℕ) (w : Fin (n - 1) → Ordering) :
    ∃ f : Fin n → Fin n, IsParkingFunction n f ∧ statEnc n f = w := by
  induction n with
  | zero =>
    refine ⟨id, (isParkingFunction_iff_card_filter_le _ _).2 ?_, ?_⟩
    · intro k
      exact k.elim0
    · funext i
      exact i.elim0
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨id, (isParkingFunction_iff_card_filter_le _ _).2 (by decide), ?_⟩
      funext i
      exact i.elim0
    | succ n =>
      obtain ⟨f, hf, henc⟩ := ih (Fin.init w)
      have extend (e : Fin (n + 1) ↪o Fin (n + 2)) (a : Fin (n + 2))
          (hpark : IsParkingFunction (n + 2) (Fin.snoc (e ∘ f) a))
          (hlast : compare (e (f (Fin.last n))) a = w (Fin.last n)) :
          ∃ g : Fin (n + 2) → Fin (n + 2), IsParkingFunction (n + 2) g ∧ statEnc (n + 2) g = w := by
        refine ⟨Fin.snoc (e ∘ f) a, hpark, ?_⟩
        rw [statEnc_snoc, henc, hlast]
        exact Fin.snoc_init_self (q := w)
      cases h : w (Fin.last n) with
      | lt =>
        exact extend Fin.castSuccOrderEmb (Fin.last (n + 1)) (hf.snoc_castSucc_comp _)
          (h.symm ▸ compare_lt_iff_lt.mpr (Fin.castSucc_lt_last _))
      | eq =>
        exact extend Fin.castSuccOrderEmb (f (Fin.last n)).castSucc (hf.snoc_castSucc_comp _)
          (h.symm ▸ compare_eq_iff_eq.mpr rfl)
      | gt =>
        exact extend (Fin.succOrderEmb _) 0 hf.snoc_succ_comp_zero
          (h.symm ▸ compare_gt_iff_gt.mpr (Fin.succ_pos _))

end MetaMathlibExt
