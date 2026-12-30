/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.List.Indexes
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace MetaMathlibExt.TwoDistantPolarized
open List

/-- Add the odd staircase with offset `j` to `o`: entry `s` increases by `2 * (j + s) + 1`. -/
private def Qof (j : ℕ) (o : List ℕ) : List ℕ := o.mapIdx (fun s x => x + (2*(j+s)+1))

@[simp] private theorem length_Qof (j : ℕ) (o : List ℕ) : (Qof j o).length =
    o.length := by simp [Qof]

private theorem getElem_Qof (j : ℕ) (o : List ℕ) (i : ℕ) (h : i < (Qof j o).length) :
    (Qof j o)[i] = o[i]'(by simpa using h) + (2*(j+i)+1) := by simp [Qof, getElem_mapIdx]

private theorem sum_range_odd_off (j m : ℕ) : ∑ i ∈ Finset.range m, (2*(j+i)+1) = 2*j*m + m^2 := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

private theorem sum_Qof (j : ℕ) (o : List ℕ) : (Qof j o).sum = o.sum +
    (2*j*o.length + o.length^2) := by
  rw [Qof, mapIdx_eq_ofFn, sum_ofFn]
  have : ∑ i : Fin o.length, (o.get i + (2 * (j + (i:ℕ)) + 1))
       = (∑ i : Fin o.length, o.get i) + ∑ i : Fin o.length, (2 * (j + (i:ℕ)) + 1) := by
    rw [Finset.sum_add_distrib]
  rw [this]; congr 1
  · rw [← List.sum_ofFn, List.ofFn_get]
  · rw [Fin.sum_univ_eq_sum_range (fun i => 2*(j+i)+1), sum_range_odd_off]

private theorem Qof_pairwise (j : ℕ) (o : List ℕ) (ho : o.Pairwise (· ≤ ·)) :
    (Qof j o).Pairwise (fun a c => a + 2 ≤ c) := by
  rw [pairwise_iff_getElem] at ho ⊢
  intro p q hp hq hpq
  rw [getElem_Qof, getElem_Qof]
  have := ho p q (by simpa using hp) (by simpa using hq) hpq
  omega

private theorem Qof_gt (j : ℕ) (o : List ℕ) : ∀ x ∈ Qof j o, 2 * j < x := by
  rw [List.forall_mem_iff_getElem]
  intro i hi
  rw [getElem_Qof]; omega

private def toBoff (j : ℕ) (Q : List ℕ) : List ℕ := Q.mapIdx (fun s x => x - (2*(j+s)+1))

@[simp] private theorem length_toBoff (j : ℕ) (Q : List ℕ) : (toBoff j Q).length = Q.length := by
  simp [toBoff]

private theorem toBoff_Qof (j : ℕ) (o : List ℕ) : toBoff j (Qof j o) = o := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [toBoff, getElem_mapIdx, getElem_Qof]; omega

/-- cumulative 2-distant gap, indexed directly by `j` -/
private theorem cumul (L : List ℕ) (hpair : L.Pairwise (fun a c => a + 2 ≤ c)) :
    ∀ j (hj : j < L.length) i (hij : i ≤ j), L[i]'(by omega) + 2 * (j - i) ≤ L[j] := by
  intro j
  induction j with
  | zero => intro hj i hij; interval_cases i; simp
  | succ e ih =>
    intro hj i hij
    rcases Nat.lt_or_ge i (e+1) with hlt | hge
    · have hie : i ≤ e := by omega
      have he : e < L.length := by omega
      have IH := ih he i hie
      have step := (pairwise_iff_getElem.mp hpair) e (e+1) (by omega) (by omega) (by omega)
      have : 2 * (e + 1 - i) = 2 * (e - i) + 2 := by omega
      omega
    · have : i = e + 1 := by omega
      subst this; simp

private theorem Qof_toBoff (j : ℕ) (Q : List ℕ) (hpair : Q.Pairwise (fun a c => a + 2 ≤ c))
    (h0 : ∀ (hpos : 0 < Q.length), 2 * j + 1 ≤ Q[0]'hpos) : Qof j (toBoff j Q) = Q := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have := h0 (by omega)
    have hgap := cumul Q hpair i h2 0 (Nat.zero_le i)
    simp only [getElem_Qof, toBoff, getElem_mapIdx]; omega

private theorem toBoff_pairwise (j : ℕ) (Q : List ℕ) (hpair : Q.Pairwise (fun a c => a + 2 ≤ c)) :
    (toBoff j Q).Pairwise (· ≤ ·) := by
  rw [pairwise_iff_getElem]
  intro s t hs ht hst
  have hc := cumul Q hpair t (by simpa using ht) s (by omega)
  simp only [toBoff, getElem_mapIdx]; omega

-- sorted parts list of a partition
private noncomputable def sl {n : ℕ} (p : Nat.Partition n) : List ℕ := p.parts.sort (· ≤ ·)

private theorem sl_pairwise {n : ℕ} (p : Nat.Partition n) : (sl p).Pairwise (· ≤ ·) :=
  Multiset.pairwise_sort _ _
private theorem sl_sum {n : ℕ} (p : Nat.Partition n) : (sl p).sum = n := by
  rw [sl, ← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
private theorem sl_mem {n : ℕ} (p : Nat.Partition n) (a : ℕ) : a ∈ sl p ↔ a ∈ p.parts :=
  Multiset.mem_sort _
private theorem sl_pos {n : ℕ} (p : Nat.Partition n) : ∀ x ∈ sl p, 0 < x := by
  intro x hx; exact p.parts_pos ((sl_mem p x).mp hx)
private theorem sl_nodup_iff {n : ℕ} (p : Nat.Partition n) : (sl p).Nodup ↔ p.parts.Nodup := by
  rw [sl, ← Multiset.coe_nodup, Multiset.sort_eq]

-- build a partition from a list
private def ofList {n : ℕ} (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hsum : L.sum = n) :
    Nat.Partition n where
  parts := (L : Multiset ℕ)
  parts_pos := by intro i hi; exact hpos i (by simpa using hi)
  parts_sum := by simpa using hsum

@[simp] private theorem ofList_parts {n : ℕ} (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hsum : L.sum = n)
    :
    (ofList L hpos hsum).parts = (L : Multiset ℕ) := rfl

private theorem sl_strict {n : ℕ} (p : Nat.Partition n) (hnd : p.parts.Nodup) :
    (sl p).Pairwise (· < ·) :=
  ((sl_pairwise p).sortedLE.sortedLT_of_nodup ((sl_nodup_iff p).mpr hnd)).pairwise

/-- the theorem's 2-distant predicate ↔ pairwise 2-gap on the sorted list -/
private theorem hA_iff {n : ℕ} (p : Nat.Partition n) :
    (p.parts.Nodup ∧ ∀ a ∈ p.parts, ∀ b ∈ p.parts, a < b → a + 2 ≤ b) ↔
      (sl p).Pairwise (fun a c => a + 2 ≤ c) := by
  constructor
  · rintro ⟨hnd, hgap⟩
    exact (sl_strict p hnd).imp_of_mem fun ha hb =>
      hgap _ ((sl_mem p _).mp ha) _ ((sl_mem p _).mp hb)
  · intro hpw
    refine ⟨(sl_nodup_iff p).mp (hpw.imp fun h => by omega), ?_⟩
    have hgap : ∀ ⦃a⦄, a ∈ sl p → ∀ ⦃b⦄, b ∈ sl p → a < b → a + 2 ≤ b := by
      apply List.Pairwise.forall_of_forall_of_flip
      · intro a _; omega
      · exact hpw.imp fun h => by omega
      · exact hpw.imp fun h => by unfold flip; omega
    exact fun a ha b hb => hgap ((sl_mem p a).mpr ha) ((sl_mem p b).mpr hb)

private def Omega (n : ℕ) := {L : List ℕ // L.Pairwise (· ≤ ·) ∧ L.sum + L.length ^ 2 = n}

private theorem sl_ofList {n : ℕ} (L : List ℕ) (hpos : ∀ x ∈ L, 0 < x) (hsum : L.sum = n)
    (hpair : L.Pairwise (· ≤ ·)) : sl (ofList L hpos hsum) = L :=
  List.mergeSort_eq_self _ hpair

private def Aset (n : ℕ) := {p : Nat.Partition n //
  p.parts.Nodup ∧ ∀ a ∈ p.parts, ∀ b ∈ p.parts, a < b → a + 2 ≤ b}

private noncomputable def e1 (n : ℕ) : Aset n ≃ Omega n where
  toFun x := ⟨toBoff 0 (sl x.1), toBoff_pairwise 0 _ ((hA_iff x.1).mp x.2), by
    have h := Qof_toBoff 0 _ ((hA_iff x.1).mp x.2) (fun hi => sl_pos x.1 _ (getElem_mem hi))
    simpa [h, sl_sum] using (sum_Qof 0 (toBoff 0 (sl x.1))).symm⟩
  invFun y := ⟨ofList (Qof 0 y.1) (Qof_gt 0 y.1) (by simpa [sum_Qof] using y.2.2),
    (hA_iff _).mpr (by
      have h := Qof_pairwise 0 _ y.2.1
      rw [sl_ofList _ _ _ (h.imp fun h => by omega)]
      exact h)⟩
  left_inv x := by
    apply Subtype.ext
    apply Nat.Partition.ext
    dsimp only
    rw [ofList_parts,
      Qof_toBoff 0 _ ((hA_iff x.1).mp x.2) (fun hi => sl_pos x.1 _ (getElem_mem hi)),
      sl, Multiset.sort_eq]
  right_inv y := by
    apply Subtype.ext
    dsimp only
    rw [sl_ofList _ _ _ ((Qof_pairwise 0 _ y.2.1).imp fun h => by omega), toBoff_Qof]

/-- If `r + s = 1`, all entries of the staircase `Qof j b` have residue `r` modulo two
exactly when all entries of `b` have residue `s`. -/
private theorem Qof_parity (j : ℕ) (b : List ℕ) (r s : ℕ) (hrs : r + s = 1) :
    (∀ x ∈ Qof j b, x % 2 = r) ↔ ∀ x ∈ b, x % 2 = s := by
  simp only [List.forall_mem_iff_getElem, getElem_Qof, length_Qof]
  constructor <;> intro h i hi <;> have := h i hi <;> omega

private def parity (r : ℕ) (b : List ℕ) := b.filter (fun x => decide (x % 2 = r))

private theorem mem_parity {x r : ℕ} {b : List ℕ} : x ∈ parity r b ↔ x ∈ b ∧ x % 2 = r := by
  simp [parity]

private theorem parity_mod (r : ℕ) (b : List ℕ) : ∀ x ∈ parity r b, x % 2 = r :=
  fun _ hx => (mem_parity.mp hx).2

private theorem split_perm (b : List ℕ) : (parity 1 b ++ parity 0 b).Perm b := by
  have h : (fun x : ℕ => !decide (x % 2 = 1)) = (fun x => decide (x % 2 = 0)) :=
    funext Nat.not_decide_mod_two_eq_one
  rw [parity, parity, ← h]
  exact List.filter_append_perm _ _

private theorem parity_append {r s : ℕ} {a b : List ℕ} (hrs : r ≠ s)
    (ha : ∀ x ∈ a, x % 2 = r) (hb : ∀ x ∈ b, x % 2 = s) : parity r (a ++ b) = a := by
  have keep : parity r a = a := List.filter_eq_self.mpr fun x hx => decide_eq_true (ha x hx)
  have drop : parity r b = [] := List.filter_eq_nil_iff.mpr fun x hx h =>
    hrs ((of_decide_eq_true h).symm.trans (hb x hx))
  unfold parity at *
  rw [List.filter_append, keep, drop, List.append_nil]

/-- Suppose `l`, `a` and `b` are nondecreasing and `l` is a permutation of `a ++ b`.
If the entries of `a` have residue `r` and those of `b` have residue `s` modulo two, with
`r ≠ s`, filtering `l` by these residues recovers `a` and `b`, respectively. -/
private theorem sorted_split {l a b : List ℕ} {r s : ℕ} (hrs : r ≠ s)
    (hl : l.Pairwise (· ≤ ·)) (hp : l.Perm (a ++ b))
    (ha : a.Pairwise (· ≤ ·)) (hb : b.Pairwise (· ≤ ·))
    (hra : ∀ x ∈ a, x % 2 = r) (hsb : ∀ x ∈ b, x % 2 = s) :
    parity r l = a ∧ parity s l = b := by
  constructor
  · refine List.Perm.eq_of_pairwise' (hl.filter _) ha ?_
    rw [← parity_append hrs hra hsb]
    exact hp.filter _
  · refine List.Perm.eq_of_pairwise' (hl.filter _) hb ?_
    rw [← parity_append hrs.symm hsb hra]
    exact (hp.trans List.perm_append_comm).filter _

private def polyParts (b : List ℕ) : List ℕ :=
  Qof 0 (parity 0 b) ++ Qof (parity 0 b).length (parity 1 b)

private theorem sum_polyParts (b : List ℕ) : (polyParts b).sum = b.sum + b.length ^ 2 := by
  have hp := List.perm_append_comm.trans (split_perm b)
  have h : polyParts b = Qof 0 (parity 0 b ++ parity 1 b) := by
    simp only [polyParts, Qof, List.mapIdx_append, Nat.zero_add, Nat.add_comm]
  rw [h, sum_Qof, hp.sum_eq, hp.length_eq]
  simp

private theorem polyParts_pos (b : List ℕ) : ∀ x ∈ polyParts b, 0 < x := by
  refine List.forall_mem_append.mpr ⟨Qof_gt 0 _, fun x hx => ?_⟩
  have := Qof_gt (parity 0 b).length (parity 1 b) x hx
  omega

private theorem polyParts_polarized (b : List ℕ) (hb : b.Pairwise (· ≤ ·)) :
    (↑(polyParts b) : Multiset ℕ).Nodup ∧
    ∀ e ∈ (↑(polyParts b) : Multiset ℕ), e % 2 = 0 →
      2 * ((↑(polyParts b) : Multiset ℕ).filter (fun i => i % 2 = 1)).card < e := by
  have ho := (Qof_parity 0 _ 1 0 rfl).mpr (parity_mod 0 b)
  have he := (Qof_parity (parity 0 b).length _ 0 1 rfl).mpr (parity_mod 1 b)
  constructor
  · rw [Multiset.coe_nodup, polyParts, List.nodup_append]
    refine ⟨(Qof_pairwise 0 _ (hb.filter _)).imp fun h => by omega,
      (Qof_pairwise _ _ (hb.filter _)).imp fun h => by omega, ?_⟩
    intro x hx y hy
    have hodd := ho x hx
    have heven := he y hy
    omega
  · intro e hmem heven
    change 2 * (parity 1 (polyParts b)).length < e
    rw [polyParts, parity_append one_ne_zero ho he, length_Qof]
    rw [Multiset.mem_coe, polyParts, List.mem_append] at hmem
    exact Qof_gt _ _ e (hmem.resolve_left fun h => one_ne_zero ((ho e h).symm.trans heven))

private theorem parity_gap {n : ℕ} (p : Nat.Partition n) (hnd : p.parts.Nodup) (r : ℕ) :
    (parity r (sl p)).Pairwise (fun a c => a + 2 ≤ c) := by
  refine ((sl_strict p hnd).filter _).imp_of_mem ?_
  intro a b ha hb hab
  have ha' := (mem_parity.mp ha).2
  have hb' := (mem_parity.mp hb).2
  omega

private noncomputable def invB {n : ℕ} (p : Nat.Partition n) : List ℕ :=
  let P := parity 1 (sl p)
  let Q := parity 0 (sl p)
  (toBoff 0 P ++ toBoff P.length Q).mergeSort (· ≤ ·)

private theorem invB_pairwise {n : ℕ} (p : Nat.Partition n) : (invB p).Pairwise (· ≤ ·) :=
  List.pairwise_mergeSort' _ _

private theorem invB_of_parts {n : ℕ} (q : Nat.Partition n) (b : List ℕ) (hb : b.Pairwise (· ≤ ·))
    (h : q.parts = ↑(polyParts b)) : invB q = b := by
  have hp : (sl q).Perm (polyParts b) := Multiset.coe_eq_coe.mp (by rw [sl, Multiset.sort_eq, h])
  have ho := (Qof_parity 0 _ 1 0 rfl).mpr (parity_mod 0 b)
  have he := (Qof_parity (parity 0 b).length _ 0 1 rfl).mpr (parity_mod 1 b)
  obtain ⟨hP, hQ⟩ := sorted_split one_ne_zero (sl_pairwise q) hp
    ((Qof_pairwise 0 _ (hb.filter _)).imp fun h => by omega)
    ((Qof_pairwise _ _ (hb.filter _)).imp fun h => by omega) ho he
  refine List.Perm.eq_of_pairwise' (invB_pairwise q) hb ?_
  simp only [invB, hP, hQ, length_Qof, toBoff_Qof]
  exact (List.mergeSort_perm _ _).trans (List.perm_append_comm.trans (split_perm b))

private theorem polyParts_invB {n : ℕ} (μ : Nat.Partition n) (hnd : μ.parts.Nodup)
    (hpol : ∀ e ∈ μ.parts, e % 2 = 0 → 2 * (μ.parts.filter (fun i => i % 2 = 1)).card < e) :
    (↑(polyParts (invB μ)) : Multiset ℕ) = μ.parts := by
  let P := parity 1 (sl μ)
  let Q := parity 0 (sl μ)
  have hP := Qof_toBoff 0 P (parity_gap μ hnd 1) fun hi =>
    sl_pos μ _ (mem_parity.mp (getElem_mem hi)).1
  have hQ := Qof_toBoff P.length Q (parity_gap μ hnd 0) (by
    intro hi
    obtain ⟨hm, he⟩ := mem_parity.mp (getElem_mem hi)
    have hc : (μ.parts.filter (fun i => i % 2 = 1)).card = P.length := by
      rw [← Multiset.sort_eq μ.parts (· ≤ ·), Multiset.filter_coe, Multiset.coe_card]
      rfl
    rw [← hc]
    exact hpol _ ((sl_mem μ _).mp hm) he)
  have hp : (invB μ).Perm (toBoff 0 P ++ toBoff P.length Q) :=
    List.mergeSort_perm _ _
  obtain ⟨he, ho⟩ := sorted_split zero_ne_one (invB_pairwise μ) hp
    (toBoff_pairwise 0 P (parity_gap μ hnd 1)) (toBoff_pairwise P.length Q (parity_gap μ hnd 0))
    ((Qof_parity 0 _ 1 0 rfl).mp (by rw [hP]; exact parity_mod 1 _))
    ((Qof_parity P.length _ 0 1 rfl).mp (by rw [hQ]; exact parity_mod 0 _))
  rw [polyParts, he, ho, hP, length_toBoff, hQ, Multiset.coe_eq_coe.mpr (split_perm (sl μ)),
    sl, Multiset.sort_eq]

private theorem invB_sum {n : ℕ} (p : Nat.Partition n) (hnd : p.parts.Nodup)
    (hpol : ∀ e ∈ p.parts, e % 2 = 0 → 2 * (p.parts.filter (fun i => i % 2 = 1)).card < e) :
    (invB p).sum + (invB p).length ^ 2 = n := by
  rw [← sum_polyParts, ← Multiset.sum_coe, polyParts_invB p hnd hpol, p.parts_sum]

private def Bset (n : ℕ) := {p : Nat.Partition n //
  p.parts.Nodup ∧ ∀ e ∈ p.parts, e % 2 = 0 → 2 * (p.parts.filter (fun i => i % 2 = 1)).card < e}

private noncomputable def e2 (n : ℕ) : Omega n ≃ Bset n where
  toFun y := ⟨ofList (polyParts y.1) (polyParts_pos y.1) (by rw [sum_polyParts]; exact y.2.2),
    polyParts_polarized y.1 y.2.1⟩
  invFun x := ⟨invB x.1, invB_pairwise x.1, invB_sum x.1 x.2.1 x.2.2⟩
  left_inv y := by
    apply Subtype.ext
    dsimp only
    exact invB_of_parts _ y.1 y.2.1 rfl
  right_inv x := by
    apply Subtype.ext
    apply Nat.Partition.ext
    dsimp only
    exact polyParts_invB x.1 x.2.1 x.2.2
end MetaMathlibExt.TwoDistantPolarized

section
namespace MetaMathlibExt

/-! # Partitions with 2-distant parts equal polarized partitions -/

/--
**Partitions with 2-distant parts and polarized partitions.** For every natural number $n$, the
number of partitions of $n$ into distinct parts any two of which differ by at least $2$ equals the
number of polarized partitions of $n$, that is, partitions of $n$ into distinct parts in which
every even part is greater than twice the number of odd parts.

Proves `Wanted` entry `partitions_two_distant_eq_polarized`.

Source: Ivica Martinjak and Dragutin Svrtan, "New Identities for the Polarized Partitions
and Partitions with d-Distant Parts," Journal of Integer Sequences 17 (2014),
Article 14.11.4, Theorem 1 (label `Thm1`), lines 150–155,
<https://cs.uwaterloo.ca/journals/JIS/VOL17/Martinjak/mart3.tex>.
-/
theorem partitions_two_distant_eq_polarized (n : ℕ) :
    Fintype.card {p : Nat.Partition n //
      p.parts.Nodup ∧ ∀ a ∈ p.parts, ∀ b ∈ p.parts, a < b → a + 2 ≤ b} =
      Fintype.card {p : Nat.Partition n //
        p.parts.Nodup ∧ ∀ e ∈ p.parts, e % 2 = 0 →
          2 * (p.parts.filter (fun i => i % 2 = 1)).card < e} :=
  Fintype.card_congr ((TwoDistantPolarized.e1 n).trans (TwoDistantPolarized.e2 n))

end MetaMathlibExt
