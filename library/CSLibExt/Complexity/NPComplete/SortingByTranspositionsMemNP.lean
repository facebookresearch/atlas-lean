/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SortingByTranspositionsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# SORTING BY TRANSPOSITIONS belongs to NP

This module proves that SORTING BY TRANSPOSITIONS belongs to `Cslib.Complexity.NP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions

open MetaMathlibExt BitstringEncoding Cslib.Complexity.PolynomialEncoding
open FrameLoop (polyDecodable_nat polyDecodable_prod polyDecodable_list)

-- A certificate: the moves `(a, b, c)` in order.
private abbrev Moves := List (ℕ × ℕ × ℕ)

-- The condition on a move `(a, b, c)` of a list of length `N`.
private abbrev IsMove (N : ℕ) (o : ℕ × ℕ × ℕ) : Prop :=
  0 < o.1 ∧ o.1 < o.2.1 ∧ o.2.1 < o.2.2 ∧ o.2.2 ≤ N - 1

-- Applying moves in order.
private def run (ops : Moves) (l : List ℕ) : List ℕ :=
  ops.foldl (fun l o => transposition l o.1 o.2.1 o.2.2) l

-- The certificate condition: the instance is well-formed, and there are at most `k` moves, all of
-- them valid, which turn `π` into the identity. The run skips invalid moves, so that no
-- certificate makes the lists grow.
private def check (z : SortingByTranspositionsInstance × Moves) : Bool :=
  decide (2 ≤ z.1.1.length) && (List.range z.1.1.length).all (fun j => decide (j ∈ z.1.1)) &&
    decide (z.1.1.getD 0 0 = 0) &&
    decide (z.1.1.getD (z.1.1.length - 1) 0 = z.1.1.length - 1) &&
    decide (z.2.length ≤ z.1.2) && z.2.all (fun o => decide (IsMove z.1.1.length o)) &&
    decide (run (z.2.filter fun o => decide (IsMove z.1.1.length o)) z.1.1 =
      List.range z.1.1.length)

private theorem check_iff {i : SortingByTranspositionsInstance} {ops : Moves} :
    check (i, ops) = true ↔ WellFormed i ∧ ops.length ≤ i.2 ∧ (∀ o ∈ ops, IsMove i.1.length o) ∧
      run ops i.1 = List.range i.1.length := by
  have hp : (∀ j ∈ List.range i.1.length, j ∈ i.1) ↔ i.1.Perm (List.range i.1.length) :=
    ⟨fun h => ((List.nodup_range.subperm h).perm_of_length_le (by simp)).symm,
      fun h j hj => h.mem_iff.2 hj⟩
  simp only [check, WellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hp,
    and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun h => ?_
  rw [List.filter_eq_self.2 fun o ho => decide_eq_true (h o ho)]

-- For `a ≤ b ≤ c`, exchanging the two consecutive blocks permutes the list.
private theorem transposition_perm (l : List ℕ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    (transposition l a b c).Perm l := by
  have h₁ : (l.drop a).take (b - a) ++ l.drop b = l.drop a := by
    rw [show l.drop b = (l.drop a).drop (b - a) by rw [List.drop_drop]; congr 1; omega,
      List.take_append_drop]
  have h₂ : (l.drop b).take (c - b) ++ l.drop c = l.drop b := by
    rw [show l.drop c = (l.drop b).drop (c - b) by rw [List.drop_drop]; congr 1; omega,
      List.take_append_drop]
  conv_rhs => rw [← List.take_append_drop a l, ← h₁, ← h₂]
  simpa only [transposition, List.append_assoc] using
    (List.perm_append_comm.append_right (l.drop c)).append_left (l.take a)

-- Valid moves permute the list.
private theorem run_perm {N : ℕ} (ops : Moves) (l : List ℕ) (h : ∀ o ∈ ops, IsMove N o) :
    (run ops l).Perm l := by
  induction ops generalizing l with
  | nil => rfl
  | cons o ops ih =>
    obtain ⟨-, hab, hbc, -⟩ := h o List.mem_cons_self
    exact (ih _ fun o ho => h o (List.mem_cons_of_mem _ ho)).trans
      (transposition_perm l hab.le hbc.le)

attribute [local fun_prop] PolyRaw.le

private theorem polyRaw_check : PolyRaw check := by
  have hf : PolyRaw fun p : List ℕ × (ℕ × ℕ × ℕ) =>
      transposition p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    unfold transposition
    fun_prop
  have hrun : PolyRaw fun z : SortingByTranspositionsInstance × Moves =>
      run (z.2.filter fun o => decide (IsMove z.1.1.length o)) z.1.1 := by
    refine PolyRaw.foldl_of_le (by fun_prop) (by fun_prop) hf Polynomial.X fun z j => ?_
    have hp := run_perm (N := z.1.1.length)
      ((z.2.filter fun o => decide (IsMove z.1.1.length o)).take j) z.1.1 fun o ho =>
        of_decide_eq_true (List.mem_filter.1 (List.mem_of_mem_take ho)).2
    rw [Polynomial.eval_X]
    refine le_trans (le_of_eq ?_) ((PolyRaw.length_encode_fst_le z.1).trans
      (PolyRaw.length_encode_fst_le z))
    rw [PolyRaw.encode_list, PolyRaw.encode_list]
    exact ((hp.map bitEncode).map delimit).flatten.length_eq
  unfold check
  fun_prop

-- The block exchange on a list split into four parts.
private theorem transposition_parts (A B C D : List ℕ) :
    transposition (A ++ (B ++ (C ++ D))) A.length (A.length + B.length)
      (A.length + B.length + C.length) = A ++ (C ++ (B ++ D)) := by
  have h : A.length + (B.length + C.length) - (A.length + B.length) = C.length := by omega
  simp [transposition, List.drop_append, Nat.add_assoc, h, List.drop_eq_nil_of_le]

-- For `i > 0`, a list that starts with `0, …, i - 1`, ends with `i + d`, and has the numbers from
-- `i` to `i + d - 1` in some order in between is sorted by at most `d` valid moves: each puts the
-- next number in place.
private theorem exists_run (d : ℕ) : ∀ (i : ℕ) (L : List ℕ), 0 < i → L.Perm (List.range' i d) →
    ∃ ops : Moves, ops.length ≤ d ∧ (∀ o ∈ ops, IsMove (i + d + 1) o) ∧
      run ops (List.range i ++ (L ++ [i + d])) = List.range (i + d + 1) := by
  induction d with
  | zero =>
    intro i L _ hL
    obtain rfl : L = [] := by simpa using hL
    exact ⟨[], le_rfl, by simp, by simp [run, List.range_succ]⟩
  | succ d ih =>
    intro i L hi hL
    obtain ⟨B, D, rfl⟩ := List.append_of_mem (hL.mem_iff.2 (by simp : i ∈ List.range' i (d + 1)))
    have hlen := hL.length_eq
    simp only [List.length_append, List.length_cons, List.length_range'] at hlen
    obtain ⟨ops, hl, hv, hr⟩ := ih (i + 1) (B ++ D) i.succ_pos
      (List.perm_cons i |>.1 (List.perm_middle.symm.trans hL))
    rw [show i + 1 + d = i + (d + 1) by omega] at hv hr
    rw [List.range_succ] at hr
    by_cases hB : B = []
    · subst hB
      exact ⟨ops, by omega, hv, by simpa using hr⟩
    · have hB' := List.length_pos_iff.2 hB
      refine ⟨(i, i + B.length, i + B.length + 1) :: ops, by simpa using hl, ?_, ?_⟩
      · rintro o (_ | ⟨_, ho⟩)
        · simp only [IsMove]
          omega
        · exact hv o ho
      · have h := transposition_parts (List.range i) B [i] (D ++ [i + (d + 1)])
        simp only [List.length_range, List.length_singleton, List.singleton_append] at h
        simpa [run, h] using hr

-- A well-formed instance that can be sorted by at most `k` valid moves has an accepted certificate
-- whose length is at most quadratic in the length of the instance: if `k` is larger than the length
-- of the list, the moves of `exists_run` replace the given ones.
private theorem complete {i : SortingByTranspositionsInstance} (hw : WellFormed i)
    (hf : SortingByTranspositionsFeasible i) : ∃ ops : Moves, check (i, ops) = true ∧
      (bitEncode ops).length ≤ 10 * (bitEncode i).length ^ 2 + 5 * (bitEncode i).length := by
  obtain ⟨ops₀, hk₀, hv₀, hr₀⟩ := hf
  have hops : ∃ ops : Moves, ops.length ≤ i.2 ∧ ops.length ≤ i.1.length ∧
      (∀ o ∈ ops, IsMove i.1.length o) ∧ run ops i.1 = List.range i.1.length := by
    by_cases hk : i.2 ≤ i.1.length
    · exact ⟨ops₀, hk₀, hk₀.trans hk, hv₀, hr₀⟩
    obtain ⟨π, k⟩ := i
    obtain ⟨h2, hp, h0, hl⟩ := hw
    simp only at *
    obtain ⟨d, hd⟩ : ∃ d, π.length = 1 + d + 1 := ⟨π.length - 2, by omega⟩
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_length_eq_add_one hd
    obtain rfl | ⟨L, y, rfl⟩ := List.eq_nil_or_concat' t
    · simp at h2
    obtain rfl : x = 0 := by simpa using h0
    have hL : L.length = d := by simpa [Nat.add_comm] using hd
    obtain rfl : y = 1 + d := by simpa [← hL, Nat.add_comm] using hl
    have hp' : L.Perm (List.range' 1 d) := by
      rw [hd, List.range_eq_range', List.range'_succ, List.perm_cons, Nat.add_comm 1 d,
        List.range'_concat] at hp
      exact (List.perm_append_right_iff _).1 (by simpa [Nat.add_comm] using hp)
    obtain ⟨ops, hl', hv, hr⟩ := exists_run d 1 L one_pos hp'
    rw [hd]
    exact ⟨ops, by omega, by omega, hv, hr⟩
  obtain ⟨ops, hk, hN, hv, hr⟩ := hops
  refine ⟨ops, check_iff.2 ⟨hw, hk, hv, hr⟩, ?_⟩
  have hX := (PolyRaw.length_le_encode_list i.1).trans (PolyRaw.length_encode_fst_le i)
  generalize (bitEncode i).length = X at hX ⊢
  refine (PolyRaw.length_encode_list_le ops (5 * X + 2) fun o ho => ?_).trans
    ((Nat.mul_le_mul_right _ (hN.trans hX)).trans_eq (by ring))
  obtain ⟨-, hab, hbc, hc⟩ := hv o ho
  have hs (n : ℕ) (hn : n ≤ X) : n.size ≤ X :=
    (Nat.size_le.2 Nat.lt_two_pow_self).trans hn
  have h₁ := hs o.1 (by omega)
  have h₂ := hs o.2.1 (by omega)
  have h₃ := hs o.2.2 (by omega)
  simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
  omega

/-- **SORTING BY TRANSPOSITIONS belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem sortingByTranspositions_mem_NP :
    sortingByTranspositionsDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have dn := polyDecodable_nat
  refine mem_NP_of_polyRaw (polyCanonical_prod (polyCanonical_list hn) hn)
    (polyDecodable_prod (polyDecodable_list dn) dn)
    (polyCanonical_list (polyCanonical_prod hn (polyCanonical_prod hn hn)))
    (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn)))
    (P := fun i => WellFormed i ∧ SortingByTranspositionsFeasible i) (fun x => ?_) polyRaw_check
    (fun i ops h => ⟨(check_iff.1 h).1, ops, (check_iff.1 h).2⟩)
    (10 * Polynomial.X ^ 2 + 5 * Polynomial.X) fun i h => ?_
  · cases h : bitDecode (α := SortingByTranspositionsInstance) x <;>
      simp [sortingByTranspositionsDec, h]
  · simpa using complete h.1 h.2

end MetaMathlibExt.Complexity.NPComplete.SortingByTranspositions
