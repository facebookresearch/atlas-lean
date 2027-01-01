/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVotersDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.BoolClosure
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# CONDORCET CONSTRUCTIVE CONTROL BY ADDING VOTERS belongs to NP

An instance `(m, V, W, c, k)` lists the registered votes `V` and the unregistered votes `W` over
the candidates `0, …, m - 1`, the distinguished candidate `c` and the bound `k`. A certificate is
the list `W'` of the added votes. The check `check i W'` asks that

* the first vote of `W` has length `m`, and each vote of `V` and of `W` has length `m` and contains
  every candidate, so that it ranks every candidate once;
* `c < m` and `0 < k ≤ |W|`;
* no vote occurs in `W'` more often than in `W`, and `W'` has at most `k` votes;
* for each candidate `d ≠ c`, more than half of the votes of `V ++ W'` rank `c` above `d`.

The check enumerates the candidates as the positions in the first vote of `W`, because `m` is
written in binary and can exceed the length of the input. The added votes form a sublist of `W` up
to their order, which does not change the number of votes that rank `c` above `d`.

* `isCondorcetWinner_iff`: for `c < m`, the candidate `c` is the Condorcet winner of an election
  exactly when more than half of its votes rank `c` above each other candidate.
* `check_iff`: a list `W'` passes the check exactly when the instance is well formed, `W'` is a
  sublist of `W` up to order with at most `k` votes, and `c` is the Condorcet winner of `V ++ W'`.
* `polyCheck`: the check is a raw polynomial-time map, as
  `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` asks.
* `condorcetConstructiveControlByAddingVoters_mem_NP`: the problem belongs to NP. A yes-instance
  has an accepted certificate whose encoding is no longer than that of the instance.

The first section is not used in this proof. It gives other verifiers a test that a list of numbers
is strictly increasing and below a bound, on decoded lists (`sortedBelow`) and on bit strings
(`sortedRaw`), which takes polynomial time (`polySortedRaw`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVoters

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (supporters)

/-! ### Strictly increasing lists -/

-- The pairs of each entry of a list with the next one, the last entry paired with the first.
def cyc {α : Type} (l : List α) (d : α) : List (α × α) := l.zip (l.tail ++ [l.headD d])

-- A strictly increasing list of numbers below `N`: each entry of `l ++ [N]` is below the next
-- one, cyclically, except `N`.
def sortedBelow (N : ℕ) (l : List ℕ) : Bool :=
  l.all (fun a => decide (a < N)) &&
    (cyc (l ++ [N]) 0).all fun p => decide (p.1 < p.2) || decide (p.1 = N)

-- The pairs of `l` with its successors, the last paired with `h`, give a chain.
theorem isChain_of_zip {α : Type} {R : α → α → Prop} {f : α × α → Bool}
    (hf : ∀ a b, f (a, b) = true → R a b) :
    ∀ (l : List α) (h : α), (l.zip (l.tail ++ [h])).all f = true → List.IsChain R l
  | [], _, _ => .nil
  | [a], _, _ => .singleton a
  | a :: b :: t, h, hall => by
    simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.all_cons,
      Bool.and_eq_true] at hall
    exact .cons_cons (hf a b hall.1) (isChain_of_zip hf (b :: t) h (by simpa using hall.2))

theorem isChain_lt_of {N : ℕ} : ∀ l : List ℕ, (∀ a ∈ l, a < N) →
    List.IsChain (fun a b => a < b ∨ a = N) (l ++ [N]) → List.IsChain (· < ·) l
  | [], _, _ => .nil
  | [a], _, _ => .singleton a
  | a :: b :: t, hl, hc => by
    rw [List.cons_append, List.cons_append, List.isChain_cons_cons] at hc
    refine .cons_cons ?_ (isChain_lt_of (b :: t) (fun x hx => hl x (by simp [hx]))
      (by simpa using hc.2))
    rcases hc.1 with h | h
    · exact h
    · exact absurd h (hl a (by simp)).ne

theorem zip_append_all {N : ℕ} : ∀ l : List ℕ, (∀ a ∈ l, a < N) →
    List.IsChain (· < ·) l → ∀ h : ℕ,
      ((l ++ [N]).zip ((l ++ [N]).tail ++ [h])).all
        (fun p => decide (p.1 < p.2) || decide (p.1 = N)) = true
  | [], _, _, h => by simp
  | [a], hl, _, h => by simp [hl a (by simp)]
  | a :: b :: t, hl, hc, h => by
    rw [List.isChain_cons_cons] at hc
    have ih := zip_append_all (b :: t) (fun x hx => hl x (by simp [hx])) hc.2 h
    simp only [List.cons_append, List.tail_cons, List.zip_cons_cons, List.all_cons] at ih ⊢
    simp only [Bool.and_eq_true]
    exact ⟨by simp [hc.1], ih⟩

open Cslib.Complexity.PolynomialEncoding.FrameLoop

-- The frames of a raw list with the first frame moved to the end.
def rot (L : List Bool) : List Bool := afterFrame L ++ delimit (firstFrame L)

-- A strictly increasing raw list `L` of numbers below `N`.
def sortedRaw (N L : List Bool) : Bool :=
  allF (fun N a => decide (decodeNat a < decodeNat N)) N L &&
    all2 (fun N a b => decide (decodeNat a < decodeNat b) || decide (decodeNat a = decodeNat N)) N
      (L ++ delimit N) (rot (L ++ delimit N))

open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit)

theorem polyRot {L : List Bool → List Bool} (hL : IsPolyTime L) :
    IsPolyTime fun s => rot (L s) :=
  polyAppend (hL.comp polyAfterFrame) ((hL.comp polyFirstFrame).comp polyDelimit)

theorem polySortedRaw {N L : List Bool → List Bool} (hN : IsPolyTime N)
    (hL : IsPolyTime L) : IsPolyTime fun s => sortedRaw (N s) (L s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hL' : IsPolyTime fun s => L s ++ delimit (N s) := polyAppend hL (hN.comp polyDelimit)
  have hStep : IsPolyTime fun s => (fun N a b => decide (decodeNat a < decodeNat b) ||
      decide (decodeNat a = decodeNat N)) (firstFrame s) (firstFrame (afterFrame s))
        (afterFrame (afterFrame s)) :=
    combine Bool.or (polyNatLt (hA.comp hF) (hA.comp hA)) (polyNatEq (hA.comp hF) hF)
  exact combine Bool.and (polyAllF (P := fun N a => decide (decodeNat a < decodeNat N))
    (polyNatLt hA hF) hN hL) (polyAll2 hStep hN hL' (polyRot hL'))

/-! ### The check on decoded instances -/

open Cslib.Complexity.PolynomialEncoding

/-- A vote `v` ranks `a` above `b`, as `voteOrder` compares candidates. -/
private def prefB (v : List ℕ) (a b : ℕ) : Bool :=
  decide (v.idxOf a < v.idxOf b) || (decide (v.idxOf a = v.idxOf b) && decide (a < b))

/-- The check of a list `W'` of added votes against a decoded instance `(m, V, W, c, k)`. The
candidates are the positions in the first vote of `W`, which has length `m`. -/
private def check (i : CondorcetConstructiveControlByAddingVotersInstance) (W' : List (List ℕ)) :
    Bool :=
  decide ((i.2.2.1.headD []).length = i.1) &&
    (i.2.1 ++ i.2.2.1).all (fun v => decide (v.length = i.1) &&
      (List.range (i.2.2.1.headD []).length).all fun a => decide (a ∈ v)) &&
    decide (i.2.2.2.1 < i.1) && decide (0 < i.2.2.2.2) && decide (i.2.2.2.2 ≤ i.2.2.1.length) &&
    W'.all (fun v => decide (W'.count v ≤ i.2.2.1.count v)) && decide (W'.length ≤ i.2.2.2.2) &&
    (List.range (i.2.2.1.headD []).length).all fun d => decide (d = i.2.2.2.1) ||
      decide ((i.2.1 ++ W').length < 2 * (i.2.1 ++ W').countP fun v => prefB v i.2.2.2.1 d)

-- A vote of length `m` that contains every candidate below `m` ranks all the candidates.
private theorem perm_range_of {m : ℕ} {v : List ℕ} (hlen : v.length = m)
    (hmem : ∀ k < m, k ∈ v) : v.Perm (List.range m) :=
  ((List.nodup_range).subperm fun k hk => hmem k (List.mem_range.1 hk)).perm_of_length_le
    (by simp [hlen]) |>.symm

/-- For a candidate `c < m`, the candidate `c` is the Condorcet winner of an election `E` over the
candidates below `m` exactly when, for every other candidate `d < m`, more than half of the votes of
`E` rank `c` above `d`. -/
private theorem isCondorcetWinner_iff {m c : ℕ} (hc : c < m) (E : List (List ℕ)) :
    IsCondorcetWinner m E c ↔
      ∀ d < m, d = c ∨ E.length < 2 * E.countP fun v => prefB v c d := by
  have hcard (a d : Fin m) :
      (supporters (profile m E) a d).card = E.countP fun v => prefB v a d := by
    conv_rhs => rw [← List.ofFn_getElem (xs := E), List.countP_ofFn]
    simp [supporters, prefB, profile, voteOrder]
  have hmaj (a d : Fin m) : MathlibExt.GameTheory.SocialChoice.CondorcetCycle.MajorityPrefers
      (profile m E) a d ↔ E.length < 2 * E.countP fun v => prefB v a d := by
    rw [← hcard]
    change Fintype.card (Fin E.length) < _ ↔ _
    rw [Fintype.card_fin]
  constructor
  · intro h d hd
    exact or_iff_not_imp_left.2 fun hdc =>
      (hmaj ⟨c, hc⟩ ⟨d, hd⟩).1 (h _ _ rfl fun h => hdc (congrArg Fin.val h))
  · rintro h a d rfl hda
    exact (hmaj a d).2 ((h d d.isLt).resolve_left fun h => hda (Fin.ext h))

/-- **Correctness of the check.** A list `W'` passes the check of an instance `(m, V, W, c, k)`
exactly when the instance is well formed, `W'` is a sublist of `W` up to order with at most `k`
votes, and `c` is the Condorcet winner of the election `V ++ W'`. -/
private theorem check_iff {i : CondorcetConstructiveControlByAddingVotersInstance}
    {W' : List (List ℕ)} : check i W' = true ↔ WellFormed i ∧ W'.Subperm i.2.2.1 ∧
      W'.length ≤ i.2.2.2.2 ∧ IsCondorcetWinner i.1 (i.2.1 ++ W') i.2.2.2.1 := by
  obtain ⟨m, V, W, c, k⟩ := i
  have hperm (v : List ℕ) : v.Perm (List.range m) ↔ v.length = m ∧ ∀ a < m, a ∈ v :=
    ⟨fun h => ⟨by simpa using h.length_eq, fun a ha => h.mem_iff.2 (List.mem_range.2 ha)⟩,
      fun h => perm_range_of h.1 h.2⟩
  simp only [check, WellFormed, hperm, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.forall_mem_append, List.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hm, hV, hW⟩, hc⟩, hk⟩, hkW⟩, hsub⟩, hlen⟩, hwin⟩
    rw [hm] at hV hW hwin
    exact ⟨⟨hV, hW, hc, hk, hkW⟩, List.subperm_ext_iff.2 hsub, hlen,
      (isCondorcetWinner_iff hc _).2 hwin⟩
  · rintro ⟨⟨hV, hW, hc, hk, hkW⟩, hsub, hlen, hwin⟩
    have hm : (W.headD []).length = m := by
      cases W with
      | nil => exact absurd (hk.trans_le hkW) (lt_irrefl 0)
      | cons w W => exact (hW w (by simp)).1
    rw [hm]
    exact ⟨⟨⟨⟨⟨⟨⟨rfl, hV, hW⟩, hc⟩, hk⟩, hkW⟩, List.subperm_ext_iff.1 hsub⟩, hlen⟩,
      (isCondorcetWinner_iff hc _).1 hwin⟩

attribute [local fun_prop] PolyRaw.le in
/-- The check is a raw polynomial-time map of the instance and the list of added votes. -/
private theorem polyCheck : PolyRaw fun z : CondorcetConstructiveControlByAddingVotersInstance ×
    List (List ℕ) => check z.1 z.2 := by
  simp only [check, prefB, List.count_eq_countP, List.countP_eq_length_filter, beq_eq_decide]
  fun_prop

/-! ### Membership in NP -/

/-- **CONDORCET CONSTRUCTIVE CONTROL BY ADDING VOTERS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem condorcetConstructiveControlByAddingVoters_mem_NP :
    condorcetConstructiveControlByAddingVotersDec ∈ Cslib.Complexity.NP := by
  have hn := polyCanonical_nat
  have hl := polyCanonical_list (polyCanonical_list hn)
  have dn := polyDecodable_nat
  have dl := polyDecodable_list (polyDecodable_list dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod hn (polyCanonical_prod hl (polyCanonical_prod hl
      (polyCanonical_prod hn hn)))) (polyDecodable_prod dn (polyDecodable_prod dl
      (polyDecodable_prod dl (polyDecodable_prod dn dn)))) hl dl
    (P := fun i => WellFormed i ∧ CondorcetConstructiveControlByAddingVotersFeasible i)
    (fun x => ?_) polyCheck (fun i W' h => ?_) Polynomial.X ?_
  · cases h : bitDecode (α := CondorcetConstructiveControlByAddingVotersInstance) x <;>
      simp [condorcetConstructiveControlByAddingVotersDec, h]
  · obtain ⟨hw, ⟨U, hU, hsub⟩, hlen, hwin⟩ := check_iff.1 h
    refine ⟨hw, U, hsub, hU.length_eq ▸ hlen, ?_⟩
    have hE := hU.append_left i.2.1
    rw [isCondorcetWinner_iff hw.2.2.1] at hwin ⊢
    simpa only [hE.length_eq, hE.countP_eq] using hwin
  · rintro i ⟨hw, W', hsub, hlen, hwin⟩
    refine ⟨W', check_iff.2 ⟨hw, hsub.subperm, hlen, hwin⟩, ?_⟩
    have := Cslib.Complexity.PolyTimeKit.length_bitEncode_sublist hsub
    simp only [Polynomial.eval_X, Cslib.Complexity.PolyTimeKit.length_bitEncode_prod]
    omega

end MetaMathlibExt.Complexity.NPComplete.CondorcetConstructiveControlByAddingVoters
