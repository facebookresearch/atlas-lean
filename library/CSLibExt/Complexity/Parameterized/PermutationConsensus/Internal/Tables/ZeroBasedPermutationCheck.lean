/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Input.ClosestCanonicalMember
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestBinarySucc
public import Mathlib.Data.List.FinRange
public import Mathlib.Tactic.DeriveFintype

@[expose] public section

/-! # Validate a canonical zero-based permutation table -/

namespace Cslib.Complexity.ZeroBasedPermutationCheck

open Turing Function Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.BinaryNatEncoding
open Cslib.Complexity.PolynomialEncoding

/- Canonical unary sizes on Bool stacks. -/
abbrev unary (k : ℕ) : List Bool := List.replicate k true

/- Every key in the indicated interval occurs, tested in increasing order. -/
def coversFrom (row : List Nat) (start count : ℕ) : Bool :=
  (List.range' start count).all fun j => decide (j ∈ row)

/- At exact length `k`, covering `[0,k)` is equivalent to being a permutation of that range.
No extra hypothesis that all row entries are less than `k` is necessary. -/
theorem covers_eq_perm (row : List Nat) (k : ℕ) (hLen : row.length = k) :
    coversFrom row 0 k = decide (row.Perm (List.range k)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [coversFrom, ← List.range_eq_range', List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    have hs : (List.range k).Subperm row := List.nodup_range.subperm h
    have hl : row.length ≤ (List.range k).length := by rw [hLen, List.length_range]
    exact (hs.perm_of_length_le hl).symm
  · intro h j hj
    exact h.symm.subset hj

/- Exact finite-index version of the permutation criterion, with order irrelevant. -/
theorem covers_eq_finPerm {k : ℕ} (xs : List (Fin k)) (hLen : xs.length = k) :
    coversFrom (xs.map Fin.val) 0 k = decide (xs.Perm (List.finRange k)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [coversFrom, ← List.range_eq_range', List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    have hSub : List.finRange k ⊆ xs := by
      intro i _
      have hi := h i.val (List.mem_range.mpr i.isLt)
      obtain ⟨j, hmem, he⟩ := List.mem_map.mp hi
      exact Fin.val_injective he ▸ hmem
    have hd := (List.nodup_finRange k).subperm hSub
    exact (hd.perm_of_length_le (by rw [hLen, List.length_finRange])).symm
  · intro h j hj
    let i : Fin k := ⟨j, List.mem_range.mp hj⟩
    have hi : i ∈ xs := h.symm.subset (List.mem_finRange i)
    exact List.mem_map.mpr ⟨i, hi, rfl⟩

/- An accepted finite-index row is exactly the complete image table of a permutation. -/
theorem perm_iff_complete {k : ℕ} (xs : List (Fin k)) :
    xs.Perm (List.finRange k) ↔ ∃ p : Equiv.Perm (Fin k), List.ofFn p = xs := by
  constructor
  · intro h
    have hLen : xs.length = k := h.length_eq.trans List.length_finRange
    have hN := h.nodup_iff.mpr (List.nodup_finRange k)
    let f (i : Fin k) : Fin k := xs[i.val]'(by rw [hLen]; exact i.isLt)
    have hi : Injective f := fun _ _ hEq => Fin.ext (hN.getElem_inj_iff.mp hEq)
    let p := Equiv.ofBijective f ⟨hi, Finite.surjective_of_injective hi⟩
    refine ⟨p, List.ext_getElem (List.length_ofFn.trans hLen.symm) ?_⟩
    intro i h₁ h₂
    rw [List.getElem_ofFn]
    rfl
  · rintro ⟨p, rfl⟩
    rw [List.ofFn_eq_map]
    exact p.map_finRange_perm

/- Unary degree and its remaining-key clock, plus the checked membership component. -/
inductive K | degree | clock | temp | member (k : ClosestCanonicalMember.K)
  deriving DecidableEq, Fintype

/- Advance on a membership hit and return false immediately on a miss. -/
inductive Lab | init | restore | loop | member (l : ClosestCanonicalMember.Lab)
  | inc | incBack | clean (answer : Bool) | done (answer : Bool)
  deriving DecidableEq, Fintype

/- The original row is the membership component's preserved source. -/
abbrev source : K := .member .source

abbrev key : K := .member ClosestCanonicalMember.target

def memberEmb : SEmb (fun _ : ClosestCanonicalMember.K => Bool) (fun _ : K => Bool) where
  e := .member
  inj _ _ h := K.member.inj h
  ι _ := Equiv.refl Bool

def memberLabel : ClosestCanonicalMember.Lab → Lab
  | .done true => .inc
  | .done false => .clean false
  | l => .member l

/- The actual validator; all physical loops are bounded by the unary clock or a bit length. -/
def prog : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .init => moveB .degree .temp some id .init .restore
  | .restore => splitB .temp .degree .clock some id id .restore .loop
  | .loop => .peek .clock (fun _ o => o.isSome) <| .branch id
      (.pop .clock (fun s _ => s) (.goto fun _ => .member .copy)) (.goto fun _ => .clean true)
  | .member l => mapS memberEmb memberLabel (ClosestCanonicalMember.prog l)
  | .inc => ClosestBinarySucc.carry key .temp .inc .incBack
  | .incBack => moveB .temp key some id .incBack .loop
  | .clean b => cleanS [.clock, key] (.clean b) (.done b)
  | .done _ => .halt

private theorem embeds_member :
    Embeds memberEmb memberLabel ClosestCanonicalMember.prog prog := by
  intro l
  cases l with
  | done b => exact .inr rfl
  | copy | restore | loop | split | order | clear => exact .inl rfl

/- Exact workspace; the membership scan's own scratch is empty between calls. -/
def st (row degree clock index : List Bool) : K → List Bool
  | .degree => degree
  | .clock => clock
  | .temp => []
  | .member k => ClosestCanonicalMember.st row [] [] index k

/- At entry and exit only the original row and unary degree are present. -/
def boundary (row : List Bool) (k : ℕ) : K → List Bool := st row (unary k) [] []

private theorem key_update (row degree clock x y : List Bool) :
    update (st row degree clock x) key y = st row degree clock y := by
  funext k
  cases k with
  | degree | clock | temp => rfl
  | member k => cases k with
    | source | scan | copyTmp | splitTmp => rfl
    | order k => cases k with
      | temp => rfl
      | word s | work s => cases s <;> rfl

private theorem init_run (row : List Bool) (k : ℕ) (v : Bool) :
    RunLe prog (2 * k + 2) ⟨some .init, v, boundary row k⟩
      ⟨some .loop, false, st row (unary k) (unary k) []⟩ := by
  let S := boundary row k
  have hr := ClosestValidityTools.copy_run (M := prog) (a := .degree) (b := .clock) (t := .temp)
    (first := .init) (second := .restore) (next := .loop) rfl rfl
    (by decide) (by decide) (by decide) S v rfl
  have he : update S .clock (S .degree ++ S .clock) = st row (unary k) (unary k) [] := by
    funext j
    cases j <;> simp [S, boundary, st]
  rwa [he, show (S .degree).length = k from List.length_replicate] at hr

private theorem member_run (row : List Nat) (k r c : ℕ) (v : Bool) :
    RunLe prog (1 + (8 * (bitEncode row).length + (3 * c.size + 10) * row.length + 3))
      ⟨some .loop, v, st (bitEncode row) (unary k) (unary (r + 1)) (encodeNat c)⟩
      ⟨some (if c ∈ row then .inc else .clean false), false,
        st (bitEncode row) (unary k) (unary r) (encodeNat c)⟩ := by
  let S := st (bitEncode row) (unary k) (unary r) (encodeNat c)
  have h₁ : Run prog 1
      ⟨some .loop, v, st (bitEncode row) (unary k) (unary (r + 1)) (encodeNat c)⟩
      ⟨some (.member .copy), true, S⟩ := by
    apply Run.single
    simp only [prog, TM2.stepAux, S, st, List.replicate_succ, List.head?_cons,
      Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons]
    congr 1
    funext j
    cases j <;> rfl
  have h₂ := ClosestCanonicalMember.run row c true
  have hs : Agree memberEmb (ClosestCanonicalMember.st (bitEncode row) [] [] (encodeNat c)) S :=
    fun _ => (List.map_id _).symm
  have hr := ClosestValidityTools.embed_to embeds_member h₂ hs hs (fun _ _ => rfl)
  have he : memberLabel (.done (decide (c ∈ row))) = if c ∈ row then .inc else .clean false := by
    by_cases h : c ∈ row <;> simp [memberLabel, h]
  rw [he] at hr
  exact (h₁.le le_rfl).trans hr

private theorem inc_run (row : List Bool) (k r c : ℕ) :
    ∃ v, RunLe prog (2 * c.size + 2) ⟨some .inc, false, st row (unary k) (unary r) (encodeNat c)⟩
      ⟨some .loop, v, st row (unary k) (unary r) (encodeNat (c + 1))⟩ := by
  let S := st row (unary k) (unary r) (encodeNat c)
  obtain ⟨v, h⟩ := ClosestBinarySucc.run_encodeNat (M := prog) (a := key) (t := .temp)
    (self := .inc) (back := .incBack) (next := .loop) rfl rfl (by decide) S false rfl c rfl
  rw [show update S key (encodeNat (c + 1)) = st row (unary k) (unary r) (encodeNat (c + 1))
    from key_update ..] at h
  exact ⟨v, h⟩

private theorem cleanup_run (row : List Bool) (k r c : ℕ) (b v : Bool)
    (hr : r ≤ k) (hc : c ≤ k) :
    RunLe prog (2 * k + 1) ⟨some (.clean b), v, st row (unary k) (unary r) (encodeNat c)⟩
      ⟨some (.done b), false, boundary row k⟩ := by
  let S := st row (unary k) (unary r) (encodeNat c)
  have hs : c.size ≤ k := Nat.size_le.mpr (hc.trans_lt Nat.lt_two_pow_self)
  have hh := clean_run (M := prog) (self := .clean b) (next := .done b) rfl (by decide)
    (2 * k) v S (by
      intro j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl
      · change (unary r).length ≤ 2 * k
        simp only [List.length_replicate]
        omega
      · change (encodeNat c).length ≤ 2 * k
        rw [length_encodeNat]
        omega)
  have he : (fun j => if j ∈ [K.clock, key] then [] else S j) = boundary row k := by
    funext j
    cases j with
    | clock | degree | temp => rfl
    | member j => cases j with
      | source | scan | copyTmp | splitTmp => rfl
      | order j => cases j with
        | temp => rfl
        | word s | work s => cases s <;> rfl
  rwa [he] at hh

/- Time for one membership scan, its clock step, and the binary successor. -/
def roundTime (k bits entries : ℕ) : ℕ := 8 * bits + (3 * k + 10) * entries + 2 * k + 6

private theorem scan_run (row : List Nat) (k : ℕ) : ∀ (r c : ℕ) (v : Bool), c + r ≤ k →
    RunLe prog (r * roundTime k (bitEncode row).length row.length + 2 * k + 2)
      ⟨some .loop, v, st (bitEncode row) (unary k) (unary r) (encodeNat c)⟩
      ⟨some (.done (coversFrom row c r)), false, boundary (bitEncode row) k⟩ := by
  intro r
  induction r with
  | zero =>
    intro c v h
    have h₁ : Run prog 1 ⟨some .loop, v, st (bitEncode row) (unary k) [] (encodeNat c)⟩
        ⟨some (.clean true), false, st (bitEncode row) (unary k) [] (encodeNat c)⟩ := Run.single rfl
    have h₂ := cleanup_run (bitEncode row) k 0 c true false (Nat.zero_le k) (by omega)
    exact ((h₁.le le_rfl).trans h₂).mono (by omega)
  | succ r ih =>
    intro c v h
    have h₁ := member_run row k r c v
    have hSize : c.size ≤ k := Nat.size_le.mpr ((show c ≤ k by omega).trans_lt Nat.lt_two_pow_self)
    have hMul := Nat.mul_le_mul_right row.length (show 3 * c.size + 10 ≤ 3 * k + 10 by omega)
    simp only [Nat.add_mul] at hMul
    have hCover : coversFrom row c (r + 1) = (decide (c ∈ row) && coversFrom row (c + 1) r) := by
      rw [coversFrom, List.range'_succ]
      rfl
    rw [hCover]
    by_cases hm : c ∈ row
    · simp only [hm, ite_true] at h₁
      simp only [hm, decide_true, Bool.true_and]
      obtain ⟨u, h₂⟩ := inc_run (bitEncode row) k r c
      have h₃ := ih (c + 1) u (by omega)
      refine ((h₁.trans h₂).trans h₃).mono ?_
      simp only [Nat.add_mul, Nat.one_mul, roundTime]
      omega
    · simp only [hm, ite_false] at h₁
      simp only [hm, decide_false, Bool.false_and]
      have h₂ := cleanup_run (bitEncode row) k r c false false (by omega) (by omega)
      refine (h₁.trans h₂).mono ?_
      simp only [Nat.add_mul, Nat.one_mul, roundTime]
      omega

/- Polynomial bound in unary degree, physical row length, and the number of encoded entries. -/
def time (k bits entries : ℕ) : ℕ := k * roundTime k bits entries + 4 * k + 4

/- The stronger interval-coverage contract holds on all canonical Nat lists, without a
size or range precondition on their entries. -/
theorem run_coverage (row : List Nat) (k : ℕ) (v : Bool) :
    RunLe prog (time k (bitEncode row).length row.length)
      ⟨some .init, v, boundary (bitEncode row) k⟩
      ⟨some (.done (coversFrom row 0 k)), false, boundary (bitEncode row) k⟩ := by
  have h₁ := init_run (bitEncode row) k v
  have h₂ := scan_run row k k 0 false (by omega)
  have hz : encodeNat 0 = [] := rfl
  rw [hz] at h₂
  exact (h₁.trans h₂).mono (by unfold time; omega)

/- Complete zero-based permutation decision for an arbitrary canonical Nat row of length `k`. -/
theorem run_nat (row : List Nat) (k : ℕ) (hLen : row.length = k) (v : Bool) :
    RunLe prog (time k (bitEncode row).length k) ⟨some .init, v, boundary (bitEncode row) k⟩
      ⟨some (.done (decide (row.Perm (List.range k)))), false, boundary (bitEncode row) k⟩ := by
  have h := run_coverage row k v
  rwa [covers_eq_perm row k hLen, hLen] at h

/- Exact finite-index contract used by pattern enumeration. -/
theorem run {k : ℕ} (xs : List (Fin k)) (hLen : xs.length = k) (v : Bool) :
    let w := bitEncode (xs.map Fin.val)
    RunLe prog (time k w.length k) ⟨some .init, v, boundary w k⟩
      ⟨some (.done (decide (xs.Perm (List.finRange k)))), false, boundary w k⟩ := by
  have h := run_coverage (xs.map Fin.val) k v
  rwa [covers_eq_finPerm xs hLen, List.length_map, hLen] at h

/- The reusable embedded call restores the entire caller stack layout. -/
theorem run_embedded {J A : Type} [DecidableEq J]
    {E : SEmb (fun _ : K => Bool) (fun _ : J => Bool)} {φ : Lab → A}
    {M : A → TM2.Stmt (fun _ : J => Bool) A Bool} (hm : Embeds E φ prog M)
    {k : ℕ} (xs : List (Fin k)) (hLen : xs.length = k) (v : Bool)
    (S : J → List Bool) (hS : Agree E (boundary (bitEncode (xs.map Fin.val)) k) S) :
    RunLe M (time k (bitEncode (xs.map Fin.val)).length k) ⟨some (φ .init), v, S⟩
      ⟨some (φ (.done (decide (xs.Perm (List.finRange k))))), false, S⟩ :=
  ClosestValidityTools.embed_to hm (run xs hLen v) hS hS (fun _ _ => rfl)

/- Exact embedded decision for a raw Nat row with the promised length. -/
theorem run_nat_embedded {J A : Type} [DecidableEq J]
    {E : SEmb (fun _ : K => Bool) (fun _ : J => Bool)} {φ : Lab → A}
    {M : A → TM2.Stmt (fun _ : J => Bool) A Bool} (hm : Embeds E φ prog M)
    (row : List Nat) (k : ℕ) (hLen : row.length = k) (v : Bool)
    (S : J → List Bool) (hS : Agree E (boundary (bitEncode row) k) S) :
    RunLe M (time k (bitEncode row).length k) ⟨some (φ .init), v, S⟩
      ⟨some (φ (.done (decide (row.Perm (List.range k))))), false, S⟩ :=
  ClosestValidityTools.embed_to hm (run_nat row k hLen v) hS hS (fun _ _ => rfl)

end Cslib.Complexity.ZeroBasedPermutationCheck
