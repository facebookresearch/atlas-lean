/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTimeDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Range
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# SAT reduces to NO-WAIT FLOW-SHOP MEAN FLOW TIME

This module proves `satDec_polyManyOneRed_noWaitFlowShopMeanFlowTime`. The proof composes the
reduction from SAT to directed Hamiltonian path (`Cslib.Complexity.Karp.reduceHam`) with a
reduction from there to the scheduling problem, which is derived here.

Take a digraph on the vertices `0, …, n - 1` with a start `s` and an end `t`, and allow a pair
`(u, v)` when it is an arc with `u ≠ t` and `v ≠ s`. A Hamiltonian path from `s` to `t` is an
ordering of the vertices in which each vertex forms an allowed pair with the next one. The
instance has one job per vertex and `2 * n + 1` processors, numbered from `0`.

* Without waiting, a job is fixed by its starting time. The task lengths let job `v` start `4` time
  units after job `u` if `(u, v)` is allowed and `5` time units after it if not, but no earlier:
  processor `2 * v + 1` needs this much, and no other processor needs more.
* Every job has total length `6 * n + 3`. So the completion times sum to at least
  `n * (6 * n + 3) + (0 + 4 + ⋯ + 4 * (n - 1)) = n * (8 * n + 1)`, which is the bound of the
  instance. Equality holds only if the jobs start at `0, 4, …, 4 * (n - 1)`, and then each job
  forms an allowed pair with the next one.
-/

namespace MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTime

open NoWaitFlowShopScheduling

/-! ### The jobs -/

section Jobs

-- `r u v` says that the pair `(u, v)` is allowed.
variable (r : ℕ → ℕ → Bool)

-- Job `v` cannot start less than `gap r u v` time units after an earlier job `u`.
private def gap (u v : ℕ) : ℕ := if r u v then 4 else 5

-- Job `j` reaches processor `p` at `offset r j p` time units after its start, and it ends after
-- `offset r j (2 * n + 1)` time units. This is `3 * p`, except that job `w` is one unit early at
-- `p = 2 * w + 1`, and that job `j` is one unit late at `p = 2 * w + 2` if `(j, w)` is not allowed.
private def offset (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | p + 1 =>
    if p % 2 = 0 then if j = p / 2 then 3 * p + 2 else 3 * p + 3
    else if r j (p / 2) then 3 * p + 3 else 3 * p + 4

private theorem offset_lt (j p : ℕ) : offset r j p < offset r j (p + 1) := by
  cases p <;> grind [offset]

-- Job `u` leaves processor `p` after `offset r u (p + 1)` time units. So processor `p` lets job `v`
-- start `gap r u v` time units after job `u`, and processor `2 * v + 1` lets it start no earlier.
private theorem offset_succ_le (u v p : ℕ) :
    offset r u (p + 1) ≤ offset r v p + gap r u v := by
  cases p <;> grind [offset, gap]

private theorem offset_succ_eq (u v : ℕ) :
    offset r u (2 * v + 1 + 1) = offset r v (2 * v + 1) + gap r u v := by
  grind [offset, gap]

private theorem offset_last {n j : ℕ} (hj : j < n) : offset r j (2 * n + 1) = 6 * n + 3 := by
  grind [offset]

private def job (n j : ℕ) : List ℕ :=
  (List.range (2 * n + 1)).map fun p => offset r j (p + 1) - offset r j p

private def inst (n : ℕ) : NoWaitFlowShopSchedulingInstance :=
  (2 * n + 1, (List.range n).map (job r n), n * (8 * n + 1))

private theorem wellFormed_inst {n : ℕ} (hn : 0 < n) : WellFormed (inst r n) :=
  ⟨Nat.succ_pos _, by simp [inst, job], Nat.mul_pos hn (Nat.succ_pos _)⟩

variable {n : ℕ}

private theorem length_jobs : (inst r n).2.1.length = n := by
  simp [inst]

private theorem job_lt (j : Fin (inst r n).2.1.length) : j.val < n := by
  simpa [inst] using j.isLt

private theorem offset_add (p : Fin (inst r n).1) (j : Fin (inst r n).2.1.length) :
    offset r j p + taskLength (inst r n) p j = offset r j (p + 1) := by
  have hj : (inst r n).2.1.get j = job r n j := by
    change ((List.range n).map (job r n))[j.val] = _
    rw [List.getElem_map, List.getElem_range]
  have hp : p.val < (job r n j).length := by
    rw [job, List.length_map, List.length_range]
    exact p.isLt
  have := offset_lt r j p
  rw [taskLength, hj, List.getD_eq_getElem _ _ hp]
  simp only [job, List.getElem_map, List.getElem_range]
  omega

/-! ### From a schedule to an ordering -/

-- Let a list of length `k` have values `S`, the first at least `c`, each at least `4` more than the
-- one before it, and at least `5` more where `q` fails. Then the values sum to at least
-- `c + (c + 4) + ⋯ + (c + 4 * (k - 1)) = k * c + 2 * k * k - 2 * k`, and if they sum to at most
-- this, then `q` holds for each entry and the next one.
private theorem chain_of_sum {α : Type*} (S : α → ℕ) (q : α → α → Bool) (l : List α) :
    ∀ c, (∀ a ∈ l.head?, c ≤ S a) →
      l.IsChain (fun a b => S a + (if q a b then 4 else 5) ≤ S b) →
      l.length * c + 2 * (l.length * l.length) ≤ (l.map S).sum + 2 * l.length ∧
      ((l.map S).sum + 2 * l.length ≤ l.length * c + 2 * (l.length * l.length) →
        l.IsChain fun a b => q a b) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro c hc h
    have ha : c ≤ S a := hc a (by simp)
    obtain _ | ⟨b, l⟩ := l
    · simpa using ha
    obtain ⟨hab, h⟩ := List.isChain_cons_cons.mp h
    have hb (d : ℕ) (hd : d ≤ S b) := ih d (by simpa using hd) h
    have h₄ := hb (c + 4) (by split at hab <;> omega)
    have hl : 0 < (b :: l).length := Nat.succ_pos _
    rw [List.map_cons, List.sum_cons, List.length_cons (a := a)]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul] at h₄ ⊢
    refine ⟨by omega, fun hs => List.isChain_cons_cons.mpr ⟨?_, h₄.2 (by omega)⟩⟩
    by_contra hq
    rw [ite_eq_right hq] at hab
    have h₅ := (hb (c + 5) (by omega)).1
    rw [Nat.mul_add] at h₅
    omega

private theorem chain_of_feasible (h : NoWaitFlowShopMeanFlowTimeFeasible (inst r n)) :
    ∃ l : List ℕ, l.Perm (List.range n) ∧ l.IsChain fun u v => r u v := by
  obtain ⟨σ, ⟨⟨inj, sep, -, -⟩, -⟩, wait, sum⟩ := h
  let S (j : Fin (inst r n).2.1.length) : ℕ := σ ⟨0, Nat.succ_pos _⟩ j
  have start (p : ℕ) (hp : p < (inst r n).1) (j) : σ ⟨p, hp⟩ j = S j + offset r j p := by
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [wait j ⟨p, by omega⟩ ⟨p + 1, hp⟩ rfl, ih, Nat.add_assoc, offset_add r ⟨p, by omega⟩ j]
  have finish (p : Fin (inst r n).1) (j) :
      σ p j + taskLength (inst r n) p j = S j + offset r j (p + 1) := by
    rw [start p p.isLt, Nat.add_assoc, offset_add r p j]
  -- The jobs keep their order on all processors.
  have order (j k) (hjk : S j < S k) (p : ℕ) (hp : p < (inst r n).1) :
      S j + offset r j (p + 1) ≤ S k + offset r k p := by
    have step (p : Fin (inst r n).1) (hlt : σ p j < σ p k) :
        S j + offset r j (p + 1) ≤ S k + offset r k p := by
      have := sep p k j hlt
      rwa [finish, start p p.isLt] at this
    induction p with
    | zero => exact step ⟨0, hp⟩ hjk
    | succ p ih =>
      have := ih (by omega)
      have := offset_lt r k p
      exact step ⟨p + 1, hp⟩ (by rw [start, start]; omega)
  have far (j k) (hjk : S j < S k) : S j + gap r j k ≤ S k := by
    have := job_lt r k
    have := order j k hjk (2 * k + 1) (by change 2 * k.val + 1 < 2 * n + 1; omega)
    rw [offset_succ_eq] at this
    omega
  let l := (List.finRange (inst r n).2.1.length).mergeSort fun j k => S j ≤ S k
  have hl : l.Perm (List.finRange _) := List.mergeSort_perm _ _
  have hchain : l.IsChain fun j k => S j + gap r j k ≤ S k := by
    have hle := List.pairwise_mergeSort (le := fun j k => S j ≤ S k)
      (fun _ _ _ => by simpa using le_trans) (fun _ _ => by simpa using le_total _ _)
      (List.finRange (inst r n).2.1.length)
    have hne : l.Nodup := hl.nodup_iff.mpr (List.nodup_finRange _)
    refine ((hle.and hne).imp fun {j k} h => far j k ?_).isChain
    exact lt_of_le_of_ne (by simpa using h.1) fun he => h.2 (inj _ he)
  have hsum : (l.map S).sum + 2 * l.length ≤ l.length * 0 + 2 * (l.length * l.length) := by
    have := sum ⟨2 * n, Nat.lt_succ_self _⟩ rfl
    simp only [finish, offset_last r (job_lt r _), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, length_jobs, smul_eq_mul] at this
    change _ ≤ n * (8 * n + 1) at this
    rw [show l.length = n by simp [l, length_jobs], (hl.map S).sum_eq, ← Fin.sum_univ_def]
    simp only [Nat.mul_add, Nat.mul_left_comm n _ n] at this
    omega
  refine ⟨l.map Fin.val, ?_, (List.isChain_map _).mpr
    ((chain_of_sum S (fun j k => r j k) l 0 (by simp) hchain).2 hsum)⟩
  have := hl.map Fin.val
  rw [List.map_coe_finRange_eq_range] at this
  exact this.trans (.of_eq (congrArg _ (length_jobs r)))

/-! ### From an ordering to a schedule -/

private theorem sum_idxOf {l : List ℕ} (hl : l.Perm (List.range n)) :
    ∑ j ∈ Finset.range n, l.idxOf j = ∑ i ∈ Finset.range n, i := by
  have h : l.map l.idxOf = List.range n :=
    List.ext_getElem (by simpa using hl.length_eq) fun i hi _ => by
      simpa using (hl.nodup_iff.mpr List.nodup_range).idxOf_getElem i (by simpa using hi)
  change ((List.range n).map l.idxOf).sum = ((List.range n).map id).sum
  rw [← (hl.map l.idxOf).sum_eq, h, List.map_id]

private theorem feasible_of_chain {l : List ℕ} (hl : l.Perm (List.range n))
    (hr : l.IsChain fun u v => r u v) : NoWaitFlowShopMeanFlowTimeFeasible (inst r n) := by
  -- The job at position `i` of the ordering starts at `4 * i`.
  let σ (p : Fin (inst r n).1) (j : Fin (inst r n).2.1.length) : ℕ :=
    4 * l.idxOf j.val + offset r j p
  have mem (j : Fin (inst r n).2.1.length) : j.val ∈ l :=
    hl.mem_iff.mpr (List.mem_range.mpr (job_lt r j))
  have finish (p j) :
      σ p j + taskLength (inst r n) p j = 4 * l.idxOf j.val + offset r j (p + 1) := by
    rw [← offset_add r p j, Nat.add_assoc]
  have before (p j k) (h : l.idxOf j.val < l.idxOf k.val) :
      σ p j + taskLength (inst r n) p j ≤ σ p k := by
    have hk := List.idxOf_lt_length_iff.mpr (mem k)
    have hg : 4 * l.idxOf j.val + gap r j k ≤ 4 * l.idxOf k.val := by
      by_cases he : l.idxOf j.val + 1 = l.idxOf k.val
      · have := List.isChain_iff_getElem.mp hr (l.idxOf j.val) (by omega)
        simp only [he, List.getElem_idxOf] at this
        rw [gap, ite_eq_left this]
        omega
      · unfold gap
        split <;> omega
    have := offset_succ_le r j k p
    rw [finish]
    change _ ≤ 4 * l.idxOf k.val + offset r k p
    omega
  have lt (p j k) (h : l.idxOf j.val < l.idxOf k.val) : σ p j < σ p k := by
    refine lt_of_lt_of_le ?_ (before p j k h)
    rw [finish]
    exact Nat.add_lt_add_left (offset_lt r j p) _
  have mono (j : ℕ) : Monotone fun p => 4 * l.idxOf j + offset r j p :=
    monotone_nat_of_le_succ fun p => Nat.add_le_add_left (offset_lt r j p).le _
  have sum (p : Fin (inst r n).1) (hp : p.val + 1 = (inst r n).1) :
      ∑ j, (σ p j + taskLength (inst r n) p j) ≤ n * (8 * n + 1) := by
    have hi := Finset.sum_range_id_mul_two n
    have := Nat.le_mul_self n
    simp only [finish, hp]
    change ∑ j : Fin (inst r n).2.1.length, (4 * l.idxOf j.val + offset r j (2 * n + 1)) ≤ _
    simp only [offset_last r (job_lt r _), Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, length_jobs, smul_eq_mul,
      Fin.sum_univ_eq_sum_range (fun j => l.idxOf j), sum_idxOf hl]
    simp only [Nat.mul_sub_one, Nat.mul_add, Nat.mul_left_comm n _ n] at hi ⊢
    omega
  refine ⟨σ, ⟨⟨fun p j k h => ?_, fun p j k h => ?_, fun j p q h => ?_, fun p j => ?_⟩,
    fun j p q h => ?_⟩, fun j p q h => ?_, sum⟩
  · rcases lt_trichotomy (l.idxOf j.val) (l.idxOf k.val) with h' | h' | h'
    · exact absurd h (lt p j k h').ne
    · exact Fin.ext ((List.idxOf_inj (mem j)).mp h')
    · exact absurd h (lt p k j h').ne'
  · refine before p k j (lt_of_not_ge fun h' => ?_)
    rcases h'.lt_or_eq with h' | h'
    · exact lt_asymm h (lt p j k h')
    · exact h.ne' (congrArg (σ p) (Fin.ext ((List.idxOf_inj (mem j)).mp h')))
  · rw [finish, finish]
    exact (mono j).pairwise_disjoint_on_Ico_succ (Fin.val_ne_of_ne h)
  · -- Every task ends by the completion time of its job, which is at most the sum.
    refine le_trans ?_ ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (sum ⟨2 * n, Nat.lt_succ_self _⟩ rfl))
    rw [finish, finish]
    exact mono j p.isLt
  · rw [finish, ← h]
  · rw [finish, ← h]

private theorem dec_inst (hn : 0 < n) :
    noWaitFlowShopMeanFlowTimeDec (BitstringEncoding.bitEncode (inst r n)) ↔
      ∃ l : List ℕ, l.Perm (List.range n) ∧ l.IsChain fun u v => r u v := by
  rw [noWaitFlowShopMeanFlowTimeDec, BitstringEncoding.bitDecode_bitEncode]
  simp only [decide_eq_true_eq, wellFormed_inst r hn, true_and]
  exact ⟨chain_of_feasible r, fun ⟨_, hl, hr⟩ => feasible_of_chain r hl hr⟩

end Jobs

/-! ### Hamiltonian paths as orderings -/

private theorem exists_isHamPath_iff {s t n : ℕ} {es : List (ℕ × ℕ)} {r : ℕ → ℕ → Bool}
    (hr : ∀ u v, r u v ↔ (u, v) ∈ es ∧ u ≠ t ∧ v ≠ s) (hs : s < n) (ht : t < n) :
    (∃ l, Cslib.Complexity.Karp.IsHamPath n es s t l) ↔
      ∃ l : List ℕ, l.Perm (List.range n) ∧ l.IsChain fun u v => r u v := by
  simp only [Cslib.Complexity.Karp.IsHamPath, List.isChain_iff_forall_rel_of_append_cons_cons, hr]
  constructor
  · rintro ⟨l, hd, hl, hb, hh, ht, hc⟩
    refine ⟨l, (hd.subperm fun v hv => List.mem_range.mpr (hb v hv)).perm_of_length_le
      (by simp [hl]), fun u v l₁ l₂ h => ⟨(hc h).1, ?_, ?_⟩⟩
    · rintro rfl
      subst h
      rw [List.getLast?_append_cons, List.getLast?_cons_cons] at ht
      exact (List.nodup_cons.mp (List.nodup_append.mp hd).2.1).1 (List.mem_of_getLast? ht)
    · rintro rfl
      subst h
      rcases l₁ with _ | ⟨a, l₁⟩ <;> simp_all
  · rintro ⟨l, hl, hc⟩
    have hmem (v : ℕ) : v ∈ l ↔ v < n := hl.mem_iff.trans List.mem_range
    refine ⟨l, hl.nodup_iff.mpr List.nodup_range, by simpa using hl.length_eq,
      fun v => (hmem v).mp, ?_, ?_, ?_⟩
    · -- No vertex comes just before `s`.
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ((hmem s).mpr hs)
      rcases List.eq_nil_or_concat l₁ with rfl | ⟨l₁, a, rfl⟩
      · rfl
      · exact absurd rfl (hc (a := a) (b := s) (l₁ := l₁) (l₂ := l₂) (by simp)).2.2
    · -- No vertex comes just after `t`.
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ((hmem t).mpr ht)
      rcases l₂ with _ | ⟨b, l₂⟩
      · simp
      · exact absurd rfl (hc rfl).2.1
    · rintro u v l₁ l₂ rfl
      exact ⟨(hc rfl).1, (hmem u).mp (by simp), (hmem v).mp (by simp)⟩

/-! ### Reading the digraph and writing the instance -/

section Writing

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

-- A PATH instance lists the numbers `s`, `t`, `n` and the two ends of each arc in unary, each
-- followed by a zero bit. With the number `0` in front, the numbers at the even positions are `0`,
-- `t` and the sources of the arcs, and those at the odd positions are `s`, `n` and their targets.
-- `column odd x` writes one of these two sequences, with one frame for each number. The state of
-- its scan tells whether the current position is odd.
private def columnStep (odd q b : Bool) : Bool × List Bool :=
  (q == b, if q = odd then if b then [true, true] else [false] else [])

private def column (odd : Bool) (x : List Bool) : List Bool :=
  scan (columnStep odd) (fun _ => []) false (false :: x)

private theorem scan_number (odd q : Bool) (k : ℕ) (x : List Bool) :
    scan (columnStep odd) (fun _ => []) q (List.replicate k true ++ false :: x) =
      (if q = odd then delimit (List.replicate k true) else []) ++
        scan (columnStep odd) (fun _ => []) (!q) x := by
  induction k with
  | zero => cases q <;> cases odd <;> rfl
  | succ k ih => cases q <;> cases odd <;> simp_all [List.replicate_succ, scan, columnStep, delimit]

private theorem column_encodeP (odd : Bool) (s t n : ℕ) (es : List (ℕ × ℕ)) :
    column odd (Path.encodeP s t n es) =
      (((if odd then s :: n :: es.map Prod.snd else 0 :: t :: es.map Prod.fst).map
        fun k => List.replicate k true).map delimit).flatten := by
  have h : scan (columnStep odd) (fun _ => []) false (edgeBits es) =
      (((es.map (if odd then Prod.snd else Prod.fst)).map
        fun k => List.replicate k true).map delimit).flatten := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [edgeBits, List.flatMap_cons, ← edgeBits]
      cases odd <;> simp_all [scan_number]
  change scan _ _ _ (List.replicate 0 true ++ false :: _) = _
  rw [Path.encodeP, encodeE_eq, scan_number, scan_number, scan_number, scan_number]
  cases odd <;> simp_all

private def source (x : List Bool) : ℕ := (firstFrame (column true x)).length

private def target (x : List Bool) : ℕ := (firstFrame (afterFrame (column false x))).length

private def numVertices (x : List Bool) : ℕ := (firstFrame (afterFrame (column true x))).length

-- Whether the arc with the lengths of `a` and `b` as its ends differs from the pair that `c` holds
-- as the lengths of its first frame and of the bits after it.
private def otherArc (c a b : List Bool) : Bool :=
  !(decide (a.length = (firstFrame c).length) && decide (b.length = (afterFrame c).length))

-- Whether the pair `(u, v)` is allowed in the PATH instance `x`.
private def allowed (x : List Bool) (u v : ℕ) : Bool :=
  !all2 otherArc (delimit (List.replicate u false) ++ List.replicate v false)
      (afterFrame (afterFrame (column false x))) (afterFrame (afterFrame (column true x))) &&
    !decide (u = target x) && !decide (v = source x)

private theorem numVertices_encodeP (s t n : ℕ) (es : List (ℕ × ℕ)) :
    numVertices (Path.encodeP s t n es) = n := by
  simp [numVertices, column_encodeP]

private theorem allowed_encodeP (s t n : ℕ) (es : List (ℕ × ℕ)) (u v : ℕ) :
    allowed (Path.encodeP s t n es) u v ↔ (u, v) ∈ es ∧ u ≠ t ∧ v ≠ s := by
  simp only [allowed, target, source, column_encodeP, Bool.false_eq_true, ↓reduceIte, List.map_cons,
    List.flatten_cons, firstFrame_delimit, afterFrame_delimit, all2_frames]
  simp [List.zip_map', otherArc, and_assoc]

private theorem polyColumn (odd : Bool) : IsPolyTime (column odd) :=
  (polyAppend (polyConst [false]) ⟨Turing.idComputableInPolyTime _⟩).comp (polyScan _ _ _)

private theorem polyNumVertices : PolyCount numVertices :=
  .length (((polyColumn true).comp polyAfterFrame).comp polyFirstFrame)

-- The input gives `v` and `u` as the lengths of its first two frames, followed by the instance.
private theorem polyAllowed : IsPolyTime fun z => allowed (afterFrame (afterFrame z))
    (firstFrame (afterFrame z)).length (firstFrame z).length := by
  have hu := PolyCount.length (polyAfterFrame.comp polyFirstFrame)
  have hv := PolyCount.length polyFirstFrame
  have hx (odd : Bool) := (polyAfterFrame.comp polyAfterFrame).comp (polyColumn odd)
  have hs := PolyCount.length ((hx true).comp polyFirstFrame)
  have ht := PolyCount.length (((hx false).comp polyAfterFrame).comp polyFirstFrame)
  have harc : IsPolyTime fun z => otherArc (firstFrame z) (firstFrame (afterFrame z))
      (afterFrame (afterFrame z)) :=
    polyNotB (combine Bool.and (hu.eq (.length (polyFirstFrame.comp polyFirstFrame)))
      ((PolyCount.length (polyAfterFrame.comp polyAfterFrame)).eq
        (.length (polyFirstFrame.comp polyAfterFrame))))
  exact combine Bool.and (combine Bool.and (polyNotB (polyAll2 harc (polyPack hu hv)
    (((hx false).comp polyAfterFrame).comp polyAfterFrame)
    (((hx true).comp polyAfterFrame).comp polyAfterFrame))) (polyNotB (hu.eq ht)))
    (polyNotB (hv.eq hs))

-- The lengths of the tasks of job `j` on processors `2 * w + 1` and `2 * w + 2`.
private def block (r : ℕ → ℕ → Bool) (j w : ℕ) : List ℕ :=
  if r j w then if j = w then [4, 3] else if j = w + 1 then [3, 2] else [3, 3]
  else if j = w then [5, 2] else if j = w + 1 then [4, 1] else [4, 2]

private theorem block_eq (r : ℕ → ℕ → Bool) (j w : ℕ) :
    block r j w = [offset r j (2 * w + 2) - offset r j (2 * w + 1),
      offset r j (2 * w + 3) - offset r j (2 * w + 2)] := by
  grind [offset, block]

private theorem job_eq (r : ℕ → ℕ → Bool) (n j : ℕ) :
    job r n j = (if j = 0 then 2 else 3) :: (List.range n).flatMap (block r j) := by
  induction n with
  | zero => simp [job, offset]
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ← List.cons_append, ← ih, List.flatMap_singleton,
      block_eq, job, job, show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega]
    simp [List.range_succ]

private theorem bitEncode_job (r : ℕ → ℕ → Bool) (n j : ℕ) :
    bitEncode (job r n j) = delimit (bitEncode (if j = 0 then 2 else 3 : ℕ)) ++
      (List.range n).flatMap fun w => bitEncode (block r j w) := by
  simp only [job_eq, bitEncode_eq_flatMap (_ :: _), List.flatMap_cons, List.flatMap_assoc,
    bitEncode_eq_flatMap (block r j _)]

private theorem polyInst {n : List Bool → ℕ} {r : List Bool → ℕ → ℕ → Bool} (hn : PolyCount n)
    (hr : IsPolyTime fun z => r (afterFrame (afterFrame z)) (firstFrame (afterFrame z)).length
      (firstFrame z).length) : IsPolyTime fun x => bitEncode (inst (r x) (n x)) := by
  have hblock : IsPolyTime fun z => bitEncode (block (r (afterFrame (afterFrame z)))
      (firstFrame (afterFrame z)).length (firstFrame z).length) := by
    have hj := PolyCount.length (polyAfterFrame.comp polyFirstFrame)
    have hw := PolyCount.length polyFirstFrame
    have h₀ := hj.eq hw
    have h₁ := hj.eq (hw.add (.const 1))
    simp only [block, apply_ite bitEncode]
    simpa only [decide_eq_true_eq, Function.comp_apply] using polyIte hr
      (polyIte h₀ (polyConst _) (polyIte h₁ (polyConst _) (polyConst _)))
      (polyIte h₀ (polyConst _) (polyIte h₁ (polyConst _) (polyConst _)))
  have hjob : IsPolyTime fun y => bitEncode (job (r (afterFrame y)) (n (afterFrame y))
      (firstFrame y).length) := by
    have h₀ := polyIte ((PolyCount.length polyFirstFrame).eq (.const 0))
      (polyConst (delimit (bitEncode 2))) (polyConst (delimit (bitEncode 3)))
    simp only [decide_eq_true_eq] at h₀
    simp only [bitEncode_job, apply_ite bitEncode, apply_ite delimit]
    exact polyAppend h₀ (polyFlatMapRange (n := fun y => n (afterFrame y))
      (f := fun y w => bitEncode (block (r (afterFrame y)) (firstFrame y).length w))
      (polyAfterFrame.comp hn) hblock)
  have hjobs := polyFlatMapRange (f := fun x j => delimit (bitEncode (job (r x) (n x) j))) hn
    (hjob.comp polyDelimit)
  convert polyPack (((PolyCount.const 2).mul hn).add (.const 1)).binary
    (polyPack hjobs (hn.mul (((PolyCount.const 8).mul hn).add (.const 1))).binary) using 2 with x
  change delimit _ ++ (delimit (bitEncode ((List.range (n x)).map (job (r x) (n x)))) ++ _) = _
  rw [bitEncode_eq_flatMap, List.flatMap_map]
  rfl

private theorem reduceHam_eq (x : List Bool) :
    ∃ s t n es, reduceHam x = Path.encodeP s t n es ∧ s < n ∧ t < n := by
  cases h : Cslib.CookLevin.decodeCNF x with
  | none => exact ⟨0, 0, 2, [], by simp [reduceHam, h, noHam], two_pos, two_pos⟩
  | some φ =>
    refine ⟨_, _, _, _, by simp only [reduceHam, h, toHam]; rfl, ?_, Nat.lt_succ_self _⟩
    unfold hpT
    omega

end Writing

/-- **SAT reduces to NO-WAIT FLOW-SHOP MEAN FLOW TIME.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS16], comment; Lenstra, Rinnooy
Kan, and Brucker (1977). -/
public theorem satDec_polyManyOneRed_noWaitFlowShopMeanFlowTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec noWaitFlowShopMeanFlowTimeDec := by
  refine ⟨_, Cslib.Complexity.Karp.isPolyTime_reduceHam.comp (polyInst polyNumVertices polyAllowed),
    fun x => ?_⟩
  obtain ⟨s, t, n, es, hx, hs, ht⟩ := reduceHam_eq x
  rw [Cslib.Complexity.Karp.satDec_eq_hamPathDec_reduceHam, Function.comp_apply, hx,
    numVertices_encodeP, Bool.eq_iff_iff, Cslib.Complexity.Karp.hamPathDec_encodeP,
    exists_isHamPath_iff (allowed_encodeP s t n es) hs ht, dec_inst _ (Nat.zero_lt_of_lt hs)]

end MetaMathlibExt.Complexity.NPComplete.NoWaitFlowShopMeanFlowTime
