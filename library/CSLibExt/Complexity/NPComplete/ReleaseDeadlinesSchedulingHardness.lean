/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ReleaseDeadlinesSchedulingDefs

import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.CookLevin.SATComplete
import CSLibExt.Computability.Complexity.Karp.PartitionComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.PairSplit
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to SINGLE-MACHINE SCHEDULING WITH RELEASE TIMES AND DEADLINES

This module proves `satDec_polyManyOneRed_releaseDeadlinesScheduling`, a polynomial-time many-one
reduction from `Cslib.CookLevin.satDec` to `releaseDeadlinesSchedulingDec`.

The reduction composes the NP-hardness of binary PARTITION
(`MetaMathlibExt.Complexity.NPComplete.Partition.partition_npComplete`, applied to
`Cslib.CookLevin.satDec` via `MetaMathlibExt.cook_levin_SAT_np_complete`) with a polynomial-time
reduction from binary PARTITION to single-machine scheduling with release times and deadlines.

For a PARTITION instance `as = [a₀, ..., aₙ₋₁]` with total sum `t = as.sum`, the constructed
scheduling instance consists of:

* one separator job `(1, t, t + 1)`, whose release time and deadline force it to occupy
  `[t, t + 1)`;
* one job `(2 * aⱼ, 0, 2 * t + 1)` for each entry `aⱼ`, which must finish by `t` or start at or
  after `t + 1`.

Because the total processing time of the `n` jobs is `2 * t` and the two available windows
`[0, t)` and `[t + 1, 2 * t + 1)` each have length `t`, a feasible schedule exists exactly when
some sublist of the doubled weights sums to `t`, which is equivalent to `PartitionFeasible as`
(handling odd totals without truncating division, as well as empty instances and zero-duration
jobs). Undecodable bitstrings are sent to `[true]`, which fails decoding.

This module proves ordinary NP-hardness under binary encoding, not NP membership and not a unary
or strong NP-hardness result. The unit-separator construction (`r_n = b`, `p_{n1} = 1`,
`d_n = b + 1`, with the remaining jobs having `r_j = 0`, `p_{j1} = a_j`, `d_j = A + 1` and
lateness bound `y = 0`) is from the binary `KNAPSACK` reduction of Brucker, Lenstra, and
Rinnooy Kan (1975, Theorem 4(c), pp. 16-17, and Figure 4, p. 17), specialized here to doubled
binary `PARTITION` (`2 * a_j`, `A = 2 * t`, `b = t`).

## References

* [P. Brucker, J. K. Lenstra, and A. H. G. Rinnooy Kan, *Complexity of Machine Scheduling
  Problems* (Report BW 43/75, Theorem 4(c), pp. 16-17; Figure 4, p. 17)][brucker1975scheduling].
* [J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker, *Complexity of Machine Scheduling
  Problems* (Annals of Discrete Mathematics 1 (1977), pp. 343-362)][lenstra1977scheduling]
  (not read; unverified).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ReleaseDeadlinesScheduling

open MetaMathlibExt BitstringEncoding ComplexityTheory Computability
open Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.FrameMap
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Correctness of the binary PARTITION reduction -/

private def scheduleOfSubsetSum (bs : List ℕ) (t : ℕ) : ReleaseDeadlinesSchedulingInstance :=
  (1, t, t + 1) :: bs.map (fun b => (b, 0, 2 * t + 1))

private theorem exists_lex_min : ∀ (l : List (ℕ × ℕ)), l ≠ [] →
    ∃ pre m post, l = pre ++ m :: post ∧
      ∀ x ∈ pre ++ post, m.1 < x.1 ∨ m.1 = x.1 ∧ m.2 ≤ x.2
  | [], h => (h rfl).elim
  | [a], _ => ⟨[], a, [], rfl, by simp⟩
  | a :: b :: rest, _ => by
    obtain ⟨pre, m, post, heq, hmin⟩ := exists_lex_min (b :: rest) (by simp)
    by_cases h : a.1 < m.1 ∨ a.1 = m.1 ∧ a.2 ≤ m.2
    · refine ⟨[], a, b :: rest, rfl, ?_⟩
      intro x hx
      rw [List.nil_append, heq] at hx
      rcases List.mem_append.mp hx with hx | hx
      · have := hmin x (List.mem_append_left _ hx)
        omega
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · have := hmin x (List.mem_append_right _ hx)
          omega
    · refine ⟨a :: pre, m, post, by simp [heq], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact hmin x hx

private theorem sum_le_of_nonoverlap :
    ∀ (n : ℕ) (ivs : List (ℕ × ℕ)) (L R : ℕ),
      ivs.length = n → L ≤ R →
      (∀ x ∈ ivs, L ≤ x.1 ∧ x.1 + x.2 ≤ R) →
      ivs.Pairwise (fun x y => x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1) →
      (ivs.map Prod.snd).sum + L ≤ R
  | 0, ivs, L, R, hlen, hLR, _, _ => by
    have := List.eq_nil_of_length_eq_zero hlen
    subst this
    simpa using hLR
  | n + 1, ivs, L, R, hlen, _, hbd, hpw => by
    have hne : ivs ≠ [] := by intro h; simp [h] at hlen
    obtain ⟨pre, m, post, rfl, hmin⟩ := exists_lex_min ivs hne
    have hm : L ≤ m.1 ∧ m.1 + m.2 ≤ R := hbd m (by simp)
    have hsub : (pre ++ post).Sublist (pre ++ m :: post) :=
      (List.Sublist.refl pre).append (List.sublist_cons_self m post)
    have hpw' : (pre ++ post).Pairwise (fun x y => x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1) :=
      hpw.sublist hsub
    have hdisj : ∀ x ∈ pre ++ post, m.1 + m.2 ≤ x.1 ∨ x.1 + x.2 ≤ m.1 := by
      intro x hx
      rw [List.pairwise_append] at hpw
      rcases List.mem_append.mp hx with hx | hx
      · rcases hpw.2.2 x hx m (List.mem_cons_self ..) with h | h
        · exact Or.inr h
        · exact Or.inl h
      · exact (List.pairwise_cons.mp hpw.2.1).1 x hx
    have hbd' : ∀ x ∈ pre ++ post, m.1 + m.2 ≤ x.1 ∧ x.1 + x.2 ≤ R := by
      intro x hx
      have h1 := hbd x (hsub.subset hx)
      have h2 := hmin x hx
      have h3 := hdisj x hx
      omega
    have hlen' : (pre ++ post).length = n := by simp at hlen ⊢; omega
    have ih := sum_le_of_nonoverlap n (pre ++ post) (m.1 + m.2) R hlen' hm.2 hbd' hpw'
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at ih ⊢
    omega

private theorem exists_assignStarts {s bs : List ℕ} (h : s.Sublist bs) :
    ∀ (e l : ℕ), e + s.sum ≤ l →
      ∃ st : List ℕ, st.length = bs.length ∧
        (∀ j < bs.length,
          (e ≤ st.getD j 0 ∧ st.getD j 0 + bs.getD j 0 ≤ e + s.sum) ∨
          (l ≤ st.getD j 0 ∧ st.getD j 0 + bs.getD j 0 ≤ l + (bs.sum - s.sum))) ∧
        (∀ a < bs.length, ∀ b < bs.length, a < b →
          st.getD a 0 + bs.getD a 0 ≤ st.getD b 0 ∨
          st.getD b 0 + bs.getD b 0 ≤ st.getD a 0) := by
  induction h with
  | slnil =>
    intro _ _ _
    exact ⟨[], rfl, fun _ hj => by simp at hj, fun _ ha => by simp at ha⟩
  | @cons s bs x h' ih =>
    intro e l hel
    have hle : s.sum ≤ bs.sum := h'.sum_le_sum (fun _ _ => Nat.zero_le _)
    obtain ⟨st, hlen, hbd, hno⟩ := ih e (l + x) (by omega)
    refine ⟨l :: st, by simp [hlen], ?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        right
        simp only [List.getD_cons_zero, List.sum_cons]
        omega
      | succ k =>
        rcases hbd k (by simpa using hj) with h1 | h2
        · left
          simpa using h1
        · right
          simp only [List.getD_cons_succ, List.sum_cons] at h2 ⊢
          omega
    · intro a ha b hb hab
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ k =>
          rcases hbd k (by simpa using hb) with h1 | h2
          · right
            simp only [List.getD_cons_zero, List.getD_cons_succ]
            omega
          · left
            simp only [List.getD_cons_zero, List.getD_cons_succ]
            omega
      | succ i =>
        cases b with
        | zero => omega
        | succ k =>
          simpa using hno i (by simpa using ha) k (by simpa using hb) (by omega)
  | @cons_cons s bs x h' ih =>
    intro e l hel
    simp only [List.sum_cons] at hel
    obtain ⟨st, hlen, hbd, hno⟩ := ih (e + x) l (by omega)
    refine ⟨e :: st, by simp [hlen], ?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        left
        simp only [List.getD_cons_zero, List.sum_cons]
        omega
      | succ k =>
        rcases hbd k (by simpa using hj) with h1 | h2
        · left
          simp only [List.getD_cons_succ, List.sum_cons] at h1 ⊢
          omega
        · right
          simp only [List.getD_cons_succ, List.sum_cons] at h2 ⊢
          omega
    · intro a ha b hb hab
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ k =>
          rcases hbd k (by simpa using hb) with h1 | h2
          · left
            simp only [List.getD_cons_zero, List.getD_cons_succ]
            omega
          · left
            simp only [List.getD_cons_zero, List.getD_cons_succ]
            omega
      | succ i =>
        cases b with
        | zero => omega
        | succ k =>
          simpa using hno i (by simpa using ha) k (by simpa using hb) (by omega)

private theorem schedule_feasible_iff (as : List ℕ) :
    ReleaseDeadlinesSchedulingFeasible (scheduleOfSubsetSum (as.map (· * 2)) as.sum) ↔
      Partition.PartitionFeasible as := by
  rw [Partition.feasible_iff_doubled_sublist]
  set bs := as.map (· * 2) with hbs
  set t := as.sum with ht
  have hbs_sum : bs.sum = 2 * t := by
    have h := List.sum_map_mul_right as id 2
    simp only [id_eq, List.map_id] at h
    rw [hbs, h, ht, Nat.mul_comm]
  constructor
  · rintro ⟨start, hlen, hbd, hno⟩
    cases start with
    | nil => simp [scheduleOfSubsetSum] at hlen
    | cons s₀ ss =>
      have hss_len : ss.length = bs.length := by simpa [scheduleOfSubsetSum] using hlen
      have h0 := hbd 0 (by simp [scheduleOfSubsetSum])
      simp only [scheduleOfSubsetSum, List.getD_cons_zero] at h0
      have hs₀ : s₀ = t := by omega
      let ivs := ss.zip bs
      have hivs_len : ivs.length = bs.length := by simp [ivs, hss_len]
      have hivs_get (k : ℕ) (hk : k < ivs.length) :
          ivs[k] = (ss.getD k 0, bs.getD k 0) := by
        have hk1 : k < ss.length := by omega
        have hk2 : k < bs.length := by omega
        simp [ivs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1,
          List.getElem?_eq_getElem hk2]
      have hjob_get (k : ℕ) (hk : k < bs.length) :
          (scheduleOfSubsetSum bs t).getD (k + 1) (0, 0, 0) = (bs.getD k 0, 0, 2 * t + 1) := by
        simp [scheduleOfSubsetSum, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem hk]
      have hivs_bd : ∀ x ∈ ivs, x.1 + x.2 ≤ 2 * t + 1 ∧ (x.1 + x.2 ≤ t ∨ t + 1 ≤ x.1) := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        have hkb : k < bs.length := by omega
        rw [hivs_get k hk]
        have hbk := hbd (k + 1) (by simp [scheduleOfSubsetSum]; omega)
        have hnk := hno 0 (by simp [scheduleOfSubsetSum]) (k + 1)
          (by simp [scheduleOfSubsetSum]; omega) (by omega)
        rw [hjob_get k hkb] at hbk hnk
        simp only [scheduleOfSubsetSum, List.getD_cons_zero, List.getD_cons_succ, hs₀] at hbk hnk
        exact ⟨hbk.2, hnk.symm⟩
      have hivs_pw : ivs.Pairwise (fun x y => x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1) := by
        rw [List.pairwise_iff_getElem]
        intro a b ha hb hab
        rw [hivs_get a ha, hivs_get b hb]
        have hna := hno (a + 1) (by simp [scheduleOfSubsetSum]; omega) (b + 1)
          (by simp [scheduleOfSubsetSum]; omega) (by omega)
        rw [hjob_get a (by omega), hjob_get b (by omega)] at hna
        simpa only [List.getD_cons_succ] using hna
      let p : ℕ × ℕ → Bool := fun x => decide (x.1 + x.2 ≤ t)
      let early := ivs.filter p
      let late := ivs.filter (fun x => !p x)
      have hearly_sum : (early.map Prod.snd).sum ≤ t := by
        have h := sum_le_of_nonoverlap early.length early 0 t rfl (Nat.zero_le t)
          (fun x hx => by
            have hmem := List.mem_filter.mp hx
            exact ⟨Nat.zero_le _, of_decide_eq_true hmem.2⟩)
          (hivs_pw.sublist List.filter_sublist)
        omega
      have hlate_sum : (late.map Prod.snd).sum ≤ t := by
        have h := sum_le_of_nonoverlap late.length late (t + 1) (2 * t + 1) rfl (by omega)
          (fun x hx => by
            have hmem := List.mem_filter.mp hx
            have hnot : ¬ (x.1 + x.2 ≤ t) := by simpa [p] using hmem.2
            have hbx := hivs_bd x hmem.1
            exact ⟨hbx.2.resolve_left hnot, hbx.1⟩)
          (hivs_pw.sublist List.filter_sublist)
        omega
      have hsplit_sum : ∀ (l : List (ℕ × ℕ)),
          ((l.filter p).map Prod.snd).sum + ((l.filter (fun x => !p x)).map Prod.snd).sum =
            (l.map Prod.snd).sum := by
        intro l
        induction l with
        | nil => rfl
        | cons x xs ih =>
          cases hp : p x <;> simp [hp] <;> omega
      have hzip_snd : ivs.map Prod.snd = bs := List.map_snd_zip (by omega : bs.length ≤ ss.length)
      have htotal : (early.map Prod.snd).sum + (late.map Prod.snd).sum = 2 * t := by
        rw [hsplit_sum ivs, hzip_snd, hbs_sum]
      refine ⟨early.map Prod.snd, ?_, by omega⟩
      rw [← hzip_snd]
      exact List.filter_sublist.map Prod.snd
  · rintro ⟨s, hsub, hsum⟩
    obtain ⟨st, hst_len, hst_bd, hst_no⟩ := exists_assignStarts hsub 0 (t + 1) (by omega)
    have hjob_get (k : ℕ) (hk : k < bs.length) :
        (scheduleOfSubsetSum bs t).getD (k + 1) (0, 0, 0) = (bs.getD k 0, 0, 2 * t + 1) := by
      simp [scheduleOfSubsetSum, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hk]
    refine ⟨t :: st, by simp [scheduleOfSubsetSum, hst_len], ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => simp [scheduleOfSubsetSum]
      | succ k =>
        have hk : k < bs.length := by simpa [scheduleOfSubsetSum] using hj
        rw [hjob_get k hk]
        simp only [List.getD_cons_succ]
        rcases hst_bd k hk with h1 | h2 <;> omega
    · intro a ha b hb hab
      cases a with
      | zero =>
        cases b with
        | zero => omega
        | succ k =>
          have hk : k < bs.length := by simpa [scheduleOfSubsetSum] using hb
          rw [hjob_get k hk]
          simp only [scheduleOfSubsetSum, List.getD_cons_zero, List.getD_cons_succ]
          rcases hst_bd k hk with h1 | h2
          · right; omega
          · left; omega
      | succ i =>
        cases b with
        | zero => omega
        | succ k =>
          have hi : i < bs.length := by simpa [scheduleOfSubsetSum] using ha
          have hk : k < bs.length := by simpa [scheduleOfSubsetSum] using hb
          rw [hjob_get i hi, hjob_get k hk]
          simp only [List.getD_cons_succ]
          exact hst_no i hi k hk (by omega)

/-! ### Polynomial-time framing machine: appending a shared suffix to every frame -/

namespace AttachFrames

open Turing Function TM2Program TM2Embedding

private def widenFrames (pat : List Bool) : List Bool → List Bool
  | [] => []
  | [true] => [true, true]
  | true :: b :: r => true :: true :: true :: b :: widenFrames pat r
  | false :: r => true :: false :: pat ++ widenFrames pat r

private def attachRaw (x : List Bool) : List Bool :=
  match undelimit x with
  | none => []
  | some (pat, r) => widenFrames pat r

private theorem widenFrames_delimit (u q r : List Bool) :
    widenFrames (delimit u) (delimit q ++ r) =
      delimit (delimit q ++ u) ++ widenFrames (delimit u) r := by
  rw [FrameMap.delimit_append]
  induction q with
  | nil => simp [delimit, widenFrames]
  | cons b q ih =>
    simp [delimit, widenFrames, ih]

private theorem widenFrames_frames (u : List Bool) (qs : List (List Bool)) :
    widenFrames (delimit u) (qs.flatMap delimit) =
      qs.flatMap (fun q => delimit (delimit q ++ u)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.flatMap_cons, widenFrames_delimit, ih]

private theorem length_widenFrames (pat : List Bool) :
    ∀ r : List Bool, (widenFrames pat r).length ≤ (pat.length + 2) * r.length + 2
  | [] => by simp [widenFrames]
  | [true] => by simp [widenFrames]
  | true :: b :: r => by
    have ih := length_widenFrames pat r
    simp only [widenFrames, List.length_cons] at ih ⊢
    nlinarith
  | false :: r => by
    have ih := length_widenFrames pat r
    simp only [widenFrames, List.length_cons, List.length_append] at ih ⊢
    nlinarith

private inductive AK
  | split (k : PairSplit.K) | rev | out
  deriving DecidableEq

private instance instFintypeAK : Fintype AK where
  elems := {AK.rev, .out} ∪ Finset.univ.image AK.split
  complete k := by cases k <;> simp

private inductive ALab
  | split (l : PairSplit.Lab) | revPat | marker | payload | copy1 | copy2 | emit | done
  deriving DecidableEq

private instance instFintypeALab : Fintype ALab where
  elems := {ALab.revPat, .marker, .payload, .copy1, .copy2, .emit, .done} ∪
    Finset.univ.image ALab.split
  complete l := by cases l <;> simp

private def splitEmb : SEmb (fun _ : PairSplit.K => Bool) (fun _ : AK => Bool) where
  e := AK.split
  inj _ _ := AK.split.inj
  ι _ := Equiv.refl Bool

private def splitLabel : PairSplit.Lab → ALab
  | .good => .revPat
  | .bad => .done
  | l => .split l

private def attachProg : ALab → TM2.Stmt (fun _ : AK => Bool) ALab Bool
  | .split l => mapS splitEmb splitLabel (PairSplit.prog l)
  | .revPat => moveB (.split .left) (.split .scratch) some id .revPat .marker
  | .marker =>
    .peek (.split .input) (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .emit)
      (.pop (.split .input) (fun _ o => o.getD false) <|
        .push .rev (fun _ => true) <| .push .rev id <|
        .branch id (.goto fun _ => .payload) (.goto fun _ => .copy1))
  | .payload =>
    .peek (.split .input) (fun _ o => o.isNone) <| .branch id
      (.goto fun _ => .emit)
      (.pop (.split .input) (fun _ o => o.getD false) <|
        .push .rev (fun _ => true) <| .push .rev id <|
        .goto fun _ => .marker)
  | .copy1 => moveB (.split .scratch) (.split .left) some id .copy1 .copy2
  | .copy2 => splitB (.split .left) (.split .scratch) .rev some id id .copy2 .marker
  | .emit => moveB .rev .out some id .emit .done
  | .done => .halt

private theorem embeds_split : Embeds splitEmb splitLabel PairSplit.prog attachProg := by
  intro l
  cases l with
  | read | copy => exact Or.inl rfl
  | good | bad => exact Or.inr rfl

private def ast (inp left scr rev out : List Bool) : AK → List Bool
  | .split .input => inp
  | .split .left => left
  | .split .scratch => scr
  | .rev => rev
  | .out => out

private theorem ast_update_input (inp left scr rev out x : List Bool) :
    update (ast inp left scr rev out) (.split .input) x = ast x left scr rev out := by
  funext k
  rcases k with k | _ | _
  · cases k <;> rfl
  · rfl
  · rfl

private theorem ast_update_rev (inp left scr rev out x : List Bool) :
    update (ast inp left scr rev out) .rev x = ast inp left scr x out := by
  funext k
  rcases k with k | _ | _
  · cases k <;> rfl
  · rfl
  · rfl

private theorem loop_run (pat : List Bool) :
    ∀ (r rev : List Bool) (v : Bool),
      ∃ v', RunLe attachProg ((2 * pat.length + 3) * r.length + 2)
        ⟨some .marker, v, ast r [] pat.reverse rev []⟩
        ⟨some .emit, v', ast [] [] pat.reverse ((widenFrames pat r).reverse ++ rev) []⟩
  | [], rev, v =>
    ⟨true, (Run.single (by simp [attachProg, TM2.stepAux, ast, widenFrames])).le (by simp)⟩
  | [true], rev, v => by
    have h₁ : Run attachProg 1 ⟨some .marker, v, ast [true] [] pat.reverse rev []⟩
        ⟨some .payload, true, ast [] [] pat.reverse (true :: true :: rev) []⟩ :=
      Run.single (by simp [attachProg, TM2.stepAux, ast, ast_update_input, ast_update_rev])
    have h₂ : Run attachProg 1 ⟨some .payload, true, ast [] [] pat.reverse (true :: true :: rev) []⟩
        ⟨some .emit, true, ast [] [] pat.reverse (true :: true :: rev) []⟩ :=
      Run.single (by simp [attachProg, TM2.stepAux, ast])
    exact ⟨true, (h₁.trans h₂).le (by simp)⟩
  | true :: b :: r, rev, v => by
    have h₁ : Run attachProg 1 ⟨some .marker, v, ast (true :: b :: r) [] pat.reverse rev []⟩
        ⟨some .payload, true, ast (b :: r) [] pat.reverse (true :: true :: rev) []⟩ :=
      Run.single (by simp [attachProg, TM2.stepAux, ast, ast_update_input, ast_update_rev])
    have h₂ : Run attachProg 1
        ⟨some .payload, true, ast (b :: r) [] pat.reverse (true :: true :: rev) []⟩
        ⟨some .marker, b, ast r [] pat.reverse (b :: true :: true :: true :: rev) []⟩ :=
      Run.single (by simp [attachProg, TM2.stepAux, ast, ast_update_input, ast_update_rev])
    obtain ⟨v', h₃⟩ := loop_run pat r (b :: true :: true :: true :: rev) b
    refine ⟨v', ?_⟩
    have h := ((h₁.trans h₂).le le_rfl |>.trans h₃).mono (B' :=
      (2 * pat.length + 3) * (true :: b :: r).length + 2) (by
        simp only [List.length_cons]
        nlinarith)
    simpa [widenFrames, List.reverse_cons, List.append_assoc] using h
  | false :: r, rev, v => by
    have h₁ : Run attachProg 1 ⟨some .marker, v, ast (false :: r) [] pat.reverse rev []⟩
        ⟨some .copy1, false, ast r [] pat.reverse (false :: true :: rev) []⟩ :=
      Run.single (by simp [attachProg, TM2.stepAux, ast, ast_update_input, ast_update_rev])
    obtain ⟨S₂, h₂, hscr, hleft, hrev, hk⟩ := copyB_run
      (M := attachProg) (first := ALab.copy1) (second := .copy2) (next := .marker)
      (a := AK.split .scratch) (b := .rev) (t := .split .left)
      (da := some) (dt := some) (ga := id) (gb := id) (gt := id)
      rfl rfl (by decide) (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)
      pat.reverse [] false (ast r [] pat.reverse (false :: true :: rev) [])
      (by simp [ast]) rfl (by simp [EndsBitBlock, ast])
    have hS₂ : S₂ = ast r [] pat.reverse (pat.reverse ++ false :: true :: rev) [] := by
      funext k
      rcases k with k | _ | _
      · cases k with
        | input => exact hk _ (by decide) (by decide) (by decide)
        | left => exact hleft
        | scratch => exact hscr
      · simpa [ast] using hrev
      · exact hk _ (by decide) (by decide) (by decide)
    rw [hS₂] at h₂
    obtain ⟨v', h₃⟩ := loop_run pat r (pat.reverse ++ false :: true :: rev) false
    refine ⟨v', ?_⟩
    have h := ((h₁.trans h₂).le le_rfl |>.trans h₃).mono (B' :=
      (2 * pat.length + 3) * (false :: r).length + 2) (by
        simp only [List.length_cons, List.length_reverse]
        nlinarith)
    simpa [widenFrames, List.reverse_append, List.append_assoc] using h

private theorem attach_run (x : List Bool) :
    ∃ v S, RunLe attachProg (10 * (x.length + 1) ^ 2)
      ⟨some (.split .read), false, update (fun _ => []) (.split .input) x⟩
      ⟨some .done, v, S⟩ ∧ S .out = attachRaw x := by
  let S₀ : AK → List Bool := update (fun _ => []) (.split .input) x
  have h₀ : Agree splitEmb (PairSplit.st x [] []) S₀ := by
    intro k
    cases k <;> simp [splitEmb, S₀, PairSplit.st]
  obtain ⟨v₁, S₁, h₁, hf₁, ha₁⟩ :=
    PairSplit.run_embedded splitEmb splitLabel embeds_split x false S₀ h₀
  have hrev₁ : S₁ .rev = [] := by simpa [S₀] using hf₁ .rev (by simp [splitEmb])
  have hout₁ : S₁ .out = [] := by simpa [S₀] using hf₁ .out (by simp [splitEmb])
  cases hd : undelimit x with
  | none =>
    simp only [hd, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, splitLabel] at h₁
    exact ⟨v₁, S₁, h₁.mono (by nlinarith), by simp [attachRaw, hd, hout₁]⟩
  | some pr =>
    obtain ⟨pat, r⟩ := pr
    simp only [hd, Option.isSome_some, ↓reduceIte, splitLabel] at h₁
    have hS₁ : S₁ = ast r pat [] [] [] := by
      funext k
      rcases k with k | _ | _
      · cases k <;> simpa [splitEmb, ast, PairSplit.st] using ha₁ pat r hd _
      · exact hrev₁
      · exact hout₁
    rw [hS₁] at h₁
    obtain ⟨v₂, S₂, h₂, hleft₂, hscr₂, hk₂⟩ := moveB_run
      (M := attachProg) (self := ALab.revPat) (next := .marker)
      (a := AK.split .left) (b := .split .scratch) (d := some) (g := id)
      rfl (by decide) pat pat [] v₁ (ast r pat [] [] [])
      (by simp [ast]) (by simp [IsBitBlock]) rfl
    have hS₂ : S₂ = ast r [] pat.reverse [] [] := by
      funext k
      rcases k with k | _ | _
      · cases k with
        | input => exact hk₂ _ (by decide) (by decide)
        | left => exact hleft₂
        | scratch => simpa [ast] using hscr₂
      · exact hk₂ _ (by decide) (by decide)
      · exact hk₂ _ (by decide) (by decide)
    rw [hS₂] at h₂
    obtain ⟨v₃, h₃⟩ := loop_run pat r [] v₂
    simp only [List.append_nil] at h₃
    obtain ⟨v₄, S₄, h₄, _, hout₄, _⟩ := moveB_run
      (M := attachProg) (self := ALab.emit) (next := .done)
      (a := AK.rev) (b := .out) (d := some) (g := id)
      rfl (by decide) (widenFrames pat r).reverse (widenFrames pat r).reverse [] v₃
      (ast [] [] pat.reverse (widenFrames pat r).reverse [])
      (by simp [ast]) (by simp [IsBitBlock]) rfl
    refine ⟨v₄, S₄, (((h₁.trans (h₂.le le_rfl)).trans h₃).trans (h₄.le le_rfl)).mono ?_, ?_⟩
    · have hx := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hd
      have hlen_x : x.length = 2 * pat.length + 1 + r.length := by
        rw [hx, List.length_append, length_delimit]
      have hlen_w := length_widenFrames pat r
      simp only [List.length_reverse]
      nlinarith
    · simpa [attachRaw, hd, ast] using hout₄

private noncomputable def attachComp : Host.Comp where
  K := AK
  Γ := fun _ => Bool
  L := ALab
  prog := attachProg
  ks := Finset.univ.toList
  ks_nodup := Finset.nodup_toList _
  mem_ks k := by simp

private theorem polyAttachRaw : IsPolyTime attachRaw :=
  Host.isPolyTime_reduction (c := attachComp) (cX := .split .input) (cO := .out)
    (gX := id) (start := .split .read) (done := .done) (Equiv.refl Bool) attachRaw
    (Polynomial.C 10 * (Polynomial.X + 1) ^ 2) rfl fun x => by
      obtain ⟨v, S, hr, ho⟩ := attach_run x
      refine ⟨v, S, ?_, ?_⟩
      · change RunLe attachProg _ ⟨some (.split .read), false,
          update (fun _ => []) (.split .input) (x.map id)⟩ ⟨some .done, v, S⟩
        rw [List.map_id]
        exact hr.mono (by simp)
      · change S .out = (attachRaw x).map id
        rwa [List.map_id]

end AttachFrames

/-! ### Assembling the polynomial-time reduction on bit strings -/

private theorem polyIncB : IsPolyTime (SSVerify.incB true) := by
  have he (c : Bool) (u : List Bool) :
      scan (fun c b => (b && c, [b ^^ c])) (fun c => if c then [true] else []) c u =
        SSVerify.incB c u := by
    induction u generalizing c with
    | nil => rfl
    | cons a u ih => simp [scan, SSVerify.incB, ih]
  have hf : scan (fun c b => (b && c, [b ^^ c])) (fun c => if c then [true] else []) true =
      SSVerify.incB true := funext (he true)
  exact hf ▸ polyScan _ _ _

private def validSS (y : List Bool) : Bool :=
  (undelimit y).isSome && (undelimitBlocks (afterFrame y)).isSome &&
    !((afterFrame y).isEmpty && !(firstFrame y).isEmpty)

private def sepJobFrame (p : List Bool) : List Bool :=
  delimit (delimit [true] ++ (delimit p ++ SSVerify.incB true p))

private def regularJobs (y : List Bool) : List Bool :=
  AttachFrames.attachRaw (delimit (delimit (false :: true :: firstFrame y)) ++ afterFrame y)

private def transformSS (y : List Bool) : List Bool :=
  if validSS y then sepJobFrame (firstFrame y) ++ regularJobs y else [true]

private theorem polyValidSS : IsPolyTime validSS :=
  IsPolyTime.combine Bool.and
    (IsPolyTime.combine Bool.and polyUndelimitIsSome
      (polyAfterFrame.comp polyUndelimitBlocksIsSome))
    (polyNotB (IsPolyTime.combine Bool.and
      (polyAfterFrame.comp polyIsEmpty)
      (polyNotB (polyFirstFrame.comp polyIsEmpty))))

private theorem polyTransformSS : IsPolyTime transformSS := by
  have hSep : IsPolyTime (fun y => sepJobFrame (firstFrame y)) :=
    (polyPack (polyConst [true]) (polyPack polyFirstFrame (polyFirstFrame.comp polyIncB))).comp
      polyDelimit
  have hReg : IsPolyTime regularJobs :=
    (polyPack ((polyAppend (polyConst [false, true]) polyFirstFrame).comp polyDelimit)
      polyAfterFrame).comp AttachFrames.polyAttachRaw
  exact polyIte polyValidSS (polyAppend hSep hReg) (polyConst [true])

private theorem transformSS_encodeSS (bs : List ℕ) (t : ℕ) (h : bs ≠ [] ∨ t = 0) :
    transformSS (encodeSS bs t) = bitEncode (scheduleOfSubsetSum bs t) := by
  have hbl : bs.flatMap (fun b => delimit (encodeNat b)) =
      ((bs.map encodeNat).map delimit).flatten := by
    simp [List.flatMap_def, List.map_map, Function.comp_def]
  have hvalid : validSS (encodeSS bs t) = true := by
    simp only [validSS, encodeSS, undelimit_delimit, Option.isSome_some, afterFrame_delimit,
      firstFrame_delimit, hbl, undelimitBlocks_flatten_delimit, Bool.true_and]
    rcases h with hbs | rfl
    · cases bs with
      | nil => exact (hbs rfl).elim
      | cons b bs =>
        cases hq : encodeNat b <;> simp [hq, delimit]
    · have h0 : encodeNat 0 = [] := rfl
      simp [h0]
  have hsep : sepJobFrame (encodeNat t) = delimit (bitEncode ((1, t, t + 1) : ℕ × ℕ × ℕ)) := by
    simp only [sepJobFrame, SSVerify.incB_encodeNat, Bool.toNat_true]
    have h1 : encodeNat 1 = [true] := rfl
    rw [← h1]
    change delimit (delimit (encodeNat 1) ++ (delimit (encodeNat t) ++ encodeNat (t + 1))) =
      delimit (delimit (bitEncode (1 : ℕ)) ++ (delimit (bitEncode t) ++ bitEncode (t + 1)))
    simp only [BinaryNatEncoding.bitEncode_nat]
  have hreg : regularJobs (encodeSS bs t) = bitEncode (bs.map fun b => (b, 0, 2 * t + 1)) := by
    simp only [regularJobs, encodeSS, firstFrame_delimit, afterFrame_delimit,
      AttachFrames.attachRaw, undelimit_delimit]
    have hflat : bs.flatMap (fun b => delimit (encodeNat b)) =
        (bs.map encodeNat).flatMap delimit := by
      simp [List.flatMap_map]
    rw [hflat, AttachFrames.widenFrames_frames, List.flatMap_map]
    change (bs.map fun b =>
        delimit (delimit (encodeNat b) ++ (false :: true :: encodeNat t))).flatten =
      (((bs.map fun b => (b, 0, 2 * t + 1)).map bitEncode).map delimit).flatten
    congr 1
    simp only [List.map_map, Function.comp_def]
    congr 1
    funext b
    have h1 : encodeNat (2 * t + 1) = true :: encodeNat t := Emit3.encodeNat_bit1 t
    change delimit (delimit (encodeNat b) ++ (false :: true :: encodeNat t)) =
      delimit (delimit (encodeNat b) ++ (delimit (encodeNat 0) ++ encodeNat (2 * t + 1)))
    rw [h1]
    rfl
  rw [transformSS, hvalid, ite_eq_left rfl, hreg]
  simp only [encodeSS, firstFrame_delimit, hsep]
  rfl

private theorem transformSS_noSS : transformSS noSS = [true] := by decide

private theorem reduce_correct (x : List Bool) :
    Partition.partitionDec x =
      releaseDeadlinesSchedulingDec (transformSS (Partition.reduceToSubsetSum x)) := by
  classical
  cases hd : bitDecode (α := List ℕ) x with
  | none =>
    rw [Partition.partitionDec, Partition.reduceToSubsetSum, hd, transformSS_noSS]
    rfl
  | some as =>
    have hne : as.map (· * 2) ≠ [] ∨ as.sum = 0 := by cases as <;> simp
    rw [Partition.partitionDec, Partition.reduceToSubsetSum, hd,
      transformSS_encodeSS _ _ hne, releaseDeadlinesSchedulingDec, bitDecode_bitEncode]
    exact Bool.eq_iff_iff.mpr (by simp [schedule_feasible_iff])

/-- **SAT reduces to SINGLE-MACHINE SCHEDULING WITH RELEASE TIMES AND DEADLINES.** The reduction
is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: J. K. Lenstra, A. H. G. Rinnooy Kan, and P. Brucker,
"Complexity of machine scheduling problems", Annals of Discrete Mathematics 1 (1977), 343-362
(strong NP-hardness of nonpreemptive 1|r_j|L_max; feasibility is L_max <= 0). -/
public theorem satDec_polyManyOneRed_releaseDeadlinesScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec releaseDeadlinesSchedulingDec :=
  (Partition.partition_npComplete.2 Cslib.CookLevin.satDec
    MetaMathlibExt.cook_levin_SAT_np_complete.1).trans
    ⟨transformSS ∘ Partition.reduceToSubsetSum,
      Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyTransformSS,
      reduce_correct⟩

/-! ### Direct check of emitted jobs on an even-total no-instance -/

-- `[3, 1]` has even total `4` and is not partitionable; the reduction emits the separator
-- `(1, 4, 5)` and doubled item jobs `(6, 0, 9)`, `(2, 0, 9)`, which are rejected.
example :
    transformSS (Partition.reduceToSubsetSum (bitEncode ([3, 1] : List ℕ))) =
      bitEncode ([(1, 4, 5), (6, 0, 9), (2, 0, 9)] : ReleaseDeadlinesSchedulingInstance) ∧
    bitDecode (α := ReleaseDeadlinesSchedulingInstance)
      (transformSS (Partition.reduceToSubsetSum (bitEncode ([3, 1] : List ℕ)))) =
      some [(1, 4, 5), (6, 0, 9), (2, 0, 9)] ∧
    releaseDeadlinesSchedulingDec
      (transformSS (Partition.reduceToSubsetSum (bitEncode ([3, 1] : List ℕ)))) = false := by
  have hred : transformSS (Partition.reduceToSubsetSum (bitEncode ([3, 1] : List ℕ))) =
      bitEncode ([(1, 4, 5), (6, 0, 9), (2, 0, 9)] : ReleaseDeadlinesSchedulingInstance) := by
    rw [Partition.reduceToSubsetSum, bitDecode_bitEncode]
    exact transformSS_encodeSS [6, 2] 4 (Or.inl (by simp))
  refine ⟨hred, ?_, ?_⟩
  · rw [hred, bitDecode_bitEncode]
  · rw [← reduce_correct]
    classical
    simp only [Partition.partitionDec, bitDecode_bitEncode, decide_eq_false_iff_not]
    rintro ⟨s, hs, hsum⟩
    rcases List.sublist_cons_iff.mp hs with h1 | ⟨t, rfl, h1⟩
    · rcases List.sublist_cons_iff.mp h1 with h2 | ⟨u, rfl, h2⟩
      · cases List.sublist_nil.mp h2; simp at hsum
      · cases List.sublist_nil.mp h2; simp at hsum
    · rcases List.sublist_cons_iff.mp h1 with h2 | ⟨u, rfl, h2⟩
      · cases List.sublist_nil.mp h2; simp at hsum
      · cases List.sublist_nil.mp h2; simp at hsum

end MetaMathlibExt.Complexity.NPComplete.ReleaseDeadlinesScheduling
