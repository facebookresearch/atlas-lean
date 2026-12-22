/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DodgsonScoreDefs
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairProjection
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.GameTheory.Matching.StableMechanism
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# SAT reduces to DODGSON SCORE

The reduction uses a vertex-cover instance. Every edge has a candidate, and each vertex has
a ballot on which the incident edges are separated from candidate zero by a block of candidates.
The swap budget bounds the number of vertex ballots on which zero can pass an edge candidate.

J. J. Bartholdi III, C. A. Tovey and M. A. Trick, "Voting schemes for which it can be difficult
to tell who won the election", Social Choice and Welfare 6 (1989), 157-165.
E. Hemaspaandra, L. A. Hemaspaandra and J. Rothe, "Exact analysis of Dodgson elections: Lewis
Carroll's 1876 voting system is complete for parallel access to NP", Journal of the ACM 44
(1997), 806-825 (arXiv:cs/9907036), Section 3.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DodgsonScore

open Cslib.Complexity Cslib.Complexity.Karp
open MathlibExt.GameTheory.SocialChoice.ArrowWanted (Profile)
open MathlibExt.GameTheory.SocialChoice.CondorcetCycle (MajorityPrefers supporters)

private theorem switchAt_pair (pre post : List ℕ) (a b : ℕ) :
    switchAt (pre ++ a :: b :: post) pre.length = pre ++ b :: a :: post := by
  induction pre with
  | nil => rfl
  | cons x pre ih =>
    change x :: switchAt (pre ++ a :: b :: post) pre.length = _
    rw [ih]
    rfl

private theorem switchAt_split {l : List ℕ} {p : ℕ} (hp : p + 1 < l.length) :
    ∃ pre a b post, pre.length = p ∧ l = pre ++ a :: b :: post := by
  induction p generalizing l with
  | zero =>
    rcases l with _ | ⟨a, _ | ⟨b, post⟩⟩ <;> simp_all
  | succ p ih =>
    cases l with
    | nil => simp at hp
    | cons a tail =>
      obtain ⟨pre, b, c, post, hpre, rfl⟩ := ih (l := tail) (by simpa using hp)
      exact ⟨a :: pre, b, c, post, by simp [hpre], rfl⟩

private theorem switchAt_perm {l : List ℕ} {p : ℕ} (hp : p + 1 < l.length) :
    (switchAt l p).Perm l := by
  obtain ⟨pre, a, b, post, rfl, rfl⟩ := switchAt_split hp
  rw [switchAt_pair]
  exact (List.Perm.swap a b post).append_left pre

private def gap (l : List ℕ) (d : ℕ) : ℕ := l.idxOf 0 - l.idxOf d

private theorem swap_gap {l : List ℕ} {p d : ℕ} (hnd : l.Nodup)
    (hp : p + 1 < l.length) : gap l d ≤ gap (switchAt l p) d + 1 := by
  obtain ⟨pre, a, b, post, rfl, rfl⟩ := switchAt_split hp
  rw [switchAt_pair]
  have hnd' := List.nodup_append.mp hnd
  have hab : a ≠ b := by
    have := hnd'.2.1
    exact fun h => (List.nodup_cons.mp this).1 (by simp [h])
  have ha : a ∉ pre := fun h => hnd'.2.2 a h a (by simp) rfl
  have hb : b ∉ pre := fun h => hnd'.2.2 b h b (by simp) rfl
  have ranks (x : ℕ) :
      ((pre ++ a :: b :: post).idxOf x, (pre ++ b :: a :: post).idxOf x) =
        if x = a then (pre.length, pre.length + 1)
        else if x = b then (pre.length + 1, pre.length)
        else ((pre ++ a :: b :: post).idxOf x, (pre ++ a :: b :: post).idxOf x) := by
    by_cases hxa : x = a
    · subst x
      simp [List.idxOf_append_of_notMem ha, List.idxOf_cons_ne _ (Ne.symm hab)]
    by_cases hxb : x = b
    · subst x
      simp [List.idxOf_append_of_notMem hb, hab, Ne.symm hab]
    · by_cases hx : x ∈ pre
      · simp [List.idxOf_append_of_mem hx, hxa, hxb]
      · simp [List.idxOf_append_of_notMem hx, List.idxOf_cons_ne _ (Ne.symm hxa),
          List.idxOf_cons_ne _ (Ne.symm hxb), hxa, hxb]
  have r0 := ranks 0
  have rd := ranks d
  unfold gap
  split_ifs at r0 rd <;> simp only [Prod.mk.injEq] at r0 rd <;> omega

private theorem majority_iff {m c : ℕ} {V : List (List ℕ)} (hc : c < m)
    (hV : ∀ l ∈ V, l.Perm (List.range m)) :
    IsCondorcetWinner m V c ↔
      ∀ d : Fin m, d.val ≠ c →
        V.length < 2 * (Finset.univ.filter fun v : Fin V.length =>
          (V.get v).idxOf c < (V.get v).idxOf d.val).card := by
  let a : Fin m := ⟨c, hc⟩
  have majority (R : Profile (Fin m) (Fin V.length))
      (hR : ∀ v x y, (R v).lt x y ↔ (V.get v).idxOf x.1 < (V.get v).idxOf y.1)
      (d : Fin m) :
      MajorityPrefers R a d ↔
        V.length < 2 * (Finset.univ.filter fun v : Fin V.length =>
          (V.get v).idxOf c < (V.get v).idxOf d.val).card := by
    unfold MajorityPrefers
    have he : supporters R a d = Finset.univ.filter fun v : Fin V.length =>
        (V.get v).idxOf c < (V.get v).idxOf d.val := by
      ext v
      simp [supporters, hR, a]
    rw [Fintype.card_fin, he]
  constructor
  · rintro ⟨R, hR, hwin⟩ d hd
    exact (majority R hR d).1 (hwin a d rfl fun e => hd (congrArg Fin.val e))
  · intro h
    let R : Profile (Fin m) (Fin V.length) := fun v =>
      MathlibExt.GameTheory.Matching.StableMechanism.rankOrder
        (fun x : Fin m => (V.get v).idxOf x.val) (by
          intro x y he
          have hx : x.val ∈ V.get v :=
            (hV _ (List.get_mem _ _)).mem_iff.2 (List.mem_range.2 x.isLt)
          exact Fin.ext ((List.idxOf_inj hx).1 he))
    refine ⟨R, fun _ _ _ => Iff.rfl, ?_⟩
    intro x d hx hxd
    have he : x = a := Fin.ext hx
    subst x
    exact (majority R (fun _ _ _ => Iff.rfl) d).2 (h d (fun e => hxd (Fin.ext e)))

private theorem getD_set_vote (V : List (List ℕ)) (i j : ℕ) (l : List ℕ) (hj : j < V.length) :
    (V.set i l).getD j [] = if j = i then l else V.getD j [] := by
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj]
  by_cases h : j = i
  · subst i
    simp
  · simp [h, Ne.symm h]

private theorem gap_foldl {V : List (List ℕ)} {m : ℕ}
    (hV : ∀ l ∈ V, l.Perm (List.range m)) (S : List (ℕ × ℕ))
    (hs : ∀ s ∈ S, s.2 + 1 < m) (v d : ℕ) :
    (∀ l ∈ S.foldl applySwitch V, l.Perm (List.range m)) ∧
    (S.foldl applySwitch V).length = V.length ∧
    gap (V.getD v []) d ≤
      gap ((S.foldl applySwitch V).getD v []) d + S.countP (fun s => s.1 == v) := by
  induction S generalizing V with
  | nil => exact ⟨hV, rfl, by simp⟩
  | cons s S ih =>
    obtain ⟨i, p⟩ := s
    have hstep : p + 1 < m := hs (i, p) (by simp)
    have hlen : (applySwitch V (i, p)).length = V.length := by simp [applySwitch]
    have hrank {j : ℕ} (hj : j < V.length) :
        (applySwitch V (i, p)).getD j [] =
          if j = i then switchAt (V.getD j []) p else V.getD j [] := by
      unfold applySwitch
      rw [getD_set_vote _ _ _ _ hj]
      split
      · rename_i he
        subst j
        rfl
      · rfl
    have hget {j : ℕ} (hj : j < V.length) :
        (V.getD j []).Perm (List.range m) := by
      rw [List.getD_eq_getElem _ _ hj]
      exact hV _ (List.getElem_mem hj)
    have hperm : ∀ l ∈ applySwitch V (i, p), l.Perm (List.range m) := by
      intro l hl
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hl
      rw [hlen] at hj
      rw [← List.getD_eq_getElem _ [] (by rw [hlen]; exact hj), hrank hj]
      split
      · have hp : p + 1 < (V.getD j []).length := by
          rw [(hget hj).length_eq, List.length_range]
          exact hstep
        exact (switchAt_perm hp).trans (hget hj)
      · exact hget hj
    obtain ⟨hfinal, hfinalLen, hgap⟩ := ih hperm (fun s h => hs s (by simp [h]))
    refine ⟨hfinal, hfinalLen.trans hlen, ?_⟩
    have hlocal : gap (V.getD v []) d ≤
        gap ((applySwitch V (i, p)).getD v []) d + (if i = v then 1 else 0) := by
      by_cases hv : v < V.length
      · rw [hrank hv]
        by_cases he : v = i
        · subst i
          simpa using swap_gap (d := d) ((hget hv).nodup_iff.2 List.nodup_range)
            (p := p) (by rw [(hget hv).length_eq, List.length_range]; exact hstep)
        · simp [he, Ne.symm he]
      · have hnone : (applySwitch V (i, p)).getD v [] = [] := by
          exact List.getD_eq_default _ _ (by rw [hlen]; omega)
        rw [hnone, List.getD_eq_default _ _ (Nat.le_of_not_gt hv)]
        omega
    simp only [List.foldl_cons, List.countP_cons, beq_iff_eq]
    by_cases he : i = v
    · subst i
      simp only [ite_true] at hlocal ⊢
      omega
    · simp only [ite_eq_right he] at hlocal ⊢
      omega

private def promote (v t : ℕ) : List (ℕ × ℕ) :=
  (List.range t).reverse.map (v, ·)

private theorem promote_rank (pre post : List ℕ) :
    ((List.range pre.length).reverse.foldl switchAt (pre ++ 0 :: post)) =
      0 :: (pre ++ post) := by
  induction pre using List.reverseRecOn generalizing post with
  | nil => rfl
  | append_singleton pre x ih =>
    simp only [List.length_append, List.length_singleton, List.range_succ, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
      List.foldl_cons, List.append_assoc]
    rw [switchAt_pair, ih]

private theorem promote_profile {V : List (List ℕ)} {v : ℕ} (hv : v < V.length)
    (pre post : List ℕ) (h : V.getD v [] = pre ++ 0 :: post) :
    (promote v pre.length).foldl applySwitch V = V.set v (0 :: (pre ++ post)) := by
  have single (ps : List ℕ) (W : List (List ℕ)) (hw : v < W.length) :
      (ps.map (v, ·)).foldl applySwitch W = W.set v (ps.foldl switchAt (W.getD v [])) := by
    induction ps generalizing W with
    | nil =>
      rw [List.map_nil, List.foldl_nil, List.foldl_nil, List.getD_eq_getElem _ _ hw,
        List.set_getElem_self]
    | cons p ps ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [ih _ (by simpa [applySwitch] using hw)]
      simp [applySwitch, hw]
  rw [promote, single _ _ hv, h, promote_rank]

-- Making progress on an edge costs more than moving zero across an entire padding block.
-- The budget pays for k such promotions, including all the edges above each block.
private def padding (k e : ℕ) : ℕ := (k + 1) * (e + 1)

private def budget (k e : ℕ) : ℕ := k * (padding k e + e) + 1

private def candidateCount (k e : ℕ) : ℕ := 1 + e + padding k e + (budget k e + 1)

private def edgeNames (e : ℕ) : List ℕ := List.range' 1 e

private def paddingNames (k e : ℕ) : List ℕ := List.range' (1 + e) (padding k e)

private def shieldNames (k e : ℕ) : List ℕ :=
  List.range' (1 + e + padding k e) (budget k e + 1)

private def incident (ends : List (ℕ × ℕ)) (i d : ℕ) : Bool :=
  let (a, b) := ends.getD (d - 1) (0, 0)
  a == i || b == i

private def front (k : ℕ) (ends : List (ℕ × ℕ)) (i : ℕ) : List ℕ :=
  (edgeNames ends.length).filter (incident ends i) ++ paddingNames k ends.length

private def back (k : ℕ) (ends : List (ℕ × ℕ)) (i : ℕ) : List ℕ :=
  (edgeNames ends.length).filter (fun d => !(incident ends i d)) ++ shieldNames k ends.length

-- Four ballots put zero first. Another n + 1 ballots oppose zero on all edges, with a shield
-- longer than the budget. The remaining n ballots represent the vertices.
private def voter (k n : ℕ) (ends : List (ℕ × ℕ)) (i : ℕ) : List ℕ :=
  if i < n then front k ends i ++ 0 :: back k ends i
  else if i < n + 4 then List.range (candidateCount k ends.length)
  else (edgeNames ends.length ++ shieldNames k ends.length) ++ 0 :: paddingNames k ends.length

private def election (k n : ℕ) (ends : List (ℕ × ℕ)) : DodgsonScoreInstance :=
  (candidateCount k ends.length, 0,
    (List.range (2 * n + 5)).map (voter k n ends), budget k ends.length)

private theorem budget_lt (k e : ℕ) : budget k e < (k + 1) * (padding k e + 1) := by
  unfold budget padding
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

private theorem names_append (k e : ℕ) :
    edgeNames e ++ paddingNames k e ++ shieldNames k e =
      List.range' 1 (e + padding k e + (budget k e + 1)) := by
  simp only [edgeNames, paddingNames, shieldNames]
  calc
    _ = List.range' 1 (e + padding k e) ++ List.range' (1 + e + padding k e) (budget k e + 1) :=
      congrArg (· ++ _) (@List.range'_append_1 1 e (padding k e))
    _ = _ := by
      simpa only [Nat.add_assoc] using
        (@List.range'_append_1 1 (e + padding k e) (budget k e + 1))

private theorem voter_perm (k n : ℕ) (ends : List (ℕ × ℕ)) (i : ℕ) :
    (voter k n ends i).Perm (List.range (candidateCount k ends.length)) := by
  generalize h : ends.length = e
  have allNames : List.range (candidateCount k e) =
      0 :: (edgeNames e ++ paddingNames k e ++ shieldNames k e) := by
    rw [names_append, List.range_eq_range', candidateCount]
    have he : 1 + e + padding k e + (budget k e + 1) =
        (e + padding k e + (budget k e + 1)) + 1 := by omega
    rw [he]
    rfl
  unfold voter
  split
  · rw [allNames]
    unfold front back
    rw [h]
    have hp := List.filter_append_perm (incident ends i) (edgeNames e)
    apply List.perm_middle.trans
    apply List.Perm.cons
    let L := (edgeNames e).filter (incident ends i)
    let R := (edgeNames e).filter (fun d => !(incident ends i d))
    let P := paddingNames k e
    let Q := shieldNames k e
    change ((L ++ P) ++ (R ++ Q)).Perm (edgeNames e ++ P ++ Q)
    rw [List.append_assoc, ← List.append_assoc P R Q]
    exact ((List.perm_append_comm.append_right Q).append_left L).trans (by
      rw [← List.append_assoc L (R ++ P) Q, ← List.append_assoc L R P]
      exact (hp.append_right P).append_right Q)
  · split
    · rw [h]
    · rw [allNames, h]
      exact List.perm_middle.trans (List.Perm.cons _ (by
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm))

private theorem election_wellFormed (k n : ℕ) (ends : List (ℕ × ℕ)) :
    WellFormed (election k n ends) := by
  refine ⟨by simp [election, candidateCount], ?_, by simp [election, budget]⟩
  intro l hl
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hl
  exact voter_perm k n ends i

private theorem election_getD (k n : ℕ) (ends : List (ℕ × ℕ))
    {i : ℕ} (hi : i < 2 * n + 5) :
    (election k n ends).2.2.1.getD i [] = voter k n ends i := by
  rw [List.getD_eq_getElem _ _ (by simpa [election] using hi)]
  simp [election]

private theorem rank_zero {L R : List ℕ} (hL : 0 ∉ L) :
    (L ++ 0 :: R).idxOf 0 = L.length := by
  simp [List.idxOf_append_of_notMem hL]

private theorem rank_beats {L R : List ℕ} {d : ℕ} (hL : 0 ∉ L) (hd : d ≠ 0)
    (h : d ∉ L) : (L ++ 0 :: R).idxOf 0 < (L ++ 0 :: R).idxOf d := by
  rw [rank_zero hL, List.idxOf_append_of_notMem h, List.idxOf_cons_ne _ (Ne.symm hd)]
  omega

private theorem prefix_gap {L P R : List ℕ} {d : ℕ} (hzero : 0 ∉ L ++ P) (hd : d ∈ L) :
    P.length + 1 ≤ gap ((L ++ P) ++ 0 :: R) d := by
  have hlt : L.idxOf d < L.length := List.idxOf_lt_length_of_mem hd
  rw [gap, rank_zero hzero, List.append_assoc, List.idxOf_append_of_mem hd, List.length_append]
  omega

private theorem mem_edgeNames {d e : ℕ} : d ∈ edgeNames e ↔ 0 < d ∧ d ≤ e := by
  simp [edgeNames, List.mem_range'_1]
  omega

private theorem mem_paddingNames {d k e : ℕ} :
    d ∈ paddingNames k e ↔ e < d ∧ d < 1 + e + padding k e := by
  simp [paddingNames, List.mem_range'_1]
  omega

private theorem mem_shieldNames {d k e : ℕ} :
    d ∈ shieldNames k e ↔ e + padding k e < d ∧ d < candidateCount k e := by
  simp [shieldNames, candidateCount, List.mem_range'_1]
  omega

private theorem not_mem_front_zero (k : ℕ) (ends : List (ℕ × ℕ)) (i : ℕ) :
    0 ∉ front k ends i := by
  simp [front, mem_edgeNames, mem_paddingNames]

private theorem sum_switches_le (S : List (ℕ × ℕ)) (t : Finset ℕ) :
    ∑ v ∈ t, S.countP (fun s => s.1 == v) ≤ S.length := by
  induction S with
  | nil => simp
  | cons s S ih =>
    simp only [List.countP_cons, beq_iff_eq, List.length_cons]
    have h : (∑ v ∈ t, if s.1 = v then 1 else 0) ≤ 1 := by
      simp only [eq_comm (a := s.1), Finset.sum_ite_eq']
      split <;> omega
    rw [Finset.sum_add_distrib]
    omega

private theorem majority_losers {m n : ℕ} {V : List (List ℕ)} (hVlen : V.length = 2 * n + 5)
    (hm : 0 < m) (hV : ∀ l ∈ V, l.Perm (List.range m)) :
    IsCondorcetWinner m V 0 ↔ ∀ d, 0 < d → d < m →
      ((Finset.range V.length).filter fun v =>
        (V.getD v []).idxOf d ≤ (V.getD v []).idxOf 0).card ≤ n + 2 := by
  rw [majority_iff hm hV]
  have hc (d : ℕ) :
      ((Finset.univ : Finset (Fin V.length)).filter fun v =>
        ¬ (V.get v).idxOf 0 < (V.get v).idxOf d).card =
      ((Finset.range V.length).filter fun v =>
        (V.getD v []).idxOf d ≤ (V.getD v []).idxOf 0).card := by
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 i.isLt, ?_⟩
      simpa [List.getD_eq_getElem _ _ i.isLt] using (Finset.mem_filter.1 hi).2
    · intro i _ j _ hij
      exact Fin.ext hij
    · intro i hi
      obtain ⟨hi', h⟩ := Finset.mem_filter.1 hi
      have hib := Finset.mem_range.1 hi'
      refine ⟨⟨i, hib⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [List.getD_eq_getElem _ _ hib] at h
      exact Nat.not_lt.2 h
  have ht (d : ℕ) := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin V.length)))
    (fun v => (V.get v).idxOf 0 < (V.get v).idxOf d)
  simp only [Finset.card_univ, Fintype.card_fin, hc, hVlen] at ht
  simp only [hVlen]
  constructor
  · intro h d hd hdm
    have hh := h ⟨d, hdm⟩ (Nat.ne_of_gt hd)
    dsimp only at hh
    have := ht d
    omega
  · intro h d hd
    have hh := h d.val (Nat.pos_of_ne_zero hd) d.isLt
    have := ht d.val
    omega

private theorem incident_iff {ends : List (ℕ × ℕ)} {i d : ℕ} :
    incident ends i d = true ↔
      ((ends.getD (d - 1) (0, 0)).1 = i ∨ (ends.getD (d - 1) (0, 0)).2 = i) := by
  unfold incident
  generalize ends.getD (d - 1) (0, 0) = w
  cases w
  simp

private def Covers (n : ℕ) (ends : List (ℕ × ℕ)) (t : Finset ℕ) : Prop :=
  (∀ i ∈ t, i < n) ∧ ∀ q (hq : q < ends.length),
    ends[q].1 ∈ t ∨ ends[q].2 ∈ t

private theorem covered_of_feasible (k n : ℕ) (ends : List (ℕ × ℕ))
    (hends : ∀ p ∈ ends, p.1 < p.2 ∧ p.2 < n)
    (hw : DodgsonScoreFeasible (election k n ends)) :
    ∃ t : Finset ℕ, t.card ≤ k ∧ Covers n ends t := by
  obtain ⟨S, hlen, hs, hwin⟩ := hw
  let e := ends.length
  let V := (election k n ends).2.2.1
  let W := S.foldl applySwitch V
  change S.length ≤ budget k e at hlen
  have hv : V.length = 2 * n + 5 := by simp [V, election]
  have bounds : ∀ s ∈ S, s.2 + 1 < candidateCount k e := fun s h => (hs s h).2
  have vg := gap_foldl (election_wellFormed k n ends).2.1 S bounds
  have hW : W.length = 2 * n + 5 := (vg 0 0).2.1.trans hv
  have hm : 0 < candidateCount k e := by unfold candidateCount; omega
  have hlose := (majority_losers hW hm (vg 0 0).1).1 hwin
  let t := (Finset.range n).filter fun v => padding k e + 1 ≤ S.countP (fun s => s.1 == v)
  have hcard : t.card ≤ k := by
    have hsum : t.card * (padding k e + 1) ≤ S.length := by
      refine le_trans ?_ (sum_switches_le S t)
      calc
        _ = ∑ _v ∈ t, (padding k e + 1) := by simp
        _ ≤ _ := Finset.sum_le_sum fun v hv' => (Finset.mem_filter.1 hv').2
    have hbudget : S.length ≤ budget k e := hlen
    by_contra! htoo
    have hm := Nat.mul_le_mul_right (padding k e + 1) htoo
    exact (budget_lt k e).not_ge (hm.trans (hsum.trans hbudget))
  refine ⟨t, hcard, fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1, ?_⟩
  intro q hq
  obtain ⟨hab, hbn⟩ := hends ends[q] (List.getElem_mem hq)
  let a := ends[q].1
  let b := ends[q].2
  let d := q + 1
  have ha : a < n := hab.trans hbn
  have hb' : b < n := hbn
  have heab : a ≠ b := hab.ne
  have hd : d ∈ edgeNames e := mem_edgeNames.2 ⟨by omega, by omega⟩
  have hdm : d < candidateCount k e := by
    have := (mem_edgeNames.1 hd).2
    unfold candidateCount
    omega
  let losers := (Finset.range W.length).filter fun v =>
    (W.getD v []).idxOf d ≤ (W.getD v []).idxOf 0
  have hlosers : losers.card ≤ n + 2 := hlose d (by omega) hdm
  have loses {v : ℕ} (hv' : v < W.length)
      (h : S.countP (fun s => s.1 == v) < gap (V.getD v []) d) : v ∈ losers := by
    have hgap := (vg v d).2.2
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hv', ?_⟩
    change gap (V.getD v []) d ≤ gap (W.getD v []) d + _ at hgap
    unfold gap at hgap h
    omega
  have balance : Finset.Ico (n + 4) (2 * n + 5) ⊆ losers := by
    intro v hv'
    obtain ⟨hvlo, hvhi⟩ := Finset.mem_Ico.1 hv'
    apply loses (by omega)
    have hgap : budget k e + 2 ≤ gap (V.getD v []) d := by
      rw [election_getD k n ends hvhi, voter, ite_eq_right (by omega), ite_eq_right (by omega)]
      have hzero : 0 ∉ edgeNames e ++ shieldNames k e := by
        simp [mem_edgeNames, mem_shieldNames]
      simpa only [shieldNames, List.length_range', ← Nat.add_assoc] using
        prefix_gap (R := paddingNames k e) hzero hd
    exact (List.countP_le_length.trans hlen).trans_lt (by omega)
  have endpoint {v : ℕ} (hv' : v < n) (hvq : a = v ∨ b = v) (hnt : v ∉ t) :
      v ∈ losers := by
    apply loses (by omega)
    have hvlt : v < 2 * n + 5 := by omega
    have hgap : padding k e + 1 ≤ gap (V.getD v []) d := by
      rw [election_getD k n ends hvlt, voter, ite_eq_left hv']
      have hmem : d ∈ (edgeNames e).filter (incident ends v) := by
        refine List.mem_filter.2 ⟨hd, incident_iff.2 ?_⟩
        have he : d - 1 = q := by simp [d]
        rw [he, List.getD_eq_getElem _ _ hq]
        exact hvq
      simpa [front, paddingNames] using
        prefix_gap (R := back k ends v) (not_mem_front_zero k ends v) hmem
    have hcount : S.countP (fun s => s.1 == v) < padding k e + 1 := by
      by_contra! hc
      exact hnt (Finset.mem_filter.2 ⟨Finset.mem_range.2 hv', hc⟩)
    exact hcount.trans_le hgap
  by_contra! hf
  have haL := endpoint ha (Or.inl rfl) hf.1
  have hbL := endpoint hb' (Or.inr rfl) hf.2
  have hdisj : Disjoint ({a, b} : Finset ℕ) (Finset.Ico (n + 4) (2 * n + 5)) := by
    apply Finset.disjoint_left.2
    intro v hv'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with rfl | rfl <;> simp only [Finset.mem_Ico, not_and] <;> omega
  have hsub : ({a, b} : Finset ℕ) ∪ Finset.Ico (n + 4) (2 * n + 5) ⊆ losers := by
    apply Finset.union_subset ?_ balance
    intro v hv'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with rfl | rfl
    · exact haL
    · exact hbL
  have hf' := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ico] at hf'
  simp [heab] at hf'
  omega

private def promotions (L : ℕ → List ℕ) (t : List ℕ) : List (ℕ × ℕ) :=
  t.flatMap (fun v => promote v (L v).length)

private theorem promoted_votes (L R : ℕ → List ℕ) {t : List ℕ} (ht : t.Nodup)
    (V : List (List ℕ)) (hV : ∀ i ∈ t, i < V.length ∧ V.getD i [] = L i ++ 0 :: R i)
    (v : ℕ) (hv : v < V.length) :
    ((promotions L t).foldl applySwitch V).getD v [] =
      if v ∈ t then 0 :: (L v ++ R v) else V.getD v [] := by
  induction t generalizing V with
  | nil => simp [promotions]
  | cons i t ih =>
    obtain ⟨hi, hV_i⟩ := hV i (by simp)
    simp only [promotions, List.flatMap_cons, List.foldl_append]
    rw [promote_profile hi _ _ hV_i]
    have ht' := List.nodup_cons.1 ht
    have hrest (j : ℕ) (hj : j ∈ t) :
        j < (V.set i (0 :: (L i ++ R i))).length ∧
          (V.set i (0 :: (L i ++ R i))).getD j [] = L j ++ 0 :: R j := by
      obtain ⟨hj', he⟩ := hV j (List.mem_cons_of_mem _ hj)
      have hne : j ≠ i := fun h => ht'.1 (h ▸ hj)
      refine ⟨by simpa using hj', ?_⟩
      rw [getD_set_vote V i j _ hj', ite_eq_right hne, he]
    change ((promotions L t).foldl applySwitch _).getD v [] = _
    rw [ih ht'.2 _ hrest (by simpa using hv), getD_set_vote V i v _ hv]
    by_cases h : v = i
    · subst v
      simp [ht'.1]
    · simp [h]

private theorem feasible_of_covered (k n : ℕ) (ends : List (ℕ × ℕ))
    {t : Finset ℕ} (ht : t.card ≤ k) (hcov : Covers n ends t) :
    DodgsonScoreFeasible (election k n ends) := by
  classical
  let e := ends.length
  let V := (election k n ends).2.2.1
  let S := promotions (front k ends) t.toList
  let W := S.foldl applySwitch V
  have hV : V.length = 2 * n + 5 := by simp [V, election]
  have hf (v : ℕ) : (front k ends v).length ≤ padding k e + e := by
    have hl := List.length_filter_le (p := incident ends v) (l := edgeNames ends.length)
    change _ ≤ padding k ends.length + ends.length
    rw [front, List.length_append, paddingNames, List.length_range']
    have he : (edgeNames ends.length).length = ends.length := List.length_range'
    rw [he] at hl
    omega
  have hslen : S.length ≤ budget k e := by
    have hcount (l : List ℕ) : (promotions (front k ends) l).length ≤
        l.length * (padding k e + e) := by
      induction l with
      | nil => simp [promotions]
      | cons v l ih =>
        change (promote v (front k ends v).length ++ promotions (front k ends) l).length ≤
          (l.length + 1) * (padding k e + e)
        rw [List.length_append, Nat.add_mul, Nat.one_mul]
        have hp : (promote v (front k ends v).length).length = (front k ends v).length :=
          by simp [promote]
        have hv := hf v
        omega
    have hh := (hcount t.toList).trans (Nat.mul_le_mul_right (padding k e + e)
      (by simpa using ht))
    exact hh.trans (by simp [budget])
  have hs : ∀ s ∈ S, s.1 < V.length ∧ s.2 + 1 < candidateCount k e := by
    intro s hs
    obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 hs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    have hvl := hcov.1 v (by simpa using hv)
    have hpl : p < (front k ends v).length := by simpa using hp
    have := hf v
    unfold candidateCount
    omega
  have vg := gap_foldl (election_wellFormed k n ends).2.1 S (fun s hs' => (hs s hs').2)
  have hW : W.length = 2 * n + 5 := (vg 0 0).2.1.trans hV
  have hm : 0 < candidateCount k e := by unfold candidateCount; omega
  refine ⟨S, hslen, hs, (majority_losers hW hm (vg 0 0).1).2 ?_⟩
  intro d hd hdm
  let losers := (Finset.range W.length).filter fun v =>
    (W.getD v []).idxOf d ≤ (W.getD v []).idxOf 0
  have vote {v : ℕ} (hv : v < 2 * n + 5) :
      W.getD v [] = if v ∈ t then 0 :: (front k ends v ++ back k ends v)
        else voter k n ends v := by
    have hw (i : ℕ) (hi : i ∈ t.toList) :
        i < V.length ∧ V.getD i [] = front k ends i ++ 0 :: back k ends i := by
      have hin := hcov.1 i (by simpa using hi)
      exact ⟨by omega, (election_getD k n ends (by omega)).trans (ite_eq_left hin)⟩
    have hh := promoted_votes (front k ends) (back k ends) (Finset.nodup_toList _) V hw v
      (by omega)
    have he : V.getD v [] = voter k n ends v := election_getD k n ends hv
    rw [he] at hh
    simpa only [Finset.mem_toList] using hh
  have misses {v : ℕ} (hv : v ∈ losers) :
      v < 2 * n + 5 ∧ v ∉ t ∧
        (v < n → d ∈ front k ends v) ∧ (n ≤ v → n + 4 ≤ v) := by
    obtain ⟨hl, hr⟩ := Finset.mem_filter.1 hv
    have hlt : v < 2 * n + 5 := hW ▸ Finset.mem_range.1 hl
    rw [vote hlt] at hr
    have noFirst (r : List ℕ) : ¬ (0 :: r).idxOf d ≤ (0 :: r).idxOf 0 := by
      rw [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hd.ne')]
      omega
    have hnot : v ∉ t := fun h => noFirst _ (by simpa [h] using hr)
    rw [ite_eq_right hnot] at hr
    refine ⟨hlt, hnot, fun hn => ?_, fun hn => ?_⟩
    · by_contra hfront
      rw [voter, ite_eq_left hn] at hr
      exact (Nat.not_lt_of_ge hr) (rank_beats (not_mem_front_zero k ends v) hd.ne' hfront)
    · by_contra! he
      rw [voter, ite_eq_right (by omega), ite_eq_left he, List.range_eq_range'] at hr
      obtain ⟨m, heq⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      change (List.range' 0 (candidateCount k e)).idxOf d ≤ _ at hr
      rw [heq] at hr
      exact noFirst _ hr
  let balance := Finset.Ico (n + 4) (2 * n + 5)
  have hbal : balance.card = n + 1 := by simp [balance, Nat.card_Ico]; omega
  change losers.card ≤ n + 2
  by_cases hde : d ≤ e
  · have hq : d - 1 < ends.length := by omega
    have hmem {v : ℕ} (hv : v ∈ losers) (hn : v < n) :
        ends[d - 1].1 = v ∨ ends[d - 1].2 = v := by
      have hh := (misses hv).2.2.1 hn
      simp only [front, List.mem_append, List.mem_filter, mem_paddingNames] at hh
      rcases hh with ⟨-, h⟩ | h
      · rw [incident_iff, List.getD_eq_getElem _ _ hq] at h
        exact h
      · omega
    have bound (z : ℕ) (hz : ∀ v ∈ losers, v < n → v = z) : losers.card ≤ n + 2 := by
      have hsub : losers ⊆ insert z balance := by
        intro v hv
        by_cases hn : v < n
        · simp [hz v hv hn]
        · exact Finset.mem_insert_of_mem
            (Finset.mem_Ico.2 ⟨(misses hv).2.2.2 (by omega), (misses hv).1⟩)
      have hl := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      omega
    rcases hcov.2 (d - 1) hq with ht₁ | ht₂
    · refine bound ends[d - 1].2 fun v hv hn => ?_
      rcases hmem hv hn with he | he
      · exact False.elim ((misses hv).2.1 (he ▸ ht₁))
      · exact he.symm
    · refine bound ends[d - 1].1 fun v hv hn => ?_
      rcases hmem hv hn with he | he
      · exact he.symm
      · exact False.elim ((misses hv).2.1 (he ▸ ht₂))
  · by_cases hpad : d < 1 + e + padding k e
    · have hsub : losers ⊆ Finset.range n := by
        intro v hv
        refine Finset.mem_range.2 (by_contra fun hn => ?_)
        have hl := misses hv
        have hbl := hl.2.2.2 (le_of_not_gt hn)
        have hlt := hl.1
        have hr := (Finset.mem_filter.1 hv).2
        rw [vote hlt, ite_eq_right hl.2.1, voter, ite_eq_right hn, ite_eq_right (by omega)] at hr
        have hzero : 0 ∉ edgeNames e ++ shieldNames k e := by
          simp [mem_edgeNames, mem_shieldNames]
        have hnmem : d ∉ edgeNames e ++ shieldNames k e := by
          simp [mem_edgeNames, mem_shieldNames, hde]
          omega
        exact (Nat.not_lt_of_ge hr) (rank_beats hzero hd.ne' hnmem)
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : losers ⊆ balance := by
        intro v hv
        have hl := misses hv
        refine Finset.mem_Ico.2 ⟨hl.2.2.2 ?_, hl.1⟩
        by_contra! hn
        have hm := hl.2.2.1 hn
        simp only [front, List.mem_append, List.mem_filter, mem_edgeNames, mem_paddingNames] at hm
        change ¬ d < 1 + ends.length + padding k ends.length at hpad
        omega
      exact (Finset.card_le_card hsub).trans (by rw [hbal]; omega)

open Cslib.Complexity.DensestKSubgraph.Internal (markedEdges)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect (cliqueToDensest edgesOfBits)

private theorem edge_mem {n : ℕ} {bits : List Bool} (h : bits.length = (pairs n).length)
    (a b : ℕ) :
    (a, b) ∈ edgesOfBits n bits ↔ a < b ∧ b < n ∧ adjBits n bits a b = true := by
  have keys : ((pairs n).zip bits).map Prod.fst = pairs n := List.map_fst_zip (by omega)
  have entry : ∀ p z, (p, z) ∈ (pairs n).zip bits → adjBits n bits p.1 p.2 = z := by
    intro p z hp
    have hlt := (mem_pairs.1 (List.of_mem_zip hp).1).1
    simp [adjBits, min_eq_left hlt.le, max_eq_right hlt.le,
      KGVerify.lookup_of_mem (by rw [keys]; exact Karp.pairs_nodup n) hp]
  simp only [edgesOfBits, markedEdges, List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, z⟩, hm, he⟩
    have hz : z = true := by cases z <;> simp_all
    have hp : p = (a, b) := by simpa [hz] using he
    subst p
    obtain ⟨ha, hb⟩ := mem_pairs.1 (List.of_mem_zip hm).1
    exact ⟨ha, hb, (entry _ _ hm).trans hz⟩
  · rintro ⟨ha, hb, hadj⟩
    have hm : (a, b) ∈ ((pairs n).zip bits).map Prod.fst := by
      rw [keys]
      exact mem_pairs.2 ⟨ha, hb⟩
    obtain ⟨⟨p, z⟩, hp, he⟩ := List.mem_map.1 hm
    change p = (a, b) at he
    subst p
    have hz := (entry (a, b) z hp).symm.trans hadj
    exact ⟨((a, b), z), hp, by simp [hz]⟩

private theorem cover_iff {n k : ℕ} {bits : List Bool}
    (hl : bits.length = (pairs n).length) (hk : k ≤ n) :
    vertexCoverDec (encodeKG k n bits) = true ↔
      DodgsonScoreFeasible (election k n (edgesOfBits n bits)) := by
  classical
  rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hl]
  let ends := edgesOfBits n bits
  have hbnd : ∀ p ∈ ends, p.1 < p.2 ∧ p.2 < n := by
    rintro ⟨a, b⟩ hp
    exact ⟨((edge_mem hl a b).1 hp).1, ((edge_mem hl a b).1 hp).2.1⟩
  constructor
  · rintro ⟨s, hsc, hs⟩
    apply feasible_of_covered k n ends (t := s.image Fin.val)
    · simp [Finset.card_image_of_injective _ Fin.val_injective, hsc]
    · refine ⟨?_, ?_⟩
      · rintro _ hi
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hi
        exact i.isLt
      · intro q hq
        obtain ⟨ha, hb, hbit⟩ := (edge_mem hl ends[q].1 ends[q].2).1 (List.getElem_mem hq)
        let a : Fin n := ⟨ends[q].1, ha.trans hb⟩
        let b : Fin n := ⟨ends[q].2, hb⟩
        have hadj : (toGraph n bits).Adj a b :=
          ⟨fun he => ha.ne (congrArg Fin.val he), hbit⟩
        exact (hs hadj).imp (fun ha' => Finset.mem_image.2 ⟨a, ha', rfl⟩)
          (fun hb' => Finset.mem_image.2 ⟨b, hb', rfl⟩)
  · intro hf
    obtain ⟨t, ht, hcov⟩ := covered_of_feasible k n ends hbnd hf
    let s := (Finset.univ : Finset (Fin n)).filter fun i => i.val ∈ t
    have hs (i : Fin n) : i ∈ s ↔ i.val ∈ t := by simp [s]
    have hst : s.image Fin.val = t := by
      ext i
      constructor
      · rintro hi
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
        exact (hs j).1 hj
      · intro hi
        exact Finset.mem_image.2 ⟨⟨i, hcov.1 i hi⟩, (hs _).2 hi, rfl⟩
    have hsize : s.card ≤ k := by
      simpa [← hst, Finset.card_image_of_injective _ Fin.val_injective] using ht
    obtain ⟨s', hss', hs'⟩ := Finset.exists_superset_card_eq hsize (by simpa using hk)
    refine ⟨s', hs', fun {i j} hj => ?_⟩
    have hne : i.val ≠ j.val := fun h => hj.1 (Fin.ext h)
    have edge {i j : Fin n} (hij : i.val < j.val) (h : (toGraph n bits).Adj i j) :
        i ∈ s' ∨ j ∈ s' := by
      have hm := (edge_mem hl i.val j.val).2 ⟨hij, j.isLt, h.2⟩
      obtain ⟨q, hq, he⟩ := List.mem_iff_getElem.1 hm
      have hv := hcov.2 q hq
      rw [he] at hv
      exact hv.imp (fun hi => hss' ((hs i).2 hi)) (fun hj' => hss' ((hs j).2 hj'))
    rcases lt_or_gt_of_ne hne with h | h
    · exact edge h hj
    · exact (edge h hj.symm).symm

/-! ### Polynomial-time serialization -/

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyLengthLe polySize)
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Computability (decodeNat encodeNat)

private abbrev Word := List Bool

private theorem polyId : IsPolyTime (id : Word → Word) :=
  isPolyTime_dup.comp Cslib.Complexity.isPolyTime_fst

private def limitGrowth (f : Word → Word) (w : Word) : Word :=
  if (f w).length ≤ w.length then f w else w

private theorem polyLimitGrowth {f : Word → Word} (hf : IsPolyTime f) :
    IsPolyTime (limitGrowth f) := by
  have h := (polyPair polyId hf).comp polyLengthLe
  unfold limitGrowth
  simpa only [Function.comp_def, id_eq, decide_eq_true_eq] using polyIte h hf polyId

private theorem limitGrowth_length (f : Word → Word) (s : Word) :
    (bitEncode (limitGrowth f s)).length ≤ (bitEncode s).length + 0 := by
  simp only [length_bitEncode_bits, limitGrowth, Nat.add_zero]
  split <;> omega

private def dropPass (s : Word) : Word :=
  if (firstFrame s).isEmpty then s else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem polyDrop {a b : Word → Word} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun w => (b w).drop (a w).length) := by
  have hp : IsPolyTime dropPass :=
    polyIte (polyFirstFrame.comp polyIsEmpty) polyId
      (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  let step := limitGrowth dropPass
  have hloop := IsPolyTime.iterate (polyLimitGrowth hp) 0 (limitGrowth_length dropPass)
  have hspec (c w : Word) (fuel : ℕ) (hle : c.length ≤ fuel) :
      step^[fuel] (delimit c ++ w) = delimit [] ++ w.drop c.length := by
    induction c generalizing w fuel with
    | nil =>
      have he : step (delimit [] ++ w) = delimit [] ++ w := by simp [step, limitGrowth, dropPass]
      simpa using Function.iterate_fixed he fuel
    | cons b c ih =>
      cases fuel with
      | zero => simp at hle
      | succ fuel =>
        have hs : step (delimit (b :: c) ++ w) = delimit c ++ w.tail := by
          have hw : w.tail.length ≤ w.length := by cases w <;> simp
          simp only [step, limitGrowth, dropPass, firstFrame_delimit, afterFrame_delimit,
            List.isEmpty_cons, Bool.false_eq_true, ite_false, List.tail_cons, List.length_append,
            length_delimit, List.length_cons]
          exact ite_eq_left (by omega)
        rw [Function.iterate_succ_apply, hs, ih _ _ (by simpa using hle)]
        cases w <;> simp
  convert ((polyPack ha hb).comp hloop).comp polyAfterFrame using 2 with w
  simp only [Function.comp_apply, length_bitEncode_bits]
  rw [hspec _ _ _ (by simp [length_delimit]; omega), afterFrame_delimit]

-- Each step prepends one row and spends one reserved bit per emitted bit. As the reservation
-- is framed, spending these bits frees at least as much space as the row occupies.
private def loopPass (body : Word → Word) (s : Word) : Word :=
  let input := firstFrame (afterFrame s)
  let remaining := firstFrame input
  if remaining.isEmpty then s
  else
    let next := delimit remaining.tail ++ afterFrame input
    let out := body next
    delimit ((firstFrame s).drop out.length) ++
      (delimit next ++ (out ++ afterFrame (afterFrame s)))

private theorem polyLoopPass {body : Word → Word} (hb : IsPolyTime body) :
    IsPolyTime (loopPass body) := by
  have hin := polyAfterFrame.comp polyFirstFrame
  have hrem := hin.comp polyFirstFrame
  have hnext := polyPack (hrem.comp polyTail) (hin.comp polyAfterFrame)
  have hout := hnext.comp hb
  exact polyIte (hrem.comp polyIsEmpty) polyId (polyPack (polyDrop hout polyFirstFrame)
    (polyPack hnext (polyAppend hout (polyAfterFrame.comp polyAfterFrame))))

private theorem loop_run (body : Word → Word) (q : Polynomial ℕ)
    (hq : ∀ w, (body w).length ≤ q.eval w.length) (ctx : Word) (Q : ℕ)
    (i fuel room : ℕ) (acc : Word) (hf : i ≤ fuel) (hr : i * Q ≤ room)
    (hQ : q.eval (2 * i + 1 + ctx.length) ≤ Q) :
    ∃ r, (limitGrowth (loopPass body))^[fuel]
        (delimit (List.replicate room false) ++
          (delimit (delimit (List.replicate i false) ++ ctx) ++ acc)) =
      delimit (List.replicate r false) ++ (delimit (delimit [] ++ ctx) ++
        ((List.range i).flatMap (fun j => body (delimit (List.replicate j false) ++ ctx)) ++
          acc)) := by
  induction i generalizing fuel room acc with
  | zero =>
    refine ⟨room, ?_⟩
    have hfix : limitGrowth (loopPass body)
        (delimit (List.replicate room false) ++ (delimit (delimit [] ++ ctx) ++ acc)) =
        delimit (List.replicate room false) ++ (delimit (delimit [] ++ ctx) ++ acc) := by
      simp [limitGrowth, loopPass]
    simpa using Function.iterate_fixed hfix fuel
  | succ i ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [Nat.succ_mul] at hr
      let next := delimit (List.replicate i false) ++ ctx
      let out := body next
      have hQi : q.eval (2 * i + 1 + ctx.length) ≤ Q :=
        (TM2Composition.eval_mono q (by omega)).trans hQ
      have hout : out.length ≤ Q := by
        apply (hq next).trans
        simpa [next, length_delimit] using hQi
      have hroom : i * Q ≤ room - out.length := by omega
      have hstep : limitGrowth (loopPass body)
          (delimit (List.replicate room false) ++
            (delimit (delimit (List.replicate (i + 1) false) ++ ctx) ++ acc)) =
          delimit (List.replicate (room - out.length) false) ++ (delimit next ++ (out ++ acc)) := by
        have hp : loopPass body
            (delimit (List.replicate room false) ++
              (delimit (delimit (List.replicate (i + 1) false) ++ ctx) ++ acc)) =
            delimit (List.replicate (room - out.length) false) ++
              (delimit next ++ (out ++ acc)) := by
          simp [loopPass, next, out, List.replicate_succ, List.drop_replicate]
        rw [limitGrowth, hp]
        apply ite_eq_left
        have hlen : next.length = 2 * i + 1 + ctx.length := by simp [next, length_delimit]
        simp only [List.length_append, length_delimit, List.length_replicate, hlen]
        have hle : out.length ≤ room := by omega
        omega
      rw [Function.iterate_succ_apply, hstep]
      obtain ⟨r, he⟩ := ih fuel (room - out.length) (out ++ acc) (by omega) hroom hQi
      refine ⟨r, ?_⟩
      rw [he]
      simp [List.range_succ, next, out, List.flatMap_append, List.append_assoc]

private theorem polyEnumerate {c a : Word → Word} (hc : IsPolyTime c) (ha : IsPolyTime a)
    {f : Word → ℕ → Word}
    (hf : IsPolyTime fun w => f (afterFrame w) (firstFrame w).length) :
    IsPolyTime fun w => (List.range (a w).length).flatMap (f (c w)) := by
  let body := fun w => f (afterFrame w) (firstFrame w).length
  obtain ⟨q, hq⟩ := IsPolyTime.length_bound hf
  let input := fun w => delimit (List.replicate (a w).length false) ++ c w
  have hcount : IsPolyTime (fun w => List.replicate (a w).length false) := by
    simpa only [Function.comp_def, Polynomial.eval_X] using ha.comp (polySize Polynomial.X)
  have hi : IsPolyTime input := polyPack hcount hc
  let step := limitGrowth (loopPass body)
  let ini := fun w =>
    delimit (List.replicate ((input w).length * q.eval (input w).length) false) ++
      (delimit (input w) ++ [])
  have hroom : IsPolyTime (fun w => List.replicate ((input w).length * q.eval (input w).length)
      false) := by
    have hsize := hi.comp (polySize (Polynomial.X * q))
    change IsPolyTime (fun w => List.replicate ((Polynomial.X * q).eval (input w).length)
      false) at hsize
    simpa only [Polynomial.eval_mul, Polynomial.eval_X] using hsize
  have hinit : IsPolyTime ini := polyPack hroom (polyPack hi (polyConst []))
  have hr := IsPolyTime.iterate (polyLimitGrowth (polyLoopPass hf)) 0
    (limitGrowth_length (loopPass body))
  convert (hinit.comp hr).comp (polyAfterFrame.comp polyAfterFrame) using 2 with w
  have hlen : (input w).length = 2 * (a w).length + 1 + (c w).length := by
    simp [input, length_delimit]
  have hnum : (a w).length ≤ (input w).length := by omega
  have hfuel : (a w).length ≤ (bitEncode (ini w)).length + 1 := by
    simp only [ini, length_bitEncode_bits, List.length_append, length_delimit]
    omega
  obtain ⟨r, he⟩ := loop_run body q hq (c w) (q.eval (input w).length) (a w).length
    ((bitEncode (ini w)).length + 1) ((input w).length * q.eval (input w).length) []
    hfuel (Nat.mul_le_mul_right _ hnum) (by rw [hlen])
  change _ = afterFrame (afterFrame (step^[((bitEncode (ini w)).length + 1)] (ini w)))
  rw [he]
  simp [body]

private theorem polyBinaryLength : IsPolyTime (fun w : Word => encodeNat w.length) := by
  exact Host.isPolyTime_reduction (c := UnaryNat.component false) (cX := .A) (cO := .O)
    (gX := fun _ => EmitSS.U) (start := .emit .hv) (done := .done) (Equiv.refl Bool) _
    (Polynomial.C 710 * Polynomial.X + Polynomial.C 306) rfl fun w => by
      let stores := Function.update (fun k : EmitSS.K => ([] : List (EmitSS.Γ k))) .A
        (w.map fun _ => EmitSS.U)
      obtain ⟨flag, result, run, output, -⟩ := UnaryNat.run_raw w.length [] false stores
        (by simp [stores, TM2Program.cnt]) (by simp [stores]) (by simp [stores]) (by simp [stores])
        (by simp [stores])
      exact ⟨flag, result, by simpa [stores] using run, by simpa using output⟩

private def UnaryLength (f : Word → ℕ) : Prop := IsPolyTime (fun w => List.replicate (f w) false)

private theorem polyWordLength {f : Word → Word} (hf : IsPolyTime f) :
    UnaryLength (fun x => (f x).length) := by
  unfold UnaryLength
  simpa only [Function.comp_def, Polynomial.eval_X] using hf.comp (polySize Polynomial.X)

private theorem UnaryLength.add {a b : Word → ℕ} (ha : UnaryLength a) (hb : UnaryLength b) :
    UnaryLength fun w => a w + b w := by
  simpa only [UnaryLength, List.replicate_add] using polyAppend ha hb

private theorem UnaryLength.mul {a b : Word → ℕ} (ha : UnaryLength a) (hb : UnaryLength b) :
    UnaryLength fun w => a w * b w := by
  have h := polyEnumerate polyId ha (f := fun w _ => List.replicate (b w) false)
    (polyAfterFrame.comp hb)
  have he (w : Word) (m : ℕ) :
      (List.range m).flatMap (fun _ => List.replicate (b w) false) =
        List.replicate (m * b w) false := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih, Nat.succ_mul,
        List.replicate_add]
  unfold UnaryLength
  simpa only [List.length_replicate, id_eq, he] using h

private theorem UnaryLength.binary {a : Word → ℕ} (ha : UnaryLength a) :
    IsPolyTime (fun w => encodeNat (a w)) :=
  by simpa only [Function.comp_def, List.length_replicate] using ha.comp polyBinaryLength

private theorem UnaryLength.const (n : ℕ) : UnaryLength (fun _ => n) := polyConst _

private def numberField (head : Bool) : Word → Word :=
  scan (fun q b => (q && b, if (if head then q && b else !q) then [b] else []))
    (fun _ => []) true

private theorem polyNumberField (head : Bool) : IsPolyTime (numberField head) := polyScan _ _ _

private theorem numberField_spec (head : Bool) (n : ℕ) (w : Word) :
    numberField head (List.replicate n true ++ false :: w) =
      if head then List.replicate n true else w := by
  have tail (z : Word) :
      scan (fun q b => (q && b, if (if head then q && b else !q) then [b] else []))
        (fun _ => []) false z = if head then [] else z := by
    induction z with
    | nil => cases head <;> rfl
    | cons b z ih =>
      cases head
      · exact congrArg (List.cons b) ih
      · exact ih
  induction n with
  | zero => simpa [numberField, scan] using tail w
  | succ n ih =>
    cases head <;> simp [List.replicate_succ, numberField, scan] at ih ⊢ <;> simp [ih]

private def sourceK (w : Word) : ℕ := (numberField true w).length

private def sourceN (w : Word) : ℕ := (numberField true (numberField false w)).length

private def sourceEdges (w : Word) : Word := firstFrame (afterFrame (cliqueToDensest w))

private def sourceE (w : Word) : ℕ := (marks [false] (sourceEdges w)).length

private theorem unaryK : UnaryLength sourceK := polyWordLength (polyNumberField true)

private theorem unaryN : UnaryLength sourceN :=
  polyWordLength ((polyNumberField false).comp (polyNumberField true))

private theorem polySourceEdges : IsPolyTime sourceEdges :=
  (DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest.comp polyAfterFrame).comp
    polyFirstFrame

private theorem unaryE : UnaryLength sourceE := polyWordLength (polySourceEdges.comp (polyBlocks
  [] (fun _ => []) (fun _ => [false])))

private theorem source_spec (k n : ℕ) (bits : Word) (h : bits.length = (pairs n).length) :
    let w := encodeKG k n bits
    sourceK w = k ∧ sourceN w = n ∧
      sourceEdges w = bitEncode (edgesOfBits n bits) ∧ sourceE w = (edgesOfBits n bits).length := by
  have he : sourceEdges (encodeKG k n bits) = bitEncode (edgesOfBits n bits) := by
    unfold sourceEdges
    rw [cliqueToDensest, decodeKG_encodeKG]
    dsimp only
    rw [ite_eq_left h]
    change firstFrame (afterFrame (delimit (encodeNat n) ++
      (delimit (bitEncode (edgesOfBits n bits)) ++
        (delimit (encodeNat k) ++ encodeNat (k.choose 2))))) = _
    rw [afterFrame_delimit, firstFrame_delimit]
  have hl (es : List (ℕ × ℕ)) : (marks [false] (bitEncode es)).length = es.length := by
    change (marks [false] (((es.map bitEncode).map delimit).flatten)).length = es.length
    rw [marks_frames]
    simp
  exact ⟨by simp [sourceK, encodeKG, numberField_spec],
    by simp [sourceN, encodeKG, numberField_spec], he, by rw [sourceE, he, hl]⟩

private theorem polyEncodeRange {a b : Word → ℕ} (ha : UnaryLength a) (hb : UnaryLength b) :
    IsPolyTime (fun w => bitEncode (List.range' (a w) (b w))) := by
  have hc := ha.binary
  have hn := polyFirstFrame.comp polyBinaryLength
  have hf := (polyEncodeAdd (polyAfterFrame.comp hc) hn).comp polyDelimit
  have hcomp :
      IsPolyTime (fun s => delimit (encodeNat (a (afterFrame s) + (firstFrame s).length))) := by
    simpa only [Function.comp_def, Computability.decode_encodeNat] using hf
  have hr := polyEnumerate polyId hb
    (f := fun s j => delimit (encodeNat (a s + j))) hcomp
  convert hr using 2 with w
  rw [bitEncode_eq_flatMap, List.range'_eq_map_range, List.flatMap_map, List.length_replicate]
  simp [Nat.add_comm]

private def rawIncident (es : Word) (v q : ℕ) : Bool :=
  let row := frameAt (encodeNat q) es
  (decodeNat (firstFrame row) == v) || (decodeNat (afterFrame row) == v)

private theorem polyRawIncident {es : Word → Word} {v q : Word → ℕ}
    (hes : IsPolyTime es) (hv : UnaryLength v) (hq : UnaryLength q) :
    IsPolyTime (fun w => rawIncident (es w) (v w) (q w)) := by
  have hr := polyFrameAt hq.binary hes
  have ha := polyNatEq (hr.comp polyFirstFrame) hv.binary
  have hb := polyNatEq (hr.comp polyAfterFrame) hv.binary
  have h : IsPolyTime (fun w =>
      (decide (decodeNat (firstFrame (frameAt (encodeNat (q w)) (es w))) = v w)) ||
      decide (decodeNat (afterFrame (frameAt (encodeNat (q w)) (es w))) = v w)) := by
    simpa only [Function.comp_def, Computability.decode_encodeNat] using
      IsPolyTime.combine Bool.or ha hb
  simpa only [rawIncident, beq_eq_decide] using h

private theorem rawIncident_spec (es : List (ℕ × ℕ)) (v q : ℕ) (h : q < es.length) :
    rawIncident (bitEncode es) v q = incident es v (q + 1) := by
  obtain ⟨ha, hb⟩ := decode_pair_fields (frameAt_decode (j := encodeNat q)
    (bitDecode_bitEncode es) (by simpa using h))
  simp only [Computability.decode_encodeNat] at ha hb
  change some (decodeNat _) = some _ at ha hb
  unfold rawIncident incident
  dsimp only
  rw [Option.some.inj ha, Option.some.inj hb, Nat.add_sub_cancel, List.getD_eq_getElem _ _ h]
  rfl

private def emitEdges (above : Bool) (es : Word) (v : ℕ) : Word :=
  (List.range (marks [false] es).length).flatMap fun q =>
    if rawIncident es v q = above then delimit (encodeNat (q + 1)) else []

private theorem polyEmitEdges (above : Bool) {es : Word → Word} {v : Word → ℕ}
    (hes : IsPolyTime es) (hv : UnaryLength v) :
    IsPolyTime (fun w => emitEdges above (es w) (v w)) := by
  let ctx := fun w => delimit (es w) ++ List.replicate (v w) false
  have hctx : IsPolyTime ctx := polyPack hes hv
  have hidx := polyWordLength polyFirstFrame
  have hvertex := polyWordLength (polyAfterFrame.comp polyAfterFrame)
  have hr := polyRawIncident (polyAfterFrame.comp polyFirstFrame) hvertex hidx
  have hc : IsPolyTime (fun w =>
      if rawIncident (firstFrame (afterFrame w)) (afterFrame (afterFrame w)).length
          (firstFrame w).length = above
      then delimit (encodeNat ((firstFrame w).length + 1)) else []) := by
    have hn := (polyEncodeAdd hidx.binary (polyConst (encodeNat 1))).comp polyDelimit
    have hout : IsPolyTime (fun w => delimit (encodeNat ((firstFrame w).length + 1))) := by
      simpa only [Function.comp_def, Computability.decode_encodeNat] using hn
    cases above
    · simpa only [Bool.not_eq_true', Function.comp_def] using
        polyIte (polyNotB hr) hout (polyConst [])
    · exact polyIte hr hout (polyConst [])
  have hrun := polyEnumerate hctx (hes.comp (polyBlocks [] (fun _ => []) (fun _ => [false])))
    (f := fun c q => if rawIncident (firstFrame c) (afterFrame c).length q = above
      then delimit (encodeNat (q + 1)) else []) hc
  convert hrun using 2 with w
  simp [emitEdges, ctx, marks]

private theorem emitEdges_spec (above : Bool) (es : List (ℕ × ℕ)) (v : ℕ) :
    emitEdges above (bitEncode es) v =
      bitEncode ((edgeNames es.length).filter fun d => incident es v d == above) := by
  have hlen : (marks [false] (bitEncode es)).length = es.length := by
    change (marks [false] (((es.map bitEncode).map delimit).flatten)).length = es.length
    rw [marks_frames]
    simp
  rw [emitEdges, hlen, bitEncode_eq_flatMap ((edgeNames es.length).filter _), edgeNames,
    List.range'_eq_map_range]
  have go (qs : List ℕ) (hqs : ∀ q ∈ qs, q < es.length) :
      (qs.flatMap fun q => if rawIncident (bitEncode es) v q = above
        then delimit (encodeNat (q + 1)) else []) =
      (((qs.map fun q => 1 + q).filter fun d => incident es v d == above).flatMap
        fun d => delimit (bitEncode d)) := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      have hq := hqs q (by simp)
      specialize ih (fun j hj => hqs j (by simp [hj]))
      rw [List.flatMap_cons, rawIncident_spec es v q hq, List.map_cons]
      by_cases hi : incident es v (q + 1) = above
      · simp [Nat.add_comm 1 q, hi, ih]
      · simp [Nat.add_comm 1 q, hi, ih]
  simpa [Nat.add_comm 1] using go (List.range es.length)
    (fun q hq => List.mem_range.1 hq)

private theorem unaryPadding : UnaryLength (fun w => padding (sourceK w) (sourceE w)) :=
  (unaryK.add (UnaryLength.const 1)).mul (unaryE.add (UnaryLength.const 1))

private theorem unaryBudget : UnaryLength (fun w => budget (sourceK w) (sourceE w)) :=
  (unaryK.mul (unaryPadding.add unaryE)).add (UnaryLength.const 1)

private theorem unaryCandidates : UnaryLength (fun w => candidateCount (sourceK w) (sourceE w)) :=
  (((UnaryLength.const 1).add unaryE).add unaryPadding).add (unaryBudget.add (UnaryLength.const 1))

private def emitBallot (w : Word) (v : ℕ) : Word :=
  let k := sourceK w
  let n := sourceN w
  let e := sourceE w
  let es := sourceEdges w
  if v < n then emitEdges true es v ++ (bitEncode (paddingNames k e) ++
    (delimit (encodeNat 0) ++ (emitEdges false es v ++ bitEncode (shieldNames k e))))
  else if v < n + 4 then bitEncode (List.range (candidateCount k e))
  else bitEncode (edgeNames e) ++ (bitEncode (shieldNames k e) ++
    (delimit (encodeNat 0) ++ bitEncode (paddingNames k e)))

private theorem polyBallot :
    IsPolyTime (fun w => emitBallot (afterFrame w) (firstFrame w).length) := by
  have pull {f : Word → ℕ} (hf : UnaryLength f) : UnaryLength (fun w => f (afterFrame w)) :=
    polyAfterFrame.comp hf
  have hv := polyWordLength polyFirstFrame
  have hen := polyAfterFrame.comp polySourceEdges
  have hp := polyAfterFrame.comp (polyEncodeRange ((UnaryLength.const 1).add unaryE) unaryPadding)
  have hs := polyAfterFrame.comp (polyEncodeRange (((UnaryLength.const 1).add unaryE).add
    unaryPadding) (unaryBudget.add (UnaryLength.const 1)))
  have hnames := polyAfterFrame.comp (polyEncodeRange (UnaryLength.const 1) unaryE)
  have hfull := polyAfterFrame.comp (polyEncodeRange (UnaryLength.const 0) unaryCandidates)
  have hn := polyNatLt hv.binary (pull unaryN).binary
  have hn4 := polyNatLt hv.binary (pull (unaryN.add (UnaryLength.const 4))).binary
  have part1 := polyAppend (polyEmitEdges true hen hv) (polyAppend hp
    (polyAppend (polyConst (delimit (encodeNat 0))) (polyAppend (polyEmitEdges false hen hv) hs)))
  have part3 := polyAppend hnames
    (polyAppend hs (polyAppend (polyConst (delimit (encodeNat 0))) hp))
  simpa only [emitBallot, Function.comp_def, Computability.decode_encodeNat, decide_eq_true_eq,
    paddingNames, shieldNames, edgeNames, ← List.range_eq_range'] using
    polyIte hn part1 (polyIte hn4 hfull part3)

private theorem emitBallot_spec {w : Word} {k n : ℕ} {es : List (ℕ × ℕ)} {v : ℕ}
    (hk : sourceK w = k) (hn : sourceN w = n) (he : sourceE w = es.length)
    (hs : sourceEdges w = bitEncode es) :
    emitBallot w v = bitEncode (voter k n es v) := by
  unfold emitBallot voter
  simp only [hk, hn, he, hs]
  split
  · rw [emitEdges_spec, emitEdges_spec]
    simp [front, back, bitEncode_eq_flatMap, List.flatMap_append, List.append_assoc]
  · split
    · rfl
    · simp [bitEncode_eq_flatMap, List.flatMap_append, List.append_assoc]

private def emitElection (w : Word) : Word :=
  let k := sourceK w
  let n := sourceN w
  let e := sourceE w
  delimit (encodeNat (candidateCount k e)) ++ (delimit (encodeNat 0) ++
    (delimit ((List.range (2 * n + 5)).flatMap fun i => delimit (emitBallot w i)) ++
      encodeNat (budget k e)))

private theorem polyEmitElection : IsPolyTime emitElection := by
  have hn : UnaryLength (fun w => 2 * sourceN w + 5) :=
    ((UnaryLength.const 2).mul unaryN).add (UnaryLength.const 5)
  have hV := polyEnumerate polyId hn
    (f := fun w i => delimit (emitBallot w i)) (polyBallot.comp polyDelimit)
  have hlist : IsPolyTime
      (fun w => (List.range (2 * sourceN w + 5)).flatMap fun i => delimit (emitBallot w i)) := by
    simpa only [List.length_replicate, id_eq] using hV
  exact polyPack unaryCandidates.binary
    (polyPack (polyConst (encodeNat 0)) (polyPack hlist unaryBudget.binary))

private theorem emitElection_spec (k n : ℕ) (bits : Word) (h : bits.length = (pairs n).length) :
    emitElection (encodeKG k n bits) = bitEncode (election k n (edgesOfBits n bits)) := by
  obtain ⟨hk, hn, hs, he⟩ := source_spec k n bits h
  unfold emitElection election
  rw [hk, hn, he]
  have hl : ((List.range (2 * n + 5)).flatMap fun i =>
      delimit (emitBallot (encodeKG k n bits) i)) =
      bitEncode ((List.range (2 * n + 5)).map (voter k n (edgesOfBits n bits))) := by
    rw [bitEncode_eq_flatMap, List.flatMap_map]
    apply List.flatMap_congr
    intro i _
    exact congrArg delimit (emitBallot_spec hk hn he hs)
  dsimp only
  rw [hl]
  rfl

private def convertGraph (w : Word) : Word :=
  if (cliqueToDensest w).isEmpty then []
  else if sourceK w ≤ sourceN w then emitElection w else []

private theorem polyConvertGraph : IsPolyTime convertGraph := by
  have hk := (polyPair ((polyNumberField false).comp (polyNumberField true))
    (polyNumberField true)).comp polyLengthLe
  unfold convertGraph sourceK sourceN
  simpa only [Function.comp_def, decide_eq_true_eq] using
    polyIte (DensestKSubgraph.Internal.CliqueReduction.isPolyTime_cliqueToDensest.comp
      polyIsEmpty) (polyConst []) (polyIte hk polyEmitElection (polyConst []))

private theorem convertGraph_correct (w : Word) :
    vertexCoverDec w = dodgsonScoreDec (convertGraph w) := by
  have hf : dodgsonScoreDec [] = false := rfl
  cases hw : decodeKG w with
  | none =>
    rw [convertGraph, cliqueToDensest, hw]
    simpa [hf, vertexCoverDec] using (kgDec_of_decodeKG_eq_none (P := _) hw)
  | some z =>
    obtain ⟨k, n, bits⟩ := z
    obtain rfl := decodeKG_eq_some_iff.1 hw
    by_cases hl : bits.length = (pairs n).length
    · obtain ⟨hk, hn, -, -⟩ := source_spec k n bits hl
      have hne : (cliqueToDensest (encodeKG k n bits)).isEmpty = false := by
        rw [cliqueToDensest, decodeKG_encodeKG]
        dsimp only
        rw [ite_eq_left hl]
        change (delimit (encodeNat n) ++ _).isEmpty = false
        cases encodeNat n <;> rfl
      by_cases hsize : k ≤ n
      · have hout : convertGraph (encodeKG k n bits) =
            bitEncode (election k n (edgesOfBits n bits)) := by
          simp only [convertGraph, hne, Bool.false_eq_true, ite_false, hk, hn, hsize, ite_true]
          exact emitElection_spec k n bits hl
        rw [hout]
        apply Bool.eq_iff_iff.2
        rw [cover_iff hl hsize]
        simp only [dodgsonScoreDec, bitDecode_bitEncode, decide_eq_true_eq,
          election_wellFormed, true_and]
      · have hout : convertGraph (encodeKG k n bits) = [] := by
          simp only [convertGraph, hne, Bool.false_eq_true, ite_false, hk, hn, hsize]
        rw [hout, hf]
        apply Bool.eq_false_iff.2
        intro h
        rw [vertexCoverDec, kgDec_encodeKG_eq_true] at h
        obtain ⟨-, s, hsc, -⟩ := h
        exact hsize (by simpa [hsc] using Finset.card_le_univ s)
    · have hout : convertGraph (encodeKG k n bits) = [] := by
        simp [convertGraph, cliqueToDensest, hl]
      rw [hout, hf]
      apply Bool.eq_false_iff.2
      intro h
      rw [vertexCoverDec, kgDec_encodeKG_eq_true] at h
      exact hl h.1

/-- **SAT reduces to DODGSON SCORE.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Bartholdi, Tovey and Trick (1989); Hemaspaandra,
Hemaspaandra and Rothe (1997), Section 3. -/
public theorem satDec_polyManyOneRed_dodgsonScore :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec dodgsonScoreDec := by
  exact PolyManyOneRed.trans
    (vertexCoverDec_npHard _ SatVerifier.Machine.satDec_mem_NP)
    ⟨convertGraph, polyConvertGraph, convertGraph_correct⟩

end MetaMathlibExt.Complexity.NPComplete.DodgsonScore
