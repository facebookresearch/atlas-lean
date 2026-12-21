/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Logic.Relation
public import Mathlib.Order.Lattice.Nat
public import MathlibExt.NumberTheory.CommaSequence
public import MathlibExt.NumberTheory.Digits.CommaDangerFinal
public import MathlibExt.NumberTheory.Digits.CommaDangerIntervalCount
public import MathlibExt.NumberTheory.Digits.CommaNotReachShift
public import MathlibExt.NumberTheory.CommaSequenceCommaNotReachUncoveredCard

import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod

/-!
# Termination of comma sequences

`MetaMathlibExt.commaTerminating_iff_no_cycle` characterizes termination from all positive
starting values by the absence of directed cycles in the reduced comma graph.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

open Relation

variable {b d u k x y z : ℕ}

private theorem cutoff (hb : 2 ≤ b) (hd : 1 ≤ d) (hk : 2 < k) :
    b ^ 2 < d * b ^ k :=
  (Nat.pow_lt_pow_right (by omega) hk).trans_le (Nat.le_mul_of_pos_left _ hd)

private theorem uniqueNext (h : IsCommaSucc b x y) (g : IsCommaSucc b x z) : y = z := by
  obtain ⟨i, hi, rfl⟩ := isCommaSucc_iff_isLeast.mp h
  obtain ⟨j, hj, rfl⟩ := isCommaSucc_iff_isLeast.mp g
  rw [hi.unique hj]

private theorem stepBounds (hb : 2 ≤ b) (h : IsCommaSucc b x y) :
    x < y ∧ y < x + b ^ 2 := by
  obtain ⟨i, ⟨hp, he⟩, rfl, -⟩ := h
  have hi : 0 < i.val := by
    rw [← he, commaMsd]
    exact Nat.div_pos (Nat.pow_log_le_self _ hp.ne') (Nat.pow_pos (by omega))
  have ht : x % b * b + i.val < b * b + 0 :=
    (Nat.mul_add_lt_iff_of_lt i.isLt (by omega)).2 (Or.inl (Nat.mod_lt _ (by omega)))
  rw [Nat.mul_comm (x % b)] at ht
  rw [Nat.pow_two]
  omega

private def Runs (b x : ℕ) : Prop :=
  ∀ N, ∃ y, N < y ∧ ReflTransGen (IsCommaSucc b) x y

private theorem runsStep (h : Runs b x) (s : IsCommaSucc b x y) : Runs b y := by
  intro N
  obtain ⟨z, hz, p⟩ := h (max N x)
  rcases p.cases_head with e | ⟨w, t, q⟩
  · omega
  · rw [uniqueNext s t]
    exact ⟨z, by omega, q⟩

private theorem runsPath (h : Runs b x) (p : ReflTransGen (IsCommaSucc b) x y) :
    Runs b y := by
  induction p with
  | refl => exact h
  | tail _ s ih => exact runsStep ih s

private theorem infiniteOfRuns (hb : 2 ≤ b) (hx : 0 < x) (h : Runs b x) :
    ∃ a, IsInfiniteCommaSeq b x a := by
  let S := {n // Runs b n}
  have next (n : S) : ∃ m : S, IsCommaSucc b n.val m.val := by
    obtain ⟨z, hz, p⟩ := n.property n.val
    rcases p.cases_head with e | ⟨w, s, -⟩
    · omega
    · exact ⟨⟨w, runsStep n.property s⟩, s⟩
  let f (n : S) := (next n).choose
  let a : ℕ → S := Nat.rec ⟨x, h⟩ (fun _ t => f t)
  refine ⟨fun i => (a (i - 1)).val, hb, hx, rfl, ?_⟩
  rintro (_ | n) hn
  · omega
  · exact (next (a n)).choose_spec

private theorem runsOfInfinite {a : ℕ → ℕ} (h : IsInfiniteCommaSeq b x a) : Runs b x := by
  have aux (n : ℕ) : n < a (n + 1) ∧ ReflTransGen (IsCommaSucc b) x (a (n + 1)) := by
    induction n with
    | zero => rw [h.2.2.1]; exact ⟨h.2.1, .refl⟩
    | succ n ih =>
      have s := h.2.2.2 (n + 1) (by omega)
      exact ⟨Nat.succ_lt_succ ih.1 |>.trans_le (stepBounds h.1 s).1, ih.2.tail s⟩
  exact fun N => ⟨_, aux N⟩

-- A run crossing a cutoff has a last term below it.
private theorem crossing (hb : 2 ≤ b) (h : Runs b x) (hx : x < y) :
    ∃ u, 0 < u ∧ u ≤ b ^ 2 ∧ ReflTransGen (IsCommaSucc b) x (y - u) ∧
      ∀ m, IsCommaSucc b (y - u) m → y ≤ m := by
  obtain ⟨z, hz, p⟩ := h y
  have aux : ∃ n m, ReflTransGen (IsCommaSucc b) x n ∧ n < y ∧
      IsCommaSucc b n m ∧ y ≤ m := by
    have hy : y ≤ z := hz.le
    clear hz
    induction p with
    | refl => omega
    | @tail n m q s ih =>
      by_cases hn : n < y
      · exact ⟨n, m, q, hn, s, hy⟩
      · exact ih (by omega)
  obtain ⟨n, m, q, hn, s, hm⟩ := aux
  have := (stepBounds hb s).2
  refine ⟨y - n, by omega, by omega, ?_⟩
  rw [Nat.sub_sub_self hn.le]
  exact ⟨q, fun _ t => (uniqueNext s t) ▸ hm⟩

private def periodSet (b c : ℕ) : Set ℕ :=
  {p | 0 < p ∧ ∃ K, ∀ k ≥ K, b ^ k % c = b ^ (k + p) % c}

private def offsets (b : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Ico 1 b).sigma fun d => insert 0 (commaDangerFinalSet b d)

private noncomputable def phase (b : ℕ) : ℕ :=
  (offsets b).lcm fun p => sInf (periodSet b (commaCycleSum b p.1 p.2))

private theorem repeatPair {α : Type} [Finite α] (f : ℕ → α) :
    ∃ i j, i < j ∧ f i = f j := by
  obtain ⟨i, j, h, e⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases h.lt_or_gt with h | h
  · exact ⟨i, j, h, e⟩
  · exact ⟨j, i, h, e.symm⟩

private theorem periodSpec {c : ℕ} (b : ℕ) (hc : 0 < c) :
    sInf (periodSet b c) ∈ periodSet b c := by
  obtain ⟨i, j, h, e⟩ := repeatPair (fun n => (⟨b ^ n % c, Nat.mod_lt _ hc⟩ : Fin c))
  have hm : b ^ i ≡ b ^ j [MOD c] := congrArg Fin.val e
  refine Nat.sInf_mem ⟨j - i, by omega, i, ?_⟩
  intro k hk
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show i + t + (j - i) = j + t by omega, pow_add, pow_add]
  exact hm.mul_right _

private theorem lengthPos (hb : 2 ≤ b) (d : ℕ) :
    0 < b / Nat.gcd b d :=
  Nat.div_pos (Nat.gcd_le_left d (by omega)) (Nat.gcd_pos_of_pos_left _ (by omega))

private theorem cyclePos (hb : 2 ≤ b) (hd : 1 ≤ d) (u : ℕ) :
    0 < commaCycleSum b d u := by
  rw [commaCycleSum_eq_sum_residues_mul_add]
  exact Nat.add_pos_right _ (Nat.mul_pos (lengthPos hb d) hd)

private theorem phaseSpec (hb : 2 ≤ b) :
    0 < phase b ∧ ∃ K, ∀ d u, 1 ≤ d → d < b → u ∈ commaDangerFinalSet b d →
      ∀ k ≥ K, ∀ j ≥ k, k % phase b = j % phase b →
        b ^ k ≡ b ^ j [MOD commaCycleSum b d u] := by
  let C (p : Σ _ : ℕ, ℕ) := commaCycleSum b p.1 p.2
  let P (p : Σ _ : ℕ, ℕ) := sInf (periodSet b (C p))
  have spec (p) (hp : p ∈ offsets b) : P p ∈ periodSet b (C p) :=
    periodSpec b (cyclePos hb (Finset.mem_Ico.mp (Finset.mem_sigma.mp hp).1).1 _)
  refine ⟨Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun p hp => (spec p hp).1.ne'), ?_⟩
  let start (p) := sInf {n : ℕ | ∀ i ≥ n, b ^ i % C p = b ^ (i + P p) % C p}
  refine ⟨(offsets b).sup start, ?_⟩
  intro d u hd hdb hu k hk j hj he
  let p : Σ _ : ℕ, ℕ := ⟨d, u⟩
  have hp : p ∈ offsets b := Finset.mem_sigma.mpr
    ⟨Finset.mem_Ico.mpr ⟨hd, hdb⟩, Finset.mem_insert_of_mem hu⟩
  have ht : ∀ i ≥ start p, b ^ i % C p = b ^ (i + P p) % C p :=
    Nat.sInf_mem (show {n : ℕ | ∀ i ≥ n, b ^ i % C p = b ^ (i + P p) % C p}.Nonempty
      from (spec p hp).2)
  have hs : start p ≤ k := (Finset.le_sup hp).trans hk
  have hdvd : P p ∣ phase b := Finset.dvd_lcm hp
  have he' : k ≡ j [MOD P p] := Nat.ModEq.of_dvd hdvd he
  obtain ⟨t, rfl⟩ := (Nat.modEq_iff_exists_eq_add hj).mp he'
  clear hj he he'
  induction t with
  | zero => simp [Nat.ModEq]
  | succ t ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact Nat.ModEq.trans ih (ht _ (by omega))

private def digit (b d : ℕ) := if d < b - 1 then d + 1 else 1

private def exponent (b d k : ℕ) := if d < b - 1 then k else k + 1

private theorem nextBounds (hb : 2 ≤ b) (hdb : d < b) (k : ℕ) :
    1 ≤ digit b d ∧ digit b d < b ∧ k ≤ exponent b d k ∧
      digit b d * b ^ exponent b d k = d * b ^ k + b ^ k ∧
      (if d < b - 1 then (d + 1) * b ^ k else b ^ (k + 1)) = d * b ^ k + b ^ k := by
  unfold digit exponent
  split
  · simp only [Nat.succ_mul, and_true]
    omega
  · have he : b ^ (k + 1) = d * b ^ k + b ^ k := by
      rw [Nat.pow_succ']
      conv_lhs => lhs; rw [show b = d + 1 by omega]
      rw [Nat.succ_mul]
    simp only [one_mul, he, and_true]
    omega

private theorem nextPhase (b d k : ℕ) :
    exponent b d k % phase b =
      if d < b - 1 then k % phase b else (k % phase b + 1) % phase b := by
  unfold exponent
  split
  · rfl
  · exact (Nat.mod_add_mod _ _ _).symm

private abbrev Vertex := ℕ × ℕ × ℕ

private def value (b : ℕ) (v : Vertex) (k : ℕ) := v.1 * b ^ k - v.2.1

private def Lifts (b : ℕ) (v w : Vertex) : Prop :=
  v.2.2 < phase b ∧ ∃ K, ∀ k ≥ K, k % phase b = v.2.2 →
    ∃ j ≥ k, j % phase b = w.2.2 ∧ value b v k < value b w j ∧
      ReflTransGen (IsCommaSucc b) (value b v k) (value b w j)

private theorem liftEdge {v w : Vertex} (hb : 2 ≤ b) (e : commaReducedGraphEdge b v w) :
    Lifts b v w := by
  obtain ⟨hv, _, hd, hp, K, hK⟩ := e
  change w.1 = digit b v.1 at hd
  refine ⟨hv.2.2.2, max K 3, ?_⟩
  intro k hk he
  obtain ⟨_, _, hj, ht, ht'⟩ := nextBounds hb hv.2.1 k
  have s := (commaIntervalStep_iff.mp (hK k (by omega) he))
  dsimp only at s
  rw [ht'] at s
  refine ⟨exponent b v.1 k, hj, ?_, ?_⟩
  · rw [nextPhase, he]
    exact hp.symm
  · unfold value
    rw [hd, ht]
    have : b ^ 2 < b ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
    exact ⟨by omega, s.2.2.1⟩

private theorem liftPath {v w : Vertex} (hb : 2 ≤ b)
    (p : TransGen (commaReducedGraphEdge b) v w) : Lifts b v w := by
  induction p with
  | single e => exact liftEdge hb e
  | tail _ e ih =>
    obtain ⟨hv, K, hK⟩ := ih
    obtain ⟨_, J, hJ⟩ := liftEdge hb e
    refine ⟨hv, max K J, ?_⟩
    intro k hk he
    obtain ⟨j, hj, h, lt, q⟩ := hK k (by omega) he
    obtain ⟨i, hi, g, lt', r⟩ := hJ j (by omega) h
    exact ⟨i, hj.trans hi, g, lt.trans lt', q.trans r⟩

private theorem runsOfCycle {v : Vertex} (hb : 2 ≤ b)
    (p : TransGen (commaReducedGraphEdge b) v v) : ∃ x, 0 < x ∧ Runs b x := by
  obtain ⟨hv, K, hK⟩ := liftPath hb p
  let k := v.2.2 + K * phase b
  have hk : K ≤ k := (Nat.le_mul_of_pos_right _ (by omega : 0 < phase b)).trans
    (Nat.le_add_left _ _)
  have he : k % phase b = v.2.2 := by simp [k, Nat.mod_eq_of_lt hv]
  obtain ⟨j, hj, hj', lt, _⟩ := hK k hk he
  refine ⟨value b v j, by omega, ?_⟩
  intro N
  have aux : ∃ i ≥ K, i % phase b = v.2.2 ∧ N < value b v i ∧
      ReflTransGen (IsCommaSucc b) (value b v j) (value b v i) := by
    induction N with
    | zero => exact ⟨j, hk.trans hj, hj', by omega, .refl⟩
    | succ n ih =>
      obtain ⟨i, hi, hi', hn, q⟩ := ih
      obtain ⟨l, hl, hl', hlt, r⟩ := hK i hi hi'
      exact ⟨l, hi.trans hl, hl', by omega, q.trans r⟩
  obtain ⟨i, _, _, h, q⟩ := aux
  exact ⟨_, h, q⟩

-- Between consecutive cutoffs the leading digit of every arrival is fixed.
private def advance (b d x y : ℕ) := y = x + b * (x % b) + d

private theorem advanceMono (p : ReflTransGen (advance b d) x y) : x ≤ y := by
  induction p with
  | refl => rfl
  | tail _ s ih => unfold advance at s; omega

private theorem advanceCopy {w : ℕ} (p : ReflTransGen (advance b d) x y)
    (h : x ≡ w [MOD b]) :
    ∃ z, ReflTransGen (advance b d) w z ∧ y ≡ z [MOD b] ∧ z + x = w + y := by
  induction p with
  | refl => exact ⟨w, .refl, h, by omega⟩
  | @tail a c _ s ih =>
    obtain ⟨z, q, he, hz⟩ := ih
    unfold advance at s
    rw [s, show a % b = z % b from he]
    exact ⟨_, q.tail (show advance b d z (z + b * (z % b) + d) from rfl),
      (he.add_right _).add_right _, by omega⟩

private theorem advanceCycle (h : x + u ≡ 0 [MOD b]) (d : ℕ) :
    ReflTransGen (advance b d) x (x + commaCycleSum b d u) ∧
      x + commaCycleSum b d u ≡ x [MOD b] := by
  let S (n : ℕ) := ∑ m ∈ Finset.range n, (((((m * d : ℕ) : ℤ) - u) % b).toNat * b + d)
  have aux (n : ℕ) : ReflTransGen (advance b d) x (x + S n) ∧
      x + S n + u ≡ n * d [MOD b] := by
    induction n with
    | zero => simpa [S] using And.intro (ReflTransGen.refl (r := advance b d) (a := x)) h
    | succ n ih =>
      have hr : (x + S n) % b = ((((n * d : ℕ) : ℤ) - u) % b).toNat := by
        have he : ((x + S n : ℕ) : ℤ) + u ≡ ((n * d : ℕ) : ℤ) [ZMOD (b : ℤ)] := by
          rw [← Nat.cast_add]; exact Int.natCast_modEq_iff.mpr ih.2
        have he' := he.sub_right (u : ℤ)
        rw [add_sub_cancel_right] at he'
        exact congrArg Int.toNat he'
      have hs : S (n + 1) = S n + ((x + S n) % b * b + d) := by
        rw [hr]
        exact Finset.sum_range_succ _ _
      rw [hs, ← Nat.add_assoc, ← Nat.add_assoc, Nat.mul_comm _ b]
      refine ⟨ih.1.tail rfl, ?_⟩
      rw [Nat.succ_mul, Nat.add_right_comm _ d u, Nat.add_right_comm _ (b * _) u]
      exact (Nat.add_modulus_mul_modEq_iff.mpr ih.2).add_right _
  obtain ⟨q, he⟩ := aux (b / Nat.gcd b d)
  have hdvd : b ∣ b / Nat.gcd b d * d := by
    obtain ⟨m, hm⟩ := Nat.gcd_dvd_right b d
    refine ⟨m, ?_⟩
    conv_lhs => rhs; rw [hm]
    rw [← Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)]
  exact ⟨q, Nat.ModEq.add_right_cancel' u
    ((he.trans hdvd.modEq_zero_nat).trans h.symm)⟩

private theorem advanceMany (h : x + u ≡ 0 [MOD b]) (d t : ℕ) :
    ReflTransGen (advance b d) x (x + commaCycleSum b d u * t) ∧
      x + commaCycleSum b d u * t ≡ x [MOD b] := by
  induction t with
  | zero => rw [Nat.mul_zero, Nat.add_zero]; exact ⟨.refl, .rfl⟩
  | succ t ih =>
    obtain ⟨p, he⟩ := advanceCycle ((ih.2.add_right u).trans h) d
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ⟨ih.1.trans p, he.trans ih.2⟩

private theorem msdInside (hd : 1 ≤ d) (hdb : d < b)
    (lo : d * b ^ k ≤ y) (hi : y < d * b ^ k + b ^ k) : commaMsd b y = d := by
  rw [← Nat.succ_mul] at hi
  exact commaMsd_eq_of_pow_bounds ((Nat.le_mul_of_pos_left _ hd).trans lo)
    (by rw [Nat.pow_succ']; exact hi.trans_le (Nat.mul_le_mul_right _ hdb)) lo hi

private theorem finalBound (h : IsCommaTerminal b x ∨ ∀ m, IsCommaSucc b x m → y ≤ m)
    (s : IsCommaSucc b x z) : y ≤ z :=
  h.elim (fun ht => (s.not_isCommaTerminal ht).elim) (fun f => f z s)

private theorem fixedPath (hd : 1 ≤ d) (hdb : d < b)
    (h : IsCommaTerminal b x ∨ ∀ m, IsCommaSucc b x m → d * b ^ k ≤ m)
    (p : ReflTransGen (IsCommaSucc b) x y) (hi : y < d * b ^ k + b ^ k) :
    ReflTransGen (advance b d) x y := by
  induction p with
  | refl => exact .refl
  | @tail n m q s ih =>
    have lo : d * b ^ k ≤ m := by
      rcases q.cases_head with rfl | ⟨w, g, r⟩
      · exact finalBound h s
      · exact (finalBound h g).trans (le_of_comma_path (r.tail s))
    refine (ih ((le_of_comma_path (.single s)).trans_lt hi)).tail ?_
    obtain ⟨i, ⟨_, he⟩, rfl, _⟩ := s
    rw [msdInside hd hdb lo hi] at he
    unfold advance
    rw [he]

private theorem realStep (hd : 1 ≤ d) (hdb : d < b)
    (h : IsCommaTerminal b x ∨ ∀ m, IsCommaSucc b x m → d * b ^ k ≤ m)
    (s : advance b d x y) (lo : d * b ^ k ≤ y) (hi : y < d * b ^ k + b ^ k) :
    IsCommaSucc b x y := by
  classical
  unfold advance at s
  let A := Finset.univ.filter (IsCommaCandidate b x)
  have hdA : (⟨d, hdb⟩ : Fin b) ∈ A := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    change 0 < x + b * (x % b) + d ∧ commaMsd b (x + b * (x % b) + d) = d
    rw [← s]
    exact ⟨by omega, msdInside hd hdb lo hi⟩
  let i := A.min' ⟨_, hdA⟩
  have hiA : IsCommaCandidate b x i := (Finset.mem_filter.mp (A.min'_mem ⟨_, hdA⟩)).2
  have hle : i.val ≤ d := A.min'_le _ hdA
  have g : IsCommaSucc b x (x + b * (x % b) + i.val) :=
    isCommaSucc_iff_isLeast.mpr ⟨i, ⟨hiA, fun j hj =>
      A.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)⟩, rfl⟩
  have he := hiA.2
  rw [msdInside hd hdb (finalBound h g) (by omega)] at he
  rwa [s, he]

private theorem realPath (hd : 1 ≤ d) (hdb : d < b)
    (h : IsCommaTerminal b x ∨ ∀ m, IsCommaSucc b x m → d * b ^ k ≤ m)
    (first : d * b ^ k ≤ x + b * (x % b) + d)
    (p : ReflTransGen (advance b d) x y) (hi : y < d * b ^ k + b ^ k) :
    ReflTransGen (IsCommaSucc b) x y := by
  induction p with
  | refl => exact .refl
  | @tail n m q s ih =>
    have hnm := advanceMono (ReflTransGen.single s)
    refine (ih (hnm.trans_lt hi)).tail ?_
    rcases q.cases_head with rfl | ⟨w, g, r⟩
    · exact realStep hd hdb h s (by rwa [show m = _ from s]) hi
    · have hw : d * b ^ k ≤ w := by rwa [show w = _ from g]
      have hn := hw.trans (advanceMono r)
      exact realStep hd hdb (.inr fun _ t => hn.trans (le_of_comma_path (.single t)))
        s (hn.trans hnm) hi

private theorem startMod (hb : 2 ≤ b) (hd : 1 ≤ d) (hk : 2 < k) (hu : u ≤ b ^ 2) :
    d * b ^ k - u + u ≡ 0 [MOD b] := by
  rw [Nat.sub_add_cancel (hu.trans (cutoff hb hd hk).le)]
  exact (dvd_mul_of_dvd_right (dvd_pow_self b (by omega : k ≠ 0)) d).modEq_zero_nat

-- Extra width in the larger interval is filled by whole cycles before replaying the path.
private theorem extendPath {j v : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hdb : d < b)
    (hu : u ∈ commaDangerFinalSet b d) (hk : 2 < k) (hj : k ≤ j)
    (hv : 0 < v) (hv' : v ≤ b ^ 2)
    (p : ReflTransGen (IsCommaSucc b) (d * b ^ k - u) (d * b ^ k + b ^ k - v))
    (he : b ^ k ≡ b ^ j [MOD commaCycleSum b d u]) :
    ReflTransGen (IsCommaSucc b) (d * b ^ j - u) (d * b ^ j + b ^ j - v) := by
  obtain ⟨_, hu', hf⟩ := (commaDanger_final_iff_mem b d k u hb hd hdb hk).mpr hu
  have hj' := hk.trans_le hj
  have hg := ((commaDanger_final_iff_mem b d j u hb hd hdb hj').mpr hu).2.2
  have bk := cutoff hb hd hk
  have bj := cutoff hb hd hj'
  have bw : b ^ 2 < b ^ k := Nat.pow_lt_pow_right (by omega) hk
  have ble : b ^ k ≤ b ^ j := Nat.pow_le_pow_right (by omega) hj
  have q := fixedPath hd hdb hf p (by omega)
  have h0 := startMod hb hd hk hu'
  have h1 := startMod hb hd hj' hu'
  have hm := Nat.ModEq.add_right_cancel' u (h0.trans h1.symm)
  have first : d * b ^ j ≤ d * b ^ j - u + b * ((d * b ^ j - u) % b) + d := by
    rcases p.cases_head with e | ⟨w, s, r⟩
    · omega
    · have lo := finalBound hf s
      have hi := le_of_comma_path r
      obtain ⟨i, ⟨_, hi'⟩, rfl, _⟩ := s
      rw [msdInside hd hdb lo (by omega)] at hi'
      rw [← show (d * b ^ k - u) % b = (d * b ^ j - u) % b from hm]
      omega
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_exists_eq_add ble).mp he
  obtain ⟨r, hr⟩ := advanceMany h1 d t
  obtain ⟨z, g, _, hz⟩ := advanceCopy q (hm.trans hr.symm)
  have ez : d * b ^ j + b ^ j - v = z := by omega
  exact realPath hd hdb hg first (ez.symm ▸ r.trans g) (by omega)

private def Live (b K : ℕ) (v : Vertex) : Prop :=
  1 ≤ v.1 ∧ v.1 < b ∧ v.2.1 ∈ commaDangerFinalSet b v.1 ∧
    ∃ k ≥ K, 2 < k ∧ k % phase b = v.2.2 ∧ Runs b (value b v k)

private theorem liveCycle {K : ℕ} (hb : 2 ≤ b) (hp : 0 < phase b)
    (start : ∃ v, Live b K v)
    (step : ∀ v, Live b K v → ∃ w, Live b K w ∧ commaReducedGraphEdge b v w) :
    ∃ v, TransGen (commaReducedGraphEdge b) v v := by
  let S := {v // Live b K v}
  have next (v : S) : ∃ w : S, commaReducedGraphEdge b v.val w.val := by
    obtain ⟨w, hw, e⟩ := step _ v.property
    exact ⟨⟨w, hw⟩, e⟩
  obtain ⟨v, hv⟩ := start
  let a : ℕ → S := Nat.rec ⟨v, hv⟩ (fun _ t => (next t).choose)
  have path (i j : ℕ) (hij : i < j) :
      TransGen (commaReducedGraphEdge b) (a i).val (a j).val := by
    induction j, hij using Nat.le_induction with
    | base => exact .single (next (a i)).choose_spec
    | succ j _ ih => exact ih.tail (next (a j)).choose_spec
  have bounds (t : S) : t.val.1 < b ∧ t.val.2.1 < b ^ 2 + 1 ∧ t.val.2.2 < phase b := by
    obtain ⟨hd, hdb, hu, k, _, hk, he, _⟩ := t.property
    have h := (commaDanger_final_iff_mem _ _ _ _ hb hd hdb hk).mpr hu
    exact ⟨hdb, Nat.lt_succ_of_le h.2.1, he ▸ Nat.mod_lt k hp⟩
  let code (t : S) : Fin b × Fin (b ^ 2 + 1) × Fin (phase b) :=
    (⟨_, (bounds t).1⟩, ⟨_, (bounds t).2.1⟩, ⟨_, (bounds t).2.2⟩)
  obtain ⟨i, j, hij, eq⟩ := repeatPair (fun n => code (a n))
  have he : (a i).val = (a j).val :=
    congrArg (fun t => (t.1.val, t.2.1.val, t.2.2.val)) eq
  have p := path i j hij
  rw [he] at p
  exact ⟨_, p⟩

private theorem cycleOfRuns (hb : 2 ≤ b) (h : Runs b x) :
    ∃ v, TransGen (commaReducedGraphEdge b) v v := by
  obtain ⟨hp, K, hK⟩ := phaseSpec hb
  apply liveCycle (K := K) hb hp
  · let k := K + 3 + Nat.log b x
    have hx : x < 1 * b ^ k := by
      rw [one_mul]
      exact (Nat.lt_pow_succ_log_self (by omega : 1 < b) x).trans_le
        (Nat.pow_le_pow_right (by omega) (by unfold k; omega))
    obtain ⟨u, hu, hu', p, hf⟩ := crossing hb h hx
    have hk : 2 < k := by unfold k; omega
    have hm := (commaDanger_final_iff_mem b 1 k u hb le_rfl (by omega) hk).mp
      ⟨hu, hu', Or.inr hf⟩
    exact ⟨(1, u, k % phase b), le_rfl, hb, hm, k, by unfold k; omega, hk, rfl, runsPath h p⟩
  · rintro ⟨d, u, r⟩ ⟨hd, hdb, hu, k, hk, hk', he, hr⟩
    change Runs b (d * b ^ k - u) at hr
    change 1 ≤ d at hd
    change d < b at hdb
    change u ∈ commaDangerFinalSet b d at hu
    change k % phase b = r at he
    subst r
    obtain ⟨ha, hab, hi, ht, _⟩ := nextBounds hb hdb k
    have bw : b ^ 2 < b ^ k := Nat.pow_lt_pow_right (by omega) hk'
    have hx : d * b ^ k - u < d * b ^ k + b ^ k := by omega
    obtain ⟨v, hv, hv', p, hf⟩ := crossing hb hr hx
    have hm : v ∈ commaDangerFinalSet b (digit b d) := by
      apply (commaDanger_final_iff_mem _ _ _ _ hb ha hab (hk'.trans_le hi)).mp
      rw [ht]
      exact ⟨hv, hv', Or.inr hf⟩
    refine ⟨(digit b d, v, exponent b d k % phase b), ?_, ?_⟩
    · refine ⟨ha, hab, hm, exponent b d k, hk.trans hi, hk'.trans_le hi, rfl, ?_⟩
      change Runs b (digit b d * b ^ exponent b d k - v)
      rw [ht]
      exact runsPath hr p
    · refine ⟨⟨hd, hdb, hu, Nat.mod_lt _ hp⟩, ⟨ha, hab, hm, Nat.mod_lt _ hp⟩,
        rfl, nextPhase b d k, k, ?_⟩
      intro j hj hj'
      change j % phase b = k % phase b at hj'
      obtain ⟨_, _, hjk, htj, top⟩ := nextBounds hb hdb j
      have g := (commaDanger_final_iff_mem b (digit b d) (exponent b d j) v hb ha hab
        (hk'.trans_le (hj.trans hjk))).mpr hm
      rw [htj] at g
      change commaIntervalStep b d u j v
      unfold commaIntervalStep
      dsimp only
      rw [top]
      exact ⟨hv, hv', extendPath hb hd hdb hu hk' hj hv hv' p
        (hK d u hd hdb hu k hk j hj hj'.symm), g.2.2⟩

end Helpers

/-- For `b ≥ 2`, all base-`b` comma sequences with positive initial values terminate if and only if
`G_b'` has no cycle.

Source: Robert Dougherty-Bliss and Natalya Ter-Saakov, *The Comma Sequence is Finite in Other
Bases*, Journal of Integer Sequences 28 (2025), Article 25.5.5,
Proposition 11 (`jis-2025-25.5.5-prop-11`). -/
public theorem commaTerminating_iff_no_cycle (b : ℕ) (hb : 2 ≤ b) :
    (∀ v, 0 < v → IsCommaTerminating b v) ↔
      ¬ ∃ x, Relation.TransGen (commaReducedGraphEdge b) x x
    := by
  constructor
  · rintro ht ⟨_, p⟩
    obtain ⟨x, hx, h⟩ := runsOfCycle hb p
    exact (ht x hx).2.2 (infiniteOfRuns hb hx h)
  · intro hn v hv
    exact ⟨hb, hv, fun ⟨_, h⟩ => hn (cycleOfRuns hb (runsOfInfinite h))⟩

end

end MetaMathlibExt
