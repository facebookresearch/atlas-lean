/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.StringMatching.ZAlgorithm

import Batteries.Data.Vector.Lemmas

/-!
# Boyer-Moore strong-shift preprocessing

Finite indexed bad-character shifts and strong good-suffix shifts are computed once.
The suffix lengths reuse the canonical Z algorithm on one reversed pattern.

Retained Lean is authored by Codex at Adam Kiezun's explicit selection.

## References

Robert S. Boyer and J Strother Moore, *A Fast String Searching Algorithm*, CACM20(10),
1977, pages762-772. The all-occurrences table fills follow Charras and Lecroq:
<http://www-igm.univ-mlv.fr/~lecroq/string/node14.html>.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.StringMatching.BoyerMoore

@[no_expose] private def badScan {σ m : Nat} (p : Vector (Fin σ) m)
    (i : Nat) (table : Vector Nat σ) : TimeM Nat (Vector Nat σ) :=
  if hi : i + 1 < m then do
    TimeM.tick 1
    badScan p (i + 1) (table.set p[i].val (m - 1 - i))
  else
    pure table
termination_by m - i

@[no_expose] private def prefixFill {m : Nat} (cutoff j : Nat)
    (table : Vector Nat m) : TimeM Nat (Nat × Vector Nat m) :=
  if hj : j < min cutoff m then do
    TimeM.tick 1
    let table := if table[j] = m then table.set j cutoff else table
    prefixFill cutoff (j + 1) table
  else
    pure (j, table)
termination_by min cutoff m - j

@[no_expose] private def borderScan {m : Nat} (suffix : Vector Nat m)
    (remaining : Nat) (hremaining : remaining ≤ m) (j : Nat) (table : Vector Nat m) :
    TimeM Nat (Nat × Vector Nat m) :=
  match remaining with
  | 0 => pure (j, table)
  | i + 1 => do
      TimeM.tick 1
      let filled ← if suffix[i] = i + 1 then prefixFill (m - 1 - i) j table
        else pure (j, table)
      borderScan suffix i (by omega) filled.1 filled.2

@[no_expose] private def suffixScan {m : Nat} (suffix : Vector Nat m)
    (i : Nat) (table : Vector Nat m) : TimeM Nat (Vector Nat m) :=
  if hi : i + 1 < m then do
    TimeM.tick 1
    suffixScan suffix (i + 1) (table.set (m - 1 - suffix[i]) (m - 1 - i))
  else
    pure table
termination_by m - i

/-- **Boyer–Moore preprocessing.** Given a pattern $p = p_0 \cdots p_{m-1}$ over the alphabet
$\{0, \dots, \sigma - 1\}$, this computes a bad-character table $B$ of length $\sigma$ and a
strong good-suffix table $G$ of length $m$. The table $B$ starts with every entry equal to $m$,
and then for $k = 0, 1, \dots, m - 2$ in turn the entry $B_{p_k}$ is set to $m - 1 - k$. For
$G$, let $s_i$ be the length of the longest common suffix of $p_0 \cdots p_i$ and $p$, computed
with the Z algorithm on the reversed pattern. The table $G$ starts with every entry equal to
$m$; then for $i = m - 1, \dots, 0$ in turn, if $s_i = i + 1$, every entry $G_j$ with
$j < m - 1 - i$ that still equals $m$ is set to $m - 1 - i$; finally, for
$i = 0, 1, \dots, m - 2$ in turn, the entry $G_{m - 1 - s_i}$ is set to $m - 1 - i$.

The event cost includes table slots, copies, fill iterations and canonical Z events;
it does not count machine instructions or unbounded-integer bit operations. -/
public def preprocess {σ m : Nat} (p : Vector (Fin σ) m) :
    TimeM Nat (Vector Nat σ × Vector Nat m) := do
  TimeM.tick σ
  let bad := Vector.replicate σ m
  if hm : 0 < m then do
    let bad ← badScan p 0 bad
    TimeM.tick m
    let reversed := p.reverse
    let z ← computeZ reversed
    TimeM.tick m
    let suffix := z.reverse
    TimeM.tick m
    let filled ← borderScan suffix m (by omega) 0 (Vector.replicate m m)
    let good ← suffixScan suffix 0 filled.2
    pure (bad, good)
  else
    pure (bad, Vector.replicate m m)

private lemma badScan_time {σ m : Nat} (p : Vector (Fin σ) m) (i : Nat)
    (table : Vector Nat σ) : (badScan p i table).time = m - 1 - i := by
  fun_induction badScan p i table <;> simp_all; omega

private lemma prefixFill_time {m : Nat} (cutoff j : Nat) (table : Vector Nat m) :
    (prefixFill cutoff j table).time = min cutoff m - j := by
  fun_induction prefixFill cutoff j table <;> simp_all <;> omega

private lemma prefixFill_index {m : Nat} (cutoff j : Nat) (table : Vector Nat m) :
    (prefixFill cutoff j table).ret.1 = max j (min cutoff m) := by
  fun_induction prefixFill cutoff j table <;> simp_all <;> omega

private lemma suffixScan_time {m : Nat} (suffix : Vector Nat m) (i : Nat)
    (table : Vector Nat m) : (suffixScan suffix i table).time = m - 1 - i := by
  fun_induction suffixScan suffix i table <;> simp_all; omega

private lemma borderScan_stats {m : Nat} (suffix : Vector Nat m)
    (remaining : Nat) (hremaining : remaining ≤ m) (j : Nat) (table : Vector Nat m) :
    j ≤ (borderScan suffix remaining hremaining j table).ret.1 ∧
    (borderScan suffix remaining hremaining j table).ret.1 ≤ max j (m - 1) ∧
    (borderScan suffix remaining hremaining j table).time =
      remaining + (borderScan suffix remaining hremaining j table).ret.1 - j := by
  induction remaining generalizing j table with
  | zero => simp only [borderScan, TimeM.ret_pure, TimeM.time_pure]; omega
  | succ i ih =>
      rw [borderScan]
      simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      split
      · simp only [TimeM.ret_bind, TimeM.time_bind]
        have hf := prefixFill_index (m - 1 - i) j table
        have ht := prefixFill_time (m - 1 - i) j table
        have hh := ih (by omega) (prefixFill (m - 1 - i) j table).ret.1
          (prefixFill (m - 1 - i) j table).ret.2
        simp only [hf, ht] at hh ⊢
        omega
      · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.ret_pure, TimeM.time_pure]
        have hh := ih (by omega) j table
        omega

private lemma preprocess_time_le_z {σ m : Nat} (p : Vector (Fin σ) m) (hm : 0 < m) :
    (preprocess p).time ≤ σ + 7 * m - 3 + (computeZ p.reverse).time := by
  rw [preprocess]
  simp only [TimeM.time_bind, TimeM.time_tick, dite_eq_left hm, TimeM.time_pure,
    badScan_time, suffixScan_time]
  have hs := borderScan_stats (computeZ p.reverse).ret.reverse m (Nat.le_refl m) 0
    (Vector.replicate m m)
  omega

/-- **Cost of Boyer–Moore preprocessing.** For a pattern of length $m$ over an alphabet of size
$\sigma$, the event cost of the Boyer–Moore preprocessing is at most $\sigma$ when $m = 0$ and at
most $\sigma + 10m - 6$ when $m \ge 1$.

The cost counts the selected events of the preprocessor, including initialization of the
alphabet table; it is not a word-RAM or bit-cost bound. -/
public theorem preprocess_time_le {σ m : Nat} (p : Vector (Fin σ) m) :
    (preprocess p).time ≤ if m = 0 then σ else σ + 10 * m - 6 := by
  by_cases hm : m = 0
  · simp [preprocess, hm]
  · have hpos : 0 < m := by omega
    have ht := preprocess_time_le_z p hpos
    have hz := computeZ_time_le p.reverse
    simp only [ite_eq_right hm]
    omega

private lemma badScan_spec {σ m : Nat} (p : Vector (Fin σ) m) (i : Nat)
    (table : Vector Nat σ) (c : Fin σ) :
    ((badScan p i table).ret[c.val] = table[c.val] ∧
      ∀ (k : Nat) (hk : k + 1 < m), i ≤ k → p[k] ≠ c) ∨
    ∃ (j : Nat) (hj : j + 1 < m), i ≤ j ∧ p[j] = c ∧
      (badScan p i table).ret[c.val] = m - 1 - j ∧
      ∀ (k : Nat) (hk : k + 1 < m), i ≤ k → p[k] = c → k ≤ j := by
  fun_induction badScan p i table with
  | case1 i table hi ih =>
      simp only [TimeM.ret_bind]
      grind
  | case2 i table hi =>
      simp only [TimeM.ret_pure]
      grind

private lemma preprocess_bad_ret {σ m : Nat} (p : Vector (Fin σ) m) :
    (preprocess p).ret.1 = (badScan p 0 (Vector.replicate σ m)).ret := by
  rw [preprocess]
  simp only [TimeM.ret_bind]
  split
  · simp only [TimeM.ret_bind, TimeM.ret_pure]
  · rename_i hm
    rw [badScan]
    simp only [show ¬0 + 1 < m by omega, ↓reduceDIte, TimeM.ret_pure]

/-- **Bad-character table of Boyer–Moore preprocessing.** Let $p = p_0 \cdots p_{m-1}$ be a
pattern over the alphabet $\{0, \dots, \sigma - 1\}$ and let $B$ be the bad-character table
computed by the Boyer–Moore preprocessing of $p$. For every symbol $c$, either $B_c = m$ and
$p_k \ne c$ for every $k$ with $k + 1 < m$, or there is $j$ with $j + 1 < m$ and $p_j = c$ such
that $B_c = m - 1 - j$ and every $k$ with $k + 1 < m$ and $p_k = c$ satisfies $k \le j$.

Thus $B_c$ is the distance from the last position of $p$ to the rightmost occurrence of $c$
before that position, or $m$ if $c$ does not occur there. -/
public theorem preprocess_badCharacter {σ m : Nat} (p : Vector (Fin σ) m) (c : Fin σ) :
    ((preprocess p).ret.1[c.val] = m ∧
      ∀ (k : Nat) (hk : k + 1 < m), p[k] ≠ c) ∨
    ∃ (j : Nat) (hj : j + 1 < m), p[j] = c ∧
      (preprocess p).ret.1[c.val] = m - 1 - j ∧
      ∀ (k : Nat) (hk : k + 1 < m), p[k] = c → k ≤ j := by
  rw [preprocess_bad_ret]
  rcases badScan_spec p 0 (Vector.replicate σ m) c with ⟨hr, hn⟩ | ⟨j, hj, _, hp, hr, hh⟩
  · left
    refine ⟨?_, ?_⟩
    · simpa only [Vector.getElem_replicate] using hr
    · intro k hk
      exact hn k hk (Nat.zero_le k)
  · right
    exact ⟨j, hj, hp, hr, fun k hk => hh k hk (Nat.zero_le k)⟩

private lemma reverseZ_prefix {σ m : Nat} (p : Vector (Fin σ) m) (i : Fin m) (q : Nat) :
    q ≤ (computeZ p.reverse).ret.reverse[i.val] ↔
      q ≤ i.val + 1 ∧ ∀ (k : Nat) (_hk : k < q),
        p[i.val - k] = p[m - 1 - k]'(by have := i.isLt; omega) := by
  rw [Vector.getElem_reverse i.isLt]
  have hc := computeZ_prefix_iff p.reverse ⟨m - 1 - i.val, by omega⟩ q
  simp only [List.ext_getElem?_iff, List.getElem?_take, List.getElem?_drop,
    Vector.getElem?_toList] at hc
  refine hc.trans ⟨?_, ?_⟩ <;> rintro ⟨hq, h⟩
  · exact ⟨by omega, fun k hk => by have := h k; grind⟩
  · refine ⟨by omega, fun k => ?_⟩
    split
    · have := h k (by assumption)
      rw [Vector.getElem?_eq_getElem (by omega), Vector.getElem?_eq_getElem (by omega)]
      grind
    · rfl

private lemma reverseZ_isSuffix {σ m : Nat} (p : Vector (Fin σ) m) (i : Fin m) :
    let s := (computeZ p.reverse).ret.reverse[i.val]
    s ≤ i.val + 1 ∧
      (∀ (k : Nat) (_hk : k < s), p[i.val - k] = p[m - 1 - k]'(by have := i.isLt; omega)) ∧
      (s = i.val + 1 ∨ p[i.val - s] ≠ p[m - 1 - s]'(by have := i.isLt; omega)) := by
  intro s
  have hs := (reverseZ_prefix p i s).1 le_rfl
  have hs' := mt (reverseZ_prefix p i (s + 1)).2 (by omega)
  refine ⟨hs.1, hs.2, ?_⟩
  by_contra! hc
  refine hs' ⟨by omega, fun k hk => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
  exacts [hs.2 k hk, hc.2]

private lemma prefixFill_get {m : Nat} (cutoff j : Nat)
    (table : Vector Nat m) (k : Fin m) :
    (prefixFill cutoff j table).ret.2[k.val] =
      if j ≤ k.val ∧ k.val < min cutoff m ∧ table[k.val] = m then cutoff else table[k.val] := by
  fun_induction prefixFill cutoff j table <;> simp only [TimeM.ret_bind, TimeM.ret_pure] <;> grind

@[no_expose] private def Fallback {m : Nat} (suffix : Vector Nat m)
    (r : Nat) (k : Fin m) (d : Nat) : Prop :=
  d = m ∨ ∃ (hd : d < m), r ≤ m - 1 - d ∧ k.val < d ∧
    suffix[m - 1 - d]'(by have := k.isLt; omega) = m - d

private lemma fallback_step {m : Nat} (suffix : Vector Nat m) (i : Nat)
    (hi : i < m) (k : Fin m) (d : Nat) :
    Fallback suffix i k d ↔ Fallback suffix (i + 1) k d ∨
      (d = m - 1 - i ∧ k.val < d ∧ suffix[i] = i + 1) := by
  grind [Fallback]

@[no_expose] private def LeastFallback {m : Nat} (suffix : Vector Nat m)
    (r : Nat) (k : Fin m) (value : Nat) : Prop :=
  Fallback suffix r k value ∧ ∀ d, Fallback suffix r k d → value ≤ d

private lemma borderScan_min {m : Nat} (suffix : Vector Nat m)
    (remaining : Nat) (hremaining : remaining ≤ m) (j : Nat) (table : Vector Nat m)
    (hj : j ≤ m - remaining)
    (hfilled : ∀ k : Fin m, k.val < j → table[k.val] ≠ m)
    (hleast : ∀ k : Fin m, LeastFallback suffix remaining k table[k.val]) :
    ∀ k : Fin m, LeastFallback suffix 0 k
      (borderScan suffix remaining hremaining j table).ret.2[k.val] := by
  induction remaining generalizing j table with
  | zero => simpa only [borderScan, TimeM.ret_pure] using hleast
  | succ i ih =>
      rw [borderScan]
      simp only [TimeM.ret_bind]
      split
      · simp only [TimeM.ret_bind]
        apply ih (by omega)
        · rw [prefixFill_index]; omega
        · intro k hk
          rw [prefixFill_index] at hk
          grind [prefixFill_get]
        · intro k
          rw [prefixFill_get]
          grind [LeastFallback, fallback_step, Fallback]
      · simp only [TimeM.ret_bind, TimeM.ret_pure]
        apply ih (by omega) j table (by omega) hfilled
        intro k
        grind [LeastFallback, fallback_step]

@[no_expose] private def ShiftCandidate {m : Nat} (suffix : Vector Nat m)
    (stop : Nat) (k : Fin m) (d : Nat) : Prop :=
  Fallback suffix 0 k d ∨ ∃ (j : Nat) (hj : j + 1 < m),
    j < stop ∧ suffix[j] = m - 1 - k.val ∧ d = m - 1 - j

@[no_expose] private def LeastShift {m : Nat} (suffix : Vector Nat m)
    (stop : Nat) (k : Fin m) (value : Nat) : Prop :=
  ShiftCandidate suffix stop k value ∧ ∀ d, ShiftCandidate suffix stop k d → value ≤ d

private lemma suffixScan_min {m : Nat} (suffix : Vector Nat m) (i : Nat)
    (table : Vector Nat m) (hbound : ∀ j : Fin m, suffix[j.val] ≤ j.val + 1)
    (hleast : ∀ k : Fin m, LeastShift suffix i k table[k.val]) :
    ∀ k : Fin m, LeastShift suffix (m - 1) k (suffixScan suffix i table).ret[k.val] := by
  fun_induction suffixScan suffix i table with
  | case1 i table hi ih =>
      simp only [TimeM.ret_bind]
      refine ih fun k => ?_
      have hb := hbound ⟨i, by omega⟩
      obtain ⟨h1, h2⟩ := hleast k
      refine ⟨by grind [ShiftCandidate], fun d hd => ?_⟩
      have := h2 d
      grind [ShiftCandidate, Fallback]
  | case2 i table hi =>
      intro k
      have h (d : Nat) : ShiftCandidate suffix i k d ↔ ShiftCandidate suffix (m - 1) k d := by
        grind [ShiftCandidate]
      simpa only [LeastShift, h, TimeM.ret_pure] using hleast k

private lemma preprocess_leastShift {σ m : Nat} (p : Vector (Fin σ) m) (k : Fin m) :
    LeastShift (computeZ p.reverse).ret.reverse (m - 1) k (preprocess p).ret.2[k.val] := by
  have hm : 0 < m := by have := k.isLt; omega
  rw [preprocess]
  simp only [TimeM.ret_bind, dite_eq_left hm, TimeM.ret_pure]
  refine suffixScan_min _ 0 _ (fun j => (reverseZ_isSuffix p j).1) (fun j => ?_) k
  have hb := borderScan_min (computeZ p.reverse).ret.reverse m (Nat.le_refl m) 0
    (Vector.replicate m m) (by omega) (by simp) (by grind [LeastFallback, Fallback]) j
  grind [LeastShift, ShiftCandidate, LeastFallback]

private lemma shiftCandidate_bounds {m : Nat} (suffix : Vector Nat m)
    (stop : Nat) (k : Fin m) (d : Nat) (hd : ShiftCandidate suffix stop k d) :
    0 < d ∧ d ≤ m := by
  grind [ShiftCandidate, Fallback]

@[no_expose] private def Strong {σ m : Nat} (p : Vector (Fin σ) m) (k : Fin m) (d : Nat) :
    Prop :=
  0 < d ∧
    (∀ t : Fin m, k.val < t.val → d ≤ t.val → p[t.val - d] = p[t.val]) ∧
    (d ≤ k.val → p[k.val - d] ≠ p[k.val])

/-- Let $s_j$ be the length of the longest common suffix of $p_0 \cdots p_j$ and $p$, where
$j = m - 1 - d$. If $t < m$, $d \le t$ and $m - 1 - t < s_j$, then $p_{t - d} = p_t$. -/
private lemma reverseZ_match {σ m : Nat} (p : Vector (Fin σ) m) (d : Nat) (j : Fin m)
    (hj : j.val = m - 1 - d) (t : Fin m) (hdt : d ≤ t.val)
    (hu : m - 1 - t.val < (computeZ p.reverse).ret.reverse[j.val]) :
    p[t.val - d] = p[t.val] := by
  have hh := (reverseZ_isSuffix p j).2.1 (m - 1 - t.val) hu
  have ha : j.val - (m - 1 - t.val) = t.val - d := by have := t.isLt; omega
  have hb : m - 1 - (m - 1 - t.val) = t.val := by have := t.isLt; omega
  simpa only [ha, hb] using hh

private lemma shiftCandidate_strong {σ m : Nat} (p : Vector (Fin σ) m) (k : Fin m)
    (d : Nat) (hd : ShiftCandidate (computeZ p.reverse).ret.reverse (m - 1) k d) :
    Strong p k d := by
  have hd0 := (shiftCandidate_bounds _ (m - 1) k d hd).1
  obtain (rfl | ⟨hdm, -, hkd, hs⟩) | ⟨j, hj, -, hs, rfl⟩ := hd
  · exact ⟨hd0, fun t _ _ => by omega, fun _ => by omega⟩
  · exact ⟨hd0, fun t _ hdt => reverseZ_match p d ⟨m - 1 - d, by omega⟩ rfl t hdt
      (by simp only; omega), fun _ => by omega⟩
  · refine ⟨hd0, fun t _ hdt => reverseZ_match p _ ⟨j, by omega⟩ (by simp only; omega) t hdt
      (by simp only; omega), fun hdk => ?_⟩
    have h := (reverseZ_isSuffix p ⟨j, by omega⟩).2.2
    simp only at h
    grind

private lemma strong_shiftCandidate {σ m : Nat} (p : Vector (Fin σ) m) (k : Fin m)
    (d : Nat) (hdm : d ≤ m) (hd : Strong p k d) :
    ShiftCandidate (computeZ p.reverse).ret.reverse (m - 1) k d := by
  by_cases hlast : d = m
  · exact Or.inl (Or.inl hlast)
  obtain ⟨hd0, hmatch, hne⟩ := hd
  have hprefix := reverseZ_prefix p ⟨m - 1 - d, by omega⟩
  have h1 := (hprefix (min (m - d) (m - 1 - k.val))).2 ⟨by simp only; omega, fun u hu => by
    have := hmatch ⟨m - 1 - u, by omega⟩ (by simp only; omega) (by simp only; omega)
    simp only at this
    grind⟩
  have hb := (reverseZ_isSuffix p ⟨m - 1 - d, by omega⟩).1
  have h2 := reverseZ_match p d ⟨m - 1 - d, by omega⟩ rfl k
  simp only at h1 hb h2
  by_cases hkd : k.val < d
  · exact Or.inl (Or.inr ⟨by omega, by omega, hkd, by omega⟩)
  · refine Or.inr ⟨m - 1 - d, by omega, by omega, ?_, by omega⟩
    by_contra
    exact hne (by omega) (h2 (by omega) (by omega))

/-- **Good-suffix table of Boyer–Moore preprocessing.** Let $p = p_0 \cdots p_{m-1}$ be a
pattern over the alphabet $\{0, \dots, \sigma - 1\}$, let $G$ be the good-suffix table computed
by the Boyer–Moore preprocessing of $p$, and let $i < m$. Call a positive integer $e$ an
admissible shift at $i$ if $p_{t - e} = p_t$ for every $t < m$ with $i < t$ and $e \le t$, and
$p_{i - e} \ne p_i$ whenever $e \le i$. Then $1 \le G_i \le m$ and $G_i$ is the least
admissible shift at $i$.

After a mismatch at position $i$, shifting by $G_i$ keeps the matched suffix
$p_{i+1} \cdots p_{m-1}$ aligned where it overlaps and, when $G_i \le i$, places the symbol
$p_{i - G_i} \ne p_i$ under the mismatched position. -/
public theorem preprocess_goodSuffix {σ m : Nat} (p : Vector (Fin σ) m) (i : Fin m) :
    let d := (preprocess p).ret.2[i.val]
    0 < d ∧ d ≤ m ∧
      (∀ t : Fin m, i.val < t.val → d ≤ t.val → p[t.val - d] = p[t.val]) ∧
      (d ≤ i.val → p[i.val - d] ≠ p[i.val]) ∧
      ∀ e, 0 < e →
        (∀ t : Fin m, i.val < t.val → e ≤ t.val → p[t.val - e] = p[t.val]) →
        (e ≤ i.val → p[i.val - e] ≠ p[i.val]) → d ≤ e := by
  dsimp only
  have hl := preprocess_leastShift p i
  have hb := shiftCandidate_bounds _ (m - 1) i _ hl.1
  have hs := shiftCandidate_strong p i _ hl.1
  refine ⟨hb.1, hb.2, hs.2.1, hs.2.2, ?_⟩
  intro e he hmatch hpred
  by_cases hem : e ≤ m
  · exact hl.2 e (strong_shiftCandidate p i e hem ⟨he, hmatch, hpred⟩)
  · omega

/-- **The full-match shift is the least period of the pattern.** Let $p = p_0 \cdots p_{m-1}$
be a nonempty pattern over the alphabet $\{0, \dots, \sigma - 1\}$ and let $G$ be the good-suffix
table computed by the Boyer–Moore preprocessing of $p$. Then $1 \le G_0 \le m$,
$p_{t - G_0} = p_t$ for every $t < m$ with $G_0 \le t$, and $G_0 \le e$ for every positive
integer $e$ such that $p_{t - e} = p_t$ for every $t < m$ with $e \le t$. That is, $G_0$ is the
least positive period of $p$.

So after a full match the matcher may shift by $G_0$ without discarding overlapping
occurrences. -/
public theorem preprocess_fullMatch {σ m : Nat} (p : Vector (Fin σ) m) (hm : 0 < m) :
    let d := (preprocess p).ret.2[0]
    0 < d ∧ d ≤ m ∧
      (∀ t : Fin m, d ≤ t.val → p[t.val - d] = p[t.val]) ∧
      ∀ e, 0 < e → (∀ t : Fin m, e ≤ t.val → p[t.val - e] = p[t.val]) → d ≤ e := by
  have hg := preprocess_goodSuffix p ⟨0, hm⟩
  dsimp only at hg ⊢
  refine ⟨hg.1, hg.2.1, ?_, ?_⟩
  · intro t hdt
    exact hg.2.2.1 t (by omega) hdt
  · intro e he hperiod
    apply hg.2.2.2.2 e he
    · intro t _ ht
      exact hperiod t ht
    · intro hzero
      omega

end Cslib.Algorithms.Lean.StringMatching.BoyerMoore
