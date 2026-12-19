/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.MeteredParkingFunctions
public import MathlibExt.Combinatorics.Enumerative.ParkingFunction
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Rotate
import MathlibExt.Combinatorics.Enumerative.MeteredParkingOutcome
import MathlibExt.Combinatorics.Enumerative.PollakPartialParkingFunctions

/-!
# Metered parking with a long meter

When the meter remembers all earlier arrivals, metered parking succeeds exactly for
classical partial parking functions (`isMeteredParkingFunction_iff_of_le`). For `n` positive,
with meter `n - 1` and more than `n` cars, the first `n` must park classically. Subsequent
cars must prefer a spot no higher than the unique vacancy, which cycles through the first
`n` outcomes in their original order.

## References

* Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking Functions*,
  INTEGERS 25 (2025), Article A73, pp. 1–37, Proposition 3 (p. 8) and Theorem 6 (pp. 29–30).
  <https://math.colgate.edu/~integers/z73/z73.pdf>
* The full-prefix counting argument extends the one-arrival argument of `last_car_iff` in
  `MathlibExt.Combinatorics.Enumerative.MeteredParkingOneVacancy` to an arbitrary tail.
-/

namespace MetaMathlibExt

open PollakPartialParking

namespace isMeteredParkingFunction_iff_of_le

-- Searching the spots in increasing order finds the minimum of the free spots.
private theorem find?_eq_linFirstFree {n : ℕ} (a : Fin n) {occupied : List ℕ}
    {occ : Finset (Fin n)} (hocc : ∀ s : Fin n, s ∈ occ ↔ s.val ∈ occupied) :
    (List.range' a (n - a)).find? (fun s => decide (s ∉ occupied)) =
      (linFirstFree n occ a).map Fin.val := by
  let free := Finset.univ.filter (fun s : Fin n => a.val ≤ s.val ∧ s ∉ occ)
  have mem_free (s : Fin n) : s ∈ free ↔ a.val ≤ s.val ∧ s.val ∉ occupied := by
    simp [free, hocc]
  unfold linFirstFree
  split_ifs with h
  · let x := free.min' h
    have hx := (mem_free x).mp (free.min'_mem h)
    change _ = some x.val
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simpa using hx.2, x.val - a.val, by simp; omega, by simp; omega, ?_⟩
    intro j hj
    simp only [List.getElem_range', Nat.one_mul, Bool.not_eq_true', decide_eq_false_iff_not,
      not_not]
    by_contra hfree
    let s : Fin n := ⟨a.val + j, by omega⟩
    have hle : x ≤ s := free.min'_le s ((mem_free s).mpr ⟨by dsimp [s]; omega, hfree⟩)
    change x.val ≤ a.val + j at hle
    omega
  · apply List.find?_eq_none.mpr
    intro s hs
    have hmem := List.mem_range'_1.mp hs
    let spot : Fin n := ⟨s, by omega⟩
    simpa using fun hn => h ⟨spot, (mem_free spot).mpr ⟨hmem.1, hn⟩⟩

-- Linear probing stops at the first failure. The metered history retains that failure,
-- or, if all cars have parked, records exactly the occupied spots.
private def Agrees {k n : ℕ} (out : List (Option ℕ)) :
    Option {occ : Finset (Fin n) // occ.card ≤ k} → Prop
  | none => none ∈ out
  | some occ => none ∉ out ∧ ∀ s : Fin n, s ∈ occ.val ↔ s.val ∈ out.filterMap id

private theorem prefix_agrees {m n t : ℕ} (ht : m - 1 ≤ t) (f : Fin m → Fin n)
    (k : ℕ) (hk : k ≤ m) :
    let prefs := List.ofFn fun i => (f i : ℕ)
    let out := meteredOutcome t n (prefs.take k)
    out.length = k ∧ Agrees out (linOccAux m n f k) := by
  intro prefs
  dsimp only
  induction k with
  | zero => simp [meteredOutcome, linOccAux, Agrees]
  | succ k ih =>
    have hkm : k < m := by omega
    let out := meteredOutcome t n (prefs.take k)
    let a := f ⟨k, hkm⟩
    obtain ⟨hlen, hagree⟩ : out.length = k ∧ Agrees out (linOccAux m n f k) := ih hkm.le
    have hdrop : out.length - t = 0 := by omega
    let next := (List.range' a (n - a)).find? (fun s => decide (s ∉ out.filterMap id))
    have hstep : meteredOutcome t n (prefs.take (k + 1)) = out ++ [next] := by
      rw [List.take_succ_eq_append_getElem (by simpa [prefs] using hkm)]
      simp only [prefs, List.getElem_ofFn, meteredOutcome, List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      change out ++ [(List.range' a (n - a)).find? (fun s =>
        decide (s ∉ (out.drop (out.length - t)).filterMap id))] = _
      rw [hdrop, List.drop_zero]
    rw [hstep]
    refine ⟨by simp [hlen], ?_⟩
    cases hprev : linOccAux m n f k with
    | none =>
      rw [hprev] at hagree
      simpa only [linOccAux, hprev, Agrees] using List.mem_append_left [next] hagree
    | some occ =>
      rw [hprev] at hagree
      obtain ⟨hsuccess, hocc⟩ := hagree
      rw [show next = (linFirstFree n occ.val a).map Fin.val from find?_eq_linFirstFree a hocc]
      cases hspot : linFirstFree n occ.val (f ⟨k, hkm⟩) with
      | none => simp [linOccAux, hprev, hkm, hspot, Agrees]
      | some x =>
        simp [linOccAux, hprev, hkm, hspot, Agrees, hsuccess, hocc, List.filterMap_append,
          Fin.val_inj, or_comm]

end isMeteredParkingFunction_iff_of_le

/-- **Metered parking functions with a long meter are classical.** Let $m \le n$ and
$t \ge m - 1$. A map $f : \{0, \dots, m-1\} \to \{0, \dots, n-1\}$ is a $t$-metered parking
function if and only if it is a partial parking function with $m$ cars and $n$ spots.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Proposition 3 (`integers-2025-A73-prop-3`). -/
public theorem isMeteredParkingFunction_iff_of_le {m n t : ℕ} (ht : m - 1 ≤ t)
    (hmn : m ≤ n) (f : Fin m → Fin n) :
    IsMeteredParkingFunction t f ↔ IsPartialParkingFunction m n f := by
  rw [← linSuccess_iff_isPartialParkingFunction m n f hmn]
  have h := (isMeteredParkingFunction_iff_of_le.prefix_agrees ht f m le_rfl).2
  simp only [List.take_of_length_le (by simp : (List.ofFn fun i => (f i : ℕ)).length ≤ m)] at h
  unfold IsMeteredParkingFunction LinSuccess
  cases hs : linOccAux m n f m with
  | none =>
    rw [hs] at h
    exact ⟨fun hall => (hall none h rfl).elim, by simp⟩
  | some occ =>
    rw [hs] at h
    exact ⟨fun _ => rfl, fun _ o ho heq => h.1 (heq ▸ ho)⟩

-- The head of the last full cycle is the only available spot for the next car.
private theorem meteredOutcome_append_recycle {n s : ℕ} {prefs rest : List ℕ}
    {done : List (Option ℕ)} (hlen : rest.length + 1 = n) (hs : s < n) (hnd : s ∉ rest)
    (hfull : ∀ x < n, x ∈ s :: rest)
    (hout : meteredOutcome (n - 1) n prefs = done ++ (s :: rest).map some) (a : ℕ) :
    meteredOutcome (n - 1) n (prefs ++ [a]) =
      meteredOutcome (n - 1) n prefs ++ [if a ≤ s then some s else none] := by
  let out := meteredOutcome (n - 1) n prefs
  have hdrop : out.length - (n - 1) = done.length + 1 := by
    simp only [out, hout, List.length_append, List.length_map, List.length_cons]
    omega
  have hactive : (out.drop (out.length - (n - 1))).filterMap id = rest := by
    rw [hdrop]
    simp [out, hout, List.drop_append, List.drop_of_length_le, List.filterMap_map]
  rw [meteredOutcome_append_singleton]
  change out ++ [(List.range' a (n - a)).find? (fun x =>
    decide (x ∉ (out.drop (out.length - (n - 1))).filterMap id))] = _
  rw [hactive]
  congr 2
  let choices := List.range' a (n - a)
  let next := choices.find? (fun x => decide (x ∉ rest))
  change next = _
  have hspot {x : ℕ} (hx : x ∈ choices) (hfree : x ∉ rest) : x = s := by
    obtain ⟨_, hhi⟩ := List.mem_range'_1.mp hx
    exact (List.mem_cons.mp (hfull x (by omega))).resolve_right hfree
  by_cases ha : a ≤ s
  · rw [ite_eq_left ha]
    cases hnext : next with
    | none =>
      have hmem : s ∈ choices := List.mem_range'_1.mpr ⟨ha, by omega⟩
      exact False.elim (List.find?_eq_none.mp hnext s hmem (by simpa using hnd))
    | some x =>
      exact congrArg some (hspot (List.mem_of_find?_eq_some hnext) (by
        simpa using List.find?_some hnext))
  · rw [ite_eq_right ha]
    apply List.find?_eq_none.mpr
    intro x hx hfree
    have hlo := (List.mem_range'_1.mp hx).1
    exact ha (hlo.trans_eq (hspot hx (of_decide_eq_true hfree)))

-- The last n spots are a rotation of the first full history whenever the run succeeds.
private theorem meteredOutcome_periodic {n : ℕ} (hn : 0 < n) {start spots : List ℕ}
    (hout : meteredOutcome (n - 1) n start = spots.map some)
    (hlen : spots.length = n) (hnd : spots.Nodup) (hfull : ∀ s, s ∈ spots ↔ s < n)
    (tail : List ℕ) :
    (none ∉ meteredOutcome (n - 1) n (start ++ tail) ↔ ∀ i : Fin tail.length,
      ∃ s, spots[i.val % n]? = some s ∧ tail[i.val] ≤ s) ∧
    (none ∉ meteredOutcome (n - 1) n (start ++ tail) → ∃ done : List (Option ℕ),
      meteredOutcome (n - 1) n (start ++ tail) = done ++ (spots.rotate tail.length).map some) := by
  induction tail using List.reverseRecOn with
  | nil => simp [hout]
  | append_singleton tail a ih =>
    let P (l : List ℕ) := ∀ i : Fin l.length, ∃ s, spots[i.val % n]? = some s ∧ l[i.val] ≤ s
    have hlast : (tail ++ [a])[tail.length]'(by simp) = a := by simp
    have hsplit : P (tail ++ [a]) ↔ P tail ∧ ∃ s, spots[tail.length % n]? = some s ∧ a ≤ s := by
      constructor
      · intro h
        refine ⟨fun i => ?_, ?_⟩
        · simpa only [List.getElem_append_left i.isLt] using
            h ⟨i.val, by
              rw [List.length_append, List.length_singleton]
              exact i.isLt.trans (Nat.lt_succ_self _)⟩
        · simpa only [hlast] using h ⟨tail.length, by simp⟩
      · rintro ⟨hprev, hnext⟩ ⟨i, hi⟩
        by_cases hlt : i < tail.length
        · simpa only [List.getElem_append_left hlt] using hprev ⟨i, hlt⟩
        · have heq : i = tail.length := by
            simp only [List.length_append, List.length_singleton] at hi
            omega
          subst i
          simpa only [hlast] using hnext
    change (_ ↔ P (tail ++ [a])) ∧ _
    rw [hsplit, ← List.append_assoc]
    by_cases hprev : none ∈ meteredOutcome (n - 1) n (start ++ tail)
    · have hnext : none ∈ meteredOutcome (n - 1) n ((start ++ tail) ++ [a]) := by
        rw [meteredOutcome_append_singleton]
        exact List.mem_append_left _ hprev
      refine ⟨iff_of_false (fun h => h hnext) ?_, fun h => (h hnext).elim⟩
      exact fun h => ih.1.mpr h.1 hprev
    · obtain ⟨done, hstate⟩ := ih.2 hprev
      have hrotlen := List.length_rotate spots tail.length
      cases hrot : spots.rotate tail.length with
      | nil =>
        simp [hrot, hlen] at hrotlen
        omega
      | cons s rest =>
        have hs : s < n := (hfull s).mp (List.mem_rotate.mp (hrot ▸ List.mem_cons_self))
        have hsr : s ∉ rest := (List.nodup_cons.mp (hrot ▸ List.nodup_rotate.mpr hnd)).1
        have hfull' (x : ℕ) (hx : x < n) : x ∈ s :: rest :=
          hrot ▸ List.mem_rotate.mpr ((hfull x).mpr hx)
        have hstep := meteredOutcome_append_recycle (by simpa [hrot, hlen] using hrotlen)
          hs hsr hfull' (hrot ▸ hstate) a
        have hsidx : spots[tail.length % n]? = some s := by
          have hget := List.getElem?_rotate (l := spots) (n := tail.length) (m := 0)
            (hlen.symm ▸ hn)
          simpa [hrot, hlen] using hget.symm
        have hpass : none ∉ meteredOutcome (n - 1) n ((start ++ tail) ++ [a]) ↔ a ≤ s := by
          rw [hstep]
          by_cases ha : a ≤ s <;> simp [ha, hprev]
        have hbefore : P tail := ih.1.mp hprev
        refine ⟨by rw [hpass, hsidx]; simp [hbefore], ?_⟩
        intro hsuccess
        have ha := hpass.mp hsuccess
        refine ⟨done ++ [some s], ?_⟩
        rw [hstep, ite_eq_left ha, hstate, List.length_append, List.length_singleton,
          ← List.rotate_rotate, hrot, List.rotate_cons_succ, List.rotate_zero]
        simp [List.map_append, List.append_assoc]

-- Use the threshold characterizations so the two parking predicates stay opaque.
private theorem isPartialParkingFunction_succ_self_iff {n : ℕ} (f : Fin (n + 1) → Fin (n + 1)) :
    IsPartialParkingFunction (n + 1) (n + 1) f ↔ IsParkingFunction (n + 1) f := by
  rw [← Fin.cons_self_tail f, isPartialParkingFunction_cons_iff,
    isParkingFunction_iff_card_filter_ge]
  simp only [Fin.card_filter_univ_succ', Fin.cons_zero, Fin.cons_succ]

/-- **Metered parking functions with meter $n - 1$ and more cars than spots.** Let $k > 0$ and
$f : \{0, \dots, n+k-1\} \to \{0, \dots, n-1\}$, and let $\pi_0, \dots, \pi_{n-1}$ be the
$(n-1)$-metered outcome of the first $n$ preferences $(f(0), \dots, f(n-1))$ on $n$ spots, where
$\pi_c$ is the spot in which car $c$ parks, if it parks. Then $f$ is an $(n-1)$-metered parking
function if and only if $(f(0), \dots, f(n-1))$ is a parking function and, for every
$i \in \{0, \dots, k-1\}$, car $i \bmod n$ parks in this outcome and $f(n + i) \le \pi_{i \bmod n}$.

The outcome is read periodically: the later preferences $f(n), f(n+1), \dots$ are compared with
$\pi_0, \dots, \pi_{n-1}, \pi_0, \dots$ in turn.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Theorem 6 (`integers-2025-A73-thm-6`). -/
public theorem isMeteredParkingFunction_pred_iff {n k : ℕ} (hk : 0 < k)
    (f : Fin (n + k) → Fin n) :
    IsMeteredParkingFunction (n - 1) f ↔
      IsParkingFunction n (fun i => f (Fin.castAdd k i)) ∧
        ∀ i : Fin k, ∃ s, (meteredOutcome (n - 1) n
            (List.ofFn fun i : Fin n => (f (Fin.castAdd k i) : ℕ)))[(i : ℕ) % n]? = some (some s) ∧
          (f (Fin.natAdd n i) : ℕ) ≤ s := by
  cases n with
  | zero => exact (Fin.elim0 (f ⟨0, by simpa using hk⟩))
  | succ n =>
    let g (i : Fin (n + 1)) := f (Fin.castAdd k i)
    let start := List.ofFn fun i => (g i : ℕ)
    let tail := List.ofFn fun i : Fin k => (f (Fin.natAdd (n + 1) i) : ℕ)
    have hwords : (List.ofFn fun i => (f i : ℕ)) = start ++ tail := List.ofFn_add
    have hclass : IsParkingFunction (n + 1) g ↔ none ∉ meteredOutcome n (n + 1) start :=
      isPartialParkingFunction_succ_self_iff g |>.symm.trans
        ((isMeteredParkingFunction_iff_of_le (by omega) le_rfl g).symm.trans
          (isMeteredParkingFunction_iff_none_notMem_meteredOutcome g))
    change IsMeteredParkingFunction n f ↔ IsParkingFunction (n + 1) g ∧
      ∀ i : Fin k, ∃ s, (meteredOutcome n (n + 1) start)[i.val % (n + 1)]? = some (some s) ∧
        (f (Fin.natAdd (n + 1) i) : ℕ) ≤ s
    rw [isMeteredParkingFunction_iff_none_notMem_meteredOutcome, hwords, hclass]
    by_cases hbase : none ∈ meteredOutcome n (n + 1) start
    · have hprefix : meteredOutcome n (n + 1) start =
          (meteredOutcome n (n + 1) (start ++ tail)).take start.length := by
        simpa using meteredOutcome_take n (n + 1) start.length (start ++ tail) (by simp)
      have hfail := List.mem_of_mem_take (hprefix ▸ hbase)
      simp [hbase, hfail]
    · obtain ⟨spots, hout, hlen, hnd, hsub⟩ := meteredOutcome_distinct_of_length_le start
        (by simp [start]) hbase
      have hlen' : spots.length = n + 1 := by simpa [start] using hlen
      have hset : spots.toFinset = Finset.range (n + 1) := by
        apply Finset.eq_of_subset_of_card_le
        · intro s hs
          exact Finset.mem_range.mpr (List.mem_range.mp (hsub (List.mem_toFinset.mp hs)))
        · simp [List.toFinset_card_of_nodup hnd, hlen']
      have hfull (s : ℕ) : s ∈ spots ↔ s < n + 1 := by
        simpa using (show s ∈ spots.toFinset ↔ s ∈ Finset.range (n + 1) by rw [hset])
      have hperiod := (meteredOutcome_periodic (n := n + 1) (by omega) hout hlen' hnd hfull tail).1
      change (none ∉ meteredOutcome n (n + 1) (start ++ tail) ↔ _) at hperiod
      rw [hperiod]
      have hentry (i s : ℕ) :
          (meteredOutcome n (n + 1) start)[i]? = some (some s) ↔ spots[i]? = some s := by
        rw [hout, List.getElem?_map]
        cases spots[i]? <;> simp
      rw [and_iff_right hbase]
      simp only [hentry]
      constructor
      · intro h i
        simpa [tail] using h ⟨i.val, by simp [tail]⟩
      · intro h i
        have hi : i.val < k := by simpa [tail] using i.isLt
        simpa [tail] using h ⟨i.val, hi⟩

end MetaMathlibExt
