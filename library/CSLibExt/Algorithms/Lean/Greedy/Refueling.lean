/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Find
import Mathlib.Tactic

/-!
# The fewest refueling stops by going as far as possible

A car drives along a road from the start to the destination, with stations on the way and a tank
that lasts for a distance $C$. The trip is possible exactly when every gap between consecutive
points is at most $C$. Then stopping at the farthest station within range, each time the destination
is out of range, uses the fewest stops: greedy stays ahead, its $j$-th stop being at least as far as
the $j$-th stop of every plan.

* `IsPlan`, `farthest`, `greedyFrom`, `greedy`: plans, the farthest point within range and the
  greedy plan.
* `exists_isPlan_iff`: a plan exists exactly when every gap is within range.
* `isPlan_greedy`, `length_greedy_le`: the greedy plan is then a plan, with the fewest stops.

**Reading.** With the points $0, 3, 5, 9, 10$ and the range $5$, greedy stops at $5$ and reaches
$10$ from there, one stop, while stopping at every station takes three (tests).

## References

* J. Kleinberg and É. Tardos, *Algorithm Design*, Addison-Wesley (2006), Chapter 4.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Refueling

/-- **A plan of the trip.** For positions $d_0 < d_1 < \dots < d_{n+1}$ of the start $0$, the
stations $1, \dots, n$ and the destination $n + 1$ on a road, and a range $C$, a list of indices
that starts at $0$, ends at $n + 1$ and increases, each step going at most the distance $C$:
$d_j - d_i \le C$ for consecutive indices $i < j$. The indices other than the first and the last are
the stops.

Source: in substance, J. Kleinberg and É. Tardos, *Algorithm Design*, Addison-Wesley (2006), Chapter
4. -/
def IsPlan (d : ℕ → ℝ) (C : ℝ) (n : ℕ) (s : List ℕ) : Prop :=
  s.head? = some 0 ∧ s.getLast? = some (n + 1) ∧ s.IsChain (fun i j => i < j ∧ d j - d i ≤ C)

/-- **The farthest point within range.** For positions $d_0 < d_1 < \dots < d_{n+1}$ of the start
$0$, the stations $1, \dots, n$ and the destination $n + 1$ on a road, and a range $C$, and an index
$i$, the largest index $j \le n + 1$ with $d_j \le d_i + C$, the destination included. It is at most
$i$ when no point beyond $i$ is within range, and $i$ itself then when $C \ge 0$; when no index
satisfies the condition it is $0$.

Source: in substance, J. Kleinberg and É. Tardos, *Algorithm Design*, Addison-Wesley (2006), Chapter
4. -/
noncomputable def farthest (d : ℕ → ℝ) (C : ℝ) (n i : ℕ) : ℕ :=
  Nat.findGreatest (fun j => d j ≤ d i + C) (n + 1)

/-- **Greedy from a station, with fuel.** For positions $d_0 < d_1 < \dots < d_{n+1}$ of the start
$0$, the stations $1, \dots, n$ and the destination $n + 1$ on a road, and a range $C$, a fuel $k$
and an index $i$: stopping at the farthest station within range, each time the destination is out of
range. From $i$ it goes to the farthest point within range and goes on from there, and it stops when
that point is not ahead of $i$, which happens at the destination. When the fuel runs out it returns
the list $[i]$ of the current index; the fuel $n + 1$ suffices.

Source: in substance, J. Kleinberg and É. Tardos, *Algorithm Design*, Addison-Wesley (2006), Chapter
4. -/
noncomputable def greedyFrom (d : ℕ → ℝ) (C : ℝ) (n : ℕ) : ℕ → ℕ → List ℕ
  | 0, i => [i]
  | k + 1, i => if farthest d C n i ≤ i then [i] else i :: greedyFrom d C n k (farthest d C n i)

/-- **The greedy plan.** For positions $d_0 < d_1 < \dots < d_{n+1}$ of the start $0$, the stations
$1, \dots, n$ and the destination $n + 1$ on a road, and a range $C$, greedy from the start $0$ with
the fuel $n + 1$: stopping at the farthest station within range, each time the destination is out of
range.

Source: in substance, J. Kleinberg and É. Tardos, *Algorithm Design*, Addison-Wesley (2006), Chapter
4. -/
noncomputable def greedy (d : ℕ → ℝ) (C : ℝ) (n : ℕ) : List ℕ := greedyFrom d C n (n + 1) 0

variable {d : ℕ → ℝ} {C : ℝ} {n : ℕ}

-- In a chain of increasing steps whose last element is `L`, every element is at most `L`.
private theorem head_le_of_chain {d : ℕ → ℝ} {C : ℝ} {L : ℕ} :
    ∀ (a : ℕ) (rest : List ℕ), (a :: rest).IsChain (fun i j => i < j ∧ d j - d i ≤ C) →
      (a :: rest).getLast? = some L → a ≤ L
  | a, [], _, hl => by simp at hl; omega
  | a, b :: rest, hc, hl => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hl
    have := head_le_of_chain b rest hc.2 hl
    omega

-- Along a chain of steps within range from `a` to `n + 1`, every gap after `a` is within range.
private theorem gap_le_of_chain (hd : StrictMonoOn d (Set.Iic (n + 1))) :
    ∀ (a : ℕ) (rest : List ℕ), (a :: rest).IsChain (fun i j => i < j ∧ d j - d i ≤ C) →
      (a :: rest).getLast? = some (n + 1) → ∀ i, a ≤ i → i ≤ n → d (i + 1) - d i ≤ C
  | a, [], _, hl, i, hai, hin => by simp at hl; omega
  | a, b :: rest, hc, hl, i, hai, hin => by
    rw [List.isChain_cons_cons] at hc
    rw [List.getLast?_cons_cons] at hl
    have hb := head_le_of_chain b rest hc.2 hl
    by_cases hib : i < b
    · have h1 : d (i + 1) ≤ d b := hd.monotoneOn (by simp; omega) (by simpa using hb) (by omega)
      have h2 : d a ≤ d i := hd.monotoneOn (by simp; omega) (by simp; omega) hai
      linarith [hc.1.2]
    · exact gap_le_of_chain hd b rest hc.2 hl i (by omega) hin

-- When every gap is within range, the farthest point within range of a station `i ≤ n` lies
-- strictly ahead, at most at the destination, and within range.
private theorem farthest_spec (hC : ∀ i ≤ n, d (i + 1) - d i ≤ C) {i : ℕ} (hi : i ≤ n) :
    i < farthest d C n i ∧ farthest d C n i ≤ n + 1 ∧
      d (farthest d C n i) - d i ≤ C := by
  have hP : d (i + 1) ≤ d i + C := by linarith [hC i hi]
  refine ⟨Nat.lt_of_succ_le (Nat.le_findGreatest (by omega) hP), Nat.findGreatest_le _, ?_⟩
  have := Nat.findGreatest_spec (P := fun j => d j ≤ d i + C) (by omega : i + 1 ≤ n + 1) hP
  simp only [farthest]
  linarith

-- From the destination, greedy stays there.
private theorem greedyFrom_last (k : ℕ) : greedyFrom d C n k (n + 1) = [n + 1] := by
  cases k with
  | zero => rfl
  | succ k =>
    have h : farthest d C n (n + 1) ≤ n + 1 := Nat.findGreatest_le _
    rw [greedyFrom, ite_eq_left h]

-- With every gap within range and enough fuel, greedy from a station is a chain of steps within
-- range that ends at the destination.
private theorem greedyFrom_spec (hd : StrictMonoOn d (Set.Iic (n + 1)))
    (hC : ∀ i ≤ n, d (i + 1) - d i ≤ C) :
    ∀ (k i : ℕ), i ≤ n + 1 → n + 1 - i ≤ k →
      (greedyFrom d C n k i).head? = some i ∧ (greedyFrom d C n k i).getLast? = some (n + 1) ∧
        (greedyFrom d C n k i).IsChain (fun i j => i < j ∧ d j - d i ≤ C)
  | 0, i, hi, hk => by
    obtain rfl : i = n + 1 := by omega
    simp [greedyFrom]
  | k + 1, i, hi, hk => by
    rcases Nat.lt_or_ge i (n + 1) with hlt | hge
    · obtain ⟨h1, h2, h3⟩ := farthest_spec hC (show i ≤ n by omega)
      rw [greedyFrom, ite_eq_right (by omega)]
      obtain ⟨ih1, ih2, ih3⟩ := greedyFrom_spec hd hC k (farthest d C n i) h2 (by omega)
      obtain ⟨t, ht⟩ : ∃ t, greedyFrom d C n k (farthest d C n i) =
          farthest d C n i :: t := by
        cases hg : greedyFrom d C n k (farthest d C n i) with
        | nil => rw [hg] at ih1; exact absurd ih1 (by simp)
        | cons x t =>
          rw [hg] at ih1
          simp only [List.head?_cons, Option.some.injEq] at ih1
          exact ⟨t, by rw [ih1]⟩
      rw [ht] at ih2 ih3 ⊢
      refine ⟨rfl, ?_, List.IsChain.cons_cons ⟨h1, h3⟩ ih3⟩
      rw [List.getLast?_cons_cons]
      exact ih2
    · obtain rfl : i = n + 1 := by omega
      rw [greedyFrom_last]
      simp

/-- **When every gap is within range, the greedy plan is a plan.** For positions
$d_0 < d_1 < \dots < d_{n+1}$ of the start $0$, the stations $1, \dots, n$ and the destination
$n + 1$ on a road, and a range $C$, if $d_{i+1} - d_i \le C$ for every $i \le n$, then the greedy
plan starts at $0$, ends at the destination and goes at most $C$ at each step.

Source: in substance, J. Kleinberg and É. Tardos, *Algorithm Design*, Addison-Wesley (2006), Chapter
4. -/
theorem isPlan_greedy (hd : StrictMonoOn d (Set.Iic (n + 1)))
    (hC : ∀ i ≤ n, d (i + 1) - d i ≤ C) : IsPlan d C n (greedy d C n) :=
  greedyFrom_spec hd hC (n + 1) 0 (Nat.zero_le _) (by omega)

/-- **A plan exists exactly when every gap is within range.** For positions
$d_0 < d_1 < \dots < d_{n+1}$ of the start $0$, the stations $1, \dots, n$ and the destination
$n + 1$ on a road, and a range $C$, a plan exists if and only if $d_{i+1} - d_i \le C$ for every
$i \le n$.

Source: in substance, J. Kleinberg and É. Tardos, *Algorithm Design*, Addison-Wesley (2006), Chapter
4. -/
theorem exists_isPlan_iff (hd : StrictMonoOn d (Set.Iic (n + 1))) :
    (∃ s, IsPlan d C n s) ↔ ∀ i ≤ n, d (i + 1) - d i ≤ C := by
  constructor
  · rintro ⟨s, h1, h2, h3⟩ i hi
    cases s with
    | nil => simp at h1
    | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      exact gap_le_of_chain hd 0 rest h3 h2 i (Nat.zero_le _) hi
  · intro hC
    exact ⟨_, isPlan_greedy hd hC⟩

-- Greedy stays ahead: from a station at least as far as the head of a chain to the destination,
-- greedy uses at most as many points as that chain.
private theorem length_greedyFrom_le (hd : StrictMonoOn d (Set.Iic (n + 1)))
    (hC : ∀ i ≤ n, d (i + 1) - d i ≤ C) :
    ∀ (a : ℕ) (rest : List ℕ), (a :: rest).IsChain (fun i j => i < j ∧ d j - d i ≤ C) →
      (a :: rest).getLast? = some (n + 1) → ∀ (k g : ℕ), a ≤ g → g ≤ n + 1 → n + 1 - g ≤ k →
        (greedyFrom d C n k g).length ≤ (a :: rest).length
  | a, [], _, hl, k, g, hag, hg, hk => by
    simp at hl
    obtain rfl : g = n + 1 := by omega
    rw [greedyFrom_last]
    simp
  | a, b :: rest, hc, hl, k, g, hag, hg, hk => by
    rcases Nat.lt_or_ge g (n + 1) with hlt | hge
    · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [List.isChain_cons_cons] at hc
      rw [List.getLast?_cons_cons] at hl
      have hb := head_le_of_chain b rest hc.2 hl
      obtain ⟨h1, h2, h3⟩ := farthest_spec hC (show g ≤ n by omega)
      -- the farthest point within range of `g` is at least as far as `b`
      have hbf : b ≤ farthest d C n g := by
        refine Nat.le_findGreatest hb ?_
        have : d a ≤ d g := hd.monotoneOn (by simp; omega) (by simpa using hg) hag
        linarith [hc.1.2]
      rw [greedyFrom, ite_eq_right (by omega), List.length_cons, List.length_cons]
      have := length_greedyFrom_le hd hC b rest hc.2 hl k (farthest d C n g) hbf h2 (by omega)
      omega
    · obtain rfl : g = n + 1 := by omega
      rw [greedyFrom_last]
      simp

/-- **Greedy uses the fewest stops.** For positions $d_0 < d_1 < \dots < d_{n+1}$ of the start $0$,
the stations $1, \dots, n$ and the destination $n + 1$ on a road, and a range $C$, every plan has at
least as many stops as the greedy plan. The number of stops of a plan is its length minus $2$, so
the statement compares lengths.

Source: in substance, J. Kleinberg and É. Tardos, *Algorithm Design*, Addison-Wesley (2006), Chapter
4. -/
theorem length_greedy_le (hd : StrictMonoOn d (Set.Iic (n + 1))) {s : List ℕ}
    (hs : IsPlan d C n s) : (greedy d C n).length ≤ s.length := by
  have hC := (exists_isPlan_iff hd).1 ⟨s, hs⟩
  obtain ⟨h1, h2, h3⟩ := hs
  cases s with
  | nil => simp at h1
  | cons a rest =>
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    exact length_greedyFrom_le hd hC 0 rest h3 h2 (n + 1) 0 le_rfl (Nat.zero_le _) (by omega)

end Cslib.Algorithms.Lean.Refueling
