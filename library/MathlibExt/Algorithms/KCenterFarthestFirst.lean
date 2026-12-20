/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Cslib.Algorithms.Lean.TimeM
public import MathlibExt.Algorithms.KCenterObjective
public import Mathlib.Order.Interval.Finset.Fin
import MathlibExt.Algorithms.KCenter
import Mathlib.Data.List.MinMax

/-!
# Gonzalez's farthest-first traversal for metric k-center

Farthest-first traversal picks an arbitrary first center in a finite set of points and then, at
each step, a point at maximum distance from the centers chosen so far, the distance from a point
to a set of centers being the least distance to one of them. On a finite metric space its `k`
centers are distinct when there are at least `k` points, and their radius, the largest distance
from a point to its nearest center, is at most twice the optimal `k`-center radius.

## Main definitions

* `MathlibExt.KCenterObjective.farthestFirst`: farthest-first traversal, with its running time
  counted in distance evaluations.

## Main results

* `MathlibExt.KCenterObjective.farthestFirst_two_approximation`: on a nonempty finite metric
  space, farthest-first traversal returns `k` centers, distinct when `k ≤ #V`, whose radius is at
  most twice the optimal `k`-center radius, after $n k (k - 1) / 2$ distance evaluations for $n$
  listed points.

## Conventions

Running time is counted with CSLib's `TimeM`: one tick per distance from a point to a center.

## References

* [T. F. Gonzalez, *Clustering to minimize the maximum intercluster distance* (not read;
  unverified)][gonzalez1985clustering]
* [D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms* (not read;
  unverified)][williamson2011design]
-/

public section

open scoped NNReal

namespace MathlibExt.KCenterObjective

variable {α : Type*}

-- Main's `kcenter_separation_impossible` for a distance `d` with the pseudometric laws on `V`:
-- points of `V`, more than `k` of them and pairwise more than `2 r` apart, cannot all lie within
-- `r` of at most `k` centers in `V`.
private theorem separation_impossible {d : α → α → ℝ≥0} {V : Finset α}
    (hd : HasPseudometricLaws d V) {k : ℕ} {r : ℝ≥0} {O P : Finset α} (hOV : O ⊆ V)
    (hPV : P ⊆ V) (hO : O.card ≤ k) (hP : k < P.card) (hcov : ∀ x ∈ P, ∃ o ∈ O, d x o ≤ r)
    (hsep : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 2 * r < d x y) : False := by
  classical
  obtain ⟨h0, hsymm, htri⟩ := hd
  let _ : PseudoMetricSpace {x // x ∈ V} :=
    { dist := fun x y => (d x y : ℝ)
      dist_self := fun x => by simp [h0 x x.2]
      dist_comm := fun x y => by simp [hsymm x x.2 y y.2]
      dist_triangle := fun x y z => by exact_mod_cast htri x x.2 y y.2 z z.2 }
  refine kcenter_separation_impossible (k := k) (r := (r : ℝ)) (O.subtype (· ∈ V))
    (P.subtype (· ∈ V)) ?_ ?_ ?_ ?_
  · rwa [Finset.card_subtype, Finset.filter_true_of_mem hOV]
  · rwa [Finset.card_subtype, Finset.filter_true_of_mem hPV]
  · intro x hx
    obtain ⟨o, ho, hxo⟩ := hcov x (Finset.mem_subtype.mp hx)
    exact ⟨⟨o, hOV ho⟩, Finset.mem_subtype.mpr ho, by exact_mod_cast hxo⟩
  · intro x hx y hy hxy
    have h := hsep x (Finset.mem_subtype.mp hx) y (Finset.mem_subtype.mp hy)
      fun h => hxy (Subtype.ext h)
    change (2 : ℝ) * r < (d x y : ℝ)
    exact_mod_cast h

-- Every farthest-first traversal `c₀, …, c_{k-1}` of `V` (points of `V`, each at least as far
-- from the earlier centers as every point of `V`) has distinct centers when `k ≤ #V`, and radius at
-- most `2 r` for every `r` at least the optimal `k`-center radius.
private theorem farthestFirst_injective_and_radius_le_two_mul [DecidableEq α] {d : α → α → ℝ≥0}
    {V : Finset α} (hd : HasPseudometricLaws d V) (hpos : ∀ v ∈ V, ∀ w ∈ V, d v w = 0 → v = w)
    {k : ℕ} (c : Fin k → α) (hcV : ∀ j, c j ∈ V)
    (hfar : ∀ j, ∀ v ∈ V,
      radius d {v} ((Finset.Iio j).image c) ≤ radius d {c j} ((Finset.Iio j).image c)) :
    (k ≤ V.card → Function.Injective c) ∧
      ∀ r : ℝ≥0, optimum d V k ≤ r →
        radius d V (Finset.univ.image c) ≤ ((2 * r : ℝ≥0) : WithTop ℝ≥0) := by
  obtain ⟨h0, hsymm, htri⟩ := hd
  constructor
  · -- If two centers coincide, every point of `V` is at distance `0` from the centers before the
    -- later one, so `V` has fewer than `k` points.
    intro hk i j hij
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this hij.symm (Ne.symm hne) ((Ne.symm hne).lt_of_le (not_lt.mp hlt))
    set E := (Finset.Iio j).image c
    have hiE : c i ∈ E := Finset.mem_image_of_mem c (Finset.mem_Iio.mpr hlt)
    have hzero : radius d {c j} E ≤ ((0 : ℝ≥0) : WithTop ℝ≥0) := by
      rw [radius_eq, Finset.sup_singleton]
      refine (Finset.inf_le hiE).trans ?_
      rw [hij, h0 (c j) (hcV j)]
    have hVE : V ⊆ E := by
      intro v hv
      have hle := (hfar j v hv).trans hzero
      rw [radius_eq, Finset.sup_singleton] at hle
      obtain ⟨e, he, heq⟩ := Finset.exists_mem_eq_inf E ⟨c i, hiE⟩
        (fun c => (d v c : WithTop ℝ≥0))
      rw [heq, WithTop.coe_le_coe, nonpos_iff_eq_zero] at hle
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp he
      rwa [hpos v hv (c i') (hcV i') hle]
    have hcard : V.card ≤ j := (Finset.card_le_card hVE).trans
      (Finset.card_image_le.trans (Fin.card_Iio j).le)
    exact absurd (hk.trans hcard) (not_le.mpr j.isLt)
  · intro r hr
    by_contra hcontra
    -- A point farther than `2 r` from every center.
    obtain ⟨v, hv, hfarv⟩ : ∃ v ∈ V, ∀ i, 2 * r < d v (c i) := by
      by_contra hall
      apply hcontra
      rw [radius_le_iff]
      intro v hv
      by_contra hno
      apply hall
      refine ⟨v, hv, fun i => ?_⟩
      exact not_le.mp fun h => hno ⟨c i, Finset.mem_image_of_mem c (Finset.mem_univ i), h⟩
    -- The farthest-first rule puts each center farther than `2 r` from every earlier one.
    have hsepc : ∀ i j, i < j → 2 * r < d (c j) (c i) := by
      intro i j hij
      have hiE : c i ∈ (Finset.Iio j).image c := Finset.mem_image_of_mem c (Finset.mem_Iio.mpr hij)
      have hlt : ((2 * r : ℝ≥0) : WithTop ℝ≥0) < radius d {v} ((Finset.Iio j).image c) := by
        rw [radius_eq, Finset.sup_singleton, Finset.lt_inf_iff (WithTop.coe_lt_top _)]
        intro e he
        obtain ⟨i', -, rfl⟩ := Finset.mem_image.mp he
        exact WithTop.coe_lt_coe.mpr (hfarv i')
      have hle : radius d {c j} ((Finset.Iio j).image c) ≤ (d (c j) (c i) : WithTop ℝ≥0) := by
        rw [radius_eq, Finset.sup_singleton]
        exact Finset.inf_le hiE
      exact WithTop.coe_lt_coe.mp ((hlt.trans_le (hfar j v hv)).trans_le hle)
    have hsep2 : ∀ i j, i ≠ j → 2 * r < d (c i) (c j) := by
      intro i j hij
      rcases hij.lt_or_gt with h | h
      · rw [hsymm (c i) (hcV i) (c j) (hcV j)]
        exact hsepc i j h
      · exact hsepc j i h
    have hinj : Function.Injective c := by
      intro i j hij
      by_contra hne
      have h := hsep2 i j hne
      rw [hij, h0 (c j) (hcV j)] at h
      exact absurd h (by simp)
    have hvS : v ∉ Finset.univ.image c := by
      intro hvS
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hvS
      have h := hfarv i
      rw [h0 (c i) (hcV i)] at h
      exact absurd h (by simp)
    obtain ⟨O, hOV, hO, hcov⟩ := optimum_le_iff.mp hr
    have hPV : insert v (Finset.univ.image c) ⊆ V := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hv
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact hcV i
    refine separation_impossible ⟨h0, hsymm, htri⟩ hOV hPV hO ?_
      (fun x hx => hcov x (hPV hx)) ?_
    · rw [Finset.card_insert_of_notMem hvS, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin]
      exact Nat.lt_succ_self k
    · have hmem : ∀ z ∈ insert v (Finset.univ.image c), z = v ∨ ∃ i, c i = z := by
        intro z hz
        rcases Finset.mem_insert.mp hz with h | h
        · exact Or.inl h
        · obtain ⟨i, -, hi⟩ := Finset.mem_image.mp h
          exact Or.inr ⟨i, hi⟩
      intro x hx y hy hxy
      rcases hmem x hx with hxv | ⟨i, rfl⟩ <;> rcases hmem y hy with hyv | ⟨j, rfl⟩
      · exact absurd (hxv.trans hyv.symm) hxy
      · subst hxv
        exact hfarv j
      · subst hyv
        rw [hsymm (c i) (hcV i) _ hv]
        exact hfarv i
      · exact hsep2 i j fun h => hxy (congrArg c h)

/-! ### The algorithm -/

open Cslib.Algorithms.Lean (TimeM)

-- `n` more farthest-first steps after the centers `cs`. A step costs the distances from the listed
-- points to the centers chosen so far.
private noncomputable def farthestFirstFrom [DecidableEq α] (d : α → α → ℝ≥0) (pts : List α) :
    ℕ → List α → TimeM ℕ (List α)
  | 0, cs => pure cs
  | n + 1, cs => do
      ✓[pts.length * cs.length]
      match pts.argmax fun v => radius d {v} cs.toFinset with
      | none => pure cs
      | some v => farthestFirstFrom d pts n (cs ++ [v])

/-- **Farthest-first traversal.** Let $d$ be a distance between points, with values in the
nonnegative reals, let $p_1, \dots, p_n$ be a list of points and let $k$ be a natural number. The
distance from a point $v$ to a finite set $S$ of centers is the least distance $d(v, s)$ over
$s \in S$, and $\infty$ when $S$ is empty. Farthest-first traversal chooses $k$ centers one at a
time: each step takes as the next center the first point of the list whose distance to the set of
centers chosen so far is largest, ties being broken by the order of the list, so the first center
is $p_1$. It returns the list of the chosen centers in the order chosen, and stops early only when
the list of points is empty. Its running time counts distance evaluations: a step with $j$ centers
chosen so far charges $n j$ units (`TimeM` ticks), one for the distance from each listed point to
each of those centers.

This algorithm statement, with its tie-breaking and its cost accounting, is introduced here.

Source: the algorithm as described on the repository page
[Gonzalez's farthest-first traversal is a 2-approximation for metric k-center](https://github.com/facebookresearch/atlas-lean/blob/f1298ca5179986123bb3caa7a376fb2369518357/graph/roadmap/ComputerScience/approximation-algorithms/metric-k-center-steiner-tree-and-tsp/gonzalez-farthest-first-two-approximation.md),
which credits [T. F. Gonzalez, *Clustering to Minimize the Maximum Intercluster
Distance*][gonzalez1985clustering] and [D. P. Williamson and D. B. Shmoys, *The Design of
Approximation Algorithms*][williamson2011design] (not read; unverified). -/
noncomputable def farthestFirst [DecidableEq α] (d : α → α → ℝ≥0) (pts : List α) (k : ℕ) :
    TimeM ℕ (List α) :=
  farthestFirstFrom d pts k []

-- Each center of `cs` is at least as far from the earlier centers as every listed point.
private def IsGreedy [DecidableEq α] (d : α → α → ℝ≥0) (pts cs : List α) : Prop :=
  ∀ j (hj : j < cs.length), ∀ v ∈ pts,
    radius d {v} (cs.take j).toFinset ≤ radius d {cs[j]} (cs.take j).toFinset

private theorem farthestFirstFrom_time [DecidableEq α] (d : α → α → ℝ≥0) (pts : List α) :
    ∀ (n : ℕ) (cs : List α), (farthestFirstFrom d pts n cs).time =
      pts.length * ∑ i ∈ Finset.range n, (cs.length + i)
  | 0, cs => by simp [farthestFirstFrom]
  | n + 1, cs => by
    rcases h : pts.argmax (fun v => radius d {v} cs.toFinset) with _ | v
    · obtain rfl : pts = [] := List.argmax_eq_none.mp h
      simp [farthestFirstFrom]
    · simp only [farthestFirstFrom, h, TimeM.time_bind, TimeM.time_tick]
      rw [farthestFirstFrom_time d pts n (cs ++ [v]), Finset.sum_range_succ', List.length_append,
        List.length_singleton]
      have : ∀ i ∈ Finset.range n, cs.length + 1 + i = cs.length + (i + 1) := fun i _ => by omega
      rw [Finset.sum_congr rfl this]
      ring

private theorem farthestFirstFrom_spec [DecidableEq α] {d : α → α → ℝ≥0} {pts : List α}
    (hne : pts ≠ []) : ∀ (n : ℕ) (cs : List α), IsGreedy d pts cs → (∀ x ∈ cs, x ∈ pts) →
      (farthestFirstFrom d pts n cs).ret.length = cs.length + n ∧
        (∀ x ∈ (farthestFirstFrom d pts n cs).ret, x ∈ pts) ∧
        IsGreedy d pts (farthestFirstFrom d pts n cs).ret
  | 0, cs, hG, hmem => by simpa [farthestFirstFrom] using ⟨hmem, hG⟩
  | n + 1, cs, hG, hmem => by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp
      (mt (List.argmax_eq_none (f := fun v => radius d {v} cs.toFinset)).mp hne)
    have hret : (farthestFirstFrom d pts (n + 1) cs).ret =
        (farthestFirstFrom d pts n (cs ++ [v])).ret := by
      simp [farthestFirstFrom, hv]
    have hG' : IsGreedy d pts (cs ++ [v]) := by
      intro j hj w hw
      by_cases hjc : j < cs.length
      · rw [List.take_append_of_le_length hjc.le, List.getElem_append_left hjc]
        exact hG j hjc w hw
      · obtain rfl : j = cs.length := by simp at hj; omega
        simpa using List.le_of_mem_argmax hw hv
    have hmem' : ∀ x ∈ cs ++ [v], x ∈ pts := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hmem x hx
      · rw [List.mem_singleton.mp hx]
        exact List.argmax_mem hv
    obtain ⟨hlen, hm, hg⟩ := farthestFirstFrom_spec hne n (cs ++ [v]) hG' hmem'
    rw [hret]
    refine ⟨?_, hm, hg⟩
    rw [hlen, List.length_append, List.length_singleton]
    omega

/-- **Gonzalez's farthest-first traversal is a 2-approximation for metric k-center.** Let
$p_1, \dots, p_n$ be a nonempty list of points, let $V$ be the finite set of the listed points, and
let $d$ be a distance with values in the nonnegative reals that is a metric on $V$: for all
$u, v, w \in V$, $d(v, v) = 0$, $d(v, w) = d(w, v)$ and $d(v, u) \le d(v, w) + d(w, u)$ (the
pseudometric laws, `HasPseudometricLaws`), and $d(v, w) = 0$ only when $v = w$. For a set $S$ of
centers, the distance from a point $v$ to $S$ is the least distance $d(v, s)$ over $s \in S$, and
$\infty$ when $S$ is empty, and the radius of $S$ (`radius d V S`) is the largest such distance over
the points of $V$. The optimal $k$-center radius $r^*_k$ (`optimum d V k`) is the least radius of a
set of at most $k$ centers in $V$; it is infinite when $k = 0$.

Farthest-first traversal (`farthestFirst`) with $k$ centers, for a natural number $k$, chooses the
centers one at a time: each step takes as the next center the first listed point whose distance to
the centers chosen so far is largest, so the first center is $p_1$, and it returns the chosen
centers in order. Its running time counts distance evaluations: a step charges one unit (a `TimeM`
tick) for the distance from each listed point to each center chosen so far.

For every natural number $k$, farthest-first traversal on $p_1, \dots, p_n$ returns a list of
exactly $k$ points of $V$, which are distinct when $V$ has at least $k$ points, whose set has radius
at most $2 r$ for every finite real $r \ge 0$ at least $r^*_k$. Its running time is
$n \sum_{j < k} j = n k (k - 1) / 2$ distance evaluations, a polynomial in $n$ and $k$. The count of
distance evaluations is derived here.

Source: the result as stated on the repository page
[Gonzalez's farthest-first traversal is a 2-approximation for metric k-center](https://github.com/facebookresearch/atlas-lean/blob/f1298ca5179986123bb3caa7a376fb2369518357/graph/roadmap/ComputerScience/approximation-algorithms/metric-k-center-steiner-tree-and-tsp/gonzalez-farthest-first-two-approximation.md),
which credits [T. F. Gonzalez, *Clustering to Minimize the Maximum Intercluster
Distance*][gonzalez1985clustering] and [D. P. Williamson and D. B. Shmoys, *The Design of
Approximation Algorithms*][williamson2011design] (not read; unverified). -/
theorem farthestFirst_two_approximation [DecidableEq α] {d : α → α → ℝ≥0} {pts : List α}
    (hne : pts ≠ []) (hd : HasPseudometricLaws d pts.toFinset)
    (hpos : ∀ v ∈ pts.toFinset, ∀ w ∈ pts.toFinset, d v w = 0 → v = w) (k : ℕ) :
    (farthestFirst d pts k).ret.length = k ∧ (∀ c ∈ (farthestFirst d pts k).ret, c ∈ pts) ∧
      (k ≤ pts.toFinset.card → (farthestFirst d pts k).ret.Nodup) ∧
      (∀ r : ℝ≥0, optimum d pts.toFinset k ≤ r →
        radius d pts.toFinset (farthestFirst d pts k).ret.toFinset ≤
          ((2 * r : ℝ≥0) : WithTop ℝ≥0)) ∧
      (farthestFirst d pts k).time = pts.length * ∑ j ∈ Finset.range k, j := by
  have hff : farthestFirst d pts k = farthestFirstFrom d pts k [] := rfl
  obtain ⟨hlen, hmem, hG⟩ := farthestFirstFrom_spec hne k [] (fun j hj => by simp at hj)
    (by simp)
  rw [hff]
  generalize (farthestFirstFrom d pts k []).ret = c at hlen hmem hG ⊢
  have hlen' : c.length = k := by simpa using hlen
  let f : Fin k → α := fun j => c[j.1]'(lt_of_lt_of_eq j.2 hlen'.symm)
  have hcV : ∀ j, f j ∈ pts.toFinset := fun j =>
    List.mem_toFinset.mpr (hmem _ (List.getElem_mem _))
  have himage : ∀ j : Fin k, (Finset.Iio j).image f = (c.take j).toFinset := by
    intro j
    ext x
    simp only [Finset.mem_image, Finset.mem_Iio, List.mem_toFinset, List.mem_take_iff_getElem]
    constructor
    · rintro ⟨i, hij, rfl⟩
      exact ⟨i.1, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by omega⟩, Fin.mk_lt_of_lt_val (by omega), rfl⟩
  have hfar : ∀ j, ∀ v ∈ pts.toFinset,
      radius d {v} ((Finset.Iio j).image f) ≤ radius d {f j} ((Finset.Iio j).image f) := by
    intro j v hv
    rw [himage j]
    exact hG j.1 (by omega) v (List.mem_toFinset.mp hv)
  have huniv : Finset.univ.image f = c.toFinset := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_iff_getElem]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.1, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, by omega⟩, rfl⟩
  obtain ⟨hinj, hbound⟩ := farthestFirst_injective_and_radius_le_two_mul hd hpos f hcV hfar
  refine ⟨hlen', fun x hx => hmem x hx, fun hk => ?_, ?_, ?_⟩
  · rw [List.nodup_iff_injective_get]
    intro a b hab
    have h := @hinj hk ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab
    exact Fin.ext (by simpa using congrArg Fin.val h)
  · intro r hr
    rw [← huniv]
    exact hbound r hr
  · rw [farthestFirstFrom_time]
    simp

end MathlibExt.KCenterObjective
