/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Counting containers for independent sets

We count indexed edges, allowing multiplicities. The degree bound at a nonempty set `S`
is written with a factor `s ^ S.card` on the left. Thus the passage to links costs one
factor of `s` regardless of the size of `S`. All density and loss constants are reciprocals
of positive integers. The count uses a tree of possible choices, not a count of runs for
each individual independent set.
-/

open Finset Filter

namespace MathlibExt.Combinatorics.TriangleTreeLocalRamsey

/-- For fixed natural `a, K` and all sufficiently large `t`, the square of the container
bound with ground size `t^(2a)` and recording budget `4q`, multiplied by the tail factor
for `4tq` samples, is below `1/4` for every positive integer `q`. -/
public theorem pair_decay (a K : ℕ) : ∀ᶠ t : ℕ in atTop, ∀ q : ℕ, 0 < q →
    (((t : ℝ) ^ (2 * a)) ^ (K * (4 * q))) ^ 2 * (81 / 128 : ℝ) ^ (t * q) < 1 / 4 := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one (16 * a * K)
    (by norm_num : 0 ≤ (81 / 128 : ℝ)) (by norm_num)
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with t ht
  intro q hq
  change (t : ℝ) ^ (16 * a * K) * (81 / 128 : ℝ) ^ t < 1 / 4 at ht
  calc
    _ = ((t : ℝ) ^ (16 * a * K) * (81 / 128 : ℝ) ^ t) ^ q := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
      ring_nf
    _ ≤ (t : ℝ) ^ (16 * a * K) * (81 / 128 : ℝ) ^ t := by
      simpa using pow_le_pow_of_le_one (by positivity) (ht.le.trans (by norm_num)) hq
    _ < _ := ht

variable {V ι κ : Type} [DecidableEq V]

private def deg (A : Finset ι) (E : ι → Finset V) (S : Finset V) : ℕ :=
  (A.filter fun i => S ⊆ E i).card

private def Bounded (A : Finset ι) (E : ι → Finset V) (W : Finset V) (r s C : ℕ) : Prop :=
  (∀ i ∈ A, E i ⊆ W ∧ (E i).card = r) ∧
    ∀ S : Finset V, S.Nonempty → deg A E S * s ^ S.card ≤ C * s ^ r

private theorem unspoiled {A : Finset ι} {E : ι → Finset V} {W : Finset V}
    {B : Finset κ} {F : κ → Finset V} {r s C D N : ℕ} (hs : 0 < s)
    (hA : Bounded A E W (r + 1) s C) (hB : Bounded B F W r s (C + 1))
    (hd : N * s ^ (r + 1) ≤ D * s * A.card)
    (hb : 8 * D * C * 2 ^ r * s * B.card < N * s ^ r) :
    ∃ U ⊆ A, N * s ^ r ≤ 2 * D * U.card ∧
      ∀ i ∈ U, ∀ S : Finset V, S.Nonempty → S ⊆ E i → deg B F S * s ^ S.card < s ^ r := by
  classical
  let P := W.powerset.filter fun S => S.Nonempty ∧ s ^ r ≤ deg B F S * s ^ S.card
  let bad := P.biUnion fun S => A.filter fun i => S ⊆ E i
  have hbad : bad ⊆ A := by
    intro i hi
    obtain ⟨_, _, h⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp h).1
  have inc : (∑ S ∈ P, deg B F S) ≤ B.card * 2 ^ r := by
    simp only [deg, card_filter]
    rw [sum_comm]
    refine le_trans (sum_le_sum (g := fun _ => 2 ^ r) ?_) (by simp)
    intro i hi
    rw [sum_boole, Nat.cast_id, ← (hB.1 i hi).2, ← card_powerset]
    exact card_le_card fun _ h => mem_powerset.mpr (mem_filter.mp h).2
  have small : bad.card ≤ C * s * (B.card * 2 ^ r) := by
    calc
      _ ≤ ∑ S ∈ P, deg A E S := card_biUnion_le
      _ ≤ ∑ S ∈ P, C * s * deg B F S := by
        apply sum_le_sum
        intro S hS
        obtain ⟨hne, hsat⟩ := (mem_filter.mp hS).2
        apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hs : 0 < s ^ S.card)
        refine (hA.2 S hne).trans ?_
        rw [pow_succ', ← mul_assoc C, mul_assoc (C * s)]
        exact Nat.mul_le_mul_left _ hsat
      _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ inc
  refine ⟨A \ bad, sdiff_subset, ?_, ?_⟩
  · have hd' : N * s ^ r ≤ D * A.card := by
      apply Nat.le_of_mul_le_mul_right _ hs
      rw [mul_assoc N, ← pow_succ, mul_right_comm D]
      exact hd
    have he := congrArg (D * ·) (card_sdiff_add_card_eq_card hbad)
    linarith only [hd', hb, he, Nat.mul_le_mul_left (8 * D) small,
      Nat.zero_le (D * bad.card)]
  · intro i hi S hne hS
    obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
    by_contra! h
    exact hn (mem_biUnion.mpr ⟨S, mem_filter.mpr
      ⟨mem_powerset.mpr (hS.trans (hA.1 i hi).1), hne, h⟩, mem_filter.mpr ⟨hi, hS⟩⟩)

private theorem high_vertices {A U : Finset ι} {E : ι → Finset V} {W : Finset V}
    {r s C D N : ℕ} (hs : 0 < s) (hw : W.card ≤ N)
    (hA : Bounded A E W (r + 1) s C) (hu : U ⊆ A) (hd : N * s ^ r ≤ 2 * D * U.card) :
    ∃ H ⊆ W, N ≤ 4 * D * C * H.card ∧
      ∀ x ∈ H, s ^ r ≤ 4 * D * deg U E {x} := by
  classical
  let f (x : V) := deg U E {x}
  let H := W.filter fun x => s ^ r ≤ 4 * D * f x
  refine ⟨H, filter_subset _ _, ?_, fun _ hx => (mem_filter.mp hx).2⟩
  have total : U.card ≤ ∑ x ∈ W, f x := by
    have sub : U ⊆ W.biUnion (fun x => U.filter fun i => {x} ⊆ E i) := by
      intro i hi
      obtain ⟨hsub, hc⟩ := hA.1 i (hu hi)
      obtain ⟨x, hx⟩ := card_pos.mp (hc.symm ▸ Nat.succ_pos r : 0 < (E i).card)
      exact mem_biUnion.mpr ⟨x, hsub hx, mem_filter.mpr ⟨hi, singleton_subset_iff.mpr hx⟩⟩
    exact (card_le_card sub).trans card_biUnion_le
  have upper (x : V) : f x ≤ C * s ^ r := by
    have hx := hA.2 {x} (singleton_nonempty _)
    rw [card_singleton, pow_one, pow_succ, ← mul_assoc] at hx
    exact le_trans (card_le_card (filter_subset_filter _ hu)) (Nat.le_of_mul_le_mul_right hx hs)
  have big : (∑ x ∈ H, 4 * D * f x) ≤ H.card * (4 * D * (C * s ^ r)) := by
    simpa using sum_le_card_nsmul H (fun x => 4 * D * f x) (4 * D * (C * s ^ r))
      (fun x _ => Nat.mul_le_mul_left _ (upper x))
  have low : (∑ x ∈ W.filter (fun x => ¬ s ^ r ≤ 4 * D * f x), 4 * D * f x) ≤ N * s ^ r := by
    refine (sum_le_sum (g := fun _ => s ^ r) fun _ hx =>
      le_of_not_ge (mem_filter.mp hx).2).trans ?_
    rw [sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hw)
  have eq := sum_filter_add_sum_filter_not W (fun x => s ^ r ≤ 4 * D * f x) (fun x => 4 * D * f x)
  rw [← mul_sum W] at eq
  unfold H at big ⊢
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos hs : 0 < s ^ r)
  linarith only [hd, big, low, eq, Nat.mul_le_mul_left (4 * D) total]

private theorem add_links {A U : Finset ι} {E : ι → Finset V} {W : Finset V}
    {B : Finset κ} {F : κ → Finset V} {r s C : ℕ} (hs : 0 < s)
    (hA : Bounded A E W (r + 1) s C) (hB : Bounded B F W r s (C + 1)) (hu : U ⊆ A)
    (hf : ∀ i ∈ U, ∀ S : Finset V, S.Nonempty → S ⊆ E i → deg B F S * s ^ S.card < s ^ r)
    (x : V) : Bounded (B.disjSum (U.filter fun i => {x} ⊆ E i))
      (Sum.elim F fun i => (E i).erase x) W r s (C + 1) := by
  let J := U.filter fun i => {x} ⊆ E i
  let G := fun i => (E i).erase x
  have mem (i : ι) (hi : i ∈ J) : i ∈ U ∧ x ∈ E i := by
    simpa only [J, mem_filter, singleton_subset_iff] using hi
  constructor
  · intro i hi
    rcases mem_disjSum.mp hi with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · exact hB.1 j hj
    · obtain ⟨hj, hx⟩ := mem j hj
      obtain ⟨hsub, hc⟩ := hA.1 j (hu hj)
      exact ⟨(erase_subset _ _).trans hsub, by simp [card_erase_of_mem hx, hc]⟩
  intro S hS
  have eq : deg (B.disjSum J) (Sum.elim F G) S = deg B F S + deg J G S := by
    unfold deg
    rw [← card_disjSum]
    congr 1
    ext i
    cases i <;> simp
  rw [eq, add_mul]
  by_cases h : (J.filter fun i => S ⊆ G i).Nonempty
  · obtain ⟨i, hi⟩ := h
    obtain ⟨hi, hsub⟩ := mem_filter.mp hi
    have hold := hf i (mem i hi).1 S hS (hsub.trans (erase_subset _ _))
    have hx : x ∉ S := fun hx => notMem_erase x (E i) (hsub hx)
    have bound : deg J G S ≤ deg A E (insert x S) := by
      apply card_le_card
      intro j hj
      obtain ⟨hj, hs'⟩ := mem_filter.mp hj
      obtain ⟨hj, hx'⟩ := mem j hj
      exact mem_filter.mpr ⟨hu hj, insert_subset_iff.mpr ⟨hx', hs'.trans (erase_subset _ _)⟩⟩
    have k := hA.2 (insert x S) (insert_nonempty _ _)
    rw [card_insert_of_notMem hx, pow_succ, pow_succ, ← mul_assoc, ← mul_assoc] at k
    have hnew := (Nat.mul_le_mul_right _ bound).trans (Nat.le_of_mul_le_mul_right k hs)
    linarith only [hold, hnew]
  · have he : deg J G S = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
    rw [he, zero_mul, add_zero]
    exact hB.2 S hS

private def Shrinks (W : Finset V) (N L : ℕ) (T : Finset (Finset V)) : Prop :=
  ∀ Y ∈ T, Y ⊆ W ∧ N ≤ L * (W.card - Y.card)

private def Step (r C D L : ℕ) : Prop :=
  ∀ {V ι : Type} [DecidableEq V] {N s Q : ℕ} {W : Finset V} {A : Finset ι} {E : ι → Finset V},
    2 ≤ N → 0 < s → Q * s = N → W.card ≤ N → Bounded A E W r s C →
    N * s ^ r ≤ D * s * A.card →
    ∃ T : Finset (Finset V), T.card ≤ N ^ (2 * r * Q) ∧ Shrinks W N L T ∧
      ∀ I ⊆ W, (∀ i ∈ A, ¬ E i ⊆ I) → ∃ Y ∈ T, I ⊆ Y

private theorem grow {A : Finset ι} {E : ι → Finset V} {W : Finset V}
    {r s C D L N Q : ℕ} (hN : 2 ≤ N) (hs : 0 < s) (hQ : Q * s = N) (hw : W.card ≤ N)
    (hC : 0 < C) (hA : Bounded A E W (r + 1) s C)
    (hd : N * s ^ (r + 1) ≤ D * s * A.card)
    (ih : Step r (C + 1) (8 * D * C * 2 ^ r) L) (hl : 4 * D * C ≤ L)
    (p : ℕ) {κ : Type} (B : Finset κ) (F : κ → Finset V)
    (hB : Bounded B F W r s (C + 1))
    (hp : N * s ^ r ≤ 8 * D * C * 2 ^ r * s * B.card + p * s * s ^ r) :
    ∃ T : Finset (Finset V), T.card ≤ N ^ (2 * r * Q + 2 * p) ∧ Shrinks W N L T ∧
      ∀ I ⊆ W, (∀ i ∈ A, ¬ E i ⊆ I) → (∀ i ∈ B, ¬ F i ⊆ I) → ∃ Y ∈ T, I ⊆ Y := by
  classical
  induction p using Nat.strong_induction_on generalizing κ with
  | ind p rec =>
    by_cases done : N * s ^ r ≤ 8 * D * C * 2 ^ r * s * B.card
    · obtain ⟨T, ht, hy, cov⟩ := ih hN hs hQ hw hB done
      exact ⟨T, ht.trans (Nat.pow_le_pow_right (by omega) (by omega)), hy,
        fun I hI _ => cov I hI⟩
    obtain _ | p := p
    · simp only [zero_mul, add_zero] at hp
      exact (done hp).elim
    obtain ⟨U, hu, hmass, hf⟩ := unspoiled hs hA hB hd (lt_of_not_ge done)
    obtain ⟨H, hwH, hsize, high⟩ := high_vertices hs hw hA hu hmass
    have branch (x : V) (hx : x ∈ H) :
        ∃ T : Finset (Finset V), T.card ≤ N ^ (2 * r * Q + 2 * p) ∧ Shrinks W N L T ∧
          ∀ I ⊆ W, (∀ i ∈ A, ¬ E i ⊆ I) → (∀ i ∈ B, ¬ F i ⊆ I) → x ∈ I →
            ∃ Y ∈ T, I ⊆ Y := by
      have cost : 4 * D ≤ 8 * D * C * 2 ^ r := by
        refine le_trans ?_ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2)))
        exact le_trans (by omega : 4 * D ≤ 8 * D) (Nat.le_mul_of_pos_right _ hC)
      have gain := (high x hx).trans (Nat.mul_le_mul_right _ cost)
      have budget : N * s ^ r ≤ 8 * D * C * 2 ^ r * s *
          (B.disjSum (U.filter fun i => {x} ⊆ E i)).card + p * s * s ^ r := by
        rw [card_disjSum]
        unfold deg at gain
        linarith only [hp, Nat.mul_le_mul_left s gain]
      obtain ⟨T, ht, hy, cov⟩ := rec p (Nat.lt_succ_self _) _ _
        (add_links hs hA hB hu hf x) budget
      refine ⟨T, ht, hy, ?_⟩
      intro I hi ha hb hxi
      apply cov I hi ha
      intro i h
      rcases mem_disjSum.mp h with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
      · exact hb j hj
      · intro sub
        apply ha j (hu (mem_filter.mp hj).1)
        intro y hy
        by_cases he : y = x
        · exact he.symm ▸ hxi
        · exact sub (mem_erase.mpr ⟨he, hy⟩)
    choose! T ht hy cov using branch
    refine ⟨insert (W \ H) (H.biUnion T), ?_, ?_, ?_⟩
    · have hs' := (card_le_card hwH).trans hw
      have hk := card_biUnion_le_card_mul H T _ ht
      have hpow := Nat.one_le_pow (2 * r * Q + 2 * p) N (by omega)
      have hstep : H.card + 1 ≤ N ^ 2 := by nlinarith
      rw [show 2 * r * Q + 2 * (p + 1) = 2 + (2 * r * Q + 2 * p) by ring, pow_add]
      refine (card_insert_le _ _).trans ?_
      refine le_trans ?_ (Nat.mul_le_mul_right _ hstep)
      rw [add_mul, one_mul]
      omega
    · intro Y hY
      rcases mem_insert.mp hY with rfl | h
      · refine ⟨sdiff_subset, ?_⟩
        rw [card_sdiff_of_subset hwH, Nat.sub_sub_self (card_le_card hwH)]
        exact hsize.trans (Nat.mul_le_mul_right _ hl)
      obtain ⟨x, hx, h⟩ := mem_biUnion.mp h
      exact hy x hx Y h
    · intro I hi ha hb
      by_cases h : ∃ x ∈ H, x ∈ I
      · obtain ⟨x, hx, hxi⟩ := h
        obtain ⟨Y, hY, hsub⟩ := cov x hx I hi ha hb hxi
        exact ⟨Y, mem_insert_of_mem (mem_biUnion.mpr ⟨x, hx, hY⟩), hsub⟩
      exact ⟨_, mem_insert_self _ _, fun x hx => mem_sdiff.mpr
        ⟨hi hx, fun hxH => h ⟨x, hxH, hx⟩⟩⟩

private theorem step_exists (r C D : ℕ) (hC : 0 < C) (hD : 0 < D) :
    ∃ L, 0 < L ∧ 4 * D ≤ L ∧ Step r C D L := by
  induction r generalizing C D with
  | zero =>
    refine ⟨4 * D, by positivity, le_rfl, ?_⟩
    intro V ι _ N s Q W A E hN hs _ _ hA hd
    have ha : A.Nonempty := by
      by_contra! he
      simp [he] at hd
      omega
    obtain ⟨i, hi⟩ := ha
    refine ⟨∅, by simp, by simp [Shrinks], ?_⟩
    intro I _ hind
    exact (hind i hi (by rw [card_eq_zero.mp (hA.1 i hi).2]; exact empty_subset _)).elim
  | succ r ih =>
    obtain ⟨L, hL, hlarge, step⟩ := ih (C + 1) (8 * D * C * 2 ^ r) (by omega) (by positivity)
    have hl : 4 * D * C ≤ L := by
      have h := Nat.le_mul_of_pos_right (8 * D * C) (Nat.pow_pos (by decide : 0 < 2) : 0 < 2 ^ r)
      linarith only [h, hlarge, Nat.zero_le (D * C)]
    refine ⟨L, hL, (Nat.le_mul_of_pos_right _ hC).trans hl, ?_⟩
    intro V ι _ N s Q W A E hN hs hQ hw hA hd
    have init : Bounded (∅ : Finset Unit) (fun _ => ∅) W r s (C + 1) := by
      simp [Bounded, deg]
    obtain ⟨T, ht, hy, cov⟩ := grow hN hs hQ hw hC hA hd step hl Q _ _ init (by simp [hQ])
    rw [show 2 * (r + 1) * Q = 2 * r * Q + 2 * Q by ring]
    exact ⟨T, ht, hy, fun I hi ha => cov I hi ha (by simp)⟩

/-- Fix rank `r` and positive density denominator `D` and degree constant `C`. There is a
natural `K` such that on any `N ≥ 2` vertices, with `N = Qs` and `s > 0`, the sets satisfying
`P` are covered by at most `N^(KQ)` sets of size at most `N/4`, provided each larger `W`
contains an indexed family of `r`-sets as follows: the number of indices times `Ds` is at
least `Ns^r`, at most `Cs^r / s^|S|` indices contain any given nonempty `S`, and no member
lies in a subset of `W` satisfying `P`. -/
public theorem containers (r C D : ℕ) (hC : 0 < C) (hD : 0 < D) :
    ∃ K : ℕ, ∀ {V : Type} [DecidableEq V] [Fintype V] {N s Q : ℕ},
      Fintype.card V = N → 2 ≤ N → 0 < s → Q * s = N → ∀ P : Finset V → Prop,
      (∀ W : Finset V, N < 4 * W.card → ∃ (ι : Type) (A : Finset ι) (E : ι → Finset V),
        (∀ i ∈ A, E i ⊆ W ∧ (E i).card = r) ∧
        (∀ S : Finset V, S.Nonempty → (A.filter fun i => S ⊆ E i).card * s ^ S.card ≤ C * s ^ r) ∧
        N * s ^ r ≤ D * s * A.card ∧ (∀ I ⊆ W, P I → ∀ i ∈ A, ¬ E i ⊆ I)) →
      ∃ T : Finset (Finset V), T.card ≤ N ^ (K * Q) ∧ (∀ Y ∈ T, 4 * Y.card ≤ N) ∧
        ∀ I, P I → ∃ Y ∈ T, I ⊆ Y := by
  obtain ⟨L, hL, -, step⟩ := step_exists r C D hC hD
  refine ⟨2 * r * L, ?_⟩
  intro V _ _ N s Q hV hN hs hQ P dense
  have iter (j : ℕ) (W : Finset V) (hw : L * W.card ≤ j * N) :
      ∃ T : Finset (Finset V), T.card ≤ N ^ (2 * r * j * Q) ∧ (∀ Y ∈ T, 4 * Y.card ≤ N) ∧
        ∀ I ⊆ W, P I → ∃ Y ∈ T, I ⊆ Y := by
    classical
    induction j generalizing W with
    | zero =>
      have h : W.card = 0 := by
        simp only [zero_mul, nonpos_iff_eq_zero, mul_eq_zero] at hw
        exact hw.resolve_left hL.ne'
      exact ⟨{W}, by simp, by simp [h], fun I hi _ => ⟨W, mem_singleton_self _, hi⟩⟩
    | succ j ih =>
      by_cases h : 4 * W.card ≤ N
      · exact ⟨{W}, by simpa using Nat.one_le_pow (2 * r * (j + 1) * Q) N (by omega),
          by simpa using h, fun I hi _ => ⟨W, mem_singleton_self _, hi⟩⟩
      obtain ⟨ι, A, E, hu, hb, hd, hind⟩ := dense W (lt_of_not_ge h)
      obtain ⟨S, hs', hy, cov⟩ := step hN hs hQ ((card_le_univ W).trans_eq hV)
        (show Bounded A E W r s C from ⟨hu, hb⟩) hd
      have bound (Y : Finset V) (hY : Y ∈ S) : L * Y.card ≤ j * N := by
        obtain ⟨hsub, hle⟩ := hy Y hY
        rw [Nat.mul_sub_left_distrib] at hle
        rw [add_mul, one_mul] at hw
        have := Nat.mul_le_mul_left L (card_le_card hsub)
        omega
      choose! T ht hy' cov' using fun Y hY => ih Y (bound Y hY)
      refine ⟨S.biUnion T, ?_, ?_, ?_⟩
      · refine (card_biUnion_le_card_mul S T _ ht).trans ?_
        refine (Nat.mul_le_mul_right _ hs').trans ?_
        rw [← pow_add, show 2 * r * Q + 2 * r * j * Q = 2 * r * (j + 1) * Q by ring]
      · intro Z hZ
        obtain ⟨Y, hY, hz⟩ := mem_biUnion.mp hZ
        exact hy' Y hY Z hz
      intro I hi hp
      obtain ⟨Y, hY, hsub⟩ := cov I hi (hind I hi hp)
      obtain ⟨Z, hz, hZ⟩ := cov' Y hY I hsub hp
      exact ⟨Z, mem_biUnion.mpr ⟨Y, hY, hz⟩, hZ⟩
  obtain ⟨T, ht, hy, cov⟩ := iter L univ (by simp [hV])
  exact ⟨T, ht, hy, fun I => cov I (subset_univ _)⟩

end MathlibExt.Combinatorics.TriangleTreeLocalRamsey
