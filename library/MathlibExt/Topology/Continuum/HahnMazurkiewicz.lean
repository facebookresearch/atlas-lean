/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Path
import Mathlib.Topology.Perfect
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.ContinuousOn

@[expose] public section

section

/-!
# Hahn–Mazurkiewicz theorem

Every nonempty compact connected locally connected second-countable Hausdorff
space is a continuous surjective image of `unitInterval`.
-/

noncomputable section

open Topology
open Filter

namespace MathlibExt.Topology.Continuum.HahnMazurkiewiczWanted

/-- Uniform small connected neighbourhoods in a compact locally connected metric space. -/
private theorem hm_small_connected {X : Type*} [MetricSpace X]
    [CompactSpace X] [LocallyConnectedSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, dist x y < δ →
      ∃ A : Set X, x ∈ A ∧ y ∈ A ∧ IsConnected A ∧ A ⊆ Metric.ball x ε := by
  have hmem (z : X) : z ∈ Metric.ball z (ε / 2) := Metric.mem_ball_self (half_pos hε)
  obtain ⟨δ, hδpos, hδ⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun z : X => Metric.isOpen_ball.connectedComponentIn (F := Metric.ball z (ε / 2)) (x := z))
    fun x _ => Set.mem_iUnion.2 ⟨x, mem_connectedComponentIn (hmem x)⟩
  refine ⟨δ, hδpos, fun x y hxy => ?_⟩
  obtain ⟨z, hz⟩ := hδ x (Set.mem_univ x)
  have hx := hz (Metric.mem_ball_self hδpos)
  refine ⟨_, hx, hz (Metric.mem_ball'.2 hxy),
    isConnected_connectedComponentIn_iff.2 (hmem z), fun w hw => ?_⟩
  have hwz := Metric.mem_ball.1 (connectedComponentIn_subset _ _ hw)
  have hxz := Metric.mem_ball.1 (connectedComponentIn_subset _ _ hx)
  exact Metric.mem_ball.2 (by linarith [dist_triangle_right w x z])

/-- Fine chains in a preconnected set: for two points `x, y` of a preconnected set `A` in a metric
space and any `δ > 0`, some sequence in `A` starts at `x`, has all steps smaller than `δ`, and is
eventually equal to `y`. -/
private theorem hm_chain {X : Type*} [MetricSpace X]
    {A : Set X} (hA : IsPreconnected A) {x y : X} (hx : x ∈ A) (hy : y ∈ A)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ p : ℕ → X, p 0 = x ∧ (∀ i, n ≤ i → p i = y) ∧ (∀ i, p i ∈ A) ∧
      ∀ i, dist (p i) (p (i + 1)) < δ := by
  let Reach (b : X) := ∃ n : ℕ, ∃ p : ℕ → X, p 0 = x ∧ (∀ i, n ≤ i → p i = b) ∧
    (∀ i, p i ∈ A) ∧ ∀ i, dist (p i) (p (i + 1)) < δ
  have step {a b : X} (hb : b ∈ A) (hab : dist a b < δ) : Reach a → Reach b := by
    rintro ⟨n, p, hp0, hpn, hmem, hstep⟩
    refine ⟨n + 1, fun i => if i ≤ n then p i else b, by simp [hp0],
      fun i hi => ite_eq_right (by omega), fun i => ?_, fun i => ?_⟩
    · dsimp only
      split_ifs
      exacts [hmem i, hb]
    · obtain h | rfl | h := lt_trichotomy i n
      · simpa only [ite_eq_left h.le, ite_eq_left (Nat.succ_le_of_lt h)] using hstep i
      · simpa [hpn] using hab
      · simpa [h.not_ge, (Nat.lt_succ_of_lt h).not_ge] using hδ
  have start : Reach x := ⟨0, fun _ => x, rfl, fun _ _ => rfl, fun _ => hx, by simpa using hδ⟩
  refine hA.induction₂' (fun a b => Reach a → Reach b) ?_
    (fun _ _ _ _ _ _ hab hbc => hbc ∘ hab) hx hy start
  intro a ha
  filter_upwards [inter_mem_nhdsWithin A (Metric.ball_mem_nhds a hδ)] with b hb
  exact ⟨step hb.1 (Metric.mem_ball'.mp hb.2), step ha (Metric.mem_ball.mp hb.2)⟩

/-- Refinement of a coarse chain into a fine chain on a dyadic grid. Let `η, δ' > 0`, and suppose
that any two points `x, y` of a metric space at distance less than `δ` lie in a connected subset of
the `η`-ball around `x`. If the first `L` steps of `P` are smaller than `δ`, then for some `m` there
is a sequence `Q` with `Q (2 ^ m * j) = P j` for all `j`, whose first `2 ^ m * L` steps are smaller
than `δ'`, and with `Q i` at distance less than `η` from `P (i / 2 ^ m)` for all `i`. -/
private theorem hm_refine {X : Type*} [MetricSpace X]
    {η δ δ' : ℝ} (hη : 0 < η) (hδ' : 0 < δ')
    (H : ∀ x y : X, dist x y < δ → ∃ A : Set X, x ∈ A ∧ y ∈ A ∧ IsConnected A ∧
      A ⊆ Metric.ball x η)
    (L : ℕ) (P : ℕ → X) (hP : ∀ j, j < L → dist (P j) (P (j + 1)) < δ) :
    ∃ m : ℕ, ∃ Q : ℕ → X, (∀ j, Q (2 ^ m * j) = P j) ∧
      (∀ i, i < 2 ^ m * L → dist (Q i) (Q (i + 1)) < δ') ∧
      ∀ i, dist (Q i) (P (i / 2 ^ m)) < η := by
  have key (j : ℕ) : ∃ n : ℕ, ∃ c : ℕ → X, c 0 = P j ∧
      (j < L → ∀ i, n ≤ i → c i = P (j + 1)) ∧ (∀ i, dist (c i) (P j) < η) ∧
      ∀ i, dist (c i) (c (i + 1)) < δ' := by
    by_cases hj : j < L
    · obtain ⟨A, h1, h2, hconn, hsub⟩ := H _ _ (hP j hj)
      obtain ⟨n, c, hc0, hcn, hcA, hcstep⟩ := hm_chain hconn.isPreconnected h1 h2 hδ'
      exact ⟨n, c, hc0, fun _ => hcn, fun i => hsub (hcA i), hcstep⟩
    · exact ⟨0, fun _ => P j, rfl, fun h => absurd h hj, by simpa using hη, by simpa using hδ'⟩
  choose n c hc0 hcn hcη hcstep using key
  let m := (Finset.range L).sup n
  have hM : 0 < 2 ^ m := Nat.two_pow_pos m
  refine ⟨m, fun i => c (i / 2 ^ m) (i % 2 ^ m), fun j => by simp [hc0], fun i hi => ?_,
    fun i => hcη _ _⟩
  have hj : i / 2 ^ m < L := Nat.div_lt_of_lt_mul hi
  have hnm : n (i / 2 ^ m) < 2 ^ m :=
    (Finset.le_sup (Finset.mem_range.2 hj)).trans_lt Nat.lt_two_pow_self
  have hmod := Nat.mod_lt i hM
  have hi' := Nat.mod_add_div i (2 ^ m)
  obtain hr | hr : i % 2 ^ m + 1 < 2 ^ m ∨ i % 2 ^ m + 1 = 2 ^ m := by omega
  · obtain ⟨h1, h2⟩ := (Nat.div_mod_unique (a := i + 1) (d := i / 2 ^ m) hM).2
      ⟨by omega, hr⟩
    simpa only [h1, h2] using hcstep _ _
  · obtain ⟨h1, h2⟩ := (Nat.div_mod_unique (a := i + 1) (d := i / 2 ^ m + 1) (c := 0) hM).2
      ⟨by rw [mul_add]; omega, hM⟩
    simpa only [h1, h2, hc0, hcn _ hj _ (show n (i / 2 ^ m) ≤ i % 2 ^ m by omega), dist_self]
      using hδ'

/-- Short paths between close points in a compact locally connected metric space. -/
private theorem hm_short_path {X : Type*} [MetricSpace X]
    [CompactSpace X] [LocallyConnectedSpace X] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : X, dist x y < δ →
      ∃ γ : Path x y, ∀ t : unitInterval, dist (γ t) x < ε := by
  have hη (k : ℕ) : 0 < ε / 4 / 2 / 2 ^ k := by positivity
  have key (k : ℕ) : ∃ d > 0, d ≤ ε / 4 / 2 / 2 ^ k ∧ ∀ x y : X, dist x y < d →
      ∃ A : Set X, x ∈ A ∧ y ∈ A ∧ IsConnected A ∧ A ⊆ Metric.ball x (ε / 4 / 2 / 2 ^ k) := by
    obtain ⟨d, hd, h⟩ := hm_small_connected (X := X) (hη k)
    exact ⟨min d _, lt_min hd (hη k), min_le_right _ _,
      fun x y hxy => h x y (hxy.trans_le (min_le_left _ _))⟩
  choose d hd hdη hdA using key
  refine ⟨d 0, hd 0, fun x y hxy => ?_⟩
  -- A stage-`k` chain has `2 ^ S.1` steps smaller than `d k`; read it as a step function of time.
  let Good (k : ℕ) (S : ℕ × (ℕ → X)) : Prop := S.2 0 = x ∧ S.2 (2 ^ S.1) = y ∧
    ∀ j, j < 2 ^ S.1 → dist (S.2 j) (S.2 (j + 1)) < d k
  let f (S : ℕ × (ℕ → X)) (t : unitInterval) : X := S.2 ⌊t.val * 2 ^ S.1⌋₊
  have step (k : ℕ) (S : ℕ × (ℕ → X)) (hS : Good k S) : ∃ S', Good (k + 1) S' ∧
      ∀ t, dist (f S t) (f S' t) ≤ ε / 4 / 2 / 2 ^ k := by
    obtain ⟨m, Q, hQP, hQstep, hQ⟩ := hm_refine (hη k) (hd (k + 1)) (hdA k) _ S.2 hS.2.2
    refine ⟨(S.1 + m, Q), ⟨?_, ?_, fun j hj => hQstep j ?_⟩, fun t => ?_⟩
    · simpa [hS.1] using hQP 0
    · simpa [pow_add, mul_comm, hS.2.1] using hQP (2 ^ S.1)
    · rwa [mul_comm, ← pow_add]
    · have h : ⌊t.val * 2 ^ (S.1 + m)⌋₊ / 2 ^ m = ⌊t.val * 2 ^ S.1⌋₊ := by
        rw [← Nat.floor_div_natCast, pow_add, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat,
          mul_div_cancel_right₀ _ (by positivity)]
      simpa only [f, h, dist_comm] using (hQ ⌊t.val * 2 ^ (S.1 + m)⌋₊).le
  have : Nonempty X := ⟨x⟩
  choose! next hnext hclose using step
  let S (k : ℕ) : ℕ × (ℕ → X) := Nat.rec (0, fun j => if j = 0 then x else y) next k
  have hS (k : ℕ) : Good k (S k) := by
    induction k with
    | zero =>
      refine ⟨rfl, rfl, fun j hj => ?_⟩
      obtain rfl : j = 0 := Nat.lt_one_iff.1 hj
      exact hxy
    | succ k ih => exact hnext k _ ih
  have hSclose (t : unitInterval) (k : ℕ) :
      dist (f (S k) t) (f (S (k + 1)) t) ≤ ε / 4 / 2 / 2 ^ k := hclose k _ (hS k) t
  choose γ hγ using fun t =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (hSclose t))
  have hfγ (k : ℕ) (t : unitInterval) : dist (f (S k) t) (γ t) ≤ ε / 4 / 2 ^ k :=
    dist_le_of_le_geometric_two_of_tendsto (hSclose t) (hγ t) k
  have hγ0 : γ 0 = x := tendsto_nhds_unique (hγ 0)
    (tendsto_const_nhds.congr fun k => by simp [f, (hS k).1])
  have hγ1 : γ 1 = y := tendsto_nhds_unique (hγ 1) (tendsto_const_nhds.congr fun k => by
    simpa [f] using ((hS k).2.1.symm.trans (congrArg _ (Nat.floor_natCast (R := ℝ) _).symm)))
  -- At stage `k`, times less than one step apart are sent to equal or consecutive chain points.
  have hnear (k : ℕ) {s t : unitInterval} (hst : s ≤ t)
      (h : t.val - s.val < 1 / 2 ^ (S k).1) : dist (f (S k) s) (f (S k) t) < d k := by
    have h1 : ⌊s.val * 2 ^ (S k).1⌋₊ ≤ ⌊t.val * 2 ^ (S k).1⌋₊ := by gcongr
    have h2 : ⌊t.val * 2 ^ (S k).1⌋₊ ≤ ⌊s.val * 2 ^ (S k).1⌋₊ + 1 := by
      rw [← Nat.floor_add_one (mul_nonneg s.2.1 (by positivity))]
      rw [lt_div_iff₀ (by positivity)] at h
      exact Nat.floor_mono (by linarith)
    have h3 : ⌊t.val * 2 ^ (S k).1⌋₊ ≤ 2 ^ (S k).1 :=
      Nat.floor_le_of_le (by push_cast; exact mul_le_of_le_one_left (by positivity) t.2.2)
    obtain h | h := h1.eq_or_lt
    · simpa [f, h] using hd k
    · simpa only [f, h2.antisymm h] using (hS k).2.2 _ (h.trans_le h3)
  have hcont : Continuous γ := Metric.continuous_iff.2 fun t τ hτ => by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hτ hε) (one_half_lt_one (α := ℝ))
    refine ⟨1 / 2 ^ (S k).1, by positivity, fun s hs => ?_⟩
    have h : dist (f (S k) s) (f (S k) t) < d k := by
      obtain ⟨h1, h2⟩ := abs_lt.1 hs
      obtain h | h := le_total s t
      · exact hnear k h (by linarith)
      · exact dist_comm (f (S k) t) _ ▸ hnear k h h2
    rw [lt_div_iff₀ hε, one_div_pow, one_div_mul_eq_div] at hk
    have h1 := hfγ k s
    have h2 := hfγ k t
    have h3 := hdη k
    rw [div_right_comm] at h1 h2
    rw [div_right_comm _ 2, div_right_comm ε] at h3
    linarith [dist_triangle4_left (f (S k) s) (f (S k) t) (γ s) (γ t)]
  refine ⟨⟨⟨γ, hcont⟩, hγ0, hγ1⟩, fun t => ?_⟩
  change dist (γ t) x < ε
  have h0 : dist (f (S 0) t) x ≤ dist x y := by
    change dist (if _ then x else y) x ≤ _
    split_ifs <;> simp [dist_comm]
  have h1 := hfγ 0 t
  have h2 := hdη 0
  rw [pow_zero, div_one] at h1 h2
  exact (dist_triangle_left _ _ (f (S 0) t)).trans_lt (by linarith)

/-- Any two points are joined by a path. -/
private theorem hm_joined {X : Type*} [MetricSpace X]
    [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X] :
    ∀ x y : X, Joined x y := by
  have key : ∀ x : X, ∀ᶠ y in 𝓝 x, Joined x y ∧ Joined y x := by
    intro x
    obtain ⟨δ, hδpos, hδ⟩ := hm_short_path (X := X) (ε := 1) one_pos
    filter_upwards [Metric.ball_mem_nhds x hδpos] with y hy
    obtain ⟨γ, -⟩ := hδ x y (Metric.mem_ball'.1 hy)
    exact ⟨⟨γ⟩, ⟨γ.symm⟩⟩
  have htrans : IsTrans X Joined := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
  exact fun x y => PreconnectedSpace.induction₂' Joined key htrans x y

/-- A choice of paths whose size shrinks with the endpoint distance. -/
private theorem hm_path_choice {X : Type*} [MetricSpace X]
    [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X] :
    ∃ Γ : ∀ x y : X, Path x y, ∀ ε > 0, ∃ δ > 0, ∀ x y : X, ∀ t : unitInterval,
      dist x y < δ → dist ((Γ x y) t) x < ε := by
  let R (x y : X) : Set ℝ := {r | ∃ γ : Path x y, ∀ t : unitInterval, dist (γ t) x < r}
  have hR (x y : X) : ∀ r ∈ R x y, 0 ≤ r := fun r ⟨γ, hγ⟩ => dist_nonneg.trans (hγ 0).le
  have claim (x y : X) : ∃ γ : Path x y, ∀ t : unitInterval,
      dist (γ t) x ≤ sInf (R x y) + dist x y := by
    obtain rfl | hxy := eq_or_ne x y
    · exact ⟨Path.refl x, fun t => by simpa using Real.sInf_nonneg (hR x x)⟩
    · obtain ⟨γ₀⟩ := hm_joined x y
      have hne : (R x y).Nonempty := ⟨Metric.diam (Set.univ : Set X) + 1, γ₀, fun t =>
        (Metric.dist_le_diam_of_mem isCompact_univ.isBounded trivial trivial).trans_lt
          (lt_add_one _)⟩
      obtain ⟨r, ⟨γ, hγ⟩, hr⟩ := Real.lt_sInf_add_pos hne (dist_pos.2 hxy)
      exact ⟨γ, fun t => ((hγ t).trans hr).le⟩
  choose Γ hΓ using claim
  refine ⟨Γ, fun ε hε => ?_⟩
  obtain ⟨δ, hδpos, hδ⟩ := hm_short_path (X := X) (half_pos hε)
  refine ⟨min δ (ε / 2), lt_min hδpos (half_pos hε), fun x y t hxy => ?_⟩
  obtain ⟨h1, h2⟩ := lt_min_iff.1 hxy
  linarith [hΓ x y t, csInf_le ⟨0, hR x y⟩ (hδ x y h1)]

/-- If a real number `c ≠ t` lies between `t` and `e`, then the segment between `t` and `c` is a
neighbourhood of `t` within the segment between `t` and `e`. -/
private lemma hm_uIcc_mem_nhdsWithin {t c e : ℝ} (hc : c ∈ Set.uIcc t e) (hct : c ≠ t) :
    Set.uIcc t c ∈ 𝓝[Set.uIcc t e] t := by
  refine Metric.mem_nhdsWithin_iff.2 ⟨dist c t, dist_pos.2 hct, fun s ⟨hs, hse⟩ => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, Real.dist_eq] at hs
  rw [Set.mem_uIcc] at *
  grind

/-- Filling the gaps of a closed set `C ⊆ [0, 1]` containing `0` and `1` with paths. Let `Γ x y` be
paths from `x` to `y` in a metric space such that for every `ε > 0` there is `δ > 0` with `Γ x y`
inside the `ε`-ball around `x` whenever `dist x y < δ`. Then every map `G` that is continuous on `C`
agrees on `C` with a map that is continuous on `[0, 1]`. -/
private theorem hm_gap_fill {X : Type*} [MetricSpace X]
    (Γ : ∀ x y : X, Path x y)
    (hΓ : ∀ ε > 0, ∃ δ > 0, ∀ x y : X, ∀ t : unitInterval,
      dist x y < δ → dist ((Γ x y) t) x < ε)
    {C : Set ℝ} (hC : IsClosed C) (h0 : (0 : ℝ) ∈ C) (h1 : (1 : ℝ) ∈ C)
    (hC01 : C ⊆ Set.Icc 0 1) {G : ℝ → X} (hG : ContinuousOn G C) :
    ∃ F : ℝ → X, ContinuousOn F (Set.Icc 0 1) ∧ Set.EqOn F G C := by
  have hcpt : IsCompact C := isCompact_Icc.of_isClosed_subset hC hC01
  choose! a ha using fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) =>
    (hcpt.inter_right isClosed_Iic).exists_isGreatest ⟨0, h0, ht.1⟩
  choose! b hb using fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) =>
    (hcpt.inter_right isClosed_Ici).exists_isLeast ⟨1, h1, ht.2⟩
  let F (t : ℝ) : X := (Γ (G (a t)) (G (b t))).extend ((t - a t) / (b t - a t))
  have hFC : Set.EqOn F G C := fun t ht => by
    have hat : a t = t := (ha t (hC01 ht)).unique ⟨⟨ht, le_rfl⟩, fun _ h => h.2⟩
    simp [F, hat]
  -- Between consecutive points `a p` and `b p` of `C`, the map `F` runs along a single path.
  have hgap {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) : ContinuousOn F (Set.Icc (a p) (b p)) := by
    obtain ⟨⟨haC, hap⟩, haub⟩ := ha p hp
    obtain ⟨⟨hbC, hpb⟩, hblb⟩ := hb p hp
    have hcont : Continuous fun t =>
        (Γ (G (a p)) (G (b p))).extend ((t - a p) / (b p - a p)) :=
      (Path.continuous_extend _).comp (by fun_prop)
    refine hcont.continuousOn.congr fun t ht => ?_
    obtain rfl | hat := ht.1.eq_or_lt
    · simp [hFC haC]
    obtain rfl | htb := ht.2.eq_or_lt
    · simp [hFC hbC, div_self (sub_ne_zero.2 hat.ne')]
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨(hC01 haC).1.trans hat.le, htb.le.trans (hC01 hbC).2⟩
    have hat' : a t = a p := (ha t ht01).unique ⟨⟨haC, hat.le⟩, fun c hc => (le_total c p).elim
      (fun h => haub ⟨hc.1, h⟩) fun h => absurd (hblb ⟨hc.1, h⟩) (hc.2.trans_lt htb).not_ge⟩
    have hbt' : b t = b p := (hb t ht01).unique ⟨⟨hbC, htb.le⟩, fun c hc => (le_total p c).elim
      (fun h => hblb ⟨hc.1, h⟩) fun h => absurd (haub ⟨hc.1, h⟩) (hat.trans_le hc.2).not_ge⟩
    change (Γ (G (a t)) (G (b t))).extend ((t - a t) / (b t - a t)) = _
    rw [hat', hbt']
  have hmem {u v t : ℝ} (hu : u ∈ C) (hv : v ∈ C) (ht : t ∈ Set.uIcc u v) :
      a t ∈ C ∩ Set.uIcc u v ∧ b t ∈ C ∩ Set.uIcc u v := by
    have ht01 := Set.uIcc_subset_Icc (hC01 hu) (hC01 hv) ht
    obtain ⟨⟨haC, hat⟩, haub⟩ := ha t ht01
    obtain ⟨⟨hbC, htb⟩, hblb⟩ := hb t ht01
    exact ⟨⟨haC, haub ⟨min_rec' (· ∈ C) hu hv, ht.1⟩, hat.trans ht.2⟩,
      hbC, ht.1.trans htb, hblb ⟨max_rec' (· ∈ C) hu hv, ht.2⟩⟩
  -- One-sided continuity at a point `t₀` of `C`, on the side of another point `e` of `C`.
  have hside {t₀ e : ℝ} (ht₀ : t₀ ∈ C) (he : e ∈ C) :
      ContinuousWithinAt F (Set.uIcc t₀ e) t₀ := by
    obtain rfl | hne := eq_or_ne t₀ e
    · simp
    have h01 : Set.uIcc t₀ e ⊆ Set.Icc 0 1 := Set.uIcc_subset_Icc (hC01 ht₀) (hC01 he)
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hδΓ⟩ := hΓ (ε / 2) (half_pos hε)
    obtain ⟨ρ, hρ, hρG⟩ := Metric.continuousWithinAt_iff.1 (hG t₀ ht₀) (min (δ / 2) (ε / 2))
      (lt_min (half_pos hδ) (half_pos hε))
    obtain ⟨p, ⟨hpρ, hpe⟩, hpt⟩ := accPt_iff_nhds.1
      (isPreconnected_uIcc.preperfect_of_nontrivial
        ⟨t₀, Set.left_mem_uIcc, e, Set.right_mem_uIcc, hne⟩ t₀ Set.left_mem_uIcc)
      _ (Metric.ball_mem_nhds t₀ hρ)
    obtain ⟨⟨haC, hap⟩, haub⟩ := ha p (h01 hpe)
    obtain ⟨⟨hbC, hpb⟩, hblb⟩ := hb p (h01 hpe)
    by_cases h : ∃ c ∈ C, c ∈ Set.uIcc t₀ p ∧ c ≠ t₀
    · -- Up to `c`, both `a` and `b` stay close to `t₀`.
      obtain ⟨c, hcC, hcp, hct⟩ := h
      filter_upwards [hm_uIcc_mem_nhdsWithin (Set.uIcc_subset_uIcc_left hpe hcp) hct] with t ht
      have hGt {u : ℝ} (hu : u ∈ C ∩ Set.uIcc t₀ c) :
          dist (G u) (G t₀) < δ / 2 ∧ dist (G u) (G t₀) < ε / 2 := lt_min_iff.1 <| hρG hu.1 <| by
        rw [dist_comm]
        exact (Real.dist_left_le_of_mem_uIcc (Set.uIcc_subset_uIcc_left hcp hu.2)).trans_lt
          (Metric.mem_ball'.1 hpρ)
      obtain ⟨ha', hb'⟩ := hmem ht₀ hcC ht
      have hF : dist (F t) (G (a t)) < ε / 2 := hδΓ _ _ (Set.projIcc 0 1 zero_le_one _)
        (by linarith [hGt ha', hGt hb', dist_triangle_right (G (a t)) (G (b t)) (G t₀)])
      rw [hFC ht₀]
      linarith [hGt ha', dist_triangle (F t) (G (a t)) (G t₀)]
    · -- Up to `p`, the map `F` runs along a single path.
      have hsub : t₀ ∈ Set.Icc (a p) (b p) := by
        obtain h' | h' := le_total t₀ p
        · exact ⟨(not_not.1 fun hne => h ⟨a p, haC,
            Set.mem_uIcc.2 (.inl ⟨haub ⟨ht₀, h'⟩, hap⟩), hne⟩).le, h'.trans hpb⟩
        · exact ⟨hap.trans h', (not_not.1 fun hne => h ⟨b p, hbC,
            Set.mem_uIcc.2 (.inr ⟨hpb, hblb ⟨ht₀, h'⟩⟩), hne⟩).ge⟩
      have hnhds := Filter.mem_of_superset (hm_uIcc_mem_nhdsWithin hpe hpt)
        (Set.uIcc_subset_Icc hsub ⟨hap, hpb⟩)
      exact Metric.tendsto_nhds.1 ((hgap (h01 hpe) t₀ hsub).mono_of_mem_nhdsWithin hnhds) ε hε
  refine ⟨F, fun t₀ ht₀ => ?_, hFC⟩
  by_cases h : t₀ ∈ C
  · exact ((hside h h0).union (hside h h1)).mono fun t ht => (le_total t t₀).imp
      (fun h => Set.mem_uIcc.2 (.inr ⟨ht.1, h⟩)) fun h => Set.mem_uIcc.2 (.inl ⟨h, ht.2⟩)
  · obtain ⟨⟨haC, hat⟩, -⟩ := ha t₀ ht₀
    obtain ⟨⟨hbC, hbt⟩, -⟩ := hb t₀ ht₀
    exact ((hgap ht₀).continuousAt (Icc_mem_nhds
      (lt_of_le_of_ne hat fun e => h (e ▸ haC))
      (lt_of_le_of_ne hbt fun e => h (e ▸ hbC)))).continuousWithinAt

/--
**Hahn–Mazurkiewicz theorem.** Let $X$ be a nonempty topological space that is compact,
connected, locally connected, Hausdorff and second countable. Then there is a continuous
surjection from the closed unit interval $[0,1]$ onto $X$.

Proves `Wanted` entry `hahnMazurkiewicz`.

Source: H. Hahn, Jahresber. DMV 23 (1914); S.
Mazurkiewicz, Fund. Math. 1 (1920) (announcement 1913); Willard, General Topology; Munkres,
Topology 2nd ed., second-countable Hausdorff compact formulation.
-/
public theorem hahnMazurkiewicz
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X]
    [LocallyConnectedSpace X] [T2Space X] [SecondCountableTopology X] [Nonempty X] :
    ∃ (f : unitInterval → X), Continuous f ∧ Function.Surjective f := by
  let m : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  obtain ⟨Γ, hΓ⟩ := @hm_path_choice X m _ _ _
  obtain ⟨h, hcont, hsurj⟩ := @exists_nat_bool_continuous_surjective_of_compact X _ m _
  let e := cantorSetHomeomorphNatToBool
  let G : ℝ → X := Function.extend Subtype.val (h ∘ e) fun _ => Classical.arbitrary X
  have hG (c : cantorSet) : G c = h (e c) := Subtype.val_injective.extend_apply _ _ c
  have hGcont : ContinuousOn G cantorSet := continuousOn_iff_continuous_domRestrict.2
    ((hcont.comp e.continuous).congr fun c => (hG c).symm)
  have h1 : (1 : ℝ) ∈ cantorSet := Set.mem_iInter.2 fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact Or.inr ⟨1, ih, by norm_num⟩
  obtain ⟨F, hF, hFG⟩ := @hm_gap_fill X m Γ hΓ cantorSet isClosed_cantorSet zero_mem_cantorSet h1
    cantorSet_subset_unitInterval G hGcont
  refine ⟨fun t => F t, continuousOn_iff_continuous_domRestrict.1 hF, fun x => ?_⟩
  obtain ⟨w, rfl⟩ := hsurj x
  exact ⟨⟨e.symm w, cantorSet_subset_unitInterval (e.symm w).2⟩,
    by simp [hFG (e.symm w).2, hG]⟩

end MathlibExt.Topology.Continuum.HahnMazurkiewiczWanted

end
