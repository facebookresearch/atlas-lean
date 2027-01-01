/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.MLSupertree.Risk
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rate of maximum-likelihood supertree reconstruction -/

open Filter Finset MeasureTheory InformationTheory
open scoped Topology ENNReal

namespace Domains.Biology.Phylogenetics.MLSupertree

section Estimates

variable {S : Type} [Fintype S] [DecidableEq S] {g₀ : ℝ}

private abbrev Param (S : Type) [Fintype S] [DecidableEq S] (g₀ : ℝ) :=
  BoundedTree (univ : Finset S) g₀

private theorem length_inj : Function.Injective (fun T : Param S g₀ => T.val.length) := by
  rintro ⟨⟨x, _, _, _⟩, _⟩ ⟨⟨y, _, _, _⟩, _⟩ (h : x = y)
  cases h
  rfl

noncomputable local instance instParamMetric : MetricSpace (Param S g₀) :=
  MetricSpace.induced _ length_inj inferInstance

private theorem coord_le (T U : Param S g₀) (a : Sym2 (Finset S)) :
    |T.val.length a - U.val.length a| ≤ dist T U := by
  rw [← Real.dist_eq]
  exact dist_le_pi_dist T.val.length U.val.length a

private theorem dist_cap (T U : Param S g₀) (hg₀ : 0 < g₀) : dist T U ≤ g₀ := by
  change dist T.val.length U.val.length ≤ g₀
  refine (dist_pi_le_iff hg₀.le).2 fun a => ?_
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [T.val.nonneg a, U.val.nonneg a, T.property a, U.property a]

-- A common face is obtained by taking the smaller length in each coordinate.
private def trim {L : Finset S} (T : Tree L) (x : Sym2 (Finset S) → ℝ) (hx : ∀ a, 0 ≤ x a) :
    Tree L where
  length a := min (x a) (T.length a)
  nonneg a := le_min (hx a) (T.nonneg a)
  split_of_pos a h := T.split_of_pos a (lt_min_iff.mp h).2
  compatible A B C D h h' := T.compatible A B C D (lt_min_iff.mp h).2 (lt_min_iff.mp h').2

private def paths {L : Finset S} (T U : Tree L) : Set ℝ :=
  {d | ∃ n : ℕ, ∃ p : Fin (n + 1) → Tree L, p 0 = T ∧ p (Fin.last n) = U ∧
    (∀ i : Fin n, (p i.castSucc).SameOrthant (p i.succ)) ∧
    d = ∑ i : Fin n, (p i.castSucc).segmentLength (p i.succ)}

private theorem via_min {L : Finset S} (T U : Tree L) :
    let V := trim T U.length U.nonneg
    T.segmentLength V + V.segmentLength U ∈ paths T U := by
  intro V
  have hT : T.SameOrthant V := ⟨T, fun _ h => h.elim id fun h => (lt_min_iff.mp h).2⟩
  have hU : V.SameOrthant U := ⟨U, fun _ h => h.elim (fun h => (lt_min_iff.mp h).1) id⟩
  refine ⟨2, ![T, V, U], rfl, rfl, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hT
    · exact hU
  · rw [Fin.sum_univ_two]; rfl

private theorem coord_path {L : Finset S} (T U : Tree L) (a : Sym2 (Finset S))
    {d : ℝ} (hd : d ∈ paths T U) : |T.length a - U.length a| ≤ d := by
  obtain ⟨n, p, rfl, rfl, _, rfl⟩ := hd
  let f (i : Fin (n + 1)) := (p i).length a
  have tel : f 0 - f (Fin.last n) = ∑ i : Fin n, (f i.castSucc - f i.succ) := by
    rw [sum_sub_distrib]
    have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
    linarith
  change |f 0 - f (Fin.last n)| ≤ _
  rw [tel]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (single_le_sum (f := fun b =>
    ((p i.castSucc).length b - (p i.succ).length b) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ a))

private theorem coord_bhv {L : Finset S} (T U : Tree L) (a : Sym2 (Finset S)) :
    |T.length a - U.length a| ≤ T.bhvDistance U :=
  le_csInf (s := paths T U) ⟨_, via_min T U⟩ fun _ hd => coord_path T U a hd

private theorem segment_bound {L : Finset S} (T U : Tree L) {r : ℝ}
    (h : ∀ a, |T.length a - U.length a| ≤ r) :
    T.segmentLength U ≤ Fintype.card (Sym2 (Finset S)) * r := by
  let f := fun a => |T.length a - U.length a|
  have hsq := sum_sq_le_sq_sum_of_nonneg (s := univ) (f := f) (fun _ _ => abs_nonneg _)
  simp only [f, sq_abs] at hsq
  refine (Real.sqrt_le_iff.mpr ⟨sum_nonneg (fun _ _ => abs_nonneg _), hsq⟩).trans ?_
  simpa using sum_le_sum (s := univ) (fun a _ => h a)

private theorem bhv_bound (S : Type) [Fintype S] [DecidableEq S] (g₀ : ℝ) :
    ∃ H : ℝ, 0 < H ∧ ∀ T U : Param S g₀, T.val.bhvDistance U.val ≤ H * dist T U := by
  let N : ℝ := Fintype.card (Sym2 (Finset S))
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨N + N, by positivity, fun T U => ?_⟩
  have hb : BddBelow (paths T.val U.val) :=
    ⟨0, fun _ hd => (abs_nonneg _).trans (coord_path _ _ s(∅, ∅) hd)⟩
  refine (csInf_le hb (via_min T.val U.val)).trans ?_
  rw [add_mul]
  apply add_le_add <;> apply segment_bound <;> intro a <;>
    simp only [trim] <;> rcases le_total (U.val.length a) (T.val.length a) with h | h <;>
    simp only [min_eq_left h, min_eq_right h, sub_self, abs_zero] <;>
    first | exact coord_le T U a | exact dist_nonneg

-- Among the positive splits separating x from y the sides containing x form a chain.
-- Mark one more leaf of A to rule out all members of that chain that miss part of A.
private theorem mark_side (U : Tree (univ : Finset S)) (A : Finset S) {x : S} (hx : x ∈ A)
    (y : S) : ∃ z ∈ A, ∀ C : Finset S, 0 < U.length s(C, Cᶜ) → x ∈ C → y ∈ Cᶜ →
      z ∈ C → A ⊆ C := by
  classical
  let F := univ.filter fun C : Finset S =>
    0 < U.length s(C, Cᶜ) ∧ x ∈ C ∧ y ∈ Cᶜ ∧ ¬ A ⊆ C
  by_cases h : F.Nonempty
  · obtain ⟨D, hD, hmax⟩ := exists_max_image F Finset.card h
    obtain ⟨hd, hxd, hyd, ha⟩ := (mem_filter.mp hD).2
    obtain ⟨z, hz, hzd⟩ := not_subset.mp ha
    refine ⟨z, hz, fun C hc hxc hyc hzc => ?_⟩
    by_contra hn
    have hcard := hmax C (mem_filter.mpr ⟨mem_univ _, hc, hxc, hyc, hn⟩)
    rcases U.compatible_full C D hc hd with h | h | h | h
    · exact disjoint_left.mp h hxc hxd
    · exact hzd (disjoint_compl_right_iff.mp h hzc)
    · have he := eq_of_subset_of_card_le (disjoint_compl_left_iff.mp h) hcard
      exact hzd (he.symm ▸ hzc)
    · exact disjoint_left.mp h hyc hyd
  · refine ⟨x, hx, fun C hc hxc hyc _ => ?_⟩
    by_contra hn
    exact h ⟨C, mem_filter.mpr ⟨mem_univ _, hc, hxc, hyc, hn⟩⟩

private theorem complement_of_split {A B : Finset S} (hd : Disjoint A B) (hu : A ∪ B = univ) :
    Aᶜ = B := (isCompl_iff.mpr ⟨hd, codisjoint_iff.mpr hu⟩).compl_eq

private theorem isolate (hTaxa : 4 ≤ Fintype.card S) (U : Tree (univ : Finset S))
    {b : Sym2 (Finset S)} (hb : IsSplit univ b) :
    ∃ Q : Finset S, Q.card = 4 ∧ ∀ A, Q ⊆ A → ∃ a, IsSplit A a ∧
      Sym2.map (fun B => B ∩ A) b = a ∧ ∀ c, 0 < U.length c →
        Sym2.map (fun B => B ∩ A) c = a → c = b := by
  obtain ⟨P, N, ⟨x, hx⟩, ⟨y, hy⟩, hd, hu, rfl⟩ := hb
  obtain ⟨z, hz, hp⟩ := mark_side U P hx y
  obtain ⟨w, hw, hn⟩ := mark_side U N hy x
  obtain ⟨Q, hQ, hcard⟩ := exists_superset_card_eq (s := {x, y, z, w}) card_le_four hTaxa
  refine ⟨Q, hcard, fun A hA => ?_⟩
  have hs := hQ.trans hA
  have hxp : x ∈ P ∩ A := mem_inter.mpr ⟨hx, hs (by simp)⟩
  have hyn : y ∈ N ∩ A := mem_inter.mpr ⟨hy, hs (by simp)⟩
  have hzp : z ∈ P ∩ A := mem_inter.mpr ⟨hz, hs (by simp)⟩
  have hwn : w ∈ N ∩ A := mem_inter.mpr ⟨hw, hs (by simp)⟩
  refine ⟨s(P ∩ A, N ∩ A), ⟨_, _, ⟨_, hxp⟩, ⟨_, hyn⟩, hd.mono inter_subset_left
    inter_subset_left, by rw [← union_inter_distrib_right, hu, univ_inter], rfl⟩,
    Sym2.map_mk _ _ _, ?_⟩
  have unique (C D : Finset S) (hc : 0 < U.length s(C, D)) (he : Cᶜ = D)
      (hC : C ∩ A = P ∩ A) (hD : D ∩ A = N ∩ A) : s(C, D) = s(P, N) := by
    subst D
    rw [← hC] at hxp hzp
    rw [← hD] at hyn hwn
    have hpc := hp C hc (mem_inter.mp hxp).1 (mem_inter.mp hyn).1 (mem_inter.mp hzp).1
    have hnc := hn Cᶜ (by rwa [compl_compl, Sym2.eq_swap]) (mem_inter.mp hyn).1
      (by rw [compl_compl]; exact (mem_inter.mp hxp).1) (mem_inter.mp hwn).1
    have hcn := complement_of_split hd hu
    rw [← hcn] at hnc ⊢
    rw [le_antisymm (compl_le_compl_iff_le.mp hnc) hpc]
  intro c hc hm
  obtain ⟨C, D, _, _, hd', hu', rfl⟩ := U.split_of_pos c hc
  rw [Sym2.map_mk, Sym2.eq_iff] at hm
  rcases hm with ⟨hC, hD⟩ | ⟨hC, hD⟩
  · exact unique C D hc (complement_of_split hd' hu') hC hD
  · rw [Sym2.eq_swap] at hc ⊢
    exact unique D C hc (complement_of_split hd'.symm (by rwa [union_comm])) hD hC

private theorem one_sided (hTaxa : 4 ≤ Fintype.card S) (R : Restrictions S)
    (T U : Tree (univ : Finset S)) {b : Sym2 (Finset S)} (hb : IsSplit univ b) :
    ∃ Q : Finset S, Q.card = 4 ∧ ∀ A, Q ⊆ A → ∃ a,
      T.length b - U.length b ≤ (R.restrict A T).length a - (R.restrict A U).length a := by
  classical
  obtain ⟨Q, hc, h⟩ := isolate hTaxa U hb
  refine ⟨Q, hc, fun A hA => ?_⟩
  obtain ⟨a, ha, he, hu⟩ := h A hA
  refine ⟨a, ?_⟩
  rw [R.length_eq, R.length_eq, Tree.restrictedLength, Tree.restrictedLength,
    ite_eq_left ha, ite_eq_left ha]
  apply sub_le_sub
  · apply le_trans _ (single_le_sum (a := b) (fun c _ => ?_) (mem_univ _))
    · simp [he]
    · split <;> first | exact T.nonneg _ | exact le_rfl
  · rw [sum_eq_single b]
    · simp [he]
    · intro c _ hne
      split_ifs with hmap
      · exact le_antisymm (le_of_not_gt fun hp => hne (hu c hp hmap)) (U.nonneg c)
      · rfl
    · simp

private theorem quartet (hTaxa : 4 ≤ Fintype.card S) (R : Restrictions S) (truth T : Param S g₀)
    (hresolved : truth.val.Resolved) :
    ∃ Q : Finset S, Q.card = 4 ∧ ∀ A, Q ⊆ A → ∃ a,
      dist truth T ≤ |(R.restrict A truth.val).length a - (R.restrict A T.val).length a| := by
  classical
  let F := univ.filter fun b => 0 < truth.val.length b ∨ 0 < T.val.length b
  have hF : F.Nonempty := by
    unfold Tree.Resolved at hresolved
    rw [card_univ] at hresolved
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < _ by rw [hresolved]; omega)
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, Or.inl (mem_filter.mp ha).2⟩⟩
  obtain ⟨b, hb, hm⟩ := exists_max_image F (fun a => |truth.val.length a - T.val.length a|) hF
  have hsplit := (mem_filter.mp hb).2.elim (truth.val.split_of_pos b) (T.val.split_of_pos b)
  have hdist : dist truth T ≤ |truth.val.length b - T.val.length b| := by
    change dist truth.val.length T.val.length ≤ _
    refine (dist_pi_le_iff (abs_nonneg _)).2 fun a => ?_
    rw [Real.dist_eq]
    by_cases h : 0 < truth.val.length a ∨ 0 < T.val.length a
    · exact hm a (mem_filter.mpr ⟨mem_univ _, h⟩)
    rw [not_or, not_lt, not_lt] at h
    rw [le_antisymm h.1 (truth.val.nonneg _), le_antisymm h.2 (T.val.nonneg _), sub_self,
      abs_zero]
    exact abs_nonneg _
  rcases le_total (T.val.length b) (truth.val.length b) with h | h
  · obtain ⟨Q, hc, hs⟩ := one_sided hTaxa R truth.val T.val hsplit
    refine ⟨Q, hc, fun A hA => ?_⟩
    obtain ⟨a, ha⟩ := hs A hA
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at hdist
    exact ⟨a, (hdist.trans ha).trans (le_abs_self _)⟩
  · obtain ⟨Q, hc, hs⟩ := one_sided hTaxa R T.val truth.val hsplit
    refine ⟨Q, hc, fun A hA => ?_⟩
    obtain ⟨a, ha⟩ := hs A hA
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hdist
    refine ⟨a, ?_⟩
    rw [abs_sub_comm]
    exact (hdist.trans ha).trans (le_abs_self _)

private theorem compact_param : IsCompact (Set.univ : Set (Param S g₀)) := by
  let f := fun T : Param S g₀ => T.val.length
  have he : Topology.IsEmbedding f := length_inj.isEmbedding_induced
  rw [he.isCompact_iff, Set.image_univ]
  refine (isCompact_Icc (a := (0 : Sym2 (Finset S) → ℝ)) (b := fun _ => g₀)).of_isClosed_subset
    ?_ (by rintro _ ⟨T, rfl⟩; exact ⟨T.val.nonneg, T.property⟩)
  rw [isClosed_iff_frequently]
  intro x hx
  have pos (a) (ha : 0 < x a) : ∀ᶠ y in 𝓝 x, 0 < y a :=
    (continuous_apply a).continuousAt.eventually (lt_mem_nhds ha)
  have hmem := isCompact_Icc.isClosed.mem_of_frequently_of_tendsto
    (hx.mono (show ∀ y ∈ Set.range f, y ∈ Set.Icc (0 : Sym2 (Finset S) → ℝ) (fun _ => g₀)
      from by rintro _ ⟨T, rfl⟩; exact ⟨T.val.nonneg, T.property⟩)) tendsto_id
  refine ⟨⟨⟨x, hmem.1, ?_, ?_⟩, hmem.2⟩, rfl⟩
  · intro a ha
    obtain ⟨_, ⟨T, rfl⟩, h⟩ := (hx.and_eventually (pos a ha)).exists
    exact T.val.split_of_pos a h
  · intro A B C D h h'
    obtain ⟨_, ⟨T, rfl⟩, hu, hv⟩ := (hx.and_eventually ((pos _ h).and (pos _ h'))).exists
    exact T.val.compatible A B C D hu hv

-- A neighbourhood-wise eventual bound uniformises on a compact set.
private theorem uniform_eventually {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsCompact s)
    {p : ℕ → X → Prop} (h : ∀ x ∈ s, ∃ t ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ t, p n y) :
    ∀ᶠ n in atTop, ∀ x ∈ s, p n x := by
  refine hs.induction_on (p := fun t => ∀ᶠ n in atTop, ∀ y ∈ t, p n y) (by simp) ?_ ?_ ?_
  · intro t u htu hu
    exact hu.mono fun n hn y hy => hn y (htu hy)
  · intro t u ht hu
    exact (ht.and hu).mono fun n hn y hy => hy.elim (hn.1 y) (hn.2 y)
  · intro x hx
    obtain ⟨t, ht, hp⟩ := h x hx
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, hp⟩

variable [∀ A : Finset S, MeasurableSpace (Tree A)] (M : Model S g₀) (truth : Param S g₀)

private theorem local_uniform (hLip : M.LocalLogLipschitz) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ T U : Param S g₀, dist T U ≤ r → ∀ A y,
      |M.logDensity T A y - M.logDensity U A y| ≤ C * dist T U := by
  obtain ⟨H, hH, hd⟩ := bhv_bound S g₀
  have h : ∀ᶠ n : ℕ in atTop, ∀ A, ∀ T ∈ (Set.univ : Set (Param S g₀)), ∀ U : Param S g₀,
      dist T U ≤ 1 / (n : ℝ) → ∀ y, |M.logDensity T A y - M.logDensity U A y| ≤ n * dist T U := by
    refine eventually_all.2 fun A => uniform_eventually compact_param fun V _ => ?_
    obtain ⟨ε, C, hε, hC, hl⟩ := hLip A V
    let r := ε / H / 2
    have hr : 0 < r := by unfold r; positivity
    refine ⟨Metric.ball V r, Metric.ball_mem_nhds _ hr, ?_⟩
    filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hr,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (C * H))]
      with n hn hn' T ht U hu y
    have small (W : Param S g₀) (hw : dist V W < r + r) : V.val.bhvDistance W.val < ε := by
      apply lt_of_le_of_lt (hd _ _)
      rw [mul_comm, ← lt_div_iff₀ hH]
      unfold r at hw
      linarith
    have ht' : dist V T < r := by rw [dist_comm]; exact ht
    have hu' : dist V U < r + r := (dist_triangle _ T _).trans_lt
      (add_lt_add_of_lt_of_le ht' (hu.trans hn))
    refine (hl T U (small T (by linarith)) (small U hu') y).trans ?_
    exact (mul_le_mul_of_nonneg_left (hd T U) hC.le).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hn' dist_nonneg)
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and h).exists
  exact ⟨1 / (n : ℝ), n, by positivity, by positivity, fun T U hu A => h A T (Set.mem_univ _) U hu⟩

private theorem uniform_log (hLip : M.LocalLogLipschitz) :
    ∃ B : ℝ, 0 < B ∧ ∀ T U : Param S g₀, ∀ A y,
      |M.logDensity T A y - M.logDensity U A y| ≤ B * dist T U := by
  obtain ⟨r, C, hr, hC, hl⟩ := local_uniform M hLip
  have step (n : ℕ) (T : Param S g₀) (h : ∀ a, T.val.length a ≤ (n + 1 : ℝ) * r) :
      ∃ V : Param S g₀, (∀ a, V.val.length a ≤ n * r) ∧ dist T V ≤ r := by
    let V := trim T.val (fun _ => (n : ℝ) * r) (fun _ => by positivity)
    refine ⟨⟨V, fun a => (min_le_right _ _).trans (T.property a)⟩, fun _ => min_le_left _ _, ?_⟩
    change dist T.val.length V.length ≤ r
    refine (dist_pi_le_iff hr.le).2 fun a => ?_
    rw [Real.dist_eq]
    simp only [V, trim]
    rw [abs_of_nonneg (sub_nonneg.mpr (min_le_right _ _))]
    rcases le_total ((n : ℝ) * r) (T.val.length a) with h' | h'
    · rw [min_eq_left h']; linarith [h a]
    · rw [min_eq_right h', sub_self]; exact hr.le
  have bound (n : ℕ) (T U : Param S g₀) (ht : ∀ a, T.val.length a ≤ (n : ℝ) * r)
      (hu : ∀ a, U.val.length a ≤ (n : ℝ) * r) (A) (y : Tree A) :
      |M.logDensity T A y - M.logDensity U A y| ≤ 2 * n * C * r := by
    induction n generalizing T U with
    | zero =>
      have he : T = U := by
        apply length_inj
        funext a
        simp only [Nat.cast_zero, zero_mul] at ht hu
        exact (le_antisymm (ht a) (T.val.nonneg a)).trans (le_antisymm (U.val.nonneg a) (hu a))
      simp [he]
    | succ n ih =>
      rw [Nat.cast_succ] at ht hu ⊢
      obtain ⟨V, hv, hd⟩ := step n T ht
      obtain ⟨W, hw, he⟩ := step n U hu
      have hf := (hl T V hd A y).trans (mul_le_mul_of_nonneg_left hd hC.le)
      have hg := (hl U W he A y).trans (mul_le_mul_of_nonneg_left he hC.le)
      rw [abs_sub_comm] at hg
      refine (abs_sub_le _ (M.logDensity V A y) _).trans ?_
      have hh := abs_sub_le (M.logDensity V A y) (M.logDensity W A y) (M.logDensity U A y)
      linarith [ih V W hv hw]
  obtain ⟨n, hn⟩ := exists_nat_gt (g₀ / r)
  have hc (T : Param S g₀) (a) := (T.property a).trans ((div_lt_iff₀ hr).mp hn).le
  refine ⟨max C (2 * n * C), lt_max_of_lt_left hC, fun T U A y => ?_⟩
  rcases le_total (dist T U) r with h | h
  · exact (hl T U h A y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  · exact (bound n T U (hc T) (hc U) A y).trans
      (mul_le_mul (le_max_right _ _) h hr.le (lt_max_of_lt_left hC).le)

private theorem ratio_lip {B : ℝ}
    (hl : ∀ T U : Param S g₀, ∀ A y, |M.logDensity T A y - M.logDensity U A y| ≤ B * dist T U)
    (T U : Param S g₀) (A) (y : Tree A) :
    |M.logRatio truth T A y - M.logRatio truth U A y| ≤ B * dist T U := by
  rw [Model.logRatio, Model.logRatio, sub_sub_sub_cancel_left, abs_sub_comm]
  exact hl T U A y

private theorem integral_lip {B : ℝ}
    (hl : ∀ T U : Param S g₀, ∀ A y, |M.logDensity T A y - M.logDensity U A y| ≤ B * dist T U)
    (T U : Param S g₀) (A : Finset S) :
    |(∫ y, M.logRatio truth T A y ∂M.law truth A) -
      (∫ y, M.logRatio truth U A y ∂M.law truth A)| ≤ B * dist T U := by
  have hi (V : Param S g₀) : Integrable (M.logRatio truth V A) (M.law truth A) := by
    have hm : Measurable (M.logRatio truth V A) :=
      (M.measurable_density truth A).ennreal_toReal.log.sub
        (M.measurable_density V A).ennreal_toReal.log
    exact (integrable_const (B * dist truth V)).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hl truth V A y)
  rw [← integral_sub (hi T) (hi U), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := B * dist T U) ?_).trans (by simp)
  exact ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact ratio_lip M truth hl T U A y

omit [∀ A : Finset S, MeasurableSpace (Tree A)] in
private theorem restriction_continuous (R : Restrictions S) (A : Finset S) (a : Sym2 (Finset S)) :
    Continuous (fun T : Param S g₀ => (R.restrict A T.val).length a) := by
  classical
  have he : Topology.IsEmbedding (fun T : Param S g₀ => T.val.length) :=
    length_inj.isEmbedding_induced
  simp only [R.length_eq, Tree.restrictedLength]
  by_cases ha : IsSplit A a
  · simp only [ite_eq_left ha]
    refine continuous_finsetSum _ fun b _ => ?_
    split_ifs
    · exact (continuous_apply b).comp he.continuous
    · exact continuous_const
  · simp only [ite_eq_right ha]; exact continuous_const

private theorem far_kl (R : Restrictions S) (hid : M.Identifiable R truth) (hpos : M.Positive)
    {B : ℝ} (hB : 0 < B)
    (hl : ∀ T U : Param S g₀, ∀ A y, |M.logDensity T A y - M.logDensity U A y| ≤ B * dist T U)
    {r : ℝ} (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ ∀ A a (T : Param S g₀),
      r ≤ |(R.restrict A truth.val).length a - (R.restrict A T.val).length a| →
      d ≤ (klDiv (M.law truth A) (M.law T A)).toReal := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ A a (T : Param S g₀),
      r ≤ |(R.restrict A truth.val).length a - (R.restrict A T.val).length a| →
      1 / (n : ℝ) ≤ (klDiv (M.law truth A) (M.law T A)).toReal := by
    refine eventually_all.2 fun A => eventually_all.2 fun a => ?_
    let s := {T : Param S g₀ |
      r ≤ |(R.restrict A truth.val).length a - (R.restrict A T.val).length a|}
    have hs : IsCompact s := compact_param.of_isClosed_subset
      (isClosed_le continuous_const (continuous_const.sub (restriction_continuous R A a)).abs)
      (Set.subset_univ _)
    let f := fun T : Param S g₀ => (klDiv (M.law truth A) (M.law T A)).toReal
    have hf : LipschitzWith ⟨B, hB.le⟩ f := by
      apply LipschitzWith.of_dist_le_mul
      intro T U
      rw [Real.dist_eq]
      have hh := integral_lip M truth hl T U A
      rw [integral_logRatio_eq_klDiv M truth T hpos,
        integral_logRatio_eq_klDiv M truth U hpos] at hh
      exact hh
    have hp (T : Param S g₀) (ht : T ∈ s) : 0 < f T := by
      have hdist := hr.trans_le (le_trans ht (coord_bhv _ _ a))
      exact ENNReal.toReal_pos (hid A T hdist).ne'
        (klDiv_ne_top_of_logRatio_bound M truth T hpos A _ (hl truth T A))
    obtain ⟨d, hd, hmin⟩ := hs.exists_forall_le' hf.continuous.continuousOn hp
    filter_upwards [(tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_le_const hd]
      with n hn T ht
    exact hn.trans (hmin T ht)
  obtain ⟨n, hn, h⟩ := ((eventually_gt_atTop 0).and h).exists
  exact ⟨1 / (n : ℝ), by positivity, h⟩

private theorem separation (hg₀ : 0 < g₀) (hTaxa : 4 ≤ Fintype.card S) (R : Restrictions S)
    (hresolved : truth.val.Resolved) (L : ℕ → Finset S) (γ m : ℝ)
    (hcover : WeakCover L γ) (hid : M.Identifiable R truth) (hpos : M.Positive)
    (hGrowth : M.KLGrowth R truth L m) {B : ℝ} (hB : 0 < B)
    (hl : ∀ T U : Param S g₀, ∀ A y, |M.logDensity T A y - M.logDensity U A y| ≤ B * dist T U) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ k : ℕ in atTop, ∀ T : Param S g₀,
      b * (k : ℝ) ^ γ * dist truth T ^ m ≤ k * M.meanRisk truth T L k := by
  obtain ⟨_, c, hc, K, hK, hcov⟩ := hcover
  obtain ⟨hm, r, a, hr, ha, hg⟩ := hGrowth
  have hm' : 0 ≤ m := by linarith
  obtain ⟨H, hH, hdist⟩ := bhv_bound S g₀
  obtain ⟨d, hd, hfar⟩ := far_kl M truth R hid hpos hB hl (div_pos hr hH)
  let e := min a (d / g₀ ^ m)
  have he : 0 < e := lt_min ha (by positivity)
  refine ⟨c * e, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop K] with k hk T
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (hK.trans_le hk)
  obtain ⟨Q, hQ, hsep⟩ := quartet hTaxa R truth T hresolved
  let I := (range k).filter fun i => Q ⊆ L i
  let D (i : ℕ) := (klDiv (M.law truth (L i)) (M.law T (L i))).toReal
  have lower (i : ℕ) (hi : i ∈ I) : e * dist truth T ^ m ≤ D i := by
    obtain ⟨b, hb⟩ := hsep (L i) (mem_filter.mp hi).2
    by_cases ht : truth.val.bhvDistance T.val ≤ r
    · have hf := klDiv_ne_top_of_logRatio_bound M truth T hpos (L i) _ (hl truth T (L i))
      refine le_trans ?_ ((ENNReal.ofReal_le_iff_le_toReal hf).mp (hg T ht i))
      exact mul_le_mul (min_le_left _ _)
        (Real.rpow_le_rpow dist_nonneg (hb.trans (coord_bhv _ _ b)) hm') (by positivity) ha.le
    · have h : r / H ≤ dist truth T := (div_le_iff₀ hH).2 (by
        rw [mul_comm]; exact (not_le.mp ht).le.trans (hdist truth T))
      refine le_trans ?_ (hfar (L i) b T (h.trans hb))
      calc
        _ ≤ d / g₀ ^ m * g₀ ^ m := mul_le_mul (min_le_right _ _)
          (Real.rpow_le_rpow dist_nonneg (dist_cap truth T hg₀) hm') (by positivity) (by positivity)
        _ = d := div_mul_cancel₀ _ (by positivity)
  rw [meanRisk_eq_average_kl M truth T hpos, ← mul_assoc, mul_one_div, div_self hk'.ne', one_mul]
  change _ ≤ ∑ i : Fin k, D i.val
  rw [Fin.sum_univ_eq_sum_range]
  calc
    _ = c * (k : ℝ) ^ γ * (e * dist truth T ^ m) := by ring
    _ ≤ (I.card : ℝ) * (e * dist truth T ^ m) :=
      mul_le_mul_of_nonneg_right (hcov Q hQ k hk) (by positivity)
    _ = ∑ _i ∈ I, e * dist truth T ^ m := by simp
    _ ≤ ∑ i ∈ I, D i := sum_le_sum lower
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => ENNReal.toReal_nonneg)

omit [∀ A : Finset S, MeasurableSpace (Tree A)] in
private theorem grid {k : ℕ} (hk : (0 : ℝ) < k) (hg : g₀ < k) :
    ∃ F : Finset (Param S g₀), F.card ≤ k ^ (2 * Fintype.card (Sym2 (Finset S))) ∧
      ∀ T : Param S g₀, ∃ U ∈ F, dist T U ≤ 1 / (k : ℝ) := by
  classical
  let code (T : Param S g₀) (a) : Fin (k ^ 2) := ⟨⌊T.val.length a * k⌋₊, by
    rw [Nat.floor_lt (mul_nonneg (T.val.nonneg a) hk.le), Nat.cast_pow, sq]
    exact mul_lt_mul_of_pos_right ((T.property a).trans_lt hg) hk⟩
  let I := Sym2 (Finset S) → Fin (k ^ 2)
  let cells := (univ : Finset I).filter fun i => ∃ T, code T = i
  have pick (i : cells) : ∃ T, code T = i.val := (mem_filter.mp i.property).2
  choose rep hrep using pick
  refine ⟨univ.image rep, ?_, fun T => ?_⟩
  · refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_coe]
    exact cells.card_le_univ.trans_eq (by simp [pow_mul])
  let i : cells := ⟨code T, mem_filter.mpr ⟨mem_univ _, T, rfl⟩⟩
  let U := rep i
  refine ⟨U, mem_image_of_mem rep (mem_univ i), ?_⟩
  change dist T.val.length U.val.length ≤ _
  refine (dist_pi_le_iff (by positivity)).2 fun a => ?_
  have he : ⌊U.val.length a * k⌋₊ = ⌊T.val.length a * k⌋₊ :=
    congrArg (fun j : I => (j a).val) (hrep i)
  have ht := Nat.floor_le (mul_nonneg (T.val.nonneg a) hk.le)
  have hu := Nat.floor_le (mul_nonneg (U.val.nonneg a) hk.le)
  have ht' := Nat.lt_floor_add_one (T.val.length a * k)
  have hu' := Nat.lt_floor_add_one (U.val.length a * k)
  rw [he] at hu hu'
  rw [Real.dist_eq, le_div_iff₀ hk, ← abs_of_pos hk, ← abs_mul, abs_le]
  constructor <;> linarith

private theorem avg_lip {k : ℕ} (hk : (0 : ℝ) < k) (f g : Fin k → ℝ) {t : ℝ}
    (h : ∀ i, |f i - g i| ≤ t) :
    |1 / (k : ℝ) * ∑ i, f i - 1 / (k : ℝ) * ∑ i, g i| ≤ t := by
  rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos (by positivity : 0 < 1 / (k : ℝ))]
  have hs := (abs_sum_le_sum_abs (fun i => f i - g i) univ).trans
    (sum_le_sum fun i _ => h i)
  refine (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1 / (k : ℝ))).trans ?_
  simp [hk.ne']

private theorem dev_lip {B : ℝ}
    (hl : ∀ T U : Param S g₀, ∀ A y, |M.logDensity T A y - M.logDensity U A y| ≤ B * dist T U)
    {L : ℕ → Finset S} {k : ℕ} (hk : (0 : ℝ) < k) (y : Sample L k) (T U : Param S g₀) :
    |(M.risk truth T y - M.meanRisk truth T L k) - (M.risk truth U y - M.meanRisk truth U L k)| ≤
      2 * B * dist T U := by
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ?_
  rw [two_mul, add_mul]
  exact add_le_add (avg_lip hk _ _ fun i => ratio_lip M truth hl T U _ (y i))
    (avg_lip hk _ _ fun i => integral_lip M truth hl T U (L i))

private theorem exp_tail (n : ℕ) {w δ : ℝ} (hw : 0 < w) (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ n *
      (2 * Real.exp (-2 * k * (w * Real.log k / Real.sqrt k) ^ 2 / w ^ 2)) ≤ δ := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2 / δ)),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop ((n : ℝ) + 1)), eventually_gt_atTop 0] with k hδk hlog hk
  change (n : ℝ) + 1 ≤ Real.log k at hlog
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h₀ : 0 ≤ Real.log k := by linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have he : -2 * k * (w * Real.log k / Real.sqrt k) ^ 2 / w ^ 2 ≤
      -(((n + 1 : ℕ) : ℝ) * Real.log k) := by
    rw [div_pow, Real.sq_sqrt hk'.le, Nat.cast_add, Nat.cast_one]
    calc
      _ = -2 * (Real.log k) ^ 2 := by field_simp
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hlog h₀]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (by norm_num : (0 : ℝ) ≤ 2)) (by positivity : 0 ≤ (k : ℝ) ^ n)).trans ?_
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hk', pow_succ]
  calc
    _ = 2 / (k : ℝ) := by field_simp
    _ ≤ δ := (div_le_iff₀ hk').mpr (by rw [mul_comm]; exact (div_le_iff₀ hδ).mp hδk)

private theorem deviation (hg₀ : 0 < g₀) (L : ℕ → Finset S) (δ : ℝ) (hδ : 0 < δ)
    {B : ℝ} (hB : 0 < B)
    (hl : ∀ T U : Param S g₀, ∀ A y, |M.logDensity T A y - M.logDensity U A y| ≤ B * dist T U) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop,
      (M.sampleLaw truth L k).real {y : Sample L k | ∃ T,
        D * Real.log k / Real.sqrt k ≤ |M.risk truth T y - M.meanRisk truth T L k|} ≤ δ := by
  let w := B * g₀ - -(B * g₀)
  have hw : 0 < w := by unfold w; linarith [mul_pos hB hg₀]
  let n := 2 * Fintype.card (Sym2 (Finset S))
  refine ⟨w + 2 * B, by positivity, ?_⟩
  filter_upwards [exp_tail n hw hδ, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop g₀), (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)] with k htail hg hlog
  change 1 ≤ Real.log k at hlog
  have hk : (0 : ℝ) < k := hg₀.trans hg
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (Nat.cast_pos.mp hk : 1 ≤ k)
  have hs : Real.sqrt k ≤ k := (Real.sqrt_le_left hk.le).2 (by nlinarith)
  have hlk : 0 ≤ Real.log k := by linarith
  have hstep : 1 / (k : ℝ) ≤ Real.log k / Real.sqrt k :=
    div_le_div₀ hlk hlog (by positivity) hs
  obtain ⟨F, hF, hnet⟩ := grid (S := S) hk hg
  let _ : IsProbabilityMeasure (M.sampleLaw truth L k) := by unfold Model.sampleLaw; infer_instance
  let dev (T : Param S g₀) (y : Sample L k) := M.risk truth T y - M.meanRisk truth T L k
  let t := w * Real.log k / Real.sqrt k
  let ε := 2 * B * (Real.log k / Real.sqrt k)
  have ht : 0 ≤ t := by unfold t; positivity
  have hnear (y : Sample L k) (T : Param S g₀) : ∃ U ∈ F, |dev T y - dev U y| ≤ ε := by
    obtain ⟨U, hu, hd⟩ := hnet T
    exact ⟨U, hu, (dev_lip M truth hl hk y T U).trans
      (mul_le_mul_of_nonneg_left (hd.trans hstep) (by positivity))⟩
  have hpoint (T : Param S g₀) (_ : T ∈ F) :
      (M.sampleLaw truth L k).real {y | t ≤ |dev T y|} ≤
        2 * Real.exp (-2 * k * t ^ 2 / w ^ 2) := by
    refine risk_tail M truth T (-(B * g₀)) (B * g₀) (fun i y => ?_) ht
    exact abs_le.mp ((hl truth T (L i) y).trans
      (mul_le_mul_of_nonneg_left (dist_cap truth T hg₀) hB.le))
  rw [show (w + 2 * B) * Real.log k / Real.sqrt k = t + ε by unfold t ε; ring]
  refine (finiteNet_tail _ dev F hnear hpoint).trans (le_trans ?_ htail)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hF : (F.card : ℝ) ≤ (k : ℝ) ^ n)
    (by positivity)

private theorem invert_rate {b D m r γ z : ℝ} (hb : 0 < b) (hD : 0 < D) (hm : 0 < m)
    (hr : 0 ≤ r) {k : ℕ} (hk : 1 ≤ k) (hsep : b * (k : ℝ) ^ γ * r ^ m ≤ k * z)
    (hz : z ≤ D * Real.log k / Real.sqrt k) :
    r ≤ (D / b) ^ (1 / m) * (Real.log k / (k : ℝ) ^ (γ - 1 / 2)) ^ (1 / m) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0 : ℝ) < k := by linarith
  have hs := Real.sqrt_pos_of_pos hk₀
  have hp := Real.rpow_pos_of_pos hk₀ γ
  have hlog := Real.log_nonneg hk'
  rw [← Real.mul_rpow (by positivity) (by positivity), one_div m,
    ← Real.rpow_le_rpow_iff hr (by positivity) hm, Real.rpow_inv_rpow (by positivity) hm.ne',
    Real.rpow_sub hk₀, ← Real.sqrt_eq_rpow]
  apply (mul_le_mul_iff_right₀ (mul_pos hb hp)).mp
  refine (hsep.trans (mul_le_mul_of_nonneg_left hz hk₀.le)).trans (le_of_eq ?_)
  field_simp
  rw [Real.sq_sqrt hk₀.le, mul_comm]

end Estimates

attribute [local instance] instParamMetric

variable {S : Type} [Fintype S] [DecidableEq S]
variable [∀ A : Finset S, MeasurableSpace (Tree A)]
variable {g₀ : ℝ}

/-- Weak quartet coverage, identifiability, and the local KL lower bound on the observed
leaf sets give the source's rate for the ML supertree. The probability bound applies to the
existence of any maximizer outside the claimed error radius, and hence to any measurable
choice of maximizer. The threshold in sample size can depend on `δ`.

Source: Ho and Dinh, [arXiv:2105.01723v1, Theorem 1 and Remark 2.3](https://arxiv.org/abs/2105.01723v1).

At least four taxa are implicit in the proof's quartet separation step; with fewer taxa the
covering condition is vacuous. The exponent `m` is the one in the KL bound as in §3.3. -/
public theorem mle_rate (M : Model S g₀) (hg₀ : 0 < g₀) (hTaxa : 4 ≤ Fintype.card S)
    (R : Restrictions S) (truth : BoundedTree (univ : Finset S) g₀)
    (hresolved : truth.val.Resolved) (L : ℕ → Finset S) (γ m : ℝ)
    (hcover : WeakCover L γ) (hid : M.Identifiable R truth)
    (hpos : M.Positive) (hLip : M.LocalLogLipschitz) (hGrowth : M.KLGrowth R truth L m)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ K : ℕ, 0 < K ∧ ∀ k ≥ K,
      (M.sampleLaw truth L k).real {y : Sample L k | ∃ T, M.IsMLE y T ∧
        C * (Real.log k / (k : ℝ) ^ (γ - 1 / 2)) ^ (1 / m) < truth.val.bhvDistance T.val} ≤ δ := by
  obtain ⟨H, hH, hd⟩ := bhv_bound S g₀
  obtain ⟨B, hB, hl⟩ := uniform_log M hLip
  obtain ⟨b, hb, hs⟩ := separation M truth hg₀ hTaxa R hresolved L γ m hcover hid hpos hGrowth hB hl
  obtain ⟨D, hD, hp⟩ := deviation M truth hg₀ L δ hδ hB hl
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hs.and hp)
  refine ⟨H * (D / b) ^ (1 / m), by positivity, max K 1, by omega, fun k hk => ?_⟩
  obtain ⟨hsep, hprob⟩ := hK k (by omega)
  let _ : IsProbabilityMeasure (M.sampleLaw truth L k) := by unfold Model.sampleLaw; infer_instance
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) hprob
  rintro y ⟨T, hT, hfar⟩
  refine ⟨T, le_of_not_gt fun h => hfar.not_ge ?_⟩
  have hm : 0 < m := lt_of_lt_of_le (by norm_num) hGrowth.1
  have ht := meanRisk_mle_le_of_deviation M truth T y hT h.le
  rw [mul_assoc]
  exact (hd truth T).trans (mul_le_mul_of_nonneg_left
    (invert_rate hb hD hm dist_nonneg (by omega : 1 ≤ k) (hsep T) ht) hH.le)

end Domains.Biology.Phylogenetics.MLSupertree
