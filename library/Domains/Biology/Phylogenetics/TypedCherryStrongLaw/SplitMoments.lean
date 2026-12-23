/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.TypedCherryStrongLaw.RankedModel
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Matrix.Order

/-!
# One-split characteristics of a ranked ERM tree

A uniform split on a full tree has bounded count increments. Given a full tree with at least two
leaves, the expectation of any statistic of the next count increment is a linear combination of
the current cherry and pendant counts per leaf.
-/

@[expose] public section

namespace WantedExt.Biology.TypedCherryStrongLawWanted.RankedTree

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology Matrix

variable {leafTypes : Tree₂ → LeafList} [model : @Model leafTypes]

private lemma leafIndex_lt {m : ℕ} (hm : 0 < m) (u : unitInterval) : leafIndex m u < m :=
  (min_le_right ..).trans_lt (by omega)

private lemma Full.ne_nil {T : Tree₂} (h : Full T) : T ≠ .nil := by cases h <;> simp

private lemma Full.length_node {l r : Tree₂} (i : Fin 2) (hl : Full l) :
    leafTypes (.node i l r) = leafTypes l ++ leafTypes r := by
  exact Model.fork_types i l r hl

private lemma node_branch {l r : Tree₂} (i k a b) (hl : Full l) :
    branchAt (.node i l r) k a b =
    if k < (leafTypes l).length then .node i (branchAt l k a b) r
    else .node i l (branchAt r (k - (leafTypes l).length) a b) :=
  Model.fork_split i l r k a b hl

private lemma Full.branch {T : Tree₂} (h : Full T) (k a b) : Full (branchAt T k a b) := by
  induction h generalizing k with
  | leaf i =>
    cases k with
    | zero => rw [Model.tip_split]; exact .fork _ (.leaf _) (.leaf _)
    | succ k => rw [Model.tip_skip]; exact .leaf _
  | fork i hl hr hl' hr' =>
    rw [node_branch _ _ _ _ hl]; split
    · exact .fork _ (hl' _) hr
    · exact .fork _ hl (hr' _)

private lemma tip_fork {l r : Tree₂} (i : Fin 2) (hl : Full l) : tip (.node i l r) = none := by
  cases hl <;> rfl

private lemma tip_branch {T : Tree₂} (h : Full T) {k : ℕ} (hk : k < (leafTypes T).length) (a b) :
    tip (branchAt T k a b) = none := by
  cases h with
  | leaf i =>
    obtain rfl : k = 0 := by simpa only [Model.tip_types, List.length_singleton,
      Nat.lt_one_iff] using hk
    rw [Model.tip_split]; rfl
  | fork i hl hr =>
    rw [node_branch _ _ _ _ hl]; split
    · exact tip_fork _ (hl.branch ..)
    · exact tip_fork _ hl

private def cherryChange (f : CherryPay) (g : PendantPay) : CherryPay :=
  fun i a b => -2 * f i a b + g i a + g i b

private lemma tip_length {T : Tree₂} {j : Fin 2} (h : tip T = some j) : (leafTypes T).length = 1 :=
    by
  have he : T = leaf j := by
    cases T with
    | nil => simp [tip] at h
    | node i l r => cases l <;> cases r <;> simp_all [tip, leaf]
  rw [he, Model.tip_types]; rfl

private lemma local_drift (f : CherryPay) (g : PendantPay) (i : Fin 2) (l r : Tree₂) :
    let v := forkPay f g i (tip l) (tip r)
    (leafTypes l).length * (forkPay f g i none (tip r) - v) +
        (leafTypes r).length * (forkPay f g i (tip l) none - v) =
      forkPay (cherryChange f g) (-g) i (tip l) (tip r) := by
  cases hl : tip l <;> cases hr : tip r <;>
    simp [forkPay, cherryChange, tip_length, *]
  ring


private noncomputable def residual (f : CherryPay) (g : PendantPay) (d : Fin 2 → Fin 2 × Fin 2)
    (T : Tree₂) (k : ℕ) : ℝ :=
  let j := (leafTypes T).getD k 0
  score f g (splitWith d T k) - score f g T - f j (d j).1 (d j).2

private lemma residual_left (f : CherryPay) (g : PendantPay) (d : Fin 2 → Fin 2 × Fin 2)
    (i : Fin 2) {l r : Tree₂} (hl : Full l) {k : ℕ} (hk : k < (leafTypes l).length) :
    residual f g d (.node i l r) k = residual f g d l k +
      (forkPay f g i none (tip r) - forkPay f g i (tip l) (tip r)) := by
  simp only [residual, splitWith, Full.length_node i hl, List.getD_append _ _ _ _ hk,
    node_branch _ _ _ _ hl, ite_eq_left hk, score, tip_branch hl hk]
  ring

private lemma residual_right (f : CherryPay) (g : PendantPay) (d : Fin 2 → Fin 2 × Fin 2)
    (i : Fin 2) {l r : Tree₂} (hl : Full l) (hr : Full r) {k : ℕ} (hk : k < (leafTypes r).length) :
    residual f g d (.node i l r) ((leafTypes l).length + k) = residual f g d r k +
      (forkPay f g i (tip l) none - forkPay f g i (tip l) (tip r)) := by
  have hn : (leafTypes l).length ≤ (leafTypes l).length + k := Nat.le_add_right ..
  simp only [residual, splitWith, Full.length_node i hl, List.getD_append_right _ _ _ _ hn,
    node_branch _ _ _ _ hl, ite_eq_right hn.not_gt, Nat.add_sub_cancel_left, score,
    tip_branch hr hk]
  ring

private lemma sum_residual (f : CherryPay) (g : PendantPay) (d : Fin 2 → Fin 2 × Fin 2)
    {T : Tree₂} (h : Full T) :
    ∑ k ∈ Finset.range (leafTypes T).length, residual f g d T k =
      score (cherryChange f g) (-g) T := by
  induction h with
  | leaf i => simp [Model.tip_types, residual, splitWith, score, forkPay, tip, Model.tip_split]
  | @fork l r i hl hr il ir =>
    rw [Full.length_node i hl, List.length_append, Finset.sum_range_add,
      Finset.sum_congr rfl (fun k hk => residual_left f g d i hl (Finset.mem_range.mp hk)),
      Finset.sum_congr rfl (fun k hk => residual_right f g d i hl hr (Finset.mem_range.mp hk))]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, il, ir,
      score]
    linarith [local_drift f g i l r]


private lemma tip_some {T : Tree₂} {j : Fin 2} : tip T = some j ↔ T = leaf j := by
  cases T with
  | nil => simp [tip, leaf]
  | node i l r => cases l <;> cases r <;> simp [tip, leaf]

private lemma score_leaf (f : CherryPay) (g : PendantPay) (i : Fin 2) : score f g (leaf i) = 0 := by
  simp [score, tip, forkPay]

private lemma score_cherry (T : Tree₂) (i s) : score (cherryAt i s) 0 T = cherryCount T i s :=
  Model.cherry_observation T i s

private lemma score_pendant (T : Tree₂) (i j) : score 0 (pendantAt i j) T = pendantCount T i j :=
  Model.pendant_observation T i j

private lemma score_add (f f' : CherryPay) (g g' : PendantPay) (T : Tree₂) :
    score (f + f') (g + g') T = score f g T + score f' g' T := by
  induction T with
  | nil => simp [score]
  | node i l r il ir =>
    simp only [score, il, ir]
    cases tip l <;> cases tip r <;> simp [forkPay] <;> ring

private lemma score_mul (c : ℝ) (f : CherryPay) (g : PendantPay) (T : Tree₂) :
    score (c • f) (c • g) T = c * score f g T := by
  induction T with
  | nil => simp [score]
  | node i l r il ir =>
    simp only [score, il, ir]
    cases tip l <;> cases tip r <;> simp [forkPay] <;> ring


private lemma Full.pos {T : Tree₂} (h : Full T) : 0 < (leafTypes T).length := by
  induction h with
  | leaf => simp [Model.tip_types]
  | fork i hl _ il _ => rw [Full.length_node i hl, List.length_append]; omega

private lemma Full.grown {Ω : Type*} (q : Propagation) (i : Fin 2) (W : ℕ → Ω → Square)
    (n : ℕ) (ω : Ω) : Full (grow q i W n ω) := by
  cases n with
  | zero => exact .leaf i
  | succ n =>
    induction n with
    | zero => exact .leaf i
    | succ n ih => exact ih.branch ..

private lemma fresh_grown {Ω : Type*} (q : Propagation) (i : Fin 2) (W : ℕ → Ω → Square)
    (n : ℕ) (ω : Ω) : grow q i W (n + 2) ω = fresh q (grow q i W (n + 1) ω) (W (n + 1) ω) := rfl

private lemma sum_score_change (f : CherryPay) (g : PendantPay) (d : Fin 2 → Fin 2 × Fin 2)
    {T : Tree₂} (h : Full T) :
    (∑ k ∈ Finset.range (leafTypes T).length, (score f g (splitWith d T k) - score f g T)) =
      (∑ k ∈ Finset.range (leafTypes T).length, let i := (leafTypes T).getD k 0
        f i (d i).1 (d i).2) + score (cherryChange f g) (-g) T := by
  have hr := sum_residual f g d h
  simp only [residual, Finset.sum_sub_distrib] at hr ⊢
  linarith

private lemma integrable_finite_draw {A B : Type*} [MeasurableSpace A] {μ : Measure A}
    [IsFiniteMeasure μ] [MeasurableSpace B] [MeasurableSingletonClass B] [Finite B]
    (V : A → B) (hV : Measurable V) (f : B → ℝ) : Integrable (fun a => f (V a)) μ := by
  let instFintypeB := Fintype.ofFinite B
  apply Integrable.of_bound ((measurable_of_countable f).comp hV).aestronglyMeasurable
    (∑ b, ‖f b‖)
  exact ae_of_all _ fun a =>
    Finset.single_le_sum (fun b _ => norm_nonneg (f b)) (Finset.mem_univ (V a))

private lemma measurable_kids (q : Propagation) : Measurable (fun z : unitInterval × Fin 2 =>
    kids q z.1 z.2) := by
  apply measurable_from_prod_countable_left; intro i
  exact Measurable.ite (measurableSet_lt measurable_subtype_coe
    (measurable_const (a := q i s(0, 0)))) measurable_const
    (Measurable.ite (measurableSet_lt measurable_subtype_coe
      (measurable_const (a := q i s(0, 0) + q i s(0, 1)))) measurable_const measurable_const)

private lemma integrable_fresh_delta (q : Propagation) {T : Tree₂} (h : Full T) (F : Tree₂ → ℝ) :
    Integrable (fun z : Square => F (fresh q T z) - F T) := by
  let k (z : Square) : Fin (leafTypes T).length := ⟨leafIndex _ z.1, leafIndex_lt h.pos _⟩
  have hk : Measurable k := by
    apply measurable_to_countable
    intro z
    have he : k ⁻¹' {k z} = {y | leafIndex (leafTypes T).length y.1 = (k z).val} := by
      ext y; simp [Fin.ext_iff, k]
    rw [he]
    exact measurableSet_eq_fun (by unfold leafIndex; fun_prop) measurable_const
  let i (z : Square) := (leafTypes T).getD (k z).val 0
  have hi : Measurable i := (measurable_of_countable (fun t : Fin (leafTypes T).length =>
    (leafTypes T).getD t.val 0)).comp hk
  have hv := (measurable_kids q).comp (measurable_snd.prodMk hi)
  exact integrable_finite_draw _ (hk.prodMk hv) (fun p => F (branchAt T p.1.val p.2.1 p.2.2) - F T)

private lemma mean_score (q : Propagation) {T : Tree₂} (h : Full T)
    (f : CherryPay) (g : PendantPay) :
    (∫ z : Square, score f g (fresh q T z) - score f g T) =
      ((∑ k ∈ Finset.range (leafTypes T).length, let i := (leafTypes T).getD k 0
        ∫ v : unitInterval, f i (kids q v i).1 (kids q v i).2) +
        score (cherryChange f g) (-g) T) / (leafTypes T).length := by
  let G (k : ℕ) (v : unitInterval) := let i := (leafTypes T).getD k 0
    f i (kids q v i).1 (kids q v i).2
  have hG (k) : Integrable (G k) := integrable_finite_draw _ ((measurable_kids q).comp
    (measurable_id.prodMk (measurable_const (a := (leafTypes T).getD k 0)))) (fun p =>
      f ((leafTypes T).getD k 0) p.1 p.2)
  rw [show (volume : Measure Square) = volume.prod volume from rfl,
    integral_prod_symm _ (integrable_fresh_delta q h (score f g))]
  have ht (v : unitInterval) := (typed_split_draw_laws q _ h.pos).1 (fun k =>
    score f g (splitWith (kids q v) T k) - score f g T)
  change (∫ v : unitInterval, ∫ u : unitInterval, score f g (splitWith (kids q v) T
    (leafIndex (leafTypes T).length u)) - score f g T) = _
  change ∀ v, (∫ u : unitInterval, score f g (splitWith (kids q v) T
    (leafIndex (leafTypes T).length u)) - score f g T) = _ at ht
  simp_rw [ht, sum_score_change f g _ h]
  rw [integral_div, integral_add (f := fun v => ∑ k ∈ Finset.range (leafTypes T).length, G k v)
    (integrable_finsetSum _ (fun k _ => hG k)) (integrable_const _),
    integral_finsetSum _ (fun k _ => hG k)]
  simp [G]


private lemma mean_kids_cherry {q : Propagation} (hq : ∀ i s, 0 ≤ q i s)
    (hs : ∀ i, ∑ s, q i s = 1) (i j : Fin 2) (s : Sym2 (Fin 2)) :
    (∫ v : unitInterval, cherryAt i s j (kids q v j).1 (kids q v j).2) =
      if j = i then q i s else 0 := by
  by_cases h : j = i
  · subst j; simpa [cherryAt, kids] using (typed_split_draw_laws q 1 Nat.one_pos).2 hq hs i s
  · simp [cherryAt, h]

private lemma drift_cherry {q : Propagation} (hq : ∀ i s, 0 ≤ q i s)
    (hsum : ∀ i, ∑ s, q i s = 1) {T : Tree₂} (hT : Full T) (i : Fin 2) (s : Sym2 (Fin 2)) :
    (∫ z : Square, (cherryCount (fresh q T z) i s : ℝ) - cherryCount T i s) =
      (((leafTypes T).count i : ℝ) * q i s - 2 * cherryCount T i s) / (leafTypes T).length := by
  have h := mean_score q hT (cherryAt i s) 0
  have he : cherryChange (cherryAt i s) 0 = (-2 : ℝ) • (cherryAt i s) := by
    funext u a b; simp [cherryChange]
  have hr := score_mul (-2) (cherryAt i s) 0 T
  simp only [smul_zero, score_cherry] at hr
  simp only [score_cherry, he, neg_zero, hr, mean_kids_cherry hq hsum] at h
  rw [show (∑ k ∈ Finset.range (leafTypes T).length,
      if (leafTypes T).getD k 0 = i then q i s else 0) = ((leafTypes T).count i : ℝ) * q i s by
    generalize leafTypes T = L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.length_cons, Finset.sum_range_succ']; simp only [List.getD_cons_succ,
        List.getD_cons_zero, ih, List.count_cons, beq_iff_eq]
      split_ifs <;> push_cast <;> ring] at h
  simpa [sub_eq_add_neg] using h

private lemma drift_pendant {q : Propagation} {T : Tree₂} (hT : Full T) (i j : Fin 2) :
    (∫ z : Square, (pendantCount (fresh q T z) i j : ℝ) - pendantCount T i j) =
      (2 * cherryCount T i s(j, j) + cherryCount T i s(0, 1) - pendantCount T i j) /
        (leafTypes T).length := by
  have h := mean_score q hT 0 (pendantAt i j)
  have he : cherryChange 0 (pendantAt i j) =
      (2 : ℝ) • cherryAt i s(j, j) + cherryAt i s(0, 1) := by
    funext u a b
    by_cases hu : u = i
    · subst u; fin_cases j <;> fin_cases a <;> fin_cases b <;>
        norm_num [cherryChange, pendantAt, cherryAt, Sym2.eq_iff]
    · simp [cherryChange, pendantAt, cherryAt, hu]
  have ha := score_add ((2 : ℝ) • cherryAt i s(j, j)) (cherryAt i s(0, 1))
    0 (0 : PendantPay) T
  have hb := score_add ((2 : ℝ) • cherryAt i s(j, j) + cherryAt i s(0, 1)) 0
    0 (-pendantAt i j) T
  have hc := score_mul 2 (cherryAt i s(j, j)) 0 T
  have hd := score_mul (-1) 0 (pendantAt i j) T
  simp only [zero_add, add_zero, smul_zero, neg_one_smul, score_cherry, score_pendant]
    at ha hb hc hd
  simpa [he, hb, ha, hc, hd, score_pendant, sub_eq_add_neg] using h


private lemma forkPay_bound {f : CherryPay} {g : PendantPay} (hf : ∀ i a b, |f i a b| ≤ 1)
    (hg : ∀ i j, |g i j| ≤ 1) (i a b) : |forkPay f g i a b| ≤ 1 := by
  cases a <;> cases b <;> simp [forkPay, hf, hg]

private lemma residual_bound {f : CherryPay} {g : PendantPay} (hf : ∀ i a b, |f i a b| ≤ 1)
    (hg : ∀ i j, |g i j| ≤ 1) (d : Fin 2 → Fin 2 × Fin 2) {T : Tree₂} (h : Full T)
    (k : ℕ) (hk : k < (leafTypes T).length) : |residual f g d T k| ≤ 2 := by
  have htip {S : Tree₂} {j : Fin 2} (hh : tip S = some j) {k : ℕ} (hk : k < (leafTypes S).length) :
      residual f g d S k = 0 := by
    obtain rfl := tip_some.mp hh
    obtain rfl : k = 0 := by simpa only [Model.tip_types, List.length_singleton,
      Nat.lt_one_iff] using hk
    simp [residual, splitWith, Model.tip_types, score, forkPay, tip, Model.tip_split]
  induction h generalizing k with
  | leaf j => rw [htip (j := j) rfl hk]; norm_num
  | @fork l r i hl hr il ir =>
    rw [Full.length_node i hl, List.length_append] at hk
    by_cases hkl : k < (leafTypes l).length
    · rw [residual_left _ _ _ _ hl hkl]
      cases e : tip l with
      | none => simpa using il k hkl
      | some a =>
        rw [htip e hkl, zero_add]
        apply (abs_sub _ _).trans
        linarith [forkPay_bound hf hg i none (tip r), forkPay_bound hf hg i (some a) (tip r)]
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hkl)
      have ht : t < (leafTypes r).length := by omega
      rw [residual_right _ _ _ _ hl hr ht]
      cases e : tip r with
      | none => simpa using ir t ht
      | some b =>
        rw [htip e ht, zero_add]
        apply (abs_sub _ _).trans
        linarith [forkPay_bound hf hg i (tip l) none, forkPay_bound hf hg i (tip l) (some b)]

private lemma score_delta_bound {f : CherryPay} {g : PendantPay} (hf : ∀ i a b, |f i a b| ≤ 1)
    (hg : ∀ i j, |g i j| ≤ 1) (q : Propagation) {T : Tree₂} (ht : Full T) (z : Square) :
    |score f g (fresh q T z) - score f g T| ≤ 3 := by
  let k := leafIndex (leafTypes T).length z.1
  let d := kids q z.2
  let i := (leafTypes T).getD k 0
  have hb := residual_bound hf hg d ht k (leafIndex_lt ht.pos _)
  have he : score f g (fresh q T z) - score f g T = residual f g d T k + f i (d i).1 (d i).2 := by
    dsimp [residual, fresh, k, i, d]; ring
  rw [he]; apply (abs_add_le ..).trans; linarith [hf i (d i).1 (d i).2]


private noncomputable def drift (q : Propagation) (F : Tree₂ → ℝ) (T : Tree₂) :=
  ∫ z : Square, F (fresh q T z) - F T

private lemma drift_bound {q : Propagation} {F : Tree₂ → ℝ} {K : ℝ}
    (hb : ∀ T, Full T → ∀ z, |F (fresh q T z) - F T| ≤ K) {T : Tree₂} (ht : Full T) :
    |drift q F T| ≤ K := by
  have hI := integrable_fresh_delta q ht F
  calc
    |drift q F T| ≤ ∫ z : Square, ‖F (fresh q T z) - F T‖ := by
      simpa only [drift, Real.norm_eq_abs] using norm_integral_le_integral_norm
        (fun z : Square => F (fresh q T z) - F T)
    _ ≤ ∫ _ : Square, K := integral_mono hI.norm (integrable_const K) (hb _ ht)
    _ = _ := by simp

private lemma grown_length {Ω : Type*} (q : Propagation) (i) (W : ℕ → Ω → Square)
    {n : ℕ} (hn : 0 < n) (ω) : (leafTypes (grow q i W n ω)).length = n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction k with
  | zero => change (leafTypes (leaf i)).length = 1; rw [Model.tip_types]; rfl
  | succ k ih =>
    rw [fresh_grown]
    exact (((Model.leaf_stats q _ (Full.grown q i W (k + 1) ω).pos).1 _).1).trans
      (congrArg (· + 1) (ih (Nat.succ_pos k)))

private lemma count_one_add_zero (L : LeafList) : L.count 1 + L.count 0 = L.length := by
  induction L with
  | nil => rfl
  | cons i L ih => fin_cases i <;> simp <;> omega

/-- Real-valued coordinates for the type-zero leaf count and all cherry and pendant counts. -/
abbrev Joint := FluctuationIndex → ℝ
private abbrev CF := FluctuationIndex → CherryPay
private abbrev PF := FluctuationIndex → PendantPay

private def birth (d : Fin 2 → Fin 2 × Fin 2) (f : CF) (a : Fin 2) : Joint :=
  fun j => f j a (d a).1 (d a).2

private noncomputable def jump (d : Fin 2 → Fin 2 × Fin 2) (f : CF) (g : PF)
    (T : Tree₂) (k : ℕ) : Joint := fun j => score (f j) (g j) (splitWith d T k) - score (f j)
      (g j) T

private def markC (d : Fin 2 → Fin 2 × Fin 2) (f : CF) (g : PF) (φ : Joint → ℝ) : CherryPay :=
  fun i a b => φ (fun j => birth d f a j + (g j i b - f j i a b)) +
    φ (fun j => birth d f b j + (g j i a - f j i a b))

private def markP (d : Fin 2 → Fin 2 × Fin 2) (f : CF) (g : PF) (φ : Joint → ℝ) : PendantPay :=
  fun i a => φ (fun j => birth d f a j - g j i a)

private def tipPay (φ : Fin 2 → ℝ) : Option (Fin 2) → ℝ
  | some i => φ i
  | none => 0

private lemma jump_leaf (d f g) (i : Fin 2) : jump d f g (leaf i) 0 = birth d f i := by
  ext j; simp [jump, birth, splitWith, Model.tip_types, score, forkPay, tip, Model.tip_split]

private lemma jump_left (d f g) (i : Fin 2) {l r : Tree₂} (hl : Full l) {k : ℕ}
    (hk : k < (leafTypes l).length) : jump d f g (.node i l r) k = fun j =>
      jump d f g l k j + (forkPay (f j) (g j) i none (tip r) - forkPay (f j) (g j) i (tip l)
        (tip r)) := by
  ext j; simp only [jump, splitWith, Full.length_node i hl, List.getD_append _ _ _ _ hk,
    node_branch _ _ _ _ hl, ite_eq_left hk, score, tip_branch hl hk]; ring

private lemma jump_right (d f g) (i : Fin 2) {l r : Tree₂} (hl : Full l) (hr : Full r) {k : ℕ}
    (hk : k < (leafTypes r).length) : jump d f g (.node i l r) ((leafTypes l).length + k) = fun j =>
      jump d f g r k j + (forkPay (f j) (g j) i (tip l) none - forkPay (f j) (g j) i (tip l)
        (tip r)) := by
  have hn : (leafTypes l).length ≤ (leafTypes l).length + k := Nat.le_add_right ..
  ext j; simp only [jump, splitWith, Full.length_node i hl, List.getD_append_right _ _ _ _ hn,
    node_branch _ _ _ _ hl, ite_eq_right hn.not_gt, Nat.add_sub_cancel_left, score,
      tip_branch hr hk]; ring

private lemma mark_sum (d f g) (φ : Joint → ℝ) {T : Tree₂} (ht : Full T) :
    ∑ k ∈ Finset.range (leafTypes T).length, φ (jump d f g T k) =
      score (markC d f g φ) (markP d f g φ) T + tipPay (fun a => φ (birth d f a)) (tip T) := by
  induction ht with
  | leaf i => simp [Model.tip_types, jump_leaf, score_leaf, tipPay, tip]
  | @fork l r i hl hr il ir =>
    rw [Full.length_node i hl, List.length_append, Finset.sum_range_add,
      Finset.sum_congr rfl (fun k hk => congrArg φ (jump_left d f g i hl (Finset.mem_range.mp hk))),
      Finset.sum_congr rfl (fun k hk => congrArg φ (jump_right d f g i hl hr (Finset.mem_range.mp
        hk))),
      tip_fork _ hl, score]
    cases h₁ : tip l with
    | none =>
      cases h₂ : tip r with
      | none => simp [h₁, h₂, forkPay, tipPay, il, ir]
      | some b =>
        obtain rfl := tip_some.mp h₂
        simp only [h₁, tipPay] at il
        simp [Model.tip_types, forkPay, tipPay, score_leaf, il, jump_leaf, markP, sub_eq_add_neg,
          add_comm]
    | some a =>
      obtain rfl := tip_some.mp h₁
      cases h₂ : tip r with
      | none =>
        simp only [h₂, tipPay] at ir
        simp [Model.tip_types, forkPay, tipPay, score_leaf, ir, jump_leaf, markP, sub_eq_add_neg]
      | some b =>
        obtain rfl := tip_some.mp h₂
        simp [Model.tip_types, forkPay, tipPay, score_leaf, jump_leaf, markC]

private lemma score_expansion (f : CherryPay) (g : PendantPay) (hs : ∀ i a b, f i a b = f i b a)
    (T : Tree₂) :
    score f g T = (∑ i, ∑ s, (cherryCount T i s : ℝ) * Sym2.lift ⟨f i, hs i⟩ s) +
      ∑ i, ∑ j, (pendantCount T i j : ℝ) * g i j := by
  simp_rw [← score_cherry, ← score_pendant]
  induction T with
  | nil => simp [score]
  | node i l r hl hr =>
    have he (a b : Option (Fin 2)) : forkPay f g i a b =
        (∑ u, ∑ s, forkPay (cherryAt u s) 0 i a b * Sym2.lift ⟨f u, hs u⟩ s) +
        ∑ u, ∑ j, forkPay 0 (pendantAt u j) i a b * g u j := by
      cases a <;> cases b <;> simp [forkPay, cherryAt, pendantAt, ite_and, ite_mul, Sym2.lift_mk]
    simp only [score, add_mul, Finset.sum_add_distrib]
    rw [he, hl, hr]; ring

private lemma average_marks (q : Propagation) (f : CF) (g : PF) (hs : ∀ j i a b,
    f j i a b = f j i b a)
    (φ : Joint → ℝ) : ∃ C : Fin 2 → Sym2 (Fin 2) → ℝ, ∃ P : Fin 2 → Fin 2 → ℝ,
    ∀ T : Tree₂, Full T → tip T = none →
      (∫ z : Square, φ (fun j => score (f j) (g j) (fresh q T z) - score (f j) (g j) T)) =
        ((∑ i, ∑ s, (cherryCount T i s : ℝ) * C i s) +
        ∑ i, ∑ j, (pendantCount T i j : ℝ) * P i j) / (leafTypes T).length := by
  let χ (d : Fin 2 → Fin 2 × Fin 2) (i : Fin 2) := Sym2.lift ⟨markC d f g φ i, by
    intro a b; simp only [markC, hs _ i a b]; rw [add_comm]⟩
  let π (d : Fin 2 → Fin 2 × Fin 2) := markP d f g φ
  have hχ (d i a b) : χ d i s(a, b) = markC d f g φ i a b := Sym2.lift_mk ..
  refine ⟨fun i s => ∫ v : unitInterval, χ (kids q v) i s,
    fun i j => ∫ v : unitInterval, π (kids q v) i j, ?_⟩
  intro T ht htip
  have hD : Measurable (kids q) := Measurable.of_eval fun i =>
    (measurable_kids q).comp (measurable_id.prodMk (measurable_const (a := i)))
  let F (S : Tree₂) := φ (fun j => score (f j) (g j) S - score (f j) (g j) T)
  have hint : Integrable (fun z : Square => F (fresh q T z)) := by
    have h := (integrable_fresh_delta q ht F).add (integrable_const (F T))
    change Integrable (fun z : Square => (F (fresh q T z) - F T) + F T) at h
    simpa only [sub_add_cancel] using h
  rw [show (volume : Measure Square) = volume.prod volume from rfl, integral_prod_symm _ hint]
  have hu (v : unitInterval) :
      (∫ u : unitInterval, F (fresh q T (u, v))) = (∑ k ∈ Finset.range (leafTypes T).length,
        φ (jump (kids q v) f g T k)) / (leafTypes T).length :=
    (typed_split_draw_laws q _ ht.pos).1 (fun k => φ (jump (kids q v) f g T k))
  change (∫ v : unitInterval, ∫ u : unitInterval, F (fresh q T (u, v))) = _
  simp_rw [hu, mark_sum _ _ _ _ ht, htip, tipPay, add_zero]
  have ex (v : unitInterval) := score_expansion (markC (kids q v) f g φ) (π (kids q v))
    (fun i a b => (hχ _ _ _ _).symm.trans ((congrArg (χ _ i) (Sym2.eq_swap ..)).trans (hχ ..))) T
  change (∫ v : unitInterval, score (markC (kids q v) f g φ) (π (kids q v)) T / _) = _
  simp_rw [ex]; rw [integral_div]; congr 1
  have hI (B : (Fin 2 → Fin 2 × Fin 2) → ℝ) : Integrable (fun v => B (kids q v)) :=
    integrable_finite_draw _ hD B
  let c (i : Fin 2) (s : Sym2 (Fin 2)) (v : unitInterval) := (cherryCount T i s : ℝ) * χ (kids q v)
    i s
  let p (i j : Fin 2) (v : unitInterval) := (pendantCount T i j : ℝ) * π (kids q v) i j
  have hc i s : Integrable (c i s) := hI (fun d => (cherryCount T i s : ℝ) * χ d i s)
  have hp i j : Integrable (p i j) := hI (fun d => (pendantCount T i j : ℝ) * π d i j)
  change (∫ v : unitInterval, (∑ i, ∑ s, c i s v) + ∑ i, ∑ j, p i j v) = _
  rw [integral_add (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun s _ => hc i s)))
    (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hp i j)))]
  simp_rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun s _ => hc i s)),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hp i j))]
  have ec (i : Fin 2) := integral_finsetSum Finset.univ (fun s _ => hc i s)
  have ep (i : Fin 2) := integral_finsetSum Finset.univ (fun j _ => hp i j)
  simp_rw [ec, ep]; simp only [c, p, integral_const_mul]


private def zeroFlag (j : Fin 2) : ℝ := if j = 0 then 1 else 0

private def stateC : CF
  | none => fun _ a b => zeroFlag a + zeroFlag b
  | some (.inl (i, s)) => cherryAt i s
  | some (.inr _) => 0

private def stateP : PF
  | none => fun _ j => zeroFlag j
  | some (.inl _) => 0
  | some (.inr (i, j)) => pendantAt i j

private lemma stateC_symm (t : FluctuationIndex) (i a b) : stateC t i a b = stateC t i b a := by
  rcases t with _ | (⟨j, s⟩ | ⟨j, k⟩)
  · exact add_comm ..
  · simp only [stateC, cherryAt, Sym2.eq_swap (a := a) (b := b)]
  · rfl

/-- Type-zero leaves followed by the original ten cherry and pendant counts. -/
noncomputable def augmentedCounts (T : BinaryTree (Fin 2)) : FluctuationIndex → ℝ
  | none => (leafTypes T).count 0
  | some (.inl (i, s)) => cherryCount T i s
  | some (.inr (i, j)) => pendantCount T i j

private lemma zeros_score {T : Tree₂} (ht : Full T) : zeros (leafTypes T) =
    score (stateC none) (stateP none) T + tipPay zeroFlag (tip T) := by
  induction ht with
  | leaf j => by_cases h : j = 0 <;> simp [Model.tip_types, zeros, score, tip, forkPay, tipPay,
    zeroFlag, h]
  | @fork l r i hl hr il ir =>
    rw [Full.length_node i hl, tip_fork i hl, score]; change ((leafTypes l ++ leafTypes r).count 0
      : ℝ) = _
    rw [List.count_append, Nat.cast_add]; change zeros (leafTypes l) + zeros (leafTypes r) = _
    rw [il, ir]; cases tip l <;> cases tip r <;> dsimp [forkPay, tipPay, stateC, stateP] <;> ring

private lemma score_state {T : Tree₂} (ht : Full T) (hi : tip T = none) (i : FluctuationIndex) :
    score (stateC i) (stateP i) T = augmentedCounts T i := by
  rcases i with _ | (⟨j, s⟩ | ⟨j, k⟩)
  · change score _ _ T = zeros (leafTypes T)
    simpa only [hi, tipPay, add_zero] using (zeros_score ht).symm
  · exact score_cherry ..
  · exact score_pendant ..

private lemma internal_grown {Ω : Type*} (q : Propagation) (i) (W : ℕ → Ω → Square) {n : ℕ}
    (hn : 2 ≤ n) (ω) : tip (grow q i W n ω) = none := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm, fresh_grown]
  exact tip_branch (Full.grown ..) (leafIndex_lt (Full.grown ..).pos _) _ _

/-- The increment in the augmented count vector from a split. -/
noncomputable def delta (q : Propagation) (T : Tree₂) (z : Square) : Joint :=
  augmentedCounts (fresh q T z) - augmentedCounts T

/-- The one-step expectation of a statistic of the joint count increment. -/
noncomputable def raw (q : Propagation) (T : Tree₂) (φ : Joint → ℝ) :=
  ∫ z : Square, φ (delta q T z)

private lemma raw_affine (q : Propagation) (φ : Joint → ℝ) : ∃ C : Fin 2 → Sym2 (Fin 2) → ℝ,
    ∃ P : Fin 2 → Fin 2 → ℝ, ∀ T : Tree₂, Full T → tip T = none → raw q T φ =
      ((∑ i, ∑ s, (cherryCount T i s : ℝ) * C i s) + ∑ i, ∑ j, (pendantCount T i j : ℝ) * P i j) /
        (leafTypes T).length := by
  obtain ⟨C, P, h⟩ := average_marks q stateC stateP stateC_symm φ
  refine ⟨C, P, fun T ht hi => ?_⟩
  have hj (z : Square) : tip (fresh q T z) = none := tip_branch ht (leafIndex_lt ht.pos _) _ _
  have hh (z : Square) (i) := score_state (T := fresh q T z) (ht.branch ..) (hj z) i
  change (∫ z : Square, φ (fun j => augmentedCounts (fresh q T z) j - augmentedCounts T j)) = _
  simpa only [score_state ht hi, hh] using h T ht hi

private lemma raw_limit (q : Propagation) (φ : Joint → ℝ) : ∃ c, ∀ (T : ℕ → Tree₂),
    (∀ n, Full (T n)) → (∀ n, 2 ≤ n → tip (T n) = none) →
    (∀ n, 2 ≤ n → (leafTypes (T n)).length = n) →
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • countVector (T n)) atTop (𝓝 (countLimit q)) →
    Tendsto (fun n => raw q (T n) φ) atTop (𝓝 c) := by
  obtain ⟨C, P, h⟩ := raw_affine q φ
  refine ⟨(∑ i, ∑ s, countLimit q (.inl (i, s)) * C i s) + ∑ i, ∑ j, countLimit q (.inr (i,
    j)) * P i j, ?_⟩
  intro T hT hi hlen hc
  have hv (i) : Tendsto (fun n : ℕ => countVector (T n) i / n) atTop (𝓝 (countLimit q i)) := by
    have hh := ((PiLp.continuous_apply 2 _ i).tendsto (countLimit q)).comp hc
    change Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * countVector (T n) i) atTop _ at hh
    simpa only [div_eq_inv_mul] using hh
  have h₁ := tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ
    (fun s _ => (hv (.inl (i, s))).mul_const (C i s)))
  have h₂ := tendsto_finsetSum Finset.univ (fun i _ => tendsto_finsetSum Finset.univ
    (fun j _ => (hv (.inr (i, j))).mul_const (P i j)))
  apply (h₁.add h₂).congr'; filter_upwards [eventually_ge_atTop 2] with n hn
  rw [h _ (hT n) (hi n hn), hlen n hn, add_div]; simp only [Finset.sum_div, div_mul_eq_mul_div,
    countVector]; rfl

/-- The conditional mean of a count increment at a fixed tree. -/
noncomputable def μstep (q : Propagation) (T : Tree₂) (i : FluctuationIndex) := raw q T (· i)
/-- The conditional covariance of a count increment at a fixed tree. -/
noncomputable def Vstep (q : Propagation) (T : Tree₂) : Matrix FluctuationIndex FluctuationIndex ℝ
    :=
  Matrix.of fun i j => raw q T (fun x => x i * x j) - μstep q T i * μstep q T j

open scoped Matrix

/-- Subtract the mean split increment at the old tree from the observed increment. -/
noncomputable def innovate (q : Propagation) (T S : Tree₂) : Joint :=
  fun i => augmentedCounts S i - augmentedCounts T i - μstep q T i

private lemma integrable_after (q : Propagation) {T : Tree₂} (ht : Full T) (F : Tree₂ → ℝ) :
    Integrable (fun z : Square => F (fresh q T z)) := by
  have h := (integrable_fresh_delta q ht F).add (integrable_const (F T))
  change Integrable (fun z : Square => (F (fresh q T z) - F T) + F T) at h
  simpa only [sub_add_cancel] using h

private lemma cov_innovation (q : Propagation) {T : Tree₂} (ht : Full T) (i j : FluctuationIndex) :
    (∫ z : Square, innovate q T (fresh q T z) i * innovate q T (fresh q T z) j) =
      Vstep q T i j := by
  let I (i) := μstep q T i
  let X (i) (z : Square) := delta q T z i
  have he (z : Square) : innovate q T (fresh q T z) i * innovate q T (fresh q T z) j =
      X i z * X j z - I i * X j z - I j * X i z + I i * I j := by
    dsimp [X, I, delta, innovate]; ring
  have hInt (i) : Integrable (X i) := integrable_after q ht (fun t => augmentedCounts t i -
    augmentedCounts T i)
  have hm : Integrable (fun z => X i z * X j z) := integrable_after q ht (fun t =>
    (augmentedCounts t i - augmentedCounts T i) * (augmentedCounts t j - augmentedCounts T j))
  simp_rw [he]
  rw [integral_add (f := fun z => X i z * X j z - I i * X j z - I j * X i z) ((hm.sub ((hInt
    j).const_mul (I i))).sub ((hInt i).const_mul (I j))) (integrable_const _),
    integral_sub (f := fun z => X i z * X j z - I i * X j z) (hm.sub ((hInt j).const_mul _)) ((hInt
      i).const_mul _),
    integral_sub hm ((hInt j).const_mul _), integral_const_mul, integral_const_mul, integral_const]
  change _ = (∫ z : Square, X i z * X j z) - I i * I j
  have hi (k) : (∫ z, X k z) = I k := rfl
  rw [hi, hi]; simp; ring

private lemma innovation_forms (q : Propagation) {T : Tree₂} (ht : Full T) (a : Joint) :
    (∫ z : Square, a ⬝ᵥ innovate q T (fresh q T z)) = 0 ∧
    (∫ z : Square, (a ⬝ᵥ innovate q T (fresh q T z)) ^ 2) = a ⬝ᵥ Vstep q T *ᵥ a := by
  constructor
  · rw [show (fun z : Square => a ⬝ᵥ innovate q T (fresh q T z)) =
        (fun z => ∑ i, a i * innovate q T (fresh q T z) i) from rfl, integral_finsetSum _
        (fun i _ => integrable_after q ht (fun t => a i * innovate q T t i))]
    apply Finset.sum_eq_zero; intro i _
    rw [integral_const_mul, show (∫ z : Square, innovate q T (fresh q T z) i) = 0 by
      change (∫ z : Square, delta q T z i - μstep q T i) = 0
      rw [integral_sub (f := fun z => delta q T z i) (integrable_after q ht (fun t =>
        augmentedCounts t i - augmentedCounts T i)) (integrable_const _)]
      simp [μstep, raw]]; ring
  · have hx (z : Square) : (a ⬝ᵥ innovate q T (fresh q T z)) ^ 2 =
        ∑ i, ∑ j, (a i * a j) * (innovate q T (fresh q T z) i * innovate q T (fresh q T z) j) := by
      simp only [dotProduct, pow_two, Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl
      intro i _; apply Finset.sum_congr rfl; intro j _; ring
    let F (i j : FluctuationIndex) (t : Tree₂) := a i * a j * (innovate q T t i * innovate q T t j)
    have hI (i j) := integrable_after q ht (F i j)
    have hInner (i) := integral_finsetSum Finset.univ (fun j _ => hI i j)
    simp_rw [hx]
    change (∫ z : Square, ∑ i, ∑ j, F i j (fresh q T z)) = _
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI i j))]
    simp_rw [hInner]; simp only [F, integral_const_mul, cov_innovation q ht, dotProduct,
      Matrix.mulVec, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring

private lemma Vstep_psd (q : Propagation) {T : Tree₂} (ht : Full T) : (Vstep q T).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j; simp [Vstep, raw, Matrix.conjTranspose_apply, mul_comm]
  · intro a; rw [star_trivial, ← (innovation_forms q ht a).2]; exact integral_nonneg fun _ =>
    sq_nonneg _

private lemma delta_bound (q : Propagation) {T : Tree₂} (ht : Full T) (z : Square) (i :
    FluctuationIndex) :
    |delta q T z i| ≤ 3 := by
  rcases i with _ | (⟨i, s⟩ | ⟨i, j⟩)
  · exact (((Model.leaf_stats q _ ht.pos).1 z).2).trans (by norm_num)
  · change |(cherryCount (fresh q T z) i s : ℝ) - cherryCount T i s| ≤ 3
    simpa only [score_cherry] using score_delta_bound (f := cherryAt i s) (g := 0)
      (fun u a b => by unfold cherryAt; split_ifs <;> norm_num) (by simp) q ht z
  · change |(pendantCount (fresh q T z) i j : ℝ) - pendantCount T i j| ≤ 3
    simpa only [score_pendant] using score_delta_bound (f := 0) (g := pendantAt i j)
      (by simp) (fun u a => by unfold pendantAt; split_ifs <;> norm_num) q ht z

private lemma innovate_bound (q : Propagation) {T : Tree₂} (ht : Full T) (z : Square) (i :
    FluctuationIndex) :
    |innovate q T (fresh q T z) i| ≤ 6 := by
  have h := drift_bound (q := q) (F := fun t => augmentedCounts t i) (K := 3)
    (fun _ hg w => delta_bound q hg w i) ht
  change |delta q T z i - μstep q T i| ≤ 6
  apply (abs_sub _ _).trans; change |μstep q T i| ≤ 3 at h; linarith [delta_bound q ht z i]

/-- The limiting count vector augmented by the limiting type-zero leaf fraction. -/
noncomputable def center (q : Propagation) : Joint
  | none => childrenMean q 1 / (2 - childrenMean q 0 + childrenMean q 1)
  | some j => countLimit q j

private def offset (q : Propagation) : Joint
  | none => childrenMean q 1
  | some (.inl (i, s)) => if i = 0 then 0 else q i s
  | some (.inr _) => 0

private lemma matrix_drift (q : Propagation) (x : Joint) (i : FluctuationIndex) :
    (typedDriftMatrix q *ᵥ x) i = match i with
    | none => leafExponent q * x none
    | some (.inl (j, s)) => (if j = 0 then q j s else -q j s) * x none - 2 * x (some (.inl (j, s)))
    | some (.inr (j, k)) => 2 * x (some (.inl (j, s(k, k)))) + x (some (.inl (j, s(0,
      1)))) - x (some (.inr (j, k))) := by
  rcases i with _ | (⟨j, s⟩ | ⟨j, k⟩)
  · exact single_dotProduct ..
  · change (Pi.single none _ + Pi.single (some (.inl (j, s))) (-2)) ⬝ᵥ x = _
    rw [add_dotProduct, single_dotProduct, single_dotProduct]; ring
  · change (Pi.single (some (.inl (j, s(k, k)))) 2 + Pi.single (some (.inl (j, s(0, 1)))) 1 +
        Pi.single (some (.inr (j, k))) (-1)) ⬝ᵥ x = _
    simp only [add_dotProduct, single_dotProduct]; ring

private lemma center_fixed {q : Propagation} (hsum : ∀ i, ∑ s, q i s = 1)
    (hcomm : 0 < 2 - childrenMean q 0 + childrenMean q 1) : offset q + typedDriftMatrix q *ᵥ center
      q = center q := by
  have rows (j : Fin 2) : q j s(0, 0) + q j s(0, 1) + q j s(1, 1) = 1 := by
    have hu : (Finset.univ : Finset (Sym2 (Fin 2))) = {s(0, 0), s(0, 1), s(1, 1)} := by decide
    simpa [hu, Sym2.eq_iff, add_assoc] using hsum j
  let D := 2 - childrenMean q 0 + childrenMean q 1
  have hD : 0 < D := hcomm
  have h0 := rows 0; have h1 := rows 1
  have e0 : q 0 s(1, 1) = 1 - q 0 s(0, 0) - q 0 s(0, 1) := by linarith
  have e1 : q 1 s(1, 1) = 1 - q 1 s(0, 0) - q 1 s(0, 1) := by linarith
  have hd : 2 - (2 * q 0 s(0, 0) + q 0 s(0, 1)) + (2 * q 1 s(0, 0) + q 1 s(0, 1)) ≠ 0 := hD.ne'
  ext j; rw [Pi.add_apply, matrix_drift]
  rcases j with _ | (⟨i, s⟩ | ⟨i, j⟩)
  · simp [offset, leafExponent, center, childrenMean]; field_simp [hd]; ring
  · fin_cases i <;> simp [offset, center, model.equilibrium, childrenMean] <;> field_simp [hd] <;>
    ring
  · fin_cases i <;> fin_cases j <;>
      simp [offset, center, model.equilibrium, div_eq_mul_inv, mul_inv_rev, e0, e1] <;> ring

private lemma drift_matrix_eq {q : Propagation} (hq : ∀ i s, 0 ≤ q i s) (hs : ∀ i, ∑ s, q i s = 1)
    {T : Tree₂} (ht : Full T) (n : ℕ) (hn : (leafTypes T).length = n) :
    μstep q T = offset q + (n : ℝ)⁻¹ • (typedDriftMatrix q *ᵥ augmentedCounts T) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (hn ▸ ht.pos).ne'
  ext j; rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, matrix_drift]
  rcases j with _ | (⟨i, s⟩ | ⟨i, j⟩)
  · have he := (Model.leaf_stats q T ht.pos).2 hq hs
    change μstep q T none = childrenMean q 1 + leafExponent q * (leafTypes T).count 0 / (leafTypes
      T).length at he
    rw [he, hn]; dsimp [augmentedCounts, offset]; ring
  · have he := drift_cherry hq hs ht i s
    change μstep q T (some (.inl (i, s))) = _ at he
    rw [he, hn]; fin_cases i <;> simp [augmentedCounts, offset]
    · ring
    · have hL := count_one_add_zero (leafTypes T); rw [hn] at hL
      have hc := congrArg (Nat.cast : ℕ → ℝ) hL; push_cast at hc
      field_simp [hn0]; linear_combination (q 1 s) * hc
  · have he := drift_pendant (q := q) ht i j
    change μstep q T (some (.inr (i, j))) = _ at he
    rw [he, hn]; simp [augmentedCounts, offset]; ring

private lemma centered_step {q : Propagation} (hq : ∀ i s, 0 ≤ q i s) (hs : ∀ i, ∑ s, q i s = 1)
    (hcomm : 0 < 2 - childrenMean q 0 + childrenMean q 1) {T : Tree₂} (ht : Full T) (n : ℕ) (hn :
      (leafTypes T).length = n) (S : Tree₂) :
    augmentedCounts S - ((n : ℝ) + 1) • center q =
      (1 + (n : ℝ)⁻¹ • typedDriftMatrix q) *ᵥ (augmentedCounts T - (n : ℝ) • center q) + innovate q
        T S := by
  have hf (i) := congrFun (center_fixed hs hcomm) i
  have he (i) := congrFun (drift_matrix_eq hq hs ht n hn) i
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (hn ▸ ht.pos).ne'
  rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_smul]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, innovate]
  rw [he]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hf ⊢
  field_simp [hn0]; linear_combination (n : ℝ) * hf i


/-- A grown tree is full, has its advertised positive leaf count, and has a nonleaf root from size
two. -/
theorem growth_invariants {Ω : Type*} (q : Propagation) (i) (W : ℕ → Ω → Square) (n ω) :
    let T := grow q i W n ω
    Full T ∧ (0 < n → (leafTypes T).length = n) ∧ (2 ≤ n → tip T = none) :=
  ⟨Full.grown .., fun h => grown_length q i W h ω, fun h => internal_grown q i W h ω⟩

/-- Exact one-step drifts and uniformly bounded jumps for each cherry and pendant coordinate. -/
theorem count_drift_laws {q : Propagation} (hq : ∀ i s, 0 ≤ q i s) (hs : ∀ i, ∑ s, q i s = 1)
    {T : Tree₂} (h : Full T) :
    (∀ i s, ((∫ z : Square, (cherryCount (fresh q T z) i s : ℝ) - cherryCount T i s) =
      (((leafTypes T).count i : ℝ) * q i s - 2 * cherryCount T i s) / (leafTypes T).length) ∧
       ∀ z, |(cherryCount (fresh q T z) i s : ℝ) - cherryCount T i s| ≤ 3) ∧
    (∀ i j, ((∫ z : Square, (pendantCount (fresh q T z) i j : ℝ) - pendantCount T i j) =
      (2 * cherryCount T i s(j, j) + cherryCount T i s(0, 1) - pendantCount T i j) / (leafTypes
        T).length) ∧
       ∀ z, |(pendantCount (fresh q T z) i j : ℝ) - pendantCount T i j| ≤ 3) := by
  refine ⟨fun i s => ⟨drift_cherry hq hs h i s, fun z => ?_⟩,
    fun i j => ⟨drift_pendant h i j, fun z => ?_⟩⟩
  · exact delta_bound q h _ (some (.inl (i, s)))
  · exact delta_bound q h _ (some (.inr (i, j)))

/-- The independent uniform noise on a split has centered innovations with this covariance;
transporting the centered state by the mean drift leaves precisely that innovation. -/
theorem split_innovation_laws {q : Propagation} (hq : ∀ i s, 0 ≤ q i s) (hs : ∀ i, ∑ s, q i s = 1)
    (hD : 0 < 2 - childrenMean q 0 + childrenMean q 1) {T : Tree₂} (h : Full T) :
    (∀ z i, |innovate q T (fresh q T z) i| ≤ 6) ∧ (Vstep q T).PosSemidef ∧
    (∀ a : Joint, (∫ z : Square, a ⬝ᵥ innovate q T (fresh q T z)) = 0 ∧
      (∫ z : Square, (a ⬝ᵥ innovate q T (fresh q T z)) ^ 2) = a ⬝ᵥ Vstep q T *ᵥ a) ∧
    ∀ n : ℕ, (leafTypes T).length = n → ∀ S : Tree₂,
      augmentedCounts S - ((n : ℝ) + 1) • center q =
        (1 + (n : ℝ)⁻¹ • typedDriftMatrix q) *ᵥ (augmentedCounts T - (n : ℝ) • center q) + innovate
          q T S :=
  ⟨innovate_bound q h, Vstep_psd q h, innovation_forms q h, centered_step hq hs hD h⟩

/-- Entrywise convergence of single-split covariance along any full tree sequence with the given
leaf counts and limiting proportions. -/
theorem covariance_of_count_limit (q : Propagation) : ∃ B : Matrix FluctuationIndex
    FluctuationIndex ℝ,
    ∀ T : ℕ → Tree₂, (∀ n, Full (T n)) → (∀ n, 2 ≤ n → tip (T n) = none) →
    (∀ n, 2 ≤ n → (leafTypes (T n)).length = n) →
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • countVector (T n)) atTop (𝓝 (countLimit q)) →
    ∀ i j, Tendsto (fun n => Vstep q (T n) i j) atTop (𝓝 (B i j)) := by
  choose c hc using raw_limit q
  refine ⟨Matrix.of (fun i j => c (fun x => x i * x j) - c (· i) * c (· j)), ?_⟩
  intro T ht hi hn h i j
  exact (hc (fun x => x i * x j) T ht hi hn h).sub ((hc (· i) T ht hi hn h).mul (hc (· j) T ht hi
    hn h))

/-- A full tree has a selectable leaf and remains full after any split. Every observable of
its successor is integrable since the possible ranks and offspring pairs form finite sets. -/
theorem split_support (q : Propagation) {T : Tree₂} (h : Full T) :
    0 < (leafTypes T).length ∧ (∀ z, Full (fresh q T z)) ∧
      ∀ F : Tree₂ → ℝ, Integrable (fun z : Square => F (fresh q T z) - F T) :=
  ⟨h.pos, fun _ => h.branch .., integrable_fresh_delta q h⟩

end WantedExt.Biology.TypedCherryStrongLawWanted.RankedTree
