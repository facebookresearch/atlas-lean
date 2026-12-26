/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.CompetingExponentialClocks
public import MathlibExt.Probability.Distributions.BetaMoments
public import MathlibExt.Probability.Distributions.GammaMoments
import MathlibExt.MeasureTheory.Measure.MomentDeterminacy
import MathlibExt.Probability.Distributions.ExponentialMoments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Greedy matching costs with exponential edge weights

Give each unordered edge of a complete labeled graph an independent exponential cost
of mean one. Repeatedly accept a cheapest edge between two free vertices and delete
both endpoints. For $N=2m+p$ vertices, $p\in\{0,1\}$, write $C_N$ for the sum of the
original costs of the $m$ accepted edges. Greedy need not minimize this sum.

Fix the first winning edge and put a lower bound on its ringing time. Translating
the actual cost field by coordinatewise thresholds shows that all surviving costs,
after subtracting the winner's time, have their original independent exponential
law on this event. The calculation uses the exponential race only for the winner
probability. Iteration gives the joint law: the ordered disjoint pairs are uniform,
independently of all gaps, and with $k$ free vertices the gap has rate $\binom{k}{2}$.

A gap with $j$ edges still to accept contributes $j$ times to the sum of the original
weights. Thus $C_N$ has the law of a sum of independent exponentials with rates
$2j+2p-1$, $1\le j\le m$. For $m\ge1$, $\exp(-2C_N)$ has the beta law of shape
$(p+1/2,m)$, identified by all moments on $[0,1]$. The rescaled laws of
$N\exp(-2C_N)$ converge on every Borel set to the chi-square law with $2p+1$ degrees
of freedom. The even and odd costs, centered by $\tfrac12\log N$, therefore approach
$-\log\chi_1$ and $-\log\chi_3$, respectively.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, Cambridge University Press,
2015, DOI 10.1017/CBO9781316339831 (not read; unverified): §22.4, p. 508, for the independent
complete-graph cost field (here genuinely exponential, not only ranked), and §6.4, p. 112, for
residual-edge selection and endpoint deletion. The locators are not verified against this
edition. The cost laws and parity limits are derived here.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Function Set Filter Topology Equiv
open scoped ENNReal BigOperators
namespace MathlibExt.Probability.ExponentialGreedyMatchingCost

private def iid (I : Type*) [Fintype I] := Measure.pi (fun _ : I ↦ expMeasure 1)

private instance iidProb (I : Type*) [Fintype I] : IsProbabilityMeasure (iid I) := by
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  unfold iid
  infer_instance

private def tail (r t : ℝ) := ENNReal.ofReal (Real.exp (-(r * max t 0)))

private lemma survival {r : ℝ} (hr : 0 < r) (x : ℝ) : expMeasure r (Ioi x) = tail r x := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1
  change (expMeasure r).real (Ioi x) = _
  rcases le_total 0 x with h | h
  · rw [max_eq_left h]
    exact expMeasure_real_Ioi_of_nonneg hr h
  · rw [max_eq_right h, ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ,
        ← cdf_eq_real, cdf_expMeasure_eq hr]
    split_ifs with z
    · have eq : x = 0 := le_antisymm h z
      simp [eq]
    · simp

private def box {I : Type*} (t : I → ℝ) := Set.pi univ (fun i ↦ Ioi (t i))

private lemma memBox {I} {t x : I → ℝ} : x ∈ box t ↔ ∀ i, t i < x i := by
  simp [box, Set.mem_pi]

private lemma box_meas {I : Type*} [Countable I] (t : I → ℝ) : MeasurableSet (box t) :=
    MeasurableSet.univ_pi (fun _ ↦ measurableSet_Ioi)

private lemma box_law {I} [Fintype I] (t : I → ℝ) : iid I (box t) = ∏ i, tail 1 (t i) := by
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  rw [iid, box, Measure.pi_pi]
  simp_rw [survival zero_lt_one]

private def span (μ : Measure ℝ) [IsFiniteMeasure μ] : μ.FiniteSpanningSetsIn (range Ioi) :=
    ⟨fun n ↦ Ioi (-(n : ℝ)), fun _ ↦ ⟨_, rfl⟩, fun _ ↦ measure_lt_top ..,
    by apply eq_univ_of_forall; intro x; obtain ⟨n, h⟩ :=
    exists_nat_gt (-x); exact mem_iUnion.mpr ⟨n, by change - (n : ℝ) < x; linarith⟩⟩

private lemma box_ext {I : Type*} [Finite I] {μ ν : Measure (I → ℝ)} [IsFiniteMeasure μ]
    (h : ∀ t : I → ℝ, μ (box t) = ν (box t)) : μ = ν := by
  classical
  let := Fintype.ofFinite I
  have := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  let S := span (expMeasure 1)
  let T := Measure.FiniteSpanningSetsIn.pi (fun _ : I ↦ S)
  have G : MeasurableSpace.generateFrom (Set.pi univ '' Set.pi univ (fun _ : I ↦ range (Ioi (α :=
      ℝ)))) = MeasurableSpace.pi := generateFrom_eq_pi (fun _ ↦ (borel_eq_generateFrom_Ioi ℝ).symm)
      (fun _ ↦ S.isCountablySpanning)
  let Q : μ.FiniteSpanningSetsIn _ := ⟨T.set, T.set_mem, fun _ ↦ measure_lt_top .., T.spanning⟩
  apply Q.ext G.symm (IsPiSystem.pi (fun _ ↦ isPiSystem_Ioi))
  rintro _ ⟨s, hs, rfl⟩
  have each (i) := hs i (mem_univ i)
  choose t ht using each
  simpa only [box, ht] using h t

private def factor {I} [Fintype I] (a : I → ℝ) := ∏ i, tail 1 (a i)
-- A coordinatewise translation of a restricted exponential field costs a scalar,
-- as checked on all upper orthants. No assumption on a post-deletion field is needed.

private lemma translate {I} [Fintype I] (a : I → ℝ) (pos : ∀ i, 0 ≤ a i) :
    ((iid I).restrict (box a)).map (fun x i ↦ x i - a i) = factor a • iid I := by
  classical
  apply box_ext
  intro t
  have m : Measurable (fun (x : I → ℝ) i ↦ x i - a i) :=
      Measurable.of_eval (fun i ↦ (measurable_pi_apply i).sub_const _)
  rw [Measure.map_apply m (box_meas t), Measure.restrict_apply (m (box_meas t)), smul_apply,
    smul_eq_mul]
  have eq : (fun (x : I → ℝ) i ↦ x i - a i) ⁻¹' box t ∩ box a = box (fun i ↦ a i +
      max (t i) 0) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, memBox]
    constructor
    · rintro ⟨l, r⟩ i
      have u := l i
      have v := r i
      change a i + max (t i) 0 < x i
      rcases le_total (t i) 0 with h | h <;> simp [h] <;> linarith
    · intro h
      constructor <;> intro i <;> have z := h i <;> have u := le_max_left (t i) 0 <;> have v :=
          le_max_right (t i) 0 <;> linarith
  rw [eq, box_law, box_law, factor, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [tail, tail, tail, max_eq_left (add_nonneg (pos i) (le_max_right _ _)), max_eq_left (pos i),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

private def wins {I : Type*} (e : I) (x : I → ℝ) := ∀ i, i ≠ e → x e < x i

private def slice {I : Type*} (e : I) (t : ℝ) := {x : I → ℝ | wins e x ∧ t < x e}

private lemma slice_meas {I : Type*} [Countable I] (e : I) (t : ℝ) : MeasurableSet (slice e t) := by
  have eq : slice e t = (⋂ i : {i // i ≠ e}, {x : I → ℝ | x e < x i.val}) ∩ {x : I →
      ℝ | t < x e} := by
    ext x
    simp [slice, wins]
  rw [eq]
  exact (MeasurableSet.iInter (fun i : {i // i ≠ e} ↦
      measurableSet_lt (measurable_pi_apply e) (measurable_pi_apply i.val))).inter
      (measurableSet_lt measurable_const (measurable_pi_apply _))

private def rate (I : Type*) [Fintype I] := (Fintype.card I : ℝ)

private def mass (I : Type*) [Fintype I] := ENNReal.ofReal (rate I)⁻¹

private lemma slice_zero {I} [Fintype I] (e : I) : iid I (slice e 0) = mass I := by
  classical
  have : Nonempty I := ⟨e⟩
  let k := Fintype.card I - 1
  have eq : Fintype.card I = k + 1 := by
    have z := Fintype.card_pos (α := I)
    dsimp [k]
    omega
  let E := (Fintype.equivFinOfCardEq eq).symm
  let X (i : Fin (k + 1)) (x : I → ℝ) := x (E i)
  have hi := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  have ind : iIndepFun X (iid I) := iIndepFun.precomp E.injective (iIndepFun_pi (X := fun _ : I ↦
      id (α := ℝ)) (fun _ ↦ measurable_id.aemeasurable))
  have law (i) : HasLaw (X i) (expMeasure 1) (iid I) :=
      (measurePreserving_eval (fun _ : I ↦ expMeasure 1) (E i)).hasLaw
  obtain ⟨J, _, ae, _, _, _, last⟩ := competing_exponential_clocks (fun _ : Fin (k + 1) ↦
      (1 : ℝ)) (fun _ ↦ zero_lt_one) (fun i ↦ measurable_pi_apply (E i)) law ind
  let T (x : I → ℝ) := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ X i x)
  have same : slice e 0 =ᵐ[iid I] (T ⁻¹' Ioi 0 ∩ J ⁻¹' {E.symm e}) := by
    filter_upwards [ae] with x hx
    change (wins e x ∧ 0 < x e) ↔ 0 < T x ∧ J x = E.symm e
    change T x = X (J x) x ∧ ∀ i, i ≠ J x → T x < X i x at hx
    constructor
    · rintro ⟨h, hr⟩
      have je : J x = E.symm e := by
        by_contra ne
        have b := hx.2 (E.symm e) (Ne.symm ne)
        have v := h (E (J x)) (fun z ↦ ne (E.injective (z.trans (E.apply_symm_apply e).symm)))
        rw [hx.1] at b
        simp only [X, E.apply_symm_apply] at b
        exact (not_lt_of_ge v.le) b
      refine ⟨?_, je⟩
      simpa [hx.1, je, X] using hr
    · rintro ⟨hr, je⟩
      have win : E (J x) = e := by
        rw [je, E.apply_symm_apply]
      have te : T x = x e := hx.1.trans (congrArg x win)
      refine ⟨fun i ne ↦ ?_, te ▸ hr⟩
      have z := hx.2 (E.symm i) (fun h ↦ ne (E.symm.injective (h.trans je)))
      simpa only [te, X, E.apply_symm_apply] using z
  rw [measure_congr same, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  congr 1
  change (iid I).real _ = _
  rw [last (E.symm e) 0 le_rfl]
  simp [rate, eq]

private lemma joint_tails {I} [Fintype I] (e : I) (s : ℝ) (hs : 0 ≤ s) (v : I → ℝ) (hv : ∀ i, 0 ≤
    v i) (he : v e = 0) : iid I {x | s < x e ∧ ∀ i, i ≠ e → x e + v i < x i} = mass I *
    tail (rate I) s * factor v := by
  let a (i) := s + v i
  let f (x : I → ℝ) i := x i - a i
  have ms : Measurable f := Measurable.of_eval (fun i ↦ (measurable_pi_apply i).sub_const _)
  have eq : {x | s < x e ∧ ∀ i, i ≠ e → x e + v i < x i} = f ⁻¹' slice e 0 ∩ box a := by
    ext x
    change _ ↔ (wins e (f x) ∧ 0 < f x e) ∧ _
    simp only [memBox]
    constructor
    · rintro ⟨h, z⟩
      refine ⟨⟨fun i ne ↦ ?_, by simpa [f, a, he] using sub_pos.mpr h⟩, fun i ↦ ?_⟩
      · have q := z i ne
        dsimp [f, a]
        rw [he]
        linarith
      · by_cases g : i = e
        · simpa [g, a, he] using h
        · have q := z i g
          dsimp [a]
          linarith
    · rintro ⟨⟨w, h⟩, _⟩
      refine ⟨by simpa [f, a, he] using h, fun i ne ↦ ?_⟩
      have z := w i ne
      dsimp [f, a] at z
      rw [he] at z
      linarith
  rw [eq, ← Measure.restrict_apply (ms (slice_meas e 0)), ← Measure.map_apply ms (slice_meas e 0),
    translate a (fun i ↦ add_nonneg hs (hv i)), smul_apply, smul_eq_mul, slice_zero]
  have fa : factor a = tail (rate I) s * factor v := by
    unfold factor tail
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le),
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le),
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
    congr 2
    simp only [a, max_eq_left hs, one_mul, max_eq_left (hv _), max_eq_left (add_nonneg hs (hv _)),
      neg_add_rev, Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, rate]
    ring
  rw [fa]
  ac_rfl

private def subfield {I J : Type*} (e : I) (q : J ↪ I) (w : I → ℝ) (i : J) := w (q i) - w e

private lemma subfield_meas {I J : Type*} (e : I) (q : J ↪ I) : Measurable (subfield e q) :=
    Measurable.of_eval (fun i ↦ (measurable_pi_apply (q i)).sub (measurable_pi_apply e))

private lemma residual_law {I J : Type*} [Fintype I] [Fintype J] (e : I) (q : J ↪ I) (away : ∀ j,
    q j ≠ e) (s : ℝ) (hs : 0 ≤ s) : ((iid I).restrict (slice e s)).map (subfield e q) = (mass I *
    tail (rate I) s) • iid J := by
  classical
  apply box_ext
  intro t
  let S := Finset.univ.map q
  let v (i : I) := if h : i ∈ S then max (t (Finset.mem_map.mp h).choose) 0 else 0
  have atq (j) : q j ∈ S := Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have val (j) : v (q j) = max (t j) 0 := by
    dsimp only [v]
    rw [dite_eq_left (atq j)]
    rw [q.injective (Finset.mem_map.mp (atq j)).choose_spec.2]
  have ev : v e = 0 := by
    apply dite_eq_right
    intro hit
    obtain ⟨j, _, h⟩ := Finset.mem_map.mp hit
    exact away j h
  have pos (i) : 0 ≤ v i := by
    dsimp [v]
    split <;> simp
  have fac : factor v = ∏ j, tail 1 (t j) := by
    unfold factor
    rw [← Finset.prod_subset (Finset.subset_univ S) (fun i _ hi ↦ by simp [v, hi, tail]),
      Finset.prod_map]
    simp only [val, tail, sup_idem, max_assoc]
  rw [Measure.map_apply (subfield_meas e q) (box_meas t),
    Measure.restrict_apply ((subfield_meas e q) (box_meas t)), smul_apply, smul_eq_mul, box_law,
    ← fac, ← joint_tails e s hs v pos ev]
  congr 1
  ext w
  change (subfield e q w ∈ box t ∧ wins e w ∧ s < w e) ↔ _
  rw [memBox]
  constructor
  · rintro ⟨r, win, st⟩
    refine ⟨st, fun i ne ↦ ?_⟩
    by_cases h : i ∈ S
    · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp h
      rw [val]
      have gap := r j
      change t j < w (q j) - w e at gap
      have above := win (q j) ne
      rcases le_total (t j) 0 with h | h <;> simp [h] <;> linarith
    · simpa [v, h] using win i ne
  · rintro ⟨st, h⟩
    refine ⟨fun j ↦ ?_, fun i ne ↦ ?_, st⟩
    · have z := h (q j) (away j)
      rw [val] at z
      change t j < w (q j) - w e
      linarith [le_max_left (t j) 0]
    · have z := h i ne
      linarith [pos i]

/-- **Edges of the complete graph.** A single cost is attached to each unordered pair
of distinct labels; opposite orientations are not separate clocks.

Source: Frieze and Karoński, *Introduction to Random Graphs* (Cambridge University Press, 2015),
§22.4 (not read; unverified). The locator is not verified against this edition. -/
public abbrev Edge (n : ℕ) := ↥((Finset.univ : Finset (Fin n)).powersetCard 2)

private lemma two {n} (e : Edge n) : e.val.card = 2 := (Finset.mem_powersetCard.mp e.2).2

private lemma edge_card (n : ℕ) : Fintype.card (Edge n) = n.choose 2 := by
  simp [Edge]

private abbrev N (p m : ℕ) := p + 2 * m

private def labels {p m : ℕ} (e : Edge (N p (m + 1))) : Fin (N p m) ≃ ↥(e.valᶜ) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_coe, Finset.card_compl, two, Fintype.card_fin]
    dsimp [N]; omega)

private def liftEdge {p m : ℕ} (e : Edge (N p (m + 1))) : Edge (N p m) ↪ Edge (N p (m + 1)) := by
  let f := (labels e).toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨fun z ↦ ⟨z.val.map f, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_map, two]⟩⟩, ?_⟩
  intro a b h
  exact Subtype.ext (Finset.map_injective f (congrArg Subtype.val h))

private lemma avoid {p m} (e : Edge (N p (m + 1))) (z : Edge (N p m)) :
    Disjoint e.val ((liftEdge e) z).val := by
  apply Finset.disjoint_left.mpr
  intro i hi hz
  obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz
  exact Finset.mem_compl.mp ((labels e j).2) hi

private lemma different {p m} (e : Edge (N p (m + 1))) (z : Edge (N p m)) : liftEdge e z ≠ e := by
  intro eq
  have h := avoid e z
  rw [eq, disjoint_self] at h
  have z := two e
  rw [h] at z
  contradiction

private lemma image_avoid {p m} {e v : Edge (N p (m + 1))} (h : Disjoint e.val v.val) :
    ∃ z, liftEdge e z = v := by
  let f := (labels e).toEmbedding.trans (Function.Embedding.subtype _)
  have inside (x) (hx : x ∈ v.val) : ∃ j, f j = x :=
      ⟨(labels e).symm ⟨x, Finset.mem_compl.mpr (fun g ↦ Finset.disjoint_left.mp h g hx)⟩,
      by simp [f]⟩
  let s := v.val.preimage f (fun _ _ _ _ eq ↦ f.injective eq)
  have eq : s.map f = v.val := by
    ext x
    simp only [Finset.mem_map]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact Finset.mem_preimage.mp hi
    · intro hx
      obtain ⟨i, rfl⟩ := inside x hx
      exact ⟨i, Finset.mem_preimage.mpr hx, rfl⟩
  have card : s.card = 2 := by
    rw [← Finset.card_map (f := f), eq, two]
  exact ⟨⟨s, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card⟩⟩, Subtype.ext eq⟩
-- Codes retain the choice at each step, using a bijection onto the unused labels.
-- Decoding is injective and covers every ordered sequence of disjoint pairs.

private def Seq (p : ℕ) : ℕ → Type
  | 0 =>
    Unit
  | m + 1 =>
    Edge (N p (m + 1)) × Seq p m

private instance seqFin (p) : (m : ℕ) → Fintype (Seq p m)
  | 0 =>
    inferInstanceAs (Fintype Unit)
  | m + 1 =>
    @instFintypeProd _ _ inferInstance (seqFin p m)

private lemma seq_pos (p) : ∀ m, 0 < Fintype.card (Seq p m)
  | 0 => by
    change 0 < Fintype.card Unit
    decide
  | m + 1 => by
    change 0 < Fintype.card (Edge (N p (m + 1)) × Seq p m)
    rw [Fintype.card_prod, edge_card]
    exact Nat.mul_pos (Nat.choose_pos (by dsimp [N]; omega)) (seq_pos p m)

private def decode (p) : (m : ℕ) → Seq p m → List (Edge (N p m))
  | 0, _ =>
    []
  | m + 1, z =>
    z.1 :: (decode p m z.2).map (liftEdge z.1)

private lemma map_disj {p m} (e : Edge (N p (m + 1))) (a b : Edge (N p m)) :
    Disjoint ((liftEdge e a).val) ((liftEdge e b).val) ↔ Disjoint a.val b.val := by
  apply Finset.disjoint_map

private lemma distinct (p) : ∀ m (z : Seq p m), (decode p m z).Pairwise (fun a b ↦
    Disjoint a.val b.val)
  | 0, _ => by
    simp [decode]
  | m + 1, z => by
    rw [decode, List.pairwise_cons, List.pairwise_map]
    exact ⟨fun y hy ↦ by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy; exact avoid _ _,
        (distinct p m z.2).imp (fun a ↦ (map_disj ..).mpr a)⟩

private lemma lengthD (p) : ∀ m (z : Seq p m), (decode p m z).length = m
  | 0, _ =>
    rfl
  | m + 1, z => by
    simp [decode, lengthD p m z.2]

private lemma injD (p) : ∀ m, Injective (decode p m)
  | 0 =>
    fun _ _ _ ↦ Subsingleton.elim (α := Unit) ..
  | m + 1 => by
    rintro ⟨e, a⟩ ⟨f, b⟩ h
    obtain ⟨rfl, eq⟩ := List.cons.inj h
    congr 1
    apply injD p m
    exact (List.map_injective_iff.mpr (liftEdge e).injective) eq

private lemma onto (p m : ℕ) (l : List (Edge (N p m))) (len : l.length =
    m) (dis : l.Pairwise (fun a b ↦ Disjoint a.val b.val)) : ∃ z, decode p m z = l := by
  induction m with
  | zero =>
    exact ⟨(), by simpa [decode] using (List.length_eq_zero_iff.mp len).symm⟩
  | succ m ih =>
    cases l with
    | nil =>
      simp at len
    | cons e l =>
      have de := List.pairwise_cons.mp dis
      have pre (v) (hv : v ∈ l) := image_avoid (de.1 v hv)
      let back := l.attach.map (fun v ↦ (pre v.val v.2).choose)
      have eq : back.map (liftEdge e) = l := by
        simp only [back, List.map_map]
        apply Eq.trans _ l.attach_map_subtype_val
        apply List.map_congr_left
        intro v _
        exact (pre v.val v.2).choose_spec
      obtain ⟨z, hz⟩ := ih back (by simpa [back] using Nat.succ.inj len) (by
        have h := de.2
        rw [← eq, List.pairwise_map] at h
        exact h.imp (fun v ↦ (map_disj ..).mp v))
      exact ⟨(e, z), by change e :: (decode p m z).map (liftEdge e) = e :: l; rw [hz, eq]⟩

private def Good (p) : (m : ℕ) → Seq p m → (Edge (N p m) → ℝ) → Prop
  | 0, _, _ =>
    True
  | m + 1, z, w =>
    w ∈ slice z.1 0 ∧ Good p m z.2 (subfield z.1 (liftEdge z.1) w)

private def gaps (p) : (m : ℕ) → Seq p m → (Edge (N p m) → ℝ) → Fin m → ℝ
  | 0, _, _ =>
    Fin.elim0
  | m + 1, z, w =>
    Fin.cons (w z.1) (gaps p m z.2 (subfield z.1 (liftEdge z.1) w))

private lemma good_meas (p) : ∀ m (z : Seq p m), MeasurableSet {w | Good p m z w}
  | 0, _ =>
    MeasurableSet.univ
  | m + 1, z =>
    (slice_meas z.1 0).inter ((subfield_meas ..) (good_meas p m z.2))

private lemma gap_meas (p) : ∀ m (z : Seq p m), Measurable (gaps p m z)
  | 0, _ =>
    Measurable.of_eval (fun i ↦ Fin.elim0 i)
  | m + 1, z =>
    Measurable.of_eval (fun i ↦ Fin.cases (measurable_pi_apply z.1) (fun j ↦
        ((measurable_pi_apply j).comp ((gap_meas p m z.2).comp (subfield_meas ..)))) i)

private def R (p : ℕ) : (m : ℕ) → Fin m → ℝ
  | 0 =>
    Fin.elim0
  | m + 1 =>
    Fin.cons (rate (Edge (N p (m + 1)))) (R p m)

private lemma rp (p) : ∀ m i, 0 < R p m i
  | 0, i =>
    Fin.elim0 i
  | m + 1, i =>
    Fin.cases (by change 0 < (Fintype.card (Edge (N p (m +
        1))) : ℝ); rw [edge_card]; exact Nat.cast_pos.mpr (Nat.choose_pos (by dsimp [N]; omega)))
        (fun j ↦ rp p m j) i

private def GapsLaw (p m : ℕ) := Measure.pi (fun i ↦ expMeasure (R p m i))

private instance gapsLawProb (p m : ℕ) : IsProbabilityMeasure (GapsLaw p m) := by
  have (i : Fin m) : IsProbabilityMeasure (expMeasure (R p m i)) :=
      isProbabilityMeasure_expMeasure (rp p m i)
  unfold GapsLaw
  infer_instance
-- Recurse on the joint event for a specified sequence and all its gap thresholds.

private lemma trace_tails (p) : ∀ m (z : Seq p m) (u : Fin m → ℝ), iid (Edge (N p m))
    {w | Good p m z w ∧ gaps p m z w ∈ box u} = mass (Seq p m) * ∏ i, tail (R p m i) (u i)
  | 0, z, u => by
    rw [show {w | Good p 0 z w ∧ gaps p 0 z w ∈ box u} = univ from eq_univ_of_forall (fun _ ↦
        ⟨True.intro, memBox.mpr (fun i ↦ Fin.elim0 i)⟩), measure_univ]
    simp only [Fin.prod_univ_zero, mul_one]
    change 1 = ENNReal.ofReal (Fintype.card Unit : ℝ)⁻¹
    norm_num [Fintype.card_unique]
  | m + 1, z, u => by
    let s := max (u 0) 0
    let B := {v | Good p m z.2 v ∧ gaps p m z.2 v ∈ box (Fin.tail u)}
    have mb : MeasurableSet B := (good_meas p m z.2).inter ((gap_meas p m z.2) (box_meas _))
    have eq : {w | Good p (m + 1) z w ∧ gaps p (m + 1) z w ∈ box u} =
        (subfield z.1 (liftEdge z.1)) ⁻¹' B ∩ slice z.1 s := by
      ext w
      change ((wins z.1 w ∧ 0 < w z.1) ∧ _) ∧ _ ↔ (_ ∧ _) ∧ wins z.1 w ∧ s < w z.1
      simp only [memBox, Fin.forall_fin_succ, gaps, Fin.cons_zero, Fin.cons_succ, Fin.tail, s,
        max_lt_iff]
      tauto
    rw [eq, ← Measure.restrict_apply ((subfield_meas ..) mb),
      ← Measure.map_apply (subfield_meas ..) mb, residual_law _ _ (different _) s (le_max_right ..),
      smul_apply, smul_eq_mul, trace_tails p m z.2 (Fin.tail u), Fin.prod_univ_succ]
    have a : mass (Seq p (m + 1)) = mass (Edge (N p (m + 1))) * mass (Seq p m) := by
      change ENNReal.ofReal (Fintype.card (Edge (N p (m + 1)) × Seq p m) : ℝ)⁻¹ = _
      rw [Fintype.card_prod, Nat.cast_mul, mul_inv_rev]
      unfold mass rate
      rw [ENNReal.ofReal_mul (by positivity), mul_comm]
    rw [a]
    simp only [R, Fin.cons_zero, Fin.cons_succ, Fin.tail, tail, s, max_assoc, max_self]
    ac_rfl

private lemma trace_law (p m : ℕ) (z : Seq p m) :
    ((iid (Edge (N p m))).restrict {w | Good p m z w}).map (gaps p m z) =
    mass (Seq p m) • GapsLaw p m := by
  apply box_ext
  intro t
  have hp (i) := isProbabilityMeasure_expMeasure (rp p m i)
  rw [Measure.map_apply (gap_meas p m z) (box_meas t),
    Measure.restrict_apply ((gap_meas p m z) (box_meas t)), smul_apply, smul_eq_mul]
  have setEq : (gaps p m z) ⁻¹' box t ∩ {w | Good p m z w} = {w | Good p m z w ∧
      gaps p m z w ∈ box t} := by
    ext
    exact and_comm
  rw [setEq, trace_tails, GapsLaw, box, Measure.pi_pi]
  simp_rw [survival (rp ..)]

private def minima {I : Type*} [Fintype I] (w : I → ℝ) :=
    Finset.univ.filter (fun e ↦ ∀ i, w e ≤ w i)

private def pickFrom {I : Type*} [Nonempty I] (s : Finset I) : I := if h :
    s.Nonempty then h.choose else Classical.choice inferInstance

private def pick {I : Type*} [Fintype I] [Nonempty I] (w : I → ℝ) := pickFrom (minima w)

private lemma pick_le {I} [Fintype I] [Nonempty I] (w : I → ℝ) (i : I) : w (pick w) ≤ w i := by
  obtain ⟨a, _, h⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  have ne : (minima w).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦
      h j (Finset.mem_univ _)⟩⟩
  have member : pick w ∈ minima w := by
    simp only [pick, pickFrom, dite_eq_left ne]
    exact ne.choose_spec
  exact (Finset.mem_filter.mp member).2 i

private lemma pick_shift {I} [Fintype I] [Nonempty I] (w : I → ℝ) (a : ℝ) :
    pick (fun i ↦ w i + a) = pick w := by
  unfold pick
  congr 1
  ext i
  simp [minima]

private lemma pick_wins {I} [Fintype I] [Nonempty I] {e : I} {w : I → ℝ} (win : wins e w) :
    pick w = e := by
  by_contra h
  exact (not_lt_of_ge (pick_le w e)) (win _ h)

private lemma pick_event {I : Type*} [Fintype I] [Nonempty I] (e : I) :
    MeasurableSet {w : I → ℝ | pick w = e} := by
  classical
  have vertex (i : I) : MeasurableSet {w : I → ℝ | i ∈ minima w} := by
    simp only [minima, Finset.mem_filter, Finset.mem_univ, true_and, ofPred_forall]
    exact MeasurableSet.iInter (fun j ↦
        measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j))
  have cell (s : Finset I) : MeasurableSet {w : I → ℝ | minima w = s} := by
    have eq : {w : I → ℝ | minima w = s}=⋂ i :
        I, {w | if i ∈ s then i ∈ minima w else i ∉ minima w} := by
      ext w
      simp only [mem_ofPred_eq, mem_iInter]
      rw [Finset.ext_iff]
      constructor <;> intro h i <;> specialize h i <;> split_ifs at * <;> tauto
    rw [eq]
    apply MeasurableSet.iInter
    intro i
    split_ifs
    · exact vertex _
    · exact (vertex _).compl
  have eq : {w : I → ℝ | pick w = e} = ⋃ s :
      {s : Finset I // pickFrom s = e}, {w | minima w = s.val} := by
    ext w
    simp only [mem_ofPred_eq, mem_iUnion, Subtype.exists]
    constructor
    · intro h
      exact ⟨_, h, rfl⟩
    · rintro ⟨s, h, eq⟩
      exact (congrArg pickFrom eq).trans h
  rw [eq]
  exact MeasurableSet.iUnion (fun s ↦ cell s.val)

private instance live (p m : ℕ) : Nonempty (Edge (N p (m + 1))) :=
    Fintype.card_pos_iff.mp (by rw [edge_card]; exact Nat.choose_pos (by dsimp [N]; omega))

private def alg (p) : (m : ℕ) → (Edge (N p m) → ℝ) → Seq p m
  | 0, _ =>
    ()
  | m + 1, w =>
    let e := pick w
    (e, alg p m (fun i ↦ w (liftEdge e i)))

private lemma alg_shift (p) : ∀ m (w : Edge (N p m) → ℝ) (a : ℝ), alg p m (fun i ↦ w i + a) =
    alg p m w
  | 0, _, _ =>
    rfl
  | m + 1, w, a => by
    rw [alg, alg, pick_shift]
    dsimp only
    rw [alg_shift p m (fun i ↦ w (liftEdge (pick w) i)) a]

private lemma good_alg (p) : ∀ m (z : Seq p m) (w), Good p m z w → alg p m w = z
  | 0, _, _, _ =>
    Subsingleton.elim (α := Unit) ..
  | m + 1, ⟨e, z⟩, w, h => by
    rw [alg, pick_wins h.1.1]
    dsimp only
    congr 1
    have sub := good_alg p m z _ h.2
    change alg p m (fun i ↦ w (liftEdge e i) + (-w e)) = z at sub
    rw [alg_shift p m (fun i ↦ w (liftEdge e i))] at sub
    exact sub

private lemma alg_meas (p) : ∀ m (z : Seq p m), MeasurableSet {w | alg p m w = z}
  | 0, z => by
    cases z
    simp [alg]
  | m + 1, ⟨e, z⟩ => by
    have eq : {w | alg p (m + 1) w = (e, z)} = {w | pick w = e} ∩ {w | alg p m (fun i ↦
        w (liftEdge e i)) = z} := by
      ext w
      change ((pick w, alg p m (fun i ↦ w (liftEdge (pick w) i))) : Edge _ × Seq p m) = (e, z) ↔
          pick w = e ∧ _
      rw [Prod.mk.injEq]
      by_cases eq : pick w = e <;> simp [eq]
    rw [eq]
    apply (pick_event e).inter
    exact (show Measurable (fun (w : Edge (N p (m + 1)) → ℝ) i ↦ w (liftEdge e i)) from
        Measurable.of_eval (fun i ↦ measurable_pi_apply _)) (alg_meas p m z)

private lemma good_prob (p m : ℕ) (z : Seq p m) :
    iid (Edge (N p m)) {w | Good p m z w} = mass (Seq p m) := by
  have eq := congrArg (fun μ : Measure (Fin m → ℝ) ↦ μ univ) (trace_law p m z)
  simpa only [Measure.map_apply (gap_meas ..) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_apply, smul_eq_mul, measure_univ,
      mul_one] using eq

private lemma ae_good (p m : ℕ) : ∀ᵐ w ∂iid (Edge (N p m)), Good p m (alg p m w) w := by
  classical
  let U := ⋃ z : Seq p m, {w | Good p m z w}
  have dis : Pairwise (fun a b : Seq p m ↦ Disjoint {w | Good p m a w} {w | Good p m b w}) :=
      fun a b ne ↦ Set.disjoint_left.mpr (fun w x y ↦
      ne ((good_alg p m a w x).symm.trans (good_alg p m b w y)))
  have hU : MeasurableSet U := MeasurableSet.iUnion (good_meas p m)
  have prob : iid (Edge (N p m)) U = 1 := by
    rw [MeasureTheory.measure_iUnion dis (good_meas p m)]
    simp_rw [good_prob]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold mass rate
    have pos := seq_pos p m
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr pos), ENNReal.ofReal_natCast,
      ENNReal.mul_inv_cancel (by exact_mod_cast pos.ne') (by simp)]
  have full : ∀ᵐ w ∂iid (Edge (N p m)), w ∈ U := by
    rw [ae_iff]
    change iid _ Uᶜ = 0
    rw [measure_compl hU (measure_ne_top _ _), measure_univ, prob, tsub_self]
  filter_upwards [full] with w h
  obtain ⟨z, hz⟩ := mem_iUnion.mp h
  rw [good_alg p m z w hz]
  exact hz

private def cost (p m : ℕ) (w : Edge (N p m) → ℝ) := ((decode p m (alg p m w)).map w).sum

private def times (p m : ℕ) (w : Edge (N p m) → ℝ) := gaps p m (alg p m w) w

private def coeff (m : ℕ) (i : Fin m) : ℝ := (m - i.val : ℕ)

private def weighted (m : ℕ) (x : Fin m → ℝ) := ∑ i, coeff m i * x i

private lemma weights_meas (m : ℕ) : Measurable (weighted m) :=
    Finset.measurable_sum _ (fun i _ ↦ measurable_const.mul (measurable_pi_apply i))

private lemma weights_cons {m} (a : ℝ) (x : Fin m → ℝ) :
    weighted (m + 1) (Fin.cons a x) = (m + 1 : ℝ) * a + weighted m x := by
  simp [weighted, coeff, Fin.sum_univ_succ]

private lemma list_add {E : Type*} (l : List E) (w : E → ℝ) (a : ℝ) :
    (l.map (fun i ↦ w i + a)).sum = (l.map w).sum + l.length * a := by
  induction l with
  | nil =>
    simp
  | cons e l ih =>
    simp [ih]
    ring

private lemma total (p) : ∀ m (z : Seq p m) (w), ((decode p m z).map w).sum =
    weighted m (gaps p m z w)
  | 0, _, _ => by
    simp [decode, weighted]
  | m + 1, ⟨e, z⟩, w => by
    change ((e :: (decode p m z).map (liftEdge e)).map w).sum = weighted (m +
        1) (Fin.cons (w e) (gaps p m z (subfield e (liftEdge e) w)))
    rw [weights_cons, List.map_cons, List.sum_cons, List.map_map]
    let v := subfield e (liftEdge e) w
    have eq : w ∘ liftEdge e = fun i ↦ v i + w e := by
      funext i
      dsimp [v, subfield]
      ring
    rw [eq, list_add, lengthD, total p m z v]
    dsimp [v]
    ring

private lemma time_meas (p m : ℕ) : Measurable (times p m) := by
  classical
  apply Measurable.of_eval
  intro i
  have eq : (fun w ↦ times p m w i) = fun w ↦ ∑ z :
      Seq p m, if alg p m w = z then gaps p m z w i else 0 := by
    funext w
    simp [times]
  rw [eq]
  exact Finset.measurable_sum _ (fun z _ ↦
      Measurable.ite (alg_meas p m z) ((measurable_pi_apply i).comp
      (gap_meas p m z)) measurable_const)

private lemma times_law (p m : ℕ) : (iid (Edge (N p m))).map (times p m) = GapsLaw p m := by
  classical
  have meas := time_meas p m
  ext S ms
  rw [Measure.map_apply meas ms]
  let A (z : Seq p m) := {w | Good p m z w ∧ gaps p m z w ∈ S}
  have unionEq : times p m ⁻¹' S =ᵐ[iid (Edge (N p m))] ⋃ z, A z := by
    filter_upwards [ae_good p m] with w g
    constructor
    · intro h
      exact mem_iUnion.mpr ⟨_, g, h⟩
    · intro h
      obtain ⟨z, gz, hz⟩ := mem_iUnion.mp h
      change gaps p m (alg p m w) w ∈ S
      rw [good_alg p m z w gz]
      exact hz
  have each (z) : iid (Edge (N p m)) (A z) = mass (Seq p m) * GapsLaw p m S := by
    have v := congrArg (fun μ : Measure (Fin m → ℝ) ↦ μ S) (trace_law p m z)
    rw [Measure.map_apply (gap_meas p m z) ms, Measure.restrict_apply ((gap_meas p m z) ms),
      smul_apply, smul_eq_mul] at v
    convert v using 2
    ext
    exact and_comm
  rw [measure_congr unionEq, measure_iUnion]
  · simp_rw [each]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
    have pos := seq_pos p m
    unfold mass rate
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr pos), ENNReal.ofReal_natCast,
      ENNReal.mul_inv_cancel (by exact_mod_cast pos.ne') (by simp), one_mul]
  · intro a b ne
    exact Set.disjoint_left.mpr (fun w ha hb ↦
        ne ((good_alg p m a w ha.1).symm.trans (good_alg p m b w hb.1)))
  · intro z
    exact (good_meas p m z).inter ((gap_meas p m z) ms)

private lemma cost_meas (p m : ℕ) : Measurable (cost p m) := by
  rw [show cost p m = weighted m ∘ times p m from funext (fun w ↦ total p m (alg p m w) w)]
  exact (weights_meas m).comp (time_meas p m)

private lemma cost_law (p m : ℕ) : (iid (Edge (N p m))).map (cost p m) = (GapsLaw p m).map
    (weighted m) := by
  rw [← times_law p m, Measure.map_map (weights_meas m) (time_meas p m)]
  congr 1
  funext w
  exact total p m _ w

private def shape (p : ℕ) : ℝ := p + 1 / 2

private def lam (p m : ℕ) (i : Fin m) := 2 * (shape p + coeff m i - 1)

private lemma cpos {m} (i : Fin m) : 0 < coeff m i := Nat.cast_pos.mpr (by have h := i.isLt; omega)

private lemma lpos (p m : ℕ) (i : Fin m) : 0 < lam p m i := by
  have h : (1 : ℝ) ≤ coeff m i := by
    unfold coeff
    exact_mod_cast (show 1 ≤ m - i.val by have l := i.isLt; omega)
  unfold lam shape
  linarith [Nat.cast_nonneg (α := ℝ) p]

private lemma rate_eq (p : ℕ) (hp : p ≤ 1) : ∀ m (i : Fin m), R p m i = coeff m i * lam p m i
  | 0, i =>
    Fin.elim0 i
  | m + 1, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · change (Fintype.card (Edge (N p (m + 1))) : ℝ) = _
      rw [edge_card, Nat.cast_choose_two]
      simp only [coeff, lam, shape, Fin.val_zero, Nat.sub_zero, N, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one]
      interval_cases p <;> push_cast <;> ring
    · simpa only [R, Fin.cons_succ, coeff, lam, Fin.val_succ, Nat.add_sub_add_right] using
          rate_eq p hp m j

private def terms (p m : ℕ) := Measure.pi (fun i ↦ expMeasure (lam p m i))

private instance termsProb (p m : ℕ) : IsProbabilityMeasure (terms p m) := by
  have (i : Fin m) : IsProbabilityMeasure (expMeasure (lam p m i)) :=
      isProbabilityMeasure_expMeasure (lpos ..)
  unfold terms
  infer_instance

private def mult (m : ℕ) (x : Fin m → ℝ) i := coeff m i * x i

private lemma mult_meas (m : ℕ) : Measurable (mult m) :=
    Measurable.of_eval (fun i ↦ measurable_const.mul (measurable_pi_apply i))

private lemma prod_law (p m : ℕ) (hp : p ≤ 1) : (GapsLaw p m).map (mult m) = terms p m := by
  have (i : Fin m) : IsProbabilityMeasure (expMeasure (R p m i)) :=
      isProbabilityMeasure_expMeasure (rp p m i)
  unfold GapsLaw terms mult
  rw [Measure.pi_map_pi (f := fun i x ↦ coeff m i * x) (fun _ ↦
    (measurable_const.mul measurable_id).aemeasurable)]
  congr 1
  funext i
  rw [expMeasure, gammaMeasure_map_const_mul zero_lt_one (rp p m i) (cpos i), rate_eq p hp,
    mul_div_cancel_left₀ _ (cpos i).ne']
  rfl

private def sumT {m} (x : Fin m → ℝ) := ∑ i, x i

private lemma sum_meas (m : ℕ) : Measurable (sumT (m := m)) :=
    Finset.measurable_sum _ (fun i _ ↦ measurable_pi_apply i)

private lemma split_law (p m : ℕ) (hp : p ≤ 1) :
    (iid (Edge (N p m))).map (cost p m) = (terms p m).map sumT := by
  rw [cost_law, ← prod_law p m hp, Measure.map_map (sum_meas _) (mult_meas _)]
  rfl

private lemma expint {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s) :
    (∫ x, Real.exp (-(s * x)) ∂expMeasure r) = r / (r + s) := by
  rw [integral_expMeasure_eq_setIntegral hr]
  simp_rw [mul_assoc, ← Real.exp_add, show ∀ x : ℝ, -(r * x) + -(s * x) = (-(r + s)) *
    x by intro x; ring]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos (by linarith : 0 < r + s))]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div]

private lemma lap (p m : ℕ) (hp : p ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    (∫ w, Real.exp (-(s * cost p m w)) ∂iid (Edge (N p m))) = ∏ i, lam p m i / (lam p m i + s) := by
  have g : Measurable (fun x : ℝ ↦ Real.exp (-(s * x))) := by
    fun_prop
  rw [← integral_map (cost_meas p m).aemeasurable g.aestronglyMeasurable, split_law p m hp,
    integral_map (sum_meas m).aemeasurable g.aestronglyMeasurable]
  have (i : Fin m) : IsProbabilityMeasure (expMeasure (lam p m i)) :=
      isProbabilityMeasure_expMeasure (lpos ..)
  simp only [sumT, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
  rw [terms, integral_fintype_prod_eq_prod (fun i x ↦ Real.exp (-(s * x)))]
  simp_rw [expint (lpos ..) hs]

private lemma mean (p m : ℕ) (hp : p ≤ 1) :
    (∫ w, cost p m w ∂iid (Edge (N p m))) = ∑ i, (lam p m i)⁻¹ := by
  change (∫ w, id (cost p m w) ∂iid (Edge (N p m))) = _
  rw [← integral_map (cost_meas p m).aemeasurable (f := id) measurable_id.aestronglyMeasurable,
    split_law p m hp, integral_map (sum_meas m).aemeasurable measurable_id.aestronglyMeasurable]
  have (i : Fin m) : IsProbabilityMeasure (expMeasure (lam p m i)) :=
      isProbabilityMeasure_expMeasure (lpos ..)
  change (∫ x, ∑ i, x i ∂Measure.pi (fun i ↦ expMeasure (lam p m i))) = _
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_eval]
    exact integral_id_expMeasure (lpos p m i)
  · intro i _
    exact integrable_eval (integrable_id_expMeasure (lpos p m i))

private def Z (p m : ℕ) (w : Edge (N p m) → ℝ) := Real.exp (-2 * cost p m w)

private lemma zm (p m : ℕ) : Measurable (Z p m) :=
    Real.measurable_exp.comp (measurable_const.mul (cost_meas p m))

private def prodLT (p m k : ℕ) := ∏ i : Fin m, lam p m i / (lam p m i + 2 * k)

private lemma moments (p m k : ℕ) (hp : p ≤ 1) :
    (∫ z, z ^ k ∂(iid (Edge (N p m))).map (Z p m)) = prodLT p m k := by
  rw [integral_map (zm p m).aemeasurable (show Measurable (fun z : ℝ ↦
    z ^ k) by fun_prop).aestronglyMeasurable]
  unfold Z prodLT
  simp_rw [← Real.exp_nat_mul, show ∀ (x : ℝ), (k : ℝ) * (-2 * x) = -(2 * k * x) by intro x; ring]
  exact lap p m hp (s := 2 * k) (by positivity)

private lemma prod_succ (p m k : ℕ) :
    prodLT p (m + 1) k = (shape p + m) / (shape p + m + k) * prodLT p m k := by
  unfold prodLT
  rw [Fin.prod_univ_succ]
  congr 1
  · have a : 0 < shape p := by
      unfold shape
      positivity
    simp only [lam, coeff, Fin.val_zero, Nat.sub_zero, Nat.cast_succ]
    rw [show shape p + ((m : ℝ) + 1) - 1 = shape p + m by ring, show 2 * (shape p + m) + 2 * k = 2 *
      (shape p + m + k) by ring]
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  · apply Finset.prod_congr rfl
    intro i _
    simp [lam, coeff]

private lemma beta_one {a : ℝ} (ha : 0 < a) : beta a 1 = a⁻¹ := by
  unfold beta
  rw [Real.Gamma_one, Real.Gamma_add_one ha.ne']
  field_simp [ne_of_gt (Real.Gamma_pos_of_pos ha)]

private lemma beta_step {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    beta a (b + 1) = beta a b * (b / (a + b)) := by
  rw [beta_comm a (b + 1), beta_add_one_left hb ha, beta_comm b a, add_comm b a]

private lemma beta_ratio (p k : ℕ) :
    ∀ m, prodLT p (m + 1) k = beta (shape p + k) (m + 1) / beta (shape p) (m + 1)
  | 0 => by
    have ap : 0 < shape p := by
      unfold shape
      positivity
    rw [prod_succ]
    simp [prodLT, beta_one ap, beta_one (add_pos_of_pos_of_nonneg ap (Nat.cast_nonneg k))]
    ring
  | m + 1 => by
    have ap : 0 < shape p := by
      unfold shape
      positivity
    rw [prod_succ, beta_ratio p k m]
    push_cast
    rw [beta_step (add_pos_of_pos_of_nonneg ap (Nat.cast_nonneg k)) (by positivity : 0 < (m : ℝ) +
      1), beta_step ap (by positivity : 0 < (m : ℝ) + 1)]
    have b := beta_pos ap (by positivity : 0 < (m : ℝ) + 1)
    field_simp
    ring

private lemma z_support (p m : ℕ) : ((iid (Edge (N p m))).map (Z p m)) (Icc 0 1)ᶜ = 0 := by
  rw [Measure.map_apply (zm p m) measurableSet_Icc.compl]
  change iid _ {w | ¬ Z p m w ∈ Icc 0 1} = 0
  rw [← ae_iff]
  filter_upwards [ae_good p m] with w h
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
  have pos : ∀ k (z : Seq p k) (w), Good p k z w → ∀ i, 0 ≤ gaps p k z w i := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ i
      exact Fin.elim0 i
    | succ k ih =>
      rintro ⟨e, z⟩ w g i
      exact Fin.cases g.1.2.le (fun j ↦ ih z _ g.2 j) i
  have c : 0 ≤ cost p m w := by
    rw [cost, total]
    exact Finset.sum_nonneg (fun i _ ↦ mul_nonneg (cpos _).le (pos _ _ _ h i))
  linarith

private lemma b_support {a b : ℝ} : betaMeasure a b (Icc 0 1)ᶜ = 0 := by
  rw [betaMeasure, withDensity_apply _ measurableSet_Icc.compl]
  apply setLIntegral_eq_zero measurableSet_Icc.compl
  intro x hx
  by_cases h : x ≤ 0
  · exact betaPDF_eq_zero_of_nonpos h
  · apply betaPDF_eq_zero_of_one_le
    by_contra! l
    exact hx ⟨(lt_of_not_ge h).le, l.le⟩
-- Moment determinacy on the compact interval upgrades the transform to equality of laws.

private lemma beta_law (p m : ℕ) (hp : p ≤ 1) (hm : 0 < m) :
    ((iid (Edge (N p m))).map (Z p m)) = betaMeasure (shape p) m := by
  have ap : 0 < shape p := by
    unfold shape
    positivity
  have mp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp' := isProbabilityMeasureBeta ap mp
  apply ext_of_forall_integral_pow_eq_of_compl_Icc (z_support p m) b_support
  intro k
  have mom := integral_pow_mul_one_sub_pow_betaMeasure ap mp k 0
  simp only [pow_zero, mul_one, Nat.cast_zero, add_zero] at mom
  rw [mom, moments p m k hp]
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simpa using beta_ratio p k u

private def width (p m : ℕ) := (N p m : ℝ)

private def kernel (a r x : ℝ) := x ^ (a - 1) * Real.exp (-(r * x))

private def height (p m : ℕ) (x : ℝ) :=
    if x < width p m then x ^ (shape p - 1) * (1 - x / width p m) ^ (m - 1) else 0

private lemma width_id (p m : ℕ) : width p m = (p : ℝ) + 2 * m := by
  simp [width, N]

private lemma wpos {p m : ℕ} (h : 0 < m) : 0 < width p m := by
  rw [width_id]
  positivity

private lemma winf (p : ℕ) : Tendsto (width p) atTop atTop := by
  apply tendsto_atTop_mono (f := fun n : ℕ ↦ (n : ℝ)) _ tendsto_natCast_atTop_atTop
  intro n
  rw [width_id]
  linarith [Nat.cast_nonneg (α := ℝ) p, Nat.cast_nonneg (α := ℝ) n]

private lemma wratio (p : ℕ) : Tendsto (fun m : ℕ ↦ ((m - 1 : ℕ) : ℝ) / width p m) atTop (𝓝 (1 /
    2 : ℝ)) := by
  have u := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have d := (tendsto_const_nhds.div_atTop (a := (p : ℝ)) tendsto_natCast_atTop_atTop).add
      (tendsto_const_nhds (x := (2 : ℝ)))
  have z := u.div d (by norm_num)
  norm_num only [sub_zero, zero_add] at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  change (1 - 1 / (m : ℝ)) / ((p : ℝ) / m + 2) = _
  rw [Nat.cast_sub hm, Nat.cast_one, width_id]
  have mp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  field_simp

private lemma decay {p m : ℕ} {x : ℝ} (hm : 0 < m) (lt : x < width p m) :
    -(((m - 1 : ℕ) : ℝ) / width p m * x) / (1 - x / width p m) ≤ ((m - 1 : ℕ) : ℝ) *
    Real.log (1 - x / width p m) ∧ ((m - 1 : ℕ) : ℝ) * Real.log (1 - x / width p m) ≤
    -(((m - 1 : ℕ) : ℝ) / width p m * x) := by
  have w := wpos (p := p) hm
  have pp : 0 < 1 - x / width p m := sub_pos.mpr ((div_lt_one w).mpr lt)
  have lb := Real.one_sub_inv_le_log_of_pos pp
  have ub := Real.log_le_sub_one_of_pos pp
  constructor
  · apply le_trans _ (mul_le_mul_of_nonneg_left lb (Nat.cast_nonneg (α := ℝ) (m - 1)))
    apply le_of_eq
    field_simp
    ring
  · apply (mul_le_mul_of_nonneg_left ub (Nat.cast_nonneg (α := ℝ) (m - 1))).trans_eq
    ring

private lemma hlim (p : ℕ) (x : ℝ) :
    Tendsto (fun m ↦ height p m x) atTop (𝓝 (kernel (shape p) (1 / 2) x)) := by
  have a := ((wratio p).mul_const x).neg
  have b := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop (a := x) (winf p))
  have low := a.div b (by norm_num)
  norm_num only [sub_zero, div_one] at low
  have big := (winf p).eventually_gt_atTop x
  have lp : Tendsto (fun m : ℕ ↦ ((m - 1 : ℕ) : ℝ) * Real.log (1 - x / width p m)) atTop (𝓝 (-(1 /
      2 * x))) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low a _ _ <;> filter_upwards [big,
        eventually_ge_atTop 1] with m h hm
    · exact (decay hm h).1
    · exact (decay hm h).2
  apply ((Real.continuous_exp.continuousAt.tendsto.comp lp).const_mul (x ^ (shape p - 1))).congr'
  filter_upwards [big, eventually_ge_atTop 1] with m h hm
  change _ * Real.exp (((m - 1 : ℕ) : ℝ) * Real.log _) = _
  rw [height, ite_eq_left h, Real.exp_nat_mul,
    Real.exp_log (sub_pos.mpr ((div_lt_one (wpos hm)).mpr h))]

private lemma envelope {p m} (hp : p ≤ 1) (hm : 3 ≤ m) {x : ℝ} (hx : 0 < x) :
    0 ≤ height p m x ∧ height p m x ≤ kernel (shape p) (1 / 4) x := by
  by_cases lt : x < width p m
  · have w := wpos (p := p) (show 0 < m by omega)
    have pp : 0 < 1 - x / width p m := sub_pos.mpr ((div_lt_one w).mpr lt)
    rw [height, ite_eq_left lt, kernel]
    constructor
    · positivity
    · gcongr
      rw [← Real.exp_log pp, ← Real.exp_nat_mul]
      apply Real.exp_monotone
      apply (decay (by omega) lt).2.trans
      have coef : (1 / 4 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / width p m := by
        rw [le_div_iff₀ w, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, width_id]
        have a : (p : ℝ) ≤ 1 := by
          exact_mod_cast hp
        have b : (3 : ℝ) ≤ m := by
          exact_mod_cast hm
        linarith
      linarith only [mul_le_mul_of_nonneg_right coef hx.le]
  · rw [height, ite_eq_right lt, kernel]
    constructor
    · rfl
    · positivity

private lemma hmeas (p m : ℕ) : Measurable (height p m) := by
  unfold height
  apply Measurable.ite (measurableSet_lt measurable_id measurable_const) _ measurable_const
  fun_prop

private lemma kernel_int {a r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IntegrableOn (kernel a r) (Ioi 0) := by
  by_contra no
  have val := Real.integral_rpow_mul_exp_neg_mul_Ioi ha hr
  change (∫ x in Ioi 0, kernel a r x) = _ at val
  rw [integral_undef no] at val
  exact (ne_of_gt (mul_pos (Real.rpow_pos_of_pos (by positivity) _)
      (Real.Gamma_pos_of_pos ha))) val.symm

private def area (g f : ℝ → ℝ) := ∫ x in Ioi (0 : ℝ), g x * f x

private lemma areas (p : ℕ) (hp : p ≤ 1) (f : ℝ → ℝ) (mf : Measurable f) (bound : ∀ x, 0 ≤ f x ∧
    f x ≤ 1) : Tendsto (fun m ↦ area (height p m) f) atTop (𝓝 (area (kernel (shape p) (1 /
    2)) f)) := by
  have ap : 0 < shape p := by
    unfold shape
    positivity
  have dom : ∀ᶠ m : ℕ in atTop, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), ‖height p m x *
      f x‖≤kernel (shape p) (1 / 4) x := by
    filter_upwards [eventually_ge_atTop 3] with m hm
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have e := envelope hp hm hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg e.1 (bound x).1)]
    exact (mul_le_of_le_one_right e.1 (bound x).2).trans e.2
  have point : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), Tendsto (fun m ↦ height p m x *
      f x) atTop (𝓝 (kernel (shape p) (1 / 2) x * f x)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    exact (hlim p x).mul_const (f x)
  exact tendsto_integral_filter_of_dominated_convergence (kernel (shape p) (1 /
      4)) (Eventually.of_forall (fun m ↦ ((hmeas p m).mul mf).aestronglyMeasurable)) dom
      (kernel_int ap (by norm_num)) point

private lemma beta_area {p m : ℕ} (hm : 0 < m) (f : ℝ → ℝ) :
    (∫ x, f (width p m * x) ∂betaMeasure (shape p) m) = (1 / (beta (shape p) m *
    (width p m) ^ (shape p - 1))) * (width p m)⁻¹ * area (height p m) f := by
  have w := wpos (p := p) hm
  have ap : 0 < shape p := by
    unfold shape
    positivity
  have mp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [integral_betaMeasure ap mp]
  let c := 1 / (beta (shape p) m * (width p m) ^ (shape p - 1))
  have eq : (fun x ↦ betaPDFReal (shape p) m x * f (width p m * x)) = (Ioi 0).indicator (fun x ↦ c *
      (height p m (width p m * x) * f (width p m * x))) := by
    funext x
    by_cases hx : 0 < x
    · rw [indicator_of_mem hx]
      by_cases l : x < 1
      · have lt : width p m * x < width p m := by
          simpa using mul_lt_mul_of_pos_left l w
        rw [betaPDFReal, ite_eq_left ⟨hx, l⟩, height, ite_eq_left lt, Real.mul_rpow w.le hx.le,
          mul_div_cancel_left₀ _ w.ne', ← Real.rpow_natCast (1 - x) (m - 1), Nat.cast_sub hm,
          Nat.cast_one]
        unfold c
        have pw := Real.rpow_pos_of_pos w (shape p - 1)
        have bp := beta_pos ap mp
        field_simp
      · have nlt : ¬ width p m * x < width p m :=
            fun h ↦ l (lt_of_mul_lt_mul_left (by simpa using h : width p m * x < width p m *
            1) w.le)
        simp [height, nlt, betaPDFReal, l]
    · rw [indicator_of_notMem hx]
      simp [betaPDFReal, hx]
  rw [eq, integral_indicator measurableSet_Ioi, integral_const_mul, integral_comp_mul_left_Ioi
    (fun y ↦ height p m y * f y) 0 w, mul_zero, smul_eq_mul, area]
  dsimp [c]
  ring

private lemma gamma_area {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (f : ℝ → ℝ) :
    (∫ x, f x ∂gammaMeasure a r) = r ^ a / Real.Gamma a * area (kernel a r) f := by
  rw [integral_gammaMeasure_eq_integral_smul]
  simp_rw [toReal_gammaPDF ha hr, smul_eq_mul]
  have eq : (fun x ↦ gammaPDFReal a r x * f x) = (Ici 0).indicator (fun x ↦ r ^ a / Real.Gamma a *
      (kernel a r x * f x)) := by
    funext x
    by_cases hx : 0 ≤ x <;> simp [gammaPDFReal, hx, kernel, Set.indicator_of_mem,
        Set.indicator_of_notMem, mul_assoc, Set.mem_Ici]
  rw [eq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_const_mul]
  rfl
-- Normalize the rescaled beta kernels by their own integrals; the gamma kernel has
-- positive total mass. This avoids a separate asymptotic for the beta normalizer.

private lemma weak_scale (p : ℕ) (hp : p ≤ 1) (f : ℝ → ℝ) (mf : Measurable f) (bd : ∀ x, 0 ≤ f x ∧
    f x ≤ 1) : Tendsto (fun m ↦ ∫ w, f (width p m * Z p m w) ∂iid (Edge (N p m))) atTop (𝓝 (∫ x,
    f x ∂gammaMeasure (shape p) (1 / 2))) := by
  let one (x : ℝ) := (1 : ℝ)
  have t1 := areas p hp one measurable_const (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
  have t2 := areas p hp f mf bd
  have ap : 0 < shape p := by
    unfold shape
    positivity
  have ratePos : (0 : ℝ) < 1 / 2 := by
    norm_num
  have gam := isProbabilityMeasure_gammaMeasure ap ratePos
  have norm : 1 = (1 / 2 : ℝ) ^ shape p / Real.Gamma (shape p) * area (kernel (shape p) (1 /
      2)) one := by
    simpa only [one, integral_const, probReal_univ, one_smul] using gamma_area ap ratePos one
  have nz : area (kernel (shape p) (1 / 2)) one ≠ 0 := fun z ↦ by
    rw [z, mul_zero] at norm
    norm_num at norm
  rw [gamma_area ap ratePos]
  have val : area (kernel (shape p) (1 / 2)) f / area (kernel (shape p) (1 / 2)) one = (1 /
      2 : ℝ) ^ shape p / Real.Gamma (shape p) * area (kernel (shape p) (1 / 2)) f := by
    apply (div_eq_iff nz).mpr
    linear_combination area (kernel (shape p) (1 / 2)) f * norm
  rw [← val]
  apply (t2.div t1 nz).congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  have mp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hb := isProbabilityMeasureBeta ap mp
  have den := beta_area (p := p) hm one
  simp only [one, integral_const, probReal_univ, one_smul] at den
  have test := beta_area (p := p) hm f
  rw [← integral_map (zm p m).aemeasurable (show Measurable (fun x ↦ f (width p m * x)) from
    mf.comp (measurable_const.mul measurable_id)).aestronglyMeasurable, beta_law p m hp hm, test]
  have nonzero : area (height p m) one ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at den; norm_num at den
  apply (div_eq_iff nonzero).mpr
  linear_combination area (height p m) f * den

private def diffs (a : ℝ) : List ℝ → List ℝ
  | [] =>
    []
  | x :: xs =>
    (x - a) :: diffs x xs

private lemma shift_diffs (l : List ℝ) (a b : ℝ) :
    diffs (a - b) (l.map (fun x ↦ x - b)) = diffs a l := by
  induction l generalizing a with
  | nil =>
    rfl
  | cons x xs ih =>
    simp [diffs, ih]

private lemma actual_diffs (p) : ∀ m (z : Seq p m) (w), List.ofFn (gaps p m z w) =
    diffs 0 ((decode p m z).map w)
  | 0, _, _ => by
    simp [decode, diffs]
  | m + 1, ⟨e, z⟩, w => by
    change List.ofFn (Fin.cons (w e) (gaps p m z (subfield e (liftEdge e) w))) =
        diffs 0 ((e :: (decode p m z).map (liftEdge e)).map w)
    rw [List.ofFn_succ, List.map_cons, diffs, sub_zero]
    congr 1
    change List.ofFn (gaps p m z _) = _
    rw [actual_diffs]
    let l := ((decode p m z).map (liftEdge e)).map w
    have h := shift_diffs l (w e) (w e)
    have fEq : subfield e (liftEdge e) w = (fun x ↦ w (liftEdge e x) - w e) := rfl
    rw [fEq]
    simpa only [sub_self, l, List.map_map, Function.comp_def] using h

private def greedy_at {n} (w : Edge n → ℝ) (l : List (Edge n)) :=
    ∀ j (hj : j < l.length) (v : Edge n), (∀ u ∈ l.take j, Disjoint u.val v.val) → w l[j] ≤ w v

private lemma cheapest (p) : ∀ m (w), greedy_at w (decode p m (alg p m w))
  | 0, _ =>
    fun j h ↦ False.elim (Nat.not_lt_zero j h)
  | m + 1, w => by
    let e := pick w
    let f := liftEdge (p := p) (m := m) e
    let v (i) := w (f i)
    let l := decode p m (alg p m v)
    change greedy_at w (e :: l.map f)
    intro j hj a dis
    cases j with
    | zero =>
      exact pick_le w a
    | succ j =>
      have le : j < l.length := by
        simpa using hj
      have edge : Disjoint e.val a.val := dis e (by simp)
      obtain ⟨b, rfl⟩ := image_avoid edge
      have h := cheapest p m v j le b
      simp only [List.getElem_cons_succ, List.getElem_map]
      apply h
      intro i hi
      apply (map_disj e i b).mp
      apply dis
      rw [List.take_succ_cons, ← List.map_take]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem hi)

private lemma path_card (p : ℕ) : ∀ m, Fintype.card (Seq p m) = ∏ i :
    Fin m, (p + 2 * (m - i.val)).choose 2
  | 0 => by
    change Fintype.card Unit = _
    simp [Fintype.card_unique]
  | m + 1 => by
    change Fintype.card (Edge (N p (m + 1)) × Seq p m) = _
    rw [Fintype.card_prod, edge_card, path_card, Fin.prod_univ_succ]
    simp [N]

private lemma counts (p) : ∀ m (i : Fin m), R p m i = ((p + 2 * (m - i.val)).choose 2 : ℝ)
  | 0, i =>
    Fin.elim0 i
  | m + 1, i => by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [R, rate, N]
    · simpa [R] using counts p m j

private lemma labels_joint (p m : ℕ) {l : List (Edge (N p m))} (hl : l.length =
    m) (hd : l.Pairwise (fun a b ↦ Disjoint a.val b.val)) (B : Set (Fin m → ℝ)) (mb :
    MeasurableSet B) : iid (Edge (N p m)) {w | decode p m (alg p m w) = l ∧ times p m w ∈ B} =
    mass (Seq p m) * GapsLaw p m B := by
  obtain ⟨z, rfl⟩ := onto p m l hl hd
  have eq : {w | decode p m (alg p m w) = decode p m z ∧
      times p m w ∈ B} =ᵐ[iid (Edge (N p m))] (gaps p m z ⁻¹' B) ∩ {w | Good p m z w} := by
    filter_upwards [ae_good p m] with w g
    change (decode p m (alg p m w) = decode p m z ∧ times p m w ∈ B) ↔ gaps p m z w ∈ B ∧
        Good p m z w
    rw [(injD p m).eq_iff]
    constructor
    · rintro ⟨e, h⟩
      simpa only [← e, times, mem_inter_iff] using And.intro h g
    · rintro ⟨h, good⟩
      have e := good_alg p m z w good
      exact ⟨e, by simpa only [times, e] using h⟩
  rw [measure_congr eq, ← Measure.restrict_apply ((gap_meas p m z) mb),
    ← Measure.map_apply (gap_meas p m z) mb, trace_law, smul_apply, smul_eq_mul]

private lemma set_limit {p : ℕ} (hp : p ≤ 1) (S : Set ℝ) (hs : MeasurableSet S) :
    Tendsto (fun m ↦ (iid (Edge (N p m))).real {w | width p m * Z p m w ∈ S}) atTop
    (𝓝 ((gammaMeasure (shape p) (1 / 2)).real S)) := by
  let f := S.indicator (fun _ : ℝ ↦ (1 : ℝ))
  have weak := weak_scale p hp f (measurable_const.indicator hs) (fun x ↦ by by_cases h : x ∈ S <;>
      simp [f, h])
  have eval {X : Type} [MeasurableSpace X] (μ : Measure X) (g : X → ℝ) (h : Measurable g) :
      (∫ x, f (g x) ∂μ) = μ.real (g ⁻¹' S) := by
    change (∫ x, ((g ⁻¹' S).indicator (fun _ ↦ (1 : ℝ))) x ∂μ) = _
    exact integral_indicator_one (h hs)
  have target : (∫ x, f x ∂gammaMeasure (shape p) (1 / 2)) = (gammaMeasure (shape p) (1 /
      2)).real S := integral_indicator_one hs
  rw [target] at weak
  apply weak.congr
  intro m
  exact eval _ _ (measurable_const.mul (zm p m))

private lemma center_limit {p : ℕ} (hp : p ≤ 1) (t : ℝ) :
    Tendsto (fun m ↦ (iid (Edge (N p m))).real {w | cost p m w - Real.log (width p m) / 2 ≤
    t}) atTop (𝓝 ((gammaMeasure (shape p) (1 / 2)).real (Ici (Real.exp (-2 * t))))) := by
  apply (set_limit hp (Ici (Real.exp (-2 * t))) measurableSet_Ici).congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  congr 1
  ext w
  change Real.exp (-2 * t) ≤ width p m * Real.exp (-2 * cost p m w) ↔
      cost p m w - Real.log (width p m) / 2 ≤ t
  rw [show width p m * Real.exp (-2 * cost p m w) = Real.exp (Real.log (width p m) + (-2 *
    cost p m w)) by rw [Real.exp_add, Real.exp_log (wpos hm)], Real.exp_le_exp]
  constructor <;> intro h <;> linarith

/-- **Independent edge costs on the complete graph.** The coordinates are unordered edges;
each coordinate has the exponential law with rate one. The field is sampled once.

Source: Frieze and Karoński, *Introduction to Random Graphs* (Cambridge University Press, 2015),
§22.4, printed p. 508 (not read; unverified). The locator is not verified against this edition. -/
public def edgeLaw (n : ℕ) := Measure.pi (fun _ : Edge n ↦ expMeasure 1)

/-- **Cheapest-edge matching in acceptance order.** Start with $p+2m$ labeled vertices,
choose a cheapest remaining edge, delete both endpoints and continue for $m$ steps.
Ties use a fixed selection from the set of minimizers. For $p=0,1$ this exhausts all edges.

Source: the residual-edge deletion rule in Frieze and Karoński, *Introduction to Random Graphs*
(Cambridge University Press, 2015), §6.4, p. 112 (not read; unverified), here ordered by sampled
costs. The locator is not verified against this edition. -/
public def matching (p m : ℕ) (w : Edge (p + 2 * m) → ℝ) : List (Edge (p + 2 * m)) :=
    decode p m (alg p m w)

/-- **The output is a greedy matching on the original labels.** It contains exactly $m$
pairwise disjoint edges. At each index its original cost is at most that of any edge
disjoint from all previously accepted edges, even on fields with ties.

Source: the deletion rule of Frieze and Karoński, *Introduction to Random Graphs* (Cambridge
University Press, 2015), §6.4 (not read; unverified). The locator is not verified against this
edition. -/
public theorem matching_spec (p m : ℕ) (w : Edge (p + 2 * m) → ℝ) :
    let l := matching p m w
    l.length = m ∧ l.Pairwise (fun a b ↦ Disjoint a.val b.val) ∧
      ∀ j (hj : j < l.length) (v : Edge (p + 2 * m)), (∀ u ∈ l.take j, Disjoint u.val v.val) →
          w l[j] ≤ w v :=
  ⟨lengthD p m _, distinct p m _, cheapest p m w⟩

/-- **Original total greedy cost.** Sum the weights in the sampled field at the accepted
edges. This is not the weight of an optimal matching and not the sum of waiting gaps.

Source: defined here for the costs of Frieze and Karoński, *Introduction to Random Graphs*
(Cambridge University Press, 2015), §22.4 (not read; unverified). The locator is not verified
against this edition. -/
@[expose] public def matchingCost (p m : ℕ) (w : Edge (p + 2 * m) → ℝ) :=
    ((matching p m w).map w).sum

/-- **Successive waiting gaps.** The first is measured from zero; differences after it
are between successive original accepted weights in acceptance order. For arbitrary real inputs
the first difference can be negative; these are waiting times under the exponential edge law.

Source: derived here from the exponential edge field of Frieze and Karoński, *Introduction to Random
Graphs* (Cambridge University Press, 2015), §22.4 (not read; unverified). The locator is not
verified against this edition. -/
public def waitingGaps (p m : ℕ) (w : Edge (p + 2 * m) → ℝ) : Fin m → ℝ := times p m w

/-- **Gaps and the original clock readings.** Taking differences of the accepted weights
gives the waiting gaps. In their weighted sum each gap is counted once for every edge
still to be accepted.

Source: deterministic identities derived here. -/
public theorem readings (p m : ℕ) (w : Edge (p + 2 * m) → ℝ) :
    let xs := (matching p m w).map w
    List.ofFn (waitingGaps p m w) = xs.zipWith (· - ·) (0 :: xs) ∧
      matchingCost p m w = ∑ i : Fin m, ((m - i.val : ℕ) : ℝ) * waitingGaps p m w i := by
  have pair (l : List ℝ) (a : ℝ) : diffs a l = l.zipWith (· - ·) (a :: l) := by
    induction l generalizing a with
    | nil =>
      rfl
    | cons x xs ih =>
      simp [diffs, ih]
  exact ⟨(actual_diffs p m (alg p m w) w).trans (pair _ _), total p m _ w⟩

/-- **Residual costs are fresh exponentials as a consequence of conditioning.** Fix an
edge $e$ and a nonnegative time $s$. On the event that $e$ wins strictly after $s$,
subtract its actual ringing time from any injectively selected other coordinates.
Their unnormalized law factors into the probability of that event and a fresh product
of rate-one exponentials. In particular one may select just the surviving edges.

Source: derived here by translating the original independent costs of Frieze and Karoński,
*Introduction to Random Graphs* (Cambridge University Press, 2015), §22.4 (not read; unverified).
The locator is not verified against this edition. -/
public theorem residual_field {n : ℕ} {J : Type*} [Fintype J] (e : Edge n) (q : J ↪ Edge n)
    (away : ∀ j, q j ≠ e) (s : ℝ) (hs : 0 ≤ s) :
    ((edgeLaw n).restrict {w | (∀ i, i ≠ e → w e < w i) ∧ s < w e}).map (fun w j ↦ w (q j) - w e) =
      (ENNReal.ofReal ((n.choose 2 : ℝ)⁻¹) * ENNReal.ofReal (Real.exp (-((n.choose 2 : ℝ) * s)))) •
        Measure.pi (fun _ : J ↦ expMeasure 1) := by
  change ((iid (Edge n)).restrict (slice e s)).map (subfield e q) = _
  rw [residual_law e q away s hs]
  simp [mass, rate, tail, max_eq_left hs, iid]

/-- **Joint law of the ordered matching and its waiting gaps.** Every admissible ordered
matching has the same probability. Independently, the gap while $k$ vertices are free
has rate $\binom{k}{2}$, and all gaps are independent. The formula applies to any Borel
set of gap vectors, not only a product of tail events.

Source: derived here for the independent rate-one exponential costs of Frieze and Karoński,
*Introduction to Random Graphs* (Cambridge University Press, 2015), §22.4 (not read; unverified).
The locator is not verified against this edition. -/
public theorem ordered_law (p m : ℕ) (l : List (Edge (p + 2 * m))) (hl : l.length = m)
    (hd : l.Pairwise (fun a b ↦ Disjoint a.val b.val)) (B : Set (Fin m → ℝ))
    (mb : MeasurableSet B) :
    edgeLaw (p + 2 * m) {w | matching p m w = l ∧ waitingGaps p m w ∈ B} =
      ENNReal.ofReal ((∏ i : Fin m, ((p + 2 * (m - i.val)).choose 2 : ℝ))⁻¹) *
        (Measure.pi (fun i : Fin m ↦ expMeasure ((p + 2 * (m - i.val)).choose 2))) B := by
  simpa only [edgeLaw, matching, waitingGaps, mass, rate, path_card, Nat.cast_prod, GapsLaw, counts,
      iid]
    using labels_joint p m hl hd B mb

/-- **Stage contribution rate for a complete greedy run ($p=0$ or $1$).** With $j=m-i$
acceptances left, the gap appears $j$ times in the cost. Its contribution therefore has rate
$\binom{2j+p}{2}/j$, which simplifies to $2j+2p-1$ for these two parities. The function also
accepts $p>1$, but its formula need not be a rate for such a partial run.

Source: derived here; the even and odd complete graphs have different rates. -/
@[expose] public def contributionRate (p m : ℕ) (i : Fin m) : ℝ :=
    2 * ((m - i.val : ℕ) : ℝ) + 2 * p - 1

private lemma lam_eq (p m : ℕ) (i : Fin m) : lam p m i = contributionRate p m i := by
  unfold lam shape coeff contributionRate
  ring

/-- **Exact total-cost distribution.** On $2m+p$ vertices, $p=0$ or $1$, the total of
the original accepted edge costs has the law of a sum of independent exponentials with
rates $2j+2p-1$ for $j=1,\ldots,m$.

Source: derived here from the rate-one edge field of Frieze and Karoński, *Introduction to Random
Graphs* (Cambridge University Press, 2015), §22.4 (not read; unverified). The locator is not
verified against this edition. -/
public theorem cost_distribution (p m : ℕ) (hp : p ≤ 1) :
    (edgeLaw (p + 2 * m)).map (matchingCost p m) =
      (Measure.pi (fun i : Fin m ↦ expMeasure (contributionRate p m i))).map
        (fun x ↦ ∑ i, x i) := by
  change (iid (Edge (N p m))).map (cost p m) = _
  rw [split_law p m hp]
  unfold terms
  simp_rw [lam_eq]
  rfl

/-- **Mean cost and Laplace transform for $p=0$ or $1$.** The mean is the sum of the reciprocal
contribution rates. At a nonnegative argument $s$, the Laplace transform is the product of
the corresponding one-clock transforms.

Source: derived here from the joint greedy law. -/
public theorem cost_statistics (p m : ℕ) (hp : p ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    (∫ w, matchingCost p m w ∂edgeLaw (p + 2 * m)) = ∑ i, (contributionRate p m i)⁻¹ ∧
    (∫ w, Real.exp (-(s * matchingCost p m w)) ∂edgeLaw (p + 2 * m)) =
      ∏ i, contributionRate p m i / (contributionRate p m i + s) := by
  simpa only [edgeLaw, matchingCost, matching, cost, iid, lam_eq] using
      And.intro (mean p m hp) (lap p m hp hs)

/-- **Beta law after exponentiating the total cost.** For $p=0$ or $1$ and at least one edge,
$\exp(-2C)$ has shape parameters $p+1/2$ and $m$. The equality is of probability
measures, not just of their first two moments.

Source: derived here by identifying all moments on the compact unit interval. -/
public theorem transformed_cost (p m : ℕ) (hp : p ≤ 1) (hm : 0 < m) :
    (edgeLaw (p + 2 * m)).map (fun w ↦ Real.exp (-2 * matchingCost p m w)) =
      betaMeasure ((p : ℝ) + 1 / 2) m :=
  beta_law p m hp hm

/-- **Scaled-cost limit at fixed parity.** Fix $p=0$ or $1$. Along $N=2m+p$, $N\exp(-2C)$ tends to a
chi-square variable with $2p+1$ degrees of freedom (gamma shape $p+1/2$, rate $1/2$).
The probabilities converge for every Borel set, including when $p=1$ leaves one label
unmatched.

Source: derived here from the exact beta law. -/
public theorem parity_limit (p : ℕ) (hp : p ≤ 1) (S : Set ℝ) (hs : MeasurableSet S) :
    Tendsto (fun m : ℕ ↦ (edgeLaw (p + 2 * m)).real
      {w | (p + 2 * m : ℕ) * Real.exp (-2 * matchingCost p m w) ∈ S})
      atTop (𝓝 ((gammaMeasure ((p : ℝ) + 1 / 2) (1 / 2)).real S)) := set_limit hp S hs

/-- **Distribution of the centered cost in the limit.** Fix $p=0$ or $1$ and let $m$ grow.
Subtracting $\frac12\log N$
from the cost gives the limit $-\log\chi_{2p+1}$: its CDF at $t$ is the chi-square
upper tail from $\exp(-2t)$.

Source: derived here from the parity-dependent scaling limit. -/
public theorem centered_cost_limit (p : ℕ) (hp : p ≤ 1) (t : ℝ) :
    Tendsto (fun m : ℕ ↦ (edgeLaw (p + 2 * m)).real
      {w | matchingCost p m w - Real.log (p + 2 * m : ℕ) / 2 ≤ t})
      atTop (𝓝 ((gammaMeasure ((p : ℝ) + 1 / 2) (1 / 2)).real (Ici (Real.exp (-2 * t))))) :=
  center_limit hp t

end MathlibExt.Probability.ExponentialGreedyMatchingCost
