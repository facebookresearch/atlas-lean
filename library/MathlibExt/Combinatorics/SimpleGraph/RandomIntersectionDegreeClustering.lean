/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.RandomSubset
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import MathlibExt.Analysis.Series.TanneryFiniteSums
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Degrees and clustering in sparse random intersection graphs

Each vertex selects each of $m$ attributes with probability $p$, independently across all
incidences of vertices and attributes. Two distinct vertices are adjacent when their sets
intersect. Conditional on the root having a particular attribute set of size $s$, each other row
hits that set independently with probability $1-(1-p)^s$. Thus the degree is a binomial mixture,
not in general a binomial with the unconditional edge probability. If $n\to\infty$,
$mp\to\lambda>0$ and $np\to\gamma$, the limiting atom law draws $s$ from Poisson($\lambda$) and
then draws the degree from Poisson($s\gamma$). A summable factorial bound justifies passing the
limit through all possible root attribute counts.

For three distinct labels, a common attribute gives a triangle. Two distinct
attributes can give a wedge without closing it; a triangle with no common attribute
needs three distinct witnesses. Work columnwise in the same incidence table to
separate their orders. In the sparse regime the wedge and triangle probabilities,
scaled by $n^2$, tend to $(\lambda+\lambda^2)\gamma^2$ and $\lambda\gamma^2$.
The ratio for positive parameters is the closure probability of a named wedge,
not the expectation of an empirical clustering coefficient.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, §10.1,
pp. 221–222, for the model, bipartite construction and edge marginal. The mixture
calculation, finite witness bounds and limiting constants are derived here.
-/

noncomputable section
open Filter Topology Finset MeasureTheory ProbabilityTheory SimpleGraph unitInterval
open MathlibExt.Probability.Combinatorics.RandomSubset
namespace MathlibExt.Combinatorics.RandomIntersectionDegreeClustering
variable {n m : ℕ}

-- The attribute set selected by an incidence row: only attributes whose bit is set.
local notation "attributes " b:max => Finset.filter (fun j ↦ b j = true) Finset.univ

private abbrev V (n : ℕ) := Finset (Fin n)

private abbrev Row (m : ℕ) := Fin m → Bool

private abbrev Ω (n m : ℕ) := Fin n → Row m

private abbrev rowLaw (m : ℕ) (p : I) := randomSubsetLaw fun _ : Fin m ↦ p

/-- **Law of the incidence table.** The rows are independent random subsets of
the attributes, each using the same Bernoulli incidence probability.

Source: Frieze–Karoński, [§10.1, pp. 221–222](https://www.math.cmu.edu/~af1p/Book.pdf#page=231). -/
@[expose] public def law (n m : ℕ) (p : I) : Measure (Fin n → Fin m → Bool) :=
  Measure.pi fun _ : Fin n ↦ randomSubsetLaw (fun _ : Fin m ↦ p)

/-- **The incidence law has total mass one.** This includes empty row or column types.

Source: Frieze–Karoński's [§10.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=231). -/
public instance probability_law (n m : ℕ) (p : I) : IsProbabilityMeasure (law n m p) := by
  unfold law
  infer_instance

/-- **The intersection graph.** Distinct vertices are adjacent exactly when their
attribute sets intersect. Many attributes witnessing the same edge still give one edge.

Source: Frieze–Karoński, [§10.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=231). -/
@[expose] public def graph (w : Fin n → Fin m → Bool) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∃ j, w x j = true ∧ w y j = true
  symm := ⟨fun _ _ ⟨h, j, a, b⟩ ↦ ⟨h.symm, j, b, a⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- **Decidable adjacency of the incidence graph.** Search the finite attribute set.

Source: graph definition of Frieze–Karoński,
[§10.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=231). -/
public instance graphDecidable (w : Fin n → Fin m → Bool) : DecidableRel (graph w).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (x ≠ y ∧ ∃ j, w x j = true ∧ w y j = true))

private def q (p : I) := 1 - (p : ℝ)

private def hit (R : V m) := {b : Row m | ∃ j ∈ R, b j = true}

private def bits (R : V m) (j : Fin m) := decide (j ∈ R)

private lemma attr_bits (b : Row m) (R : V m) : attributes b = R ↔ b = bits R := by
  constructor
  · intro e
    funext i
    have h : b i = true ↔ i ∈ R := by
      rw [← e]
      simp
    cases c : b i <;> simp_all [bits]
  · rintro rfl
    ext
    simp [bits]

private lemma row_atom (p : I) (R : V m) :
    (rowLaw m p).real {bits R} = (p : ℝ) ^ R.card * q p ^ (m - R.card) := by
  rw [randomSubsetLaw_real_singleton]
  simp only [bits, decide_eq_true_eq]
  rw [prod_ite]
  simp [← compl_eq_univ_sdiff, ← sdiff_eq_filter, card_compl, q]

private lemma hit_prob (p : I) (R : V m) : (rowLaw m p).real (hit R) = 1 - q p ^ R.card := by
  have e : (hit R)ᶜ = avoidEvent R := by
    ext b
    simp [hit, avoidEvent, Bool.not_eq_true]
  have miss : (rowLaw m p).real (hit R)ᶜ = q p ^ R.card := by
    rw [e, randomSubsetLaw_real_avoidEvent, prod_const]; rfl
  rw [← probReal_univ (μ := rowLaw m p), ← miss]
  rw [measureReal_compl (Set.toFinite _).measurableSet]
  ring

private lemma neighbor (w : Ω n m) (x y) :
    y ∈ (graph w).neighborFinset x ↔ x ≠ y ∧ w y ∈ hit (attributes (w x)) := by
  rw [SimpleGraph.mem_neighborFinset]
  simp [graph, hit]

-- Pin the root row and prescribe its exact neighbor set before grouping either by size.
private lemma fixed (x : Fin n) (R : V m) (T : V n) (tx : x ∉ T) (p : I) :
    (law n m p).real {w | attributes (w x) = R ∧ (graph w).neighborFinset x = T} =
    (p : ℝ) ^ R.card * q p ^ (m - R.card) * (1 - q p ^ R.card) ^ T.card *
        (q p ^ R.card) ^ (n - 1 - T.card) := by
  classical
  let cell (i : Fin n) : Set (Row m) :=
      if i = x then {bits R} else if i ∈ T then hit R else (hit R)ᶜ
  have eq : {w : Ω n m | attributes (w x) = R ∧ (graph w).neighborFinset x = T} =
      Set.univ.pi cell := by
    ext w
    rw [Set.mem_univ_pi]
    constructor
    · rintro ⟨a, b⟩ i
      by_cases e : i = x
      · subst i
        simpa [cell] using (attr_bits _ _).mp a
      · have g := Finset.ext_iff.mp b i
        rw [neighbor, a] at g
        by_cases h : i ∈ T <;> simp_all [cell, Ne.symm]
    · intro h
      have wx : w x = bits R := by
        simpa [cell] using h x
      have ar := (attr_bits _ _).mpr wx
      refine ⟨ar, ?_⟩
      ext y
      rw [neighbor, ar]
      by_cases e : y = x
      · subst y
        simp [tx]
      · have hy := h y
        by_cases ty : y ∈ T <;> simp_all [cell, Ne.symm]
  rw [eq, measureReal_def, law, Measure.pi_pi, ENNReal.toReal_prod]
  change (∏ i, (rowLaw m p).real (cell i)) = _
  rw [← prod_erase_mul _ _ (mem_univ x)]
  have atx : cell x = {bits R} := by
    simp [cell]
  rw [atx, row_atom]
  have term (i) (hi : i ∈ univ.erase x) :
      (rowLaw m p).real (cell i) = if i ∈ T then 1 - q p ^ R.card else q p ^ R.card := by
    have ne := (mem_erase.mp hi).1
    by_cases h : i ∈ T <;> simp [cell, ne, h, hit_prob,
        measureReal_compl (Set.toFinite _).measurableSet]
  rw [prod_congr rfl term, prod_ite]
  have sub : T ⊆ univ.erase x := by
    simpa [subset_erase] using tx
  have pos : ((univ.erase x).filter (· ∈ T)) = T := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr sub]
  have neg : ((univ.erase x).filter (· ∉ T)) = univ.erase x \ T := by
    ext
    simp [Finset.mem_sdiff]
  rw [pos, neg, prod_const, prod_const, card_sdiff_of_subset sub, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin]
  ring

private lemma partition {α β : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (S : Finset β) (f : α → β) (E : Set α) :
    μ.real {w | f w ∈ S ∧ w ∈ E} = ∑ x ∈ S, μ.real {w | f w = x ∧ w ∈ E} := by
  classical
  have eq : {w | f w ∈ S ∧ w ∈ E} = ⋃ x ∈ S, {w | f w = x ∧ w ∈ E} := by
    ext
    simp
  rw [eq, measureReal_biUnion_finset]
  exacts [(fun i _ j _ ne ↦ Set.disjoint_left.mpr (fun w a b ↦ ne (a.1.symm.trans b.1))), fun x _ ↦
      (Set.toFinite _).measurableSet]

private def bin (n : ℕ) (p : ℝ) (k : ℕ) := (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- **Joint attribute-count and degree law.** With $s$ root attributes, each
of the other vertices independently hits the root with probability
$1-(1-p)^s$. The formula is stated as a joint mass so it also holds for a
conditioning event of probability zero.

Source: derived here in the model of Frieze–Karoński,
[§10.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=231). -/
public theorem joint_degree (n m : ℕ) (p : I) (x : Fin n) (s d : ℕ) :
    (law n m p).real {w | (attributes (w x)).card = s ∧ (graph w).degree x = d} =
      ((m.choose s : ℝ) * (p : ℝ) ^ s * (1 - (p : ℝ)) ^ (m - s)) *
      ((n - 1).choose d * (1 - (1 - (p : ℝ)) ^ s) ^ d * ((1 - (p : ℝ)) ^ s) ^ (n - 1 - d)) := by
  classical
  let U := (univ : V m).powersetCard s
  let T := (univ.erase x).powersetCard d
  have eq : {w : Ω n m | (attributes (w x)).card = s ∧ (graph w).degree x = d} =
      {w | attributes (w x) ∈ U ∧ w ∈ {w : Ω n m | (graph w).degree x = d}} := by
    ext
    simp [U]
  rw [eq, partition]
  have row (R : V m) (hr : R ∈ U) : (law n m p).real {w | attributes (w x) = R ∧
      w ∈ {w : Ω n m | (graph w).degree x = d}} = T.card * ((p : ℝ) ^ s * q p ^ (m - s) *
      (1 - q p ^ s) ^ d * (q p ^ s) ^ (n - 1 - d)) := by
    have eq : {w | attributes (w x) = R ∧ w ∈ {w : Ω n m | (graph w).degree x = d}} =
        {w | (graph w).neighborFinset x ∈ T ∧ w ∈ {w : Ω n m | attributes (w x) = R}} := by
      ext
      simp [T, mem_powersetCard, subset_erase, and_comm]
    rw [eq, partition]
    have a (t : V n) (ht : t ∈ T) : (law n m p).real {w | (graph w).neighborFinset x = t ∧
        w ∈ {w : Ω n m | attributes (w x) = R}} = (p :
        ℝ) ^ s * q p ^ (m - s) * (1 - q p ^ s) ^ d * (q p ^ s) ^ (n - 1 - d) := by
      rw [show {w | (graph w).neighborFinset x = t ∧ w ∈ {w : Ω n m | attributes (w x) = R}} =
        {w | attributes (w x) = R ∧ (graph w).neighborFinset x = t} by ext; simp [and_comm],
        fixed x R t (fun hx ↦ (mem_erase.mp ((mem_powersetCard.mp ht).1 hx)).1 rfl),
        (mem_powersetCard.mp hr).2, (mem_powersetCard.mp ht).2]
    rw [sum_congr rfl a, sum_const, nsmul_eq_mul]
  rw [sum_congr rfl row, sum_const, nsmul_eq_mul]
  simp only [U, T, card_powersetCard, card_univ, Fintype.card_fin, card_erase_of_mem, mem_univ]
  unfold q
  ring

/-- **Root attribute count.** It has the binomial law on $m$ trials, regardless
of the number of other vertices. This is the mixing distribution in `joint_degree`.

Source: Frieze–Karoński, [§10.1, p. 221](https://www.math.cmu.edu/~af1p/Book.pdf#page=231). -/
public theorem attribute_count (n m : ℕ) (p : I) (x : Fin n) (s : ℕ) :
    (law n m p).real {w | (attributes (w x)).card = s} =
      (m.choose s : ℝ) * (p : ℝ) ^ s * (1 - (p : ℝ)) ^ (m - s) := by
  let U := (univ : V m).powersetCard s
  have eq : {w : Ω n m | (attributes (w x)).card = s} =
      {w | attributes (w x) ∈ U ∧ w ∈ (Set.univ : Set (Ω n m))} := by
        ext
        simp [U]
  rw [eq, partition]
  have term (R : V m) (hr : R ∈ U) :
      (law n m p).real {w | attributes (w x) = R ∧ w ∈ (Set.univ : Set (Ω n m))} =
        (p : ℝ) ^ s * q p ^ (m - s) := by
    have e : {w | attributes (w x) = R ∧ w ∈ (Set.univ : Set (Ω n m))} =
        (fun w : Ω n m ↦ w x) ⁻¹' ({bits R} : Set (Row m)) := by
          ext
          simp [attr_bits]
    rw [e, measureReal_def]
    have z := (measurePreserving_eval (fun _ : Fin n ↦ rowLaw m p) x).measure_preimage
      (measurableSet_singleton (bits R)).nullMeasurableSet
    change ((Measure.pi (fun _ : Fin n ↦ rowLaw m p)) _).toReal = _
    rw [z]
    change (rowLaw m p).real {bits R} = _
    rw [row_atom, (mem_powersetCard.mp hr).2]
  rw [sum_congr rfl term, sum_const, nsmul_eq_mul]
  simp [U, q, mul_assoc]

/-- **Degree conditional on the attribute count.** For positive conditioning
mass, the root's projected degree has exactly the binomial mass on $n-1$ trials
with success probability $1-(1-p)^s$.

Source: derived here for Frieze–Karoński,
[§10.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=231). -/
public theorem conditional_degree (n m : ℕ) (p : I) (x : Fin n) (s d : ℕ)
    (pos : 0 < (law n m p).real {w | (attributes (w x)).card = s}) :
    (law n m p).real {w | (attributes (w x)).card = s ∧ (graph w).degree x = d} /
      (law n m p).real {w | (attributes (w x)).card = s} =
        ((n - 1).choose d : ℝ) * (1 - (1 - (p : ℝ)) ^ s) ^ d *
          ((1 - (p : ℝ)) ^ s) ^ (n - 1 - d) := by
  rw [attribute_count] at pos ⊢
  rw [joint_degree]
  apply (div_eq_iff pos.ne').mpr
  ring

/-- **Finite mixture for the root degree.** Sum the conditional binomial mass
over the root's binomially distributed number of attributes.

Source: derived here from Frieze–Karoński,
[§10.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=231). -/
public theorem degree_mixture (n m : ℕ) (p : I) (x : Fin n) (d : ℕ) :
    (law n m p).real {w | (graph w).degree x = d} =
      ∑ s ∈ range (m + 1), ((m.choose s : ℝ) * (p : ℝ) ^ s * (1 - (p : ℝ)) ^ (m - s)) *
        ((n - 1).choose d * (1 - (1 - (p : ℝ)) ^ s) ^ d * ((1 - (p : ℝ)) ^ s) ^ (n - 1 - d)) := by
  let E := {w : Ω n m | (graph w).degree x = d}
  have h (w : Ω n m) : (attributes (w x)).card ∈ range (m + 1) :=
    mem_range.mpr (Nat.lt_succ_of_le (by
      simpa using card_le_card (subset_univ (attributes (w x)))))
  change (law n m p).real E = _
  rw [← show {w : Ω n m | (attributes (w x)).card ∈ range (m + 1) ∧ w ∈ E} = E by ext; simp [h],
    partition]
  exact sum_congr rfl (fun s _ ↦ joint_degree n m p x s d)

private lemma scale_zero {N : ℕ → ℕ} {b : ℕ → ℝ} {a : ℝ} (size : Tendsto N atTop atTop)
    (h : Tendsto (fun n ↦ (N n : ℝ) * b n) atTop (𝓝 a)) : Tendsto b atTop (𝓝 0) := by
  have z := h.mul (tendsto_one_div_atTop_nhds_zero_nat.comp size)
  rw [mul_zero] at z
  apply z.congr'
  filter_upwards [size.eventually_gt_atTop 0] with n hn
  change _ * (1 / (N n : ℝ)) = _
  field_simp

private lemma norm_choose (d : ℕ) : Tendsto (fun k : ℕ ↦ (k.choose d : ℝ) / (k : ℝ) ^ d) atTop
    (𝓝 (1 / (d.factorial : ℝ))) := by
  have z : Tendsto (fun k : ℕ ↦ (k : ℝ) * (1 / k)) atTop (𝓝 1) :=
      tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop 0] with k hk; field_simp)
  simpa [one_div, inv_pow, div_eq_mul_inv] using tendsto_choose_mul_pow_atTop d z

private def poi (a : ℝ) (d : ℕ) := Real.exp (-a) * a ^ d / d.factorial

private lemma mixed_bin {K : ℕ → ℕ} {b : ℕ → ℝ} {a : ℝ} (size : Tendsto K atTop atTop)
    (hb : Tendsto (fun n ↦ (K n : ℝ) * b n) atTop (𝓝 a)) (d : ℕ) :
        Tendsto (fun n ↦ bin (K n) (b n) d) atTop (𝓝 (poi a d)) := by
  have z0 := scale_zero size hb
  have q1 : Tendsto (fun n ↦ 1 - b n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub z0
  have l : Tendsto (fun n ↦ (K n : ℝ) * Real.log (1 - b n)) atTop (𝓝 (-a)) := by
    have lower := (hb.div q1 one_ne_zero).neg
    rw [div_one] at lower
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower hb.neg
    · filter_upwards [q1.eventually_const_lt zero_lt_one] with n hp
      change - ((K n : ℝ) * b n / (1 - b n)) ≤ _
      have eq : -b n / (1 - b n) = 1 - (1 - b n)⁻¹ := by
        field_simp
        ring
      have u := mul_le_mul_of_nonneg_left (eq.trans_le (Real.one_sub_inv_le_log_of_pos hp))
          (Nat.cast_nonneg (K n) : (0 : ℝ) ≤ K n)
      convert u using 1
      ring
    · filter_upwards [q1.eventually_const_lt zero_lt_one] with n hp
      have u := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp)
          (Nat.cast_nonneg (K n) : (0 : ℝ) ≤ K n)
      linarith only [u]
  have full : Tendsto (fun n ↦ (1 - b n) ^ (K n)) atTop (𝓝 (Real.exp (-a))) := by
    apply ((Real.continuous_exp.tendsto _).comp l).congr'
    filter_upwards [q1.eventually_const_lt zero_lt_one] with n hp
    change Real.exp ((K n : ℝ) * Real.log (1 - b n)) = _
    rw [Real.exp_nat_mul, Real.exp_log hp]
  have tail : Tendsto (fun n ↦ (1 - b n) ^ (K n - d)) atTop (𝓝 (Real.exp (-a))) := by
    have z := full.div (q1.pow d) (by simp)
    simp only [one_pow, div_one] at z
    apply z.congr'
    filter_upwards [q1.eventually_ne one_ne_zero, size.eventually_ge_atTop d] with n ne kn
    exact (pow_sub₀ _ ne kn).symm
  have z := (((norm_choose d).comp size).mul (hb.pow d)).mul tail
  rw [show 1 / (d.factorial : ℝ) * a ^ d * Real.exp (-a) = poi a d by unfold poi; ring] at z
  apply z.congr'
  filter_upwards [size.eventually_gt_atTop 0] with n hn
  change ((K n).choose d : ℝ) / ((K n : ℝ) ^ d) * ((K n : ℝ) * b n) ^ d * _ = _
  unfold bin
  rw [mul_pow]
  field_simp

private lemma bnn {b : ℝ} (h : 0 ≤ b) (u : b ≤ 1) (k d : ℕ) : 0 ≤ bin k b d := by
  unfold bin
  positivity

private lemma bone {b : ℝ} (h : 0 ≤ b) (u : b ≤ 1) (k d : ℕ) : bin k b d ≤ 1 := by
  by_cases le : d ≤ k
  · have v := single_le_sum (f := fun i ↦ b ^ i * (1 - b) ^ (k - i) * (k.choose i : ℝ)) (fun i _ ↦
        by positivity) (mem_range.mpr (Nat.lt_succ_of_le le))
    rw [← add_pow] at v
    simpa [bin, mul_comm, mul_left_comm, mul_assoc, add_sub_cancel] using v
  · simp [bin, Nat.choose_eq_zero_of_lt (lt_of_not_ge le)]

private lemma factorial_bound {p : I} (m s : ℕ) :
    bin m p s ≤ (m * (p : ℝ)) ^ s / (s.factorial : ℝ) := by
  have e : (m.choose s : ℝ) * (s.factorial : ℝ) ≤ (m : ℝ) ^ s := by
    have h := Nat.descFactorial_le_pow m s
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm] at h
    exact_mod_cast h
  have p0 := p.2.1
  have q0 := sub_nonneg.mpr p.2.2
  have u : (1 - (p : ℝ)) ^ (m - s) ≤ 1 := pow_le_one₀ q0 (by linarith)
  unfold bin
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_pow]
  have a := mul_le_mul_of_nonneg_right e (pow_nonneg p0 s)
  have t := mul_le_mul_of_nonneg_left u (show 0 ≤ (m.choose s : ℝ) * (p : ℝ) ^ s *
      s.factorial by positivity)
  linarith only [a, t]

private lemma m_top {M : ℕ → ℕ} {p : ℕ → I} {a : ℝ} (ha : 0 < a) (zero : Tendsto (fun n ↦
    (p n : ℝ)) atTop (𝓝 0)) (h : Tendsto (fun n ↦ (M n : ℝ) *
    (p n : ℝ)) atTop (𝓝 a)) : Tendsto M atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  have small := zero.const_mul (k : ℝ)
  rw [mul_zero] at small
  filter_upwards [h.eventually_const_lt (show a / 2 < a by linarith), small.eventually_lt_const
      (show 0 < a / 2 by linarith)] with n high low
  by_contra! bad
  have le : (M n : ℝ) ≤ k := by
    exact_mod_cast bad.le
  linarith only [mul_le_mul_of_nonneg_right le (p n).2.1, high, low]

private lemma hit_size {N : ℕ → ℕ} {p : ℕ → I} {γ : ℝ} (size : Tendsto N atTop atTop)
    (h : Tendsto (fun n ↦ (N n : ℝ) * (p n : ℝ)) atTop (𝓝 γ)) (s : ℕ) :
    Tendsto (fun n ↦ ((N n - 1 : ℕ) : ℝ) * (1 - q (p n) ^ s)) atTop (𝓝 (s * γ)) := by
  have z0 := scale_zero size h
  have q1 : Tendsto (fun n ↦ q (p n)) atTop (𝓝 1) := by
    simpa [q] using (tendsto_const_nhds (x := (1 : ℝ))).sub z0
  have sums := tendsto_finsetSum (range s) (fun i _ ↦ q1.pow i)
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at sums
  have z := (h.sub z0).mul sums
  rw [sub_zero, mul_comm] at z
  apply z.congr'
  filter_upwards [size.eventually_ge_atTop 1] with n hn
  rw [Nat.cast_sub hn]
  have g := geom_sum_mul_neg (q (p n)) s
  rw [show 1 - q (p n) = (p n : ℝ) by unfold q; ring] at g
  rw [← g]
  push_cast
  ring

/-- **Sparse degree atoms.** If $mp\to\lambda>0$ and $np\to\gamma$ along growing
graphs, the degree of any named root converges in atom probabilities to a mixture:
draw $s$ from Poisson($\lambda$), then draw the degree from Poisson($s\gamma$).
The root and the number of attributes may vary along the sequence.

Source: mixture and limit derived here for Frieze–Karoński's
[§10.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=231). -/
public theorem degree_atoms (N M : ℕ → ℕ) (p : ℕ → I) (x : (n : ℕ) → Fin (N n))
    (lam γ : ℝ) (ha : 0 < lam) (size : Tendsto N atTop atTop)
    (attrs : Tendsto (fun n ↦ (M n : ℝ) * (p n : ℝ)) atTop (𝓝 lam))
    (verts : Tendsto (fun n ↦ (N n : ℝ) * (p n : ℝ)) atTop (𝓝 γ)) (d : ℕ) :
    Tendsto (fun n ↦ (law (N n) (M n) (p n)).real {w | (graph w).degree (x n) = d}) atTop
      (𝓝 (∑' s : ℕ, (Real.exp (-lam) * lam ^ s / s.factorial) * (Real.exp (-(s * γ)) * (s * γ) ^ d /
          d.factorial))) := by
  have mt := m_top ha (scale_zero size verts) attrs
  have rt : Tendsto (fun n ↦ N n - 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [size.eventually_ge_atTop (a + 1)] with n hn
    omega
  let v (n s : ℕ) := 1 - q (p n) ^ s
  let F (n s : ℕ) := bin (M n) (p n) s * bin (N n - 1) (v n s) d
  have v0 (n s : ℕ) : 0 ≤ v n s := sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr (p n).2.2)
      (by unfold q; linarith [(p n).2.1]))
  have v1 (n s : ℕ) : v n s ≤ 1 := by
    dsimp [v, q]
    have a := pow_nonneg (sub_nonneg.mpr (p n).2.2) s
    linarith
  have point (s : ℕ) := (mixed_bin mt attrs s).mul (mixed_bin rt (hit_size size verts s) d)
  let B := lam + 1
  have summable : Summable (fun s : ℕ ↦ B ^ s / (s.factorial : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp B).summable
  have bound : ∀ᶠ n in atTop, ∀ s < M n + 1, ‖F n s‖≤B ^ s / s.factorial := by
    filter_upwards [attrs.eventually_lt_const (show lam < B by dsimp [B]; linarith)] with n hb s _
    unfold F
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (bnn (p n).2.1 (p n).2.2 _ _) (bnn (v0 n s)
      (v1 n s) _ _))]
    apply (mul_le_of_le_one_right (bnn (p n).2.1 (p n).2.2 _ _) (bone (v0 n s) (v1 n s) _ _)).trans
    apply (factorial_bound _ _).trans
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg
        (Nat.cast_nonneg _) (p n).2.1) hb.le _) (by positivity)
  have len : Tendsto (fun n ↦ M n + 1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [mt.eventually_ge_atTop a] with n hn
    omega
  have z := MathlibExt.Analysis.Series.tendsto_sum_range_of_dominated_convergence (F :=
      F) summable len point bound
  apply z.congr
  intro n
  rw [degree_mixture]
  unfold F bin v q
  simp only [sub_sub_cancel]

/-- **Sparse isolation probability.** For $n\to\infty$, $mp\to\lambda>0$ and
$np\to\gamma$, the probability that the specified root has degree zero tends to
$\exp(\lambda(e^{-\gamma}-1))$. A root with attributes can also be isolated. This is
not the probability that the graph has no isolated vertices.

Source: derived here by summing the zero-degree mixture in the
[§10.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=231) of Frieze–Karoński. -/
public theorem isolation_limit (N M : ℕ → ℕ) (p : ℕ → I) (x : (n : ℕ) → Fin (N n))
    (lam γ : ℝ) (hl : 0 < lam) (size : Tendsto N atTop atTop)
    (attrs : Tendsto (fun n ↦ (M n : ℝ) * (p n : ℝ)) atTop (𝓝 lam))
    (verts : Tendsto (fun n ↦ (N n : ℝ) * (p n : ℝ)) atTop (𝓝 γ)) :
    Tendsto (fun n ↦ (law (N n) (M n) (p n)).real {w | (graph w).degree (x n) = 0})
      atTop (𝓝 (Real.exp (lam * (Real.exp (-γ) - 1)))) := by
  have h := degree_atoms N M p x lam γ hl size attrs verts 0
  have sum := (NormedSpace.expSeries_div_hasSum_exp (lam * Real.exp (-γ))).mul_left
      (Real.exp (-lam))
  rw [← Real.exp_eq_exp_ℝ] at sum
  have coeff (s : ℕ) : (Real.exp (-lam) * lam ^ s / s.factorial) * (Real.exp (-(s * γ)) * (s *
      γ) ^ 0 / ((0 : ℕ).factorial : ℝ)) = Real.exp (-lam) * ((lam * Real.exp (-γ)) ^ s /
      s.factorial) := by
    rw [← mul_neg, Real.exp_nat_mul, mul_pow]
    simp
    ring
  simp_rw [coeff] at h
  rw [sum.tsum_eq, ← Real.exp_add, show - lam + lam * Real.exp (-γ) = lam *
    (Real.exp (-γ) - 1) by ring] at h
  exact h

private def flip (w : Ω n m) (j : Fin m) (x : Fin n) := w x j

private lemma tab_atom (p : I) (w : Ω n m) :
    (law n m p).real {w} = ∏x, ∏j, if w x j then (p : ℝ) else q p := by
  rw [measureReal_def, law, Measure.pi_singleton, ENNReal.toReal_prod]
  change (∏ x, (rowLaw m p).real {w x}) = _
  simp_rw [randomSubsetLaw_real_singleton]
  rfl

-- Transposition of the table identifies independent columns as well as independent rows.
private lemma boxes (p : I) (P : Fin m → Set (Row n)) :
    (law n m p).real {w | ∀ j, flip w j ∈ P j} = ∏ j, (rowLaw n p).real (P j) := by
  have eq : (law n m p).map flip = law m n p := by
    apply Measure.ext_of_singleton
    intro w
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    have pre : flip ⁻¹' ({w} : Set (Ω m n)) = {flip w} := by
      ext v
      change flip v = w ↔ v = flip w
      constructor <;> rintro rfl <;> rfl
    rw [pre]
    change (law n m p).real {flip w} = (law m n p).real {w}
    rw [tab_atom, tab_atom]
    exact Finset.prod_comm
  have e : {w : Ω n m | ∀ j, flip w j ∈ P j} = flip ⁻¹' (Set.univ.pi P) := by
    ext
    simp
  rw [e, measureReal_def, ← Measure.map_apply (f :=
    flip) Measurable.of_discrete (Set.toFinite _).measurableSet, eq, law, Measure.pi_pi,
    ENNReal.toReal_prod]
  rfl

private def XY (x y : Fin n) := containsEvent ({x, y} : V n)

private def XYZ (x y z : Fin n) := containsEvent ({x, y, z} : V n)

private def occurs (E : Set (Row n)) := {w : Ω n m | ∃ j, flip w j ∈ E}

private lemma column_pair {x y : Fin n} {w : Row n} : w ∈ XY x y ↔ w x = true ∧ w y = true := by
  simp [XY, containsEvent]

private lemma column_triple {x y z : Fin n} {w : Row n} :
    w ∈ XYZ x y z ↔ w x = true ∧ w y = true ∧ w z = true := by
  simp [XYZ, containsEvent]

private lemma edge_occurs {x y : Fin n} (ne : x ≠ y) (w : Ω n m) :
    (graph w).Adj x y ↔ w ∈ occurs (XY x y) := by
  change (x ≠ y ∧ _) ↔ ∃ j, flip w j ∈ XY x y
  simp [column_pair, ne, flip]

private lemma pair_mass (p : I) {x y : Fin n} (h : x ≠ y) :
    (rowLaw n p).real (XY x y) = (p : ℝ) ^ 2 := by
  simp [XY, rowLaw, randomSubsetLaw_real_containsEvent, card_pair h]

private lemma triple_mass (p : I) {x y z : Fin n} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (rowLaw n p).real (XYZ x y z) = (p : ℝ) ^ 3 := by
  simp [XYZ, rowLaw, randomSubsetLaw_real_containsEvent, card_insert_of_notMem, xy, xz, yz]

private lemma occur_prob (p : I) (P : Set (Row n)) :
    (law n m p).real (occurs P) = 1 - (1 - (rowLaw n p).real P) ^ m := by
  have e : (occurs P)ᶜ = {w : Ω n m | ∀ j, flip w j ∈ Pᶜ} := by
    ext
    simp [occurs]
  have h := boxes p (fun _ : Fin m ↦ Pᶜ)
  rw [← e, measureReal_compl (Set.toFinite _).measurableSet, probReal_univ] at h
  simp only [prod_const, card_univ, Fintype.card_fin,
    measureReal_compl (Set.toFinite _).measurableSet, probReal_univ] at h
  linarith

/-- **Exact edge marginal.** An edge exists unless all attributes miss at least
one endpoint. Different edges need not be independent.

Source: Frieze–Karoński, [§10.1, p. 222](https://www.math.cmu.edu/~af1p/Book.pdf#page=232). -/
public theorem edge_mass (m : ℕ) (p : I) (x y : Fin n) (ne : x ≠ y) :
    (law n m p).real {w | (graph w).Adj x y} = 1 - (1 - (p : ℝ) ^ 2) ^ m := by
  rw [show {w : Ω n m | (graph w).Adj x y} = occurs (XY x y) from Set.ext (edge_occurs ne),
    occur_prob, pair_mass p ne]

/-- **A named wedge.** For three distinct labels the two required edges share their first vertex;
for $y=z$ the event is a single edge. This is a probability for specified labels, not a count of
all wedges.

Source: derived here for Frieze–Karoński,
[§10.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=231). -/
@[expose] public def wedge (m : ℕ) (p : I) (x y z : Fin n) :=
  (law n m p).real {w | (graph w).Adj x y ∧ (graph w).Adj x z}

/-- **A named triangle.** For three distinct labels pairwise intersection suffices; the witnesses
for the three edges need not be the same attribute.

Source: derived here for Frieze–Karoński,
[§10.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=231). -/
@[expose] public def triangle (m : ℕ) (p : I) (x y z : Fin n) :=
  (law n m p).real {w | (graph w).Adj x y ∧ (graph w).Adj x z ∧ (graph w).Adj y z}

private def common (m : ℕ) (p : I) := 1 - (1 - (p : ℝ) ^ 3) ^ m

private def lone (p : I) := (p : ℝ) ^ 2 * (1 - (p : ℝ))

private def free (p : I) := 1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 3

private def Box (T : Fin m → Set (Row n)) := {w : Ω n m | ∀ i, flip w i ∈ T i}

private def select2 (i j : Fin m) (A B U : Set (Row n)) :=
    Box (fun r ↦ if r = i then A else if r = j then B else U)

private lemma two_box {i j : Fin m} (ne : i ≠ j) (A B U : Set (Row n)) (p : I) :
    (law n m p).real (select2 i j A B U) = (rowLaw n p).real A * (rowLaw n p).real B *
    ((rowLaw n p).real U) ^ (m - 2) := by
  classical
  rw [select2, Box, boxes]
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ _ (show j ∈ univ.erase i from
    mem_erase.mpr ⟨Ne.symm ne, mem_univ _⟩)]
  have term (r) (h : r ∈ (univ.erase i).erase j) :
      (if r = i then A else if r = j then B else U) = U := by
    simp [(mem_erase.mp (mem_erase.mp h).2).1, (mem_erase.mp h).1]
  rw [prod_congr rfl (fun r h ↦ congrArg (rowLaw n p).real (term r h)), prod_const,
    card_erase_of_mem (mem_erase.mpr ⟨Ne.symm ne, mem_univ _⟩), card_erase_of_mem (mem_univ _)]
  simp [ne.symm, Nat.sub_sub]
  ring

private lemma three_box {i j l : Fin m} (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) (A B C : Set (Row n))
    (p : I) :
    (law n m p).real (Box (fun r ↦ if r = i then A else if r = j then B else if r =
        l then C else Set.univ)) = (rowLaw n p).real A * (rowLaw n p).real B *
        (rowLaw n p).real C := by
  rw [Box, boxes]
  let K := ((univ : V m).erase i).erase j
  have je : j ∈ univ.erase i := mem_erase.mpr ⟨ij.symm, mem_univ _⟩
  have le : l ∈ K := mem_erase.mpr ⟨jl.symm, mem_erase.mpr ⟨il.symm, mem_univ _⟩⟩
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ _ je, ← prod_erase_mul _ _ le]
  have equal (r) (h : r ∈ K.erase l) :
      (if r = i then A else if r = j then B else if r = l then C else Set.univ) = Set.univ := by
    obtain ⟨z, h⟩ := mem_erase.mp h
    obtain ⟨y, h⟩ := mem_erase.mp h
    obtain ⟨x, _⟩ := mem_erase.mp h
    simp [x, y, z]
  rw [prod_congr rfl (fun r h ↦ congrArg (rowLaw n p).real (equal r h))]
  simp [ij.symm, jl.symm, il.symm]
  ring

private lemma witnesses (m : ℕ) (p : I) {x y z : Fin n} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    let c := common m p
    let a := (m : ℝ) * (m - 1)
    let b := lone p
    c + a * b ^ 2 * (free p) ^ (m - 2) ≤ wedge m p x y z ∧ wedge m p x y z ≤ c + (m : ℝ) ^ 2 *
        (p : ℝ) ^ 4 ∧
    c ≤ triangle m p x y z ∧ triangle m p x y z ≤ c + (m : ℝ) ^ 3 * (p : ℝ) ^ 6 := by
  classical
  let A := XY x y
  let B := XY x z
  let C := XY y z
  let H := XYZ x y z
  let u := rowLaw n p
  let μ := law n m p
  let PA := @occurs n m A
  let PB := @occurs n m B
  let PC := @occurs n m C
  let PH := @occurs n m H
  have ab : A ∩ B = H := by
    ext
    simp [A, B, H, column_pair, column_triple]
    tauto
  have ac : A ∩ C = H := by
    ext
    simp [A, C, H, column_pair, column_triple]
    tauto
  have bc : B ∩ C = H := by
    ext
    simp [B, C, H, column_pair, column_triple]
    tauto
  have a : u.real A = (p : ℝ) ^ 2 := pair_mass _ xy
  have b : u.real B = (p : ℝ) ^ 2 := pair_mass _ xz
  have c : u.real C = (p : ℝ) ^ 2 := pair_mass _ yz
  have h : u.real H = (p : ℝ) ^ 3 := triple_mass _ xy xz yz
  have ph : μ.real PH = common m p := (occur_prob p H).trans (by rw [h]; rfl)
  have wedge_eq : wedge m p x y z = μ.real (PA ∩ PB) := by
    unfold wedge
    congr 1
    ext w
    exact and_congr (edge_occurs xy w) (edge_occurs xz w)
  have tri_eq : triangle m p x y z = μ.real (PA ∩ PB ∩ PC) := by
    unfold triangle
    congr 1
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, edge_occurs xy, edge_occurs xz, edge_occurs yz,
      and_assoc]
    rfl
  have sub : PH ⊆ PA ∩ PB ∩ PC := by
    rintro w ⟨r, hr⟩
    have l : flip w r ∈ A ∩ B := ab ▸ hr
    have q : flip w r ∈ A ∩ C := ac ▸ hr
    exact ⟨⟨⟨r, l.1⟩, ⟨r, l.2⟩⟩, ⟨r, q.2⟩⟩
  let Z := (A∪B)ᶜ
  have F : u.real Z = free p := by
    have s := measureReal_union_add_inter (μ := u) (s := A) (Set.toFinite B).measurableSet
    rw [ab, h, a, b] at s
    dsimp [Z]
    rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]
    unfold free
    linarith
  have da : u.real (A \ B) = lone p := by
    rw [← Set.sdiff_inter_self_eq_sdiff, measureReal_sdiff (μ :=
      u) Set.inter_subset_right (Set.toFinite _).measurableSet, Set.inter_comm B A, ab, a, h]
    unfold lone
    ring
  have db : u.real (B \ A) = lone p := by
    rw [← Set.sdiff_inter_self_eq_sdiff, measureReal_sdiff (μ :=
      u) Set.inter_subset_right (Set.toFinite _).measurableSet, ab, b, h]
    unfold lone
    ring
  let I2 := Fin 2 ↪ Fin m
  let I3 := Fin 3 ↪ Fin m
  -- Strict witnesses specify the only two supporting columns. Loose witnesses
  -- merely demand the indicated overlaps, so only the former are disjoint.
  let strict (f : I2) := select2 (f 0) (f 1) (A \ B) (B \ A) Z
  let loose (f : I2) := select2 (f 0) (f 1) A B Set.univ
  let wide (f : I3) := Box (fun r ↦ if r = f 0 then A else if r = f 1 then B else if r =
      f 2 then C else Set.univ)
  have neq (f : I2) : f 0 ≠ f 1 := f.injective.ne (by decide)
  have sx (f : I2) : μ.real (strict f) = (lone p) ^ 2 * (free p) ^ (m - 2) := by
    dsimp only [strict]
    rw [two_box (neq f), da, db, F]
    ring
  have lx (f : I2) : μ.real (loose f) = (p : ℝ) ^ 4 := by
    dsimp only [loose]
    rw [two_box (neq f), a, b, probReal_univ]
    ring
  have wx (f : I3) : μ.real (wide f) = (p : ℝ) ^ 6 := by
    dsimp only [wide]
    rw [three_box (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne
      (by decide)) A B C p, a, b, c]
    ring
  have key {f : I2} {w : Ω n m} (hw : w ∈ strict f) (r) :
      (flip w r ∈ A ↔ r = f 0) ∧ (flip w r ∈ B ↔ r = f 1) := by
    have v := hw r
    change flip w r ∈ (if r = f 0 then A \ B else if r = f 1 then B \ A else Z) at v
    by_cases e : r = f 0 <;> by_cases d : r = f 1 <;> simp_all [Z, neq f]
  have ds : (Set.univ : Set I2).PairwiseDisjoint strict := by
    intro f _ g _ ne
    rw [Function.onFun, Set.disjoint_left]
    intro w u v
    apply ne
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact (key v _).1.mp ((key u _).1.mpr rfl)
    · exact (key v _).2.mp ((key u _).2.mpr rfl)
  have sl : (⋃ f, strict f) ⊆ (PA ∩ PB) \ PH := by
    intro w hw
    obtain ⟨f, v⟩ := Set.mem_iUnion.mp hw
    refine ⟨⟨⟨f 0, (key v _).1.mpr rfl⟩, ⟨f 1, (key v _).2.mpr rfl⟩⟩, ?_⟩
    rintro ⟨r, hr⟩
    have z : flip w r ∈ A ∩ B := ab ▸ hr
    exact neq f (((key v _).1.mp z.1).symm.trans ((key v _).2.mp z.2))
  have lu : (PA ∩ PB) \ PH ⊆ ⋃ f, loose f := by
    rintro w ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, no⟩
    have ne : i ≠ j := by
      rintro rfl
      exact no ⟨i, ab ▸ (show flip w i ∈ A ∩ B from ⟨hi, hj⟩)⟩
    let f : I2 := ⟨![i, j], by intro x y eq; fin_cases x <;> fin_cases y <;> simp_all⟩
    apply Set.mem_iUnion.mpr
    refine ⟨f, ?_⟩
    intro r
    change flip w r ∈ (if r = i then A else if r = j then B else Set.univ)
    by_cases u : r = i <;> by_cases v : r = j <;> simp_all
  have wu : (PA ∩ PB ∩ PC) \ PH ⊆ ⋃ f, wide f := by
    rintro w ⟨⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, ⟨l, hl⟩⟩, no⟩
    have ij : i ≠ j := by
      rintro rfl
      exact no ⟨i, ab ▸ (show flip w i ∈ A ∩ B from ⟨hi, hj⟩)⟩
    have il : i ≠ l := by
      rintro rfl
      exact no ⟨i, ac ▸ (show flip w i ∈ A ∩ C from ⟨hi, hl⟩)⟩
    have jl : j ≠ l := by
      rintro rfl
      exact no ⟨j, bc ▸ (show flip w j ∈ B ∩ C from ⟨hj, hl⟩)⟩
    let f : I3 := ⟨![i, j, l], by intro a b eq; fin_cases a <;> fin_cases b <;> simp_all⟩
    apply Set.mem_iUnion.mpr
    refine ⟨f, ?_⟩
    intro r
    change flip w r ∈ (if r = i then A else if r = j then B else if r = l then C else Set.univ)
    by_cases u : r = i <;> by_cases v : r = j <;> by_cases g : r = l <;> simp_all
  have sum : μ.real (⋃ f, strict f) = ∑ f, μ.real (strict f) := by
    have v := measureReal_biUnion_finset (μ := μ) (s := univ) (f := strict) (by simpa using
        ds) (fun _ _ ↦ (Set.toFinite _).measurableSet)
    simpa using v
  have ul := (measureReal_mono (μ := μ) lu).trans (measureReal_iUnion_fintype_le _)
  have ut := (measureReal_mono (μ := μ) wu).trans (measureReal_iUnion_fintype_le _)
  have lb := measureReal_mono (μ := μ) sl
  have sub2 := sub.trans Set.inter_subset_left
  rw [sum, measureReal_sdiff sub2 (Set.toFinite _).measurableSet, ph] at lb
  rw [measureReal_sdiff sub2 (Set.toFinite _).measurableSet, ph] at ul
  rw [measureReal_sdiff sub (Set.toFinite _).measurableSet, ph] at ut
  simp only [sx, lx, wx, sum_const, card_univ, nsmul_eq_mul, I2, I3, Fintype.card_embedding_eq,
    Fintype.card_fin] at lb ul ut
  have cnt : (m.descFactorial 2 : ℝ) = m * (m - 1 : ℝ) := by
    cases m <;> simp [Nat.descFactorial_succ]
    ring
  have cap (j) : (m.descFactorial j : ℝ) ≤ (m : ℝ) ^ j := by
    exact_mod_cast Nat.descFactorial_le_pow m j
  rw [cnt] at lb
  have mid := measureReal_mono (μ := μ) sub
  rw [ph] at mid
  rw [wedge_eq, tri_eq]
  have pairBound := mul_le_mul_of_nonneg_right (cap 2) (by positivity : 0 ≤ (p : ℝ) ^ 4)
  have tripleBound := mul_le_mul_of_nonneg_right (cap 3) (by positivity : 0 ≤ (p : ℝ) ^ 6)
  exact ⟨by linarith only [lb], by linarith only [ul, pairBound], mid,
    by linarith only [ut, tripleBound]⟩

/-- **Probability of a common attribute at three distinct vertices.** At least one of
the $m$ attributes occurs at all three vertices with probability $1-(1-p^3)^m$.
This event implies a triangle but misses triangles whose three edges have separate
witnesses. The distinct-label requirement matters: repeated rows need not be independent.

Source: derived here from the independent incidences of Frieze–Karoński,
[§10.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=231). -/
public theorem common_mass (m : ℕ) (p : I) (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) :
    (law n m p).real {w | ∃ j, w x j = true ∧ w y j = true ∧ w z j = true} =
        1 - (1 - (p : ℝ) ^ 3) ^ m := by
  have eq : {w : Ω n m | ∃ j, w x j = true ∧ w y j = true ∧ w z j = true} = occurs (XYZ x y z) := by
    ext
    simp only [occurs, Set.mem_ofPred_eq, column_triple, flip]
  rw [eq, occur_prob, triple_mass p xy xz yz]

/-- **Common and distinct attribute witness bounds.** For three distinct
labels $x,y,z$ the common-attribute probability is $C=1-(1-p^3)^m$. A wedge without a common
attribute requires two distinct witnesses. For a lower bound require one unique witness of each
kind and no other witness. A triangle without a common attribute requires
three distinct witnesses, costing at most $m^3p^6$ in probability.

Source: the witness bounds are derived here in the model of Frieze–Karoński,
[§10.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=231). -/
public theorem witness_bounds (m : ℕ) (p : I) (x y z : Fin n) (xy : x ≠ y) (xz : x ≠ z)
    (yz : y ≠ z) :
    let c := 1 - (1 - (p : ℝ) ^ 3) ^ m
    let b := (p : ℝ) ^ 2 * (1 - (p : ℝ))
    let f := 1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 3
    c + (m : ℝ) * (m - 1) * b ^ 2 * f ^ (m - 2) ≤ wedge m p x y z ∧
    wedge m p x y z ≤ c + (m : ℝ) ^ 2 * (p : ℝ) ^ 4 ∧
    c ≤ triangle m p x y z ∧ triangle m p x y z ≤ c + (m : ℝ) ^ 3 * (p : ℝ) ^ 6 :=
  witnesses m p xy xz yz

private lemma union_est (m : ℕ) {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    (m : ℝ) * a * (1 - a) ^ m ≤ 1 - (1 - a) ^ m ∧ 1 - (1 - a) ^ m ≤ m * a := by
  have z := geom_sum_mul_neg (1 - a) m
  rw [sub_sub_cancel] at z
  rw [← z]
  have q0 := sub_nonneg.mpr a1
  have q1 : 1 - a ≤ 1 := by
    linarith
  have hi := sum_le_sum (s := range m) (f := fun i ↦ (1 - a) ^ i) (g := fun _ ↦ (1 : ℝ)) (fun i _ ↦
      pow_le_one₀ q0 q1)
  have lo := sum_le_sum (s := range m) (f := fun _ ↦ (1 - a) ^ m) (g := fun i ↦
      (1 - a) ^ i) (fun i hi ↦ pow_le_pow_of_le_one q0 q1 (mem_range.mp hi).le)
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at lo hi
  constructor
  · linarith only [mul_le_mul_of_nonneg_right lo a0]
  · exact mul_le_mul_of_nonneg_right hi a0

private lemma near_one {M : ℕ → ℕ} {a : ℕ → ℝ} (a0 : ∀ n, 0 ≤ a n) (a1 : ∀ n, a n ≤
    1) (h : Tendsto (fun n ↦ (M n : ℝ) * a n) atTop (𝓝 0)) : Tendsto (fun n ↦ (1 - a n) ^
    (M n)) atTop (𝓝 1) := by
  have lo := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo tendsto_const_nhds
  · intro n
    linarith only [(union_est (M n) (a0 n) (a1 n)).2]
  · exact fun n ↦ pow_le_one₀ (sub_nonneg.mpr (a1 n)) (by linarith [a0 n])

private lemma profiles {N M : ℕ → ℕ} {p : ℕ → I} {lam γ : ℝ} (sN : Tendsto N atTop atTop)
    (attrs : Tendsto (fun n ↦ (M n : ℝ) * (p n : ℝ)) atTop (𝓝 lam))
    (verts : Tendsto (fun n ↦ (N n : ℝ) * (p n : ℝ)) atTop (𝓝 γ))
    (x y z : (n : ℕ) → Fin (N n))
    (xy : ∀ n, x n ≠ y n) (xz : ∀ n, x n ≠ z n) (yz : ∀ n, y n ≠ z n) :
    Tendsto (fun n ↦ (N n : ℝ) ^ 2 * wedge (M n) (p n) (x n) (y n) (z n))
      atTop (𝓝 ((lam + lam ^ 2) * γ ^ 2)) ∧
    Tendsto (fun n ↦ (N n : ℝ) ^ 2 * triangle (M n) (p n) (x n) (y n) (z n)) atTop (𝓝 (lam *
        γ ^ 2)) := by
  have p0 := scale_zero sN verts
  have nn (n) := (p n).2.1
  have le (n) := (p n).2.2
  have q1 : Tendsto (fun n ↦ q (p n)) atTop (𝓝 1) := by
    simpa [q] using (tendsto_const_nhds (x := (1 : ℝ))).sub p0
  have cube (n) : (p n : ℝ) ^ 3 ≤ 1 := pow_le_one₀ (nn n) (le n)
  have small : Tendsto (fun n ↦ (M n : ℝ) * (p n : ℝ) ^ 3) atTop (𝓝 0) := by
    have v := attrs.mul (p0.pow 2)
    norm_num at v
    exact v.congr (fun _ ↦ by ring)
  have survive := near_one (fun n ↦ pow_nonneg (nn n) 3) cube small
  have u : Tendsto (fun n ↦ (N n : ℝ) ^ 2 * ((M n : ℝ) * (p n : ℝ) ^ 3)) atTop (𝓝 (lam * γ ^ 2)) :=
      (attrs.mul (verts.pow 2)).congr (fun _ ↦ by ring)
  have base : Tendsto (fun n ↦ (N n : ℝ) ^ 2 * common (M n) (p n)) atTop (𝓝 (lam * γ ^ 2)) := by
    have lo := u.mul survive
    rw [mul_one] at lo
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo u
    · intro n
      have z := mul_le_mul_of_nonneg_left (union_est (M n) (pow_nonneg (nn n) 3) (cube n)).1
          (sq_nonneg (N n : ℝ))
      change _ ≤ (N n : ℝ) ^ 2 * (1 - (1 - (p n : ℝ) ^ 3) ^ (M n))
      linarith only [z]
    · intro n
      exact mul_le_mul_of_nonneg_left (union_est _ (pow_nonneg (nn n) _) (cube n)).2 (sq_nonneg _)
  have clos (n) : 0 ≤ free (p n) ∧ free (p n) ≤ 1 := by
    unfold free
    have a := nn n
    have b := le n
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ 1 + (p n : ℝ) *
        (1 - p n) by positivity [sub_nonneg.mpr b]), mul_nonneg (sq_nonneg (p n : ℝ)) (show 0 ≤
        2 - (p n : ℝ) by linarith)]
  have fsmall : Tendsto (fun n ↦ (M n : ℝ) * (1 - free (p n))) atTop (𝓝 0) := by
    have z := (attrs.mul p0).mul ((tendsto_const_nhds (x := (2 : ℝ))).sub p0)
    simp only [mul_zero, zero_mul] at z
    apply z.congr
    intro n
    unfold free
    ring
  -- Barring all other wedge witnesses costs a factor tending to one.
  have fs : Tendsto (fun n ↦ (free (p n)) ^ (M n - 2)) atTop (𝓝 1) := by
    have lim := near_one (fun n ↦ sub_nonneg.mpr (clos n).2) (fun n ↦
        by linarith [(clos n).1]) fsmall
    simp only [sub_sub_cancel] at lim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds
    · exact fun n ↦ pow_le_pow_of_le_one (clos n).1 (clos n).2 (Nat.sub_le _ _)
    · exact fun n ↦ pow_le_one₀ (clos n).1 (clos n).2
  have hiW := (attrs.pow 2).mul (verts.pow 2)
  have loW := (((attrs.mul (attrs.sub p0)).mul (verts.pow 2)).mul (q1.pow 2)).mul fs
  simp only [sub_zero, one_pow, mul_one] at loW
  have hiT := (((attrs.pow 3).mul (verts.pow 2)).mul p0)
  rw [mul_zero] at hiT
  constructor
  · have l := base.add loW
    have u := base.add hiW
    rw [show lam * γ ^ 2 + lam * lam * γ ^ 2 = (lam + lam ^ 2) * γ ^ 2 by ring] at l
    rw [show lam * γ ^ 2 + lam ^ 2 * γ ^ 2 = (lam + lam ^ 2) * γ ^ 2 by ring] at u
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le l u
    · intro n
      have b := (witnesses (M n) (p n) (xy n) (xz n) (yz n)).1
      have v := mul_le_mul_of_nonneg_left b (sq_nonneg (N n : ℝ))
      dsimp only [lone, q] at v ⊢
      linarith only [v]
    · intro n
      have v := mul_le_mul_of_nonneg_left (witnesses (M n) (p n) (xy n) (xz n) (yz n)).2.1
          (sq_nonneg (N n : ℝ))
      linarith only [v]
  · have up := base.add hiT
    rw [add_zero] at up
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le base up
    · intro n
      exact mul_le_mul_of_nonneg_left (witnesses (M n) (p n) (xy n) (xz n) (yz n)).2.2.1
          (sq_nonneg _)
    · intro n
      have v := mul_le_mul_of_nonneg_left (witnesses (M n) (p n) (xy n) (xz n) (yz n)).2.2.2
          (sq_nonneg (N n : ℝ))
      linarith only [v]

/-- **Wedge and triangle probabilities in sparse intersection graphs.** Take $n\to\infty$,
$mp\to\lambda$ and $np\to\gamma$. For three pairwise distinct labels (possibly varying
with $n$), $n^2$ times the named wedge probability tends to $(\lambda+\lambda^2)\gamma^2$
and $n^2$ times the triangle probability tends to $\lambda\gamma^2$. These limits can
be zero; they do not give a conditional probability by division in that case.

Source: the witness argument and constants are derived here from the model in
Frieze–Karoński, [§10.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=231). -/
public theorem triple_limits (N M : ℕ → ℕ) (p : ℕ → I) (lam γ : ℝ) (sN : Tendsto N atTop atTop)
    (attrs : Tendsto (fun n ↦ (M n : ℝ) * (p n : ℝ)) atTop (𝓝 lam))
    (verts : Tendsto (fun n ↦ (N n : ℝ) * (p n : ℝ)) atTop (𝓝 γ))
    (x y z : (n : ℕ) → Fin (N n))
    (xy : ∀ n, x n ≠ y n) (xz : ∀ n, x n ≠ z n) (yz : ∀ n, y n ≠ z n) :
    Tendsto (fun n ↦ (N n : ℝ) ^ 2 * wedge (M n) (p n) (x n) (y n) (z n))
      atTop (𝓝 ((lam + lam ^ 2) * γ ^ 2)) ∧
    Tendsto (fun n ↦ (N n : ℝ) ^ 2 * triangle (M n) (p n) (x n) (y n) (z n))
      atTop (𝓝 (lam * γ ^ 2)) :=
  profiles sN attrs verts x y z xy xz yz

/-- **Closure probability of a named wedge.** Suppose $n\to\infty$, $mp\to\lambda>0$ and
$np\to\gamma>0$, with three pairwise distinct named vertices. Eventually the two edges
at the center have positive joint probability. Conditional on them, the third edge has
limiting probability $1/(1+\lambda)$. This is not the expected value of an empirical
clustering coefficient.

Source: derived here for Frieze–Karoński,
[§10.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=231). -/
public theorem conditional_closure (N M : ℕ → ℕ) (p : ℕ → I) (lam γ : ℝ) (hl : 0 < lam) (hg : 0 < γ)
    (sN : Tendsto N atTop atTop) (attrs : Tendsto (fun n ↦ (M n : ℝ) * (p n : ℝ)) atTop (𝓝 lam))
    (verts : Tendsto (fun n ↦ (N n : ℝ) * (p n : ℝ)) atTop (𝓝 γ))
    (x y z : (n : ℕ) → Fin (N n))
    (xy : ∀ n, x n ≠ y n) (xz : ∀ n, x n ≠ z n) (yz : ∀ n, y n ≠ z n) :
    (∀ᶠ n in atTop, 0 < wedge (M n) (p n) (x n) (y n) (z n)) ∧
    Tendsto (fun n ↦ triangle (M n) (p n) (x n) (y n) (z n) /
        wedge (M n) (p n) (x n) (y n) (z n)) atTop (𝓝 (1 / (1 + lam))) := by
  obtain ⟨w, t⟩ := profiles sN attrs verts x y z xy xz yz
  have pos : 0 < (lam + lam ^ 2) * γ ^ 2 := by
    positivity
  constructor
  · filter_upwards [w.eventually_const_lt pos] with n hn
    exact pos_of_mul_pos_right hn (sq_nonneg _)
  · have u := t.div w pos.ne'
    rw [show lam * γ ^ 2 / ((lam + lam ^ 2) * γ ^ 2) = 1 / (1 + lam) by field_simp] at u
    apply u.congr'
    filter_upwards [sN.eventually_gt_atTop 0] with n hn
    exact mul_div_mul_left _ _ (by positivity)

end MathlibExt.Combinatorics.RandomIntersectionDegreeClustering
