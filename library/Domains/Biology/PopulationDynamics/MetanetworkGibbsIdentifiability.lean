/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import MathlibExt.Probability.ProductGibbsIdentifiability
import CSLibExt.MachineLearning.Regression.LeastSquaresMinimizers

/-!
# Identifiability of the metanetwork Gibbs model of species co-occurrence

A configuration is the subset of species present at each site. With no environmental covariates,
the co-presence and co-absence scores count undirected edges internal to the subset and its
complement. We compare the probabilities of the empty, singleton and adjacent-pair configurations.

The edge assumption in the proof of Proposition 1 matters: on an edgeless graph neither
interaction coefficient enters the distribution. Two different degrees imply this assumption.
-/

@[expose] public section

namespace MetanetworkGibbs

open Finset Matrix

/-- **Parameters without environmental covariates.**
For `n` species and location type `L`, a tuple consists of one real species effect per species
and a real site effect, co-presence coefficient and co-absence coefficient per location.

Sources: Ohlmann et al., arXiv:2103.10433, Supplement S.2.1, Gibbs model before Proposition 1. -/
@[ext] structure Parameters (n : ℕ) (L : Type*) where
  /-- The intrinsic species effects `aᵢ`.

  Sources: Ohlmann et al., arXiv:2103.10433, Supplement S.2.1. -/
  species : Fin n → ℝ
  /-- The location effects `aₗ`.

  Sources: Ohlmann et al., arXiv:2103.10433, Supplement S.2.1. -/
  site : L → ℝ
  /-- The co-presence strengths `βₗᵖ`.

  Sources: Ohlmann et al., arXiv:2103.10433, Supplement S.2.1. -/
  presence : L → ℝ
  /-- The co-absence strengths `βₗᵃ`.

  Sources: Ohlmann et al., arXiv:2103.10433, Supplement S.2.1. -/
  absence : L → ℝ

variable {n : ℕ} {L : Type*}

private noncomputable def block (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s t : Finset (Fin n)) : ℝ :=
  ∑ i ∈ s, ∑ j ∈ t, G.adjMatrix ℝ i j

private theorem block_comm (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s t : Finset (Fin n)) : block G s t = block G t s := by
  simp only [block, SimpleGraph.adjMatrix_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  by_cases h : G.Adj i j
  · simp [h, h.symm]
  · have h' : ¬ G.Adj j i := fun h' => h h'.symm
    simp [h, h']

private theorem block_partition (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s t : Finset (Fin n)) : block G s t + block G sᶜ t = block G univ t :=
  sum_add_sum_compl s _

private theorem block_degree (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Finset (Fin n)) : block G s univ = ∑ i ∈ s, (G.degree i : ℝ) := by
  apply sum_congr rfl
  intro i _
  simpa only [Matrix.mulVec, dotProduct, Function.const_apply, mul_one] using
    (G.adjMatrix_mulVec_const_apply (a := (1 : ℝ)) (v := i))

private theorem complement_edges (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (s : Finset (Fin n)) : block G sᶜ sᶜ / 2 =
      block G univ univ / 2 - (∑ i ∈ s, (G.degree i : ℝ)) + block G s s / 2 := by
  have h₁ := block_partition G s univ
  have h₂ := block_partition G s s
  have h₃ := block_partition G s sᶜ
  rw [block_comm G univ s] at h₂
  rw [block_comm G univ sᶜ, block_comm G s sᶜ] at h₃
  rw [← block_degree G s]
  linarith

/-- **Unnormalized log weight at one location.**
For a finite simple species graph with decidable adjacency, parameters without covariates, a
location `l` and its set `s` of present species, the score is `∑ i ∈ s, (aᵢ + aₗ)` plus
`βₗᵖ` times the number of edges inside `s` and `βₗᵃ` times the number inside its complement.
Each undirected edge is counted once (half the sum over ordered adjacent pairs).

Sources: Ohlmann et al., arXiv:2103.10433, Supplement S.2.1, Gibbs law before Proposition 1. -/
noncomputable def logWeight (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Parameters n L) (l : L) (s : Finset (Fin n)) : ℝ :=
  (∑ i ∈ s, (p.species i + p.site l)) +
    p.presence l * ((∑ i ∈ s, ∑ j ∈ s, G.adjMatrix ℝ i j) / 2) +
    p.absence l * ((∑ i ∈ sᶜ, ∑ j ∈ sᶜ, G.adjMatrix ℝ i j) / 2)

/-- **Joint metanetwork Gibbs probability.**
For a finite simple species graph with decidable adjacency, finite independent locations and no
covariates, the mass of a configuration `z` is the product over `l` of `exp (logWeight G p l (z l))`
divided at each location by the sum of its exponential weights over all species subsets.

Sources: Ohlmann et al., arXiv:2103.10433, Supplement S.2.1, product law before Proposition 1. -/
noncomputable def probability [Fintype L] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Parameters n L) (z : L → Finset (Fin n)) : ℝ :=
  ∏ l, Real.softmax (logWeight G p l) (z l)

private theorem contrast (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Parameters n L) (l : L) (s : Finset (Fin n)) :
    logWeight G p l s - logWeight G p l ∅ =
      (∑ i ∈ s, (p.species i + p.site l - p.absence l * G.degree i)) +
        (p.presence l + p.absence l) * (block G s s / 2) := by
  have raw (t : Finset (Fin n)) : logWeight G p l t =
      (∑ i ∈ t, (p.species i + p.site l)) + p.presence l * (block G t t / 2) +
        p.absence l * (block G tᶜ tᶜ / 2) := rfl
  have hz : block G ∅ ∅ = 0 := by simp [block]
  simp only [raw, hz, sum_empty, compl_empty, zero_div, mul_zero, add_zero, zero_add]
  rw [complement_edges, sum_sub_distrib, ← mul_sum]
  ring

private theorem fields [Fintype L] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {p q : Parameters n L} (h : probability G p = probability G q) (l : L) (i : Fin n) :
    p.species i + p.site l - p.absence l * G.degree i =
      q.species i + q.site l - q.absence l * G.degree i := by
  have hc := (Real.prod_softmax_eq_iff_sub_eq (logWeight G p) (logWeight G q) ∅).1
    (congrFun h) l {i}
  rw [contrast, contrast] at hc
  simpa only [sum_singleton, block, SimpleGraph.adjMatrix_apply, G.irrefl,
    ite_false, zero_div, mul_zero, add_zero] using hc

/-- **Identifiable coupling at each site.**
For a finite simple species graph with decidable adjacency and at least one edge, finite independent
locations, and two parameter tuples without covariates inducing the same joint law, the sums
`βₗᵖ + βₗᵃ` agree at every location.

Sources: Ohlmann et al., arXiv:2103.10433, Supplement S.2.1, Proposition 1, (S.2);
the proof on p. 23 states the edge hypothesis. -/
theorem identifiableCouplingSum [Fintype L] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (he : ∃ i j, G.Adj i j) {p q : Parameters n L} (h : probability G p = probability G q)
    (l : L) : p.presence l + p.absence l = q.presence l + q.absence l := by
  obtain ⟨i, j, hij⟩ := he
  have hc := (Real.prod_softmax_eq_iff_sub_eq (logWeight G p) (logWeight G q) ∅).1
    (congrFun h) l {i, j}
  rw [contrast, contrast] at hc
  have hp : block G {i, j} {i, j} / 2 = 1 := by
    have hmem : i ∉ ({j} : Finset _) := by simpa using hij.ne
    simp only [block, sum_insert hmem, sum_singleton, SimpleGraph.adjMatrix_apply,
      G.irrefl, ite_false, hij, hij.symm, ite_true]
    norm_num
  simp only [hp, mul_one, sum_insert (by simpa using hij.ne : i ∉ ({j} : Finset _)),
    sum_singleton, fields G h l i, fields G h l j] at hc
  linarith only [hc]

/-- **Identifiable single-species fields.**
For any finite simple species graph with decidable adjacency, finite independent locations, and
two no-covariate parameter tuples with equal joint laws, both `aᵢ + aₗ − βₗᵃ deg(i)` and
`aᵢ + aₗ + βₗᵖ deg(i)` agree for each species `i` and location `l`. No edge is required:
for an isolated species the two fields are both `aᵢ + aₗ`.

Sources: Ohlmann et al., arXiv:2103.10433, Supplement S.2.1, Proposition 1, (S.3). -/
theorem identifiableFields [Fintype L] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {p q : Parameters n L} (h : probability G p = probability G q) (l : L) (i : Fin n) :
    p.species i + p.site l - p.absence l * G.degree i =
        q.species i + q.site l - q.absence l * G.degree i ∧
      p.species i + p.site l + p.presence l * G.degree i =
        q.species i + q.site l + q.presence l * G.degree i := by
  have hf := fields G h l i
  refine ⟨hf, ?_⟩
  by_cases hi : G.degree i = 0
  · simpa only [hi, Nat.cast_zero, mul_zero, sub_zero, add_zero] using hf
  · obtain ⟨j, hij⟩ := (G.degree_pos_iff_exists_adj i).1 (Nat.pos_of_ne_zero hi)
    have hk := identifiableCouplingSum G ⟨i, j, hij⟩ h l
    linear_combination hf + (G.degree i : ℝ) * hk

private theorem edge_of_degrees (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∃ i j, G.degree i ≠ G.degree j) : ∃ i j, G.Adj i j := by
  obtain ⟨i, j, hij⟩ := hd
  by_cases hi : G.degree i = 0
  · have hj : 0 < G.degree j := by omega
    obtain ⟨k, hk⟩ := (G.degree_pos_iff_exists_adj j).1 hj
    exact ⟨j, k, hk⟩
  · obtain ⟨k, hk⟩ := (G.degree_pos_iff_exists_adj i).1 (Nat.pos_of_ne_zero hi)
    exact ⟨i, k, hk⟩

/-- **Between-location differences are identifiable.**
For a finite simple species graph with decidable adjacency and two vertices of different degrees,
finite independent locations, and two no-covariate tuples inducing the same joint probabilities,
the co-absence, co-presence and site-effect differences agree for every pair of locations.

Sources: Ohlmann et al., arXiv:2103.10433, Supplement S.2.1, Proposition 1, (S.4)–(S.5). -/
theorem identifiableDifferences [Fintype L] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∃ i j, G.degree i ≠ G.degree j) {p q : Parameters n L}
    (h : probability G p = probability G q) (l k : L) :
    p.absence l - p.absence k = q.absence l - q.absence k ∧
    p.presence l - p.presence k = q.presence l - q.presence k ∧
    p.site l - p.site k = q.site l - q.site k := by
  have he := edge_of_degrees G hd
  obtain ⟨i, j, hij⟩ := hd
  have hij' : (G.degree i : ℝ) - G.degree j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hij)
  have hz : (p.absence l - p.absence k - (q.absence l - q.absence k)) *
      ((G.degree i : ℝ) - G.degree j) = 0 := by
    nlinarith only [fields G h l i, fields G h k i, fields G h l j, fields G h k j]
  have ha := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hij')
  refine ⟨ha, ?_, ?_⟩
  · linarith only [ha, identifiableCouplingSum G he h l, identifiableCouplingSum G he h k]
  · linear_combination fields G h l i - fields G h k i + (G.degree i : ℝ) * ha

/-- **Two-parameter change of representative.**
For a finite simple species graph with decidable adjacency, any parameter tuple and real `γ, δ`,
replace `aᵢ` by `aᵢ + γ deg(i) − δ`, `aₗ` by `aₗ + δ`, `βₗᵖ` by `βₗᵖ − γ` and `βₗᵃ` by `βₗᵃ + γ`.

Sources: Ohlmann et al., arXiv:2103.10433, Supplement S.2.1, Definition 1. -/
noncomputable def shift (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Parameters n L) (γ δ : ℝ) : Parameters n L where
  species i := p.species i + γ * G.degree i - δ
  site l := p.site l + δ
  presence l := p.presence l - γ
  absence l := p.absence l + γ

/-- **Identifiability up to two shifts.**
For a finite simple species graph with decidable adjacency and two species of different degrees,
and finitely many independent locations, at least one, two no-covariate parameter tuples give the
same joint law exactly when the second is obtained from the first by `shift` for some real `γ, δ`.

Sources: Ohlmann et al., arXiv:2103.10433, Supplement S.2.1, Definition 1 and Corollary 1;
the reverse implication follows by cancellation of the constant log-weight shift. -/
theorem probability_eq_iff_shift [Fintype L] [Nonempty L] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hd : ∃ i j, G.degree i ≠ G.degree j) (p q : Parameters n L) :
    probability G p = probability G q ↔ ∃ γ δ, q = shift G p γ δ := by
  constructor
  · intro h
    let k : L := Classical.choice inferInstance
    let γ := q.absence k - p.absence k
    let δ := q.site k - p.site k
    refine ⟨γ, δ, Parameters.ext ?_ ?_ ?_ ?_⟩
    · funext i
      change q.species i = p.species i + γ * G.degree i - δ
      dsimp only [γ, δ]
      linarith only [fields G h k i]
    · funext l
      change q.site l = p.site l + δ
      linarith only [(identifiableDifferences G hd h l k).2.2]
    · funext l
      change q.presence l = p.presence l - γ
      have hk := identifiableCouplingSum G (edge_of_degrees G hd) h k
      linarith only [hk, (identifiableDifferences G hd h l k).2.1]
    · funext l
      change q.absence l = p.absence l + γ
      linarith only [(identifiableDifferences G hd h l k).1]
  · rintro ⟨γ, δ, rfl⟩
    funext z
    apply ((Real.prod_softmax_eq_iff_sub_eq (logWeight G p) (logWeight G (shift G p γ δ)) ∅).2 ?_) z
    intro l s
    rw [contrast, contrast]
    have hf (i : Fin n) : (shift G p γ δ).species i + (shift G p γ δ).site l -
        (shift G p γ δ).absence l * G.degree i =
          p.species i + p.site l - p.absence l * G.degree i := by
      simp only [shift]
      ring
    simp_rw [hf]
    congr 2
    change p.presence l + p.absence l = (p.presence l - γ) + (p.absence l + γ)
    ring

/-- **No interaction score on an edgeless graph.**
For a finite edgeless species graph, any no-covariate parameters, site and subset of species,
the log weight is just the sum of the species and location effects over the present species.

Sources: Ohlmann et al., arXiv:2103.10433, Supplement S.2.1, Gibbs formula specialized here. -/
@[simp]
theorem logWeight_bot (p : Parameters n L) (l : L) (s : Finset (Fin n)) :
    logWeight ⊥ p l s = ∑ i ∈ s, (p.species i + p.site l) := by
  simp [logWeight]

private noncomputable def loss (d y : Fin n → ℝ) (a b : ℝ) : ℝ :=
  ∑ i, (y i - a * d i - b) ^ 2

private theorem unique_fit (d y : Fin n → ℝ) (hd : ∃ i j, d i ≠ d j) :
    ∃! c : ℝ × ℝ, ∀ a b, loss d y c.1 c.2 ≤ loss d y a b := by
  let X : Matrix (Fin n) (Fin 2) ℝ := fun i => ![d i, 1]
  have fit (t : Fin 2 → ℝ) (i : Fin n) : X.mulVec t i = t 0 * d i + t 1 := by
    simp [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  have inj : Function.Injective X.mulVec := by
    intro a b hab
    obtain ⟨i, j, hij⟩ := hd
    have e (k : Fin n) : a 0 * d k + a 1 = b 0 * d k + b 1 := by
      simpa only [fit] using congrFun hab k
    have hz : (a 0 - b 0) * (d i - d j) = 0 := by linarith only [e i, e j]
    have h₀ := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hij))
    have h₁ : a 1 = b 1 := by simpa only [h₀, add_right_inj] using e i
    funext k
    fin_cases k <;> assumption
  have value (t : Fin 2 → ℝ) : Cslib.MachineLearning.LeastSquares.rss X y t =
      loss d y (t 0) (t 1) := by
    simp only [Cslib.MachineLearning.LeastSquares.rss_eq_sum, loss, fit, ← sub_sub]
  have minimal (t : Fin 2 → ℝ) : t ∈ Cslib.MachineLearning.LeastSquares.rssMinimizers X y ↔
      ∀ a b, loss d y (t 0) (t 1) ≤ loss d y a b := by
    constructor
    · intro h a b
      simpa [value] using h ![a, b]
    · intro h v
      simpa only [value] using h (v 0) (v 1)
  obtain ⟨t, ht, hu⟩ :=
    (Cslib.MachineLearning.LeastSquares.existsUnique_rssMinimizer_iff_injective X y).2 inj
  refine ⟨(t 0, t 1), (minimal t).1 ht, ?_⟩
  rintro ⟨a, b⟩ h
  have he : ![a, b] = t := hu _ ((minimal _).2 (by simpa using h))
  exact Prod.ext (by simpa using congrFun he 0) (by simpa using congrFun he 1)

/-- **Unique degree-centered representative.**
For a finite simple species graph with decidable adjacency and two species of different degrees,
every no-covariate parameter tuple at locations `L` has exactly one representative in its
two-shift class whose least-squares regression of species effects on degree has zero slope and
intercept. Explicitly, the residual sum of squares at `(0, 0)` is at most that for every real
slope and intercept. Unequal degrees make the minimizing slope and intercept unique.

Sources: Ohlmann et al., arXiv:2103.10433, Supplement S.2.1, Definition 1 and Proposition 2. -/
theorem existsUnique_centered (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hd : ∃ i j, G.degree i ≠ G.degree j) (p : Parameters n L) :
    ∃! q : Parameters n L, (∃ γ δ, q = shift G p γ δ) ∧
      ∀ a b : ℝ, (∑ i, (q.species i) ^ 2) ≤ ∑ i, (q.species i - a * G.degree i - b) ^ 2 := by
  let d (i : Fin n) : ℝ := G.degree i
  obtain ⟨i, j, hij⟩ := hd
  have hd' : d i ≠ d j := by dsimp [d]; exact_mod_cast hij
  obtain ⟨c, hc, hu⟩ := unique_fit d p.species ⟨i, j, hd'⟩
  have convertLoss (γ δ a b : ℝ) : loss d (shift G p γ δ).species a b =
      loss d p.species (a - γ) (b + δ) := by
    apply sum_congr rfl
    intro k _
    dsimp [shift, d]
    ring
  have centered (γ δ : ℝ) :
      (∀ a b : ℝ, (∑ i, ((shift G p γ δ).species i) ^ 2) ≤
        ∑ i, ((shift G p γ δ).species i - a * G.degree i - b) ^ 2) ↔
        ∀ a b, loss d p.species (-γ) δ ≤ loss d p.species a b := by
    have zeroLoss : (∑ i, ((shift G p γ δ).species i) ^ 2) = loss d p.species (-γ) δ := by
      simpa [loss, d] using convertLoss γ δ 0 0
    simp_rw [zeroLoss]
    change (∀ a b, _ ≤ loss d (shift G p γ δ).species a b) ↔ _
    simp_rw [convertLoss]
    constructor
    · intro h a b
      simpa using h (a + γ) (b - δ)
    · exact fun h a b => h (a - γ) (b + δ)
  refine ⟨shift G p (-c.1) c.2, ⟨⟨_, _, rfl⟩, (centered _ _).2 (by simpa using hc)⟩, ?_⟩
  rintro q ⟨⟨γ, δ, rfl⟩, h⟩
  have he : (-γ, δ) = c := hu _ ((centered _ _).1 h)
  have hg : γ = -c.1 := by simpa using congrArg (fun v : ℝ × ℝ => -v.1) he
  have hδ : δ = c.2 := congrArg Prod.snd he
  rw [hg, hδ]

end MetanetworkGibbs
