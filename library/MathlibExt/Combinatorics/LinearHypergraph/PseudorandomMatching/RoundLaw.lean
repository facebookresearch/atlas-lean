/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Counting
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.Coins
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.Round
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.Linarith

/-!
# The law of one nibble round

For a hypergraph `H` on a finite vertex type, the coins of one round are indexed by
`Coin H = {e // e ∈ H} ⊕ V`: each edge is selected with probability `p`, and each vertex `v`
fires its equalising coin with probability `1 - (1 - p) ^ (D - d_H(v))`. The law of the coins is
`roundLaw H p D`, a product of Bernoulli laws.

For a linear hypergraph whose degrees are at most `D`, the equalising coins make the probability
that an edge `e` survives the round, and the probability that it joins the round matching,
independent of the degrees of its vertices:

* `roundLaw_real_survives`: `P(e survives) = (1 - p) * (1 - p) ^ (|e| (D - 1))`;
* `roundLaw_real_roundMatching`: `P(e ∈ round matching) = p * (1 - p) ^ (|e| (D - 1))`.

This is the step of the nibble for the sparsified pseudorandom matching result (Corollary 4.3 of
D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture*, Ann. of Math. 198 (2023), 537–618) that replaces the regularity of the hypergraph.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval Finset
open MathlibExt.Probability.Combinatorics.RandomSubset

namespace MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching

variable {V : Type*} [DecidableEq V]

-- **Coins of a round of the nibble.** For a hypergraph $H$ on a vertex set $V$, the coins of a
-- round are indexed by the disjoint union of $H$ and $V$: one coin for each edge $e \in H$ and one
-- equalising coin for each vertex $v \in V$. An outcome of the round assigns true or false to every
-- coin.
abbrev Coin (H : Finset (Finset V)) : Type _ := {e // e ∈ H} ⊕ V

-- **Coin probabilities of a round.** Edge coins have probability `p`, and the equalising coin of
-- `v` has probability $1 - (1 - p)^{D - d_H(v)}$; both are clamped to $[0, 1]$, which changes
-- nothing when $0 \le p \le 1$ and $d_H(v) \le D$.
noncomputable def coinProb (H : Finset (Finset V)) (p D : ℝ) : Coin H → I
  | .inl _ => Set.projIcc 0 1 zero_le_one p
  | .inr v => Set.projIcc 0 1 zero_le_one (eqProb p (D - degree H v))

-- **Law of a round.** The product law of the coins of a round, `randomSubsetLaw` of
-- `coinProb H p D`.
noncomputable def roundLaw [Fintype V] (H : Finset (Finset V)) (p D : ℝ) :
    Measure (Coin H → Bool) :=
  randomSubsetLaw (coinProb H p D)

instance [Fintype V] (H : Finset (Finset V)) (p D : ℝ) :
    IsProbabilityMeasure (roundLaw H p D) := by
  unfold roundLaw
  infer_instance

-- **Selected edges of an outcome.** For a hypergraph $H$ and an outcome $\omega$ of the coins of a
-- round, the selected edges are the edges $e \in H$ whose coin is true under $\omega$.
def selOf (H : Finset (Finset V)) (ω : Coin H → Bool) : Finset (Finset V) :=
  H.filter fun f => ∃ h : f ∈ H, ω (Sum.inl ⟨f, h⟩) = true

-- **Fired vertices of an outcome.** For a hypergraph $H$ on a finite vertex set $V$ and an outcome
-- $\omega$ of the coins of a round, the fired vertices are the vertices $v \in V$ whose equalising
-- coin is true under $\omega$.
def firedOf [Fintype V] (H : Finset (Finset V)) (ω : Coin H → Bool) : Finset V :=
  univ.filter fun v => ω (Sum.inr v) = true

-- **Coins hitting an edge, other than its own.** For an edge `e`, the coins of the edges `f ≠ e` of
-- `H` meeting `e`, and the equalising coins of the vertices of `e`.
def otherCoins (H : Finset (Finset V)) (e : Finset V) : Finset (Coin H) :=
  ((H.attach.filter fun f => f.1 ≠ e ∧ (f.1 ∩ e).Nonempty).map Function.Embedding.inl) ∪
    e.map Function.Embedding.inr

variable {H : Finset (Finset V)}

theorem coinProb_inl {p D : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (f : {e // e ∈ H}) :
    (coinProb H p D (Sum.inl f) : ℝ) = p := by
  change ((Set.projIcc 0 1 zero_le_one p : I) : ℝ) = p
  rw [Set.projIcc_of_mem _ hp]

theorem coinProb_inr {p D : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {v : V}
    (hv : (degree H v : ℝ) ≤ D) : (coinProb H p D (Sum.inr v) : ℝ) = eqProb p (D - degree H v) := by
  change ((Set.projIcc 0 1 zero_le_one (eqProb p (D - degree H v)) : I) : ℝ) = _
  rw [Set.projIcc_of_mem _ (eqProb_mem_Icc hp.1 hp.2 (by linarith))]

theorem mem_selOf {ω : Coin H → Bool} {f : Finset V} :
    f ∈ selOf H ω ↔ ∃ h : f ∈ H, ω (Sum.inl ⟨f, h⟩) = true := by
  rw [selOf, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

theorem selOf_subset (ω : Coin H → Bool) : selOf H ω ⊆ H :=
  filter_subset _ _

omit [DecidableEq V] in
theorem mem_firedOf [Fintype V] {ω : Coin H → Bool} {v : V} :
    v ∈ firedOf H ω ↔ ω (Sum.inr v) = true := by
  rw [firedOf, mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ v, h⟩⟩

theorem mem_otherCoins_inl {e : Finset V} {f : {e // e ∈ H}} :
    (Sum.inl f : Coin H) ∈ otherCoins H e ↔ f.1 ≠ e ∧ (f.1 ∩ e).Nonempty := by
  simp [otherCoins]

theorem mem_otherCoins_inr {e : Finset V} {u : V} :
    (Sum.inr u : Coin H) ∈ otherCoins H e ↔ u ∈ e := by
  simp [otherCoins]

theorem inl_notMem_otherCoins {e : Finset V} (he : e ∈ H) :
    (Sum.inl ⟨e, he⟩ : Coin H) ∉ otherCoins H e := fun h =>
  (mem_otherCoins_inl.1 h).1 rfl

/-- **The matching event.** An edge `e ∈ H` joins the round matching exactly when its own coin
is `true` and every other coin hitting it is `false`. -/
private theorem setOf_mem_roundMatching [Fintype V] {e : Finset V} (he : e ∈ H) :
    {ω : Coin H → Bool | e ∈ roundMatching (selOf H ω) (firedOf H ω)} =
      containsEvent {(Sum.inl ⟨e, he⟩ : Coin H)} ∩ avoidEvent (otherCoins H e) := by
  ext ω
  simp only [Set.mem_inter_iff, containsEvent, avoidEvent, Set.mem_ofPred_eq, mem_singleton,
    forall_eq]
  constructor
  · intro h
    obtain ⟨hsel, hconf⟩ := mem_filter.1 h
    rw [conflicts_eq_zero_iff] at hconf
    refine ⟨(mem_selOf.1 hsel).2, fun c hc => ?_⟩
    cases c with
    | inl f =>
      rw [mem_otherCoins_inl] at hc
      by_contra hω
      have hf : f.1 ∈ selOf H ω := mem_selOf.2 ⟨f.2, by simpa using hω⟩
      exact (not_disjoint_iff_nonempty_inter.2 hc.2) (hconf.1 f.1 hf hc.1)
    | inr u =>
      rw [mem_otherCoins_inr] at hc
      by_contra hω
      exact disjoint_left.1 hconf.2 (mem_firedOf.2 (by simpa using hω)) hc
  · rintro ⟨h1, h2⟩
    refine mem_filter.2 ⟨mem_selOf.2 ⟨he, h1⟩, conflicts_eq_zero_iff.2 ⟨fun f hf hne => ?_, ?_⟩⟩
    · obtain ⟨hfH, hω⟩ := mem_selOf.1 hf
      by_contra hd
      have := h2 (Sum.inl ⟨f, hfH⟩)
        (mem_otherCoins_inl.2 ⟨hne, not_disjoint_iff_nonempty_inter.1 hd⟩)
      rw [hω] at this
      exact Bool.noConfusion this
    · rw [disjoint_left]
      intro u hu hue
      have := h2 _ (mem_otherCoins_inr.2 hue)
      rw [mem_firedOf.1 hu] at this
      exact Bool.noConfusion this

-- **The survival event.** A nonempty edge `e ∈ H` survives the round exactly when its own coin and
-- every other coin hitting it are `false`.
theorem setOf_mem_survivors [Fintype V] {e : Finset V} (he : e ∈ H) (hne : e.Nonempty) :
    {ω : Coin H → Bool | e ∈ survivors H (selOf H ω) (firedOf H ω)} =
      avoidEvent (insert (Sum.inl ⟨e, he⟩) (otherCoins H e)) := by
  ext ω
  simp only [avoidEvent, Set.mem_ofPred_eq, mem_insert, forall_eq_or_imp]
  rw [mem_survivors_iff, hits_eq_zero_iff]
  constructor
  · rintro ⟨-, hS, hQ⟩
    refine ⟨?_, fun c hc => ?_⟩
    · by_contra hω
      have hd := hS e (mem_selOf.2 ⟨he, by simpa using hω⟩)
      rw [disjoint_self_iff_empty] at hd
      exact hne.ne_empty hd
    · cases c with
      | inl f =>
        rw [mem_otherCoins_inl] at hc
        by_contra hω
        have hf : f.1 ∈ selOf H ω := mem_selOf.2 ⟨f.2, by simpa using hω⟩
        exact (not_disjoint_iff_nonempty_inter.2 hc.2) (hS f.1 hf)
      | inr u =>
        rw [mem_otherCoins_inr] at hc
        by_contra hω
        exact disjoint_left.1 hQ (mem_firedOf.2 (by simpa using hω)) hc
  · rintro ⟨h1, h2⟩
    refine ⟨he, fun f hf => ?_, ?_⟩
    · obtain ⟨hfH, hω⟩ := mem_selOf.1 hf
      by_contra hd
      by_cases hfe : f = e
      · subst hfe
        rw [hω] at h1
        exact Bool.noConfusion h1
      · have := h2 (Sum.inl ⟨f, hfH⟩)
          (mem_otherCoins_inl.2 ⟨hfe, not_disjoint_iff_nonempty_inter.1 hd⟩)
        rw [hω] at this
        exact Bool.noConfusion this
    · rw [disjoint_left]
      intro u hu hue
      have := h2 _ (mem_otherCoins_inr.2 hue)
      rw [mem_firedOf.1 hu] at this
      exact Bool.noConfusion this

omit [DecidableEq V] in
theorem card_attach_filter (P : Finset V → Prop) [DecidablePred P] :
    (H.attach.filter fun f => P f.1).card = (H.filter P).card := by
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp [and_comm]

theorem one_le_degree {e : Finset V} (he : e ∈ H) {u : V} (hu : u ∈ e) : 1 ≤ degree H u :=
  card_pos.2 ⟨e, mem_filter.2 ⟨he, hu⟩⟩

-- **Exponent bookkeeping.** For $0 \le p < 1$ and natural numbers $d_u \ge 1$, $(1 - p)^{\sum_{u
-- \in s} (d_u - 1)} \prod_{u \in s} \bigl(1 - \mathrm{eqProb}(p, D - d_u)\bigr) = (1 - p)^{|s| (D -
-- 1)}$.
theorem pow_sum_mul_prod_eqProb {ι : Type*} (s : Finset ι) (d : ι → ℕ) (hd : ∀ u ∈ s, 1 ≤ d u)
    {p : ℝ} (D : ℝ) (hp1 : p < 1) :
    (1 - p) ^ (∑ u ∈ s, (d u - 1)) * ∏ u ∈ s, (1 - eqProb p (D - d u)) =
      (1 - p) ^ ((s.card : ℝ) * (D - 1)) := by
  have hpos : 0 < 1 - p := by linarith
  rw [← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  have hfac : ∀ u ∈ s, (1 - p) ^ (d u - 1) * (1 - eqProb p (D - d u)) = (1 - p) ^ (D - 1) :=
    fun u hu => by
      rw [one_sub_eqProb, ← Real.rpow_natCast, ← Real.rpow_add hpos, Nat.cast_sub (hd u hu),
        Nat.cast_one]
      congr 1
      ring
  rw [prod_congr rfl hfac, prod_const, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
    mul_comm (D - 1)]

/-- Product of the probabilities that the other coins hitting `e` stay `false`, for a linear
hypergraph with degrees at most `D`: $(1 - p)^{|e| (D - 1)}$. -/
private theorem prod_otherCoins (hH : IsLinear H) {e : Finset V} (he : e ∈ H) {p D : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hp1 : p < 1) (hD : ∀ v, (degree H v : ℝ) ≤ D) :
    ∏ c ∈ otherCoins H e, (1 - (coinProb H p D c : ℝ)) = (1 - p) ^ ((e.card : ℝ) * (D - 1)) := by
  have hdisj : Disjoint
      ((H.attach.filter fun f => f.1 ≠ e ∧ (f.1 ∩ e).Nonempty).map
        (Function.Embedding.inl : {e // e ∈ H} ↪ Coin H))
      (e.map (Function.Embedding.inr : V ↪ Coin H)) := by
    rw [disjoint_left]
    intro c hc1 hc2
    obtain ⟨f, -, rfl⟩ := mem_map.1 hc1
    obtain ⟨u, -, hu⟩ := mem_map.1 hc2
    simp at hu
  rw [otherCoins, prod_union hdisj, prod_map, prod_map]
  simp only [Function.Embedding.inl_apply, Function.Embedding.inr_apply, coinProb_inl hp,
    coinProb_inr hp (hD _)]
  rw [prod_const, card_attach_filter (fun f => f ≠ e ∧ (f ∩ e).Nonempty),
    hH.card_filter_ne_inter_nonempty he]
  exact pow_sum_mul_prod_eqProb e (degree H) (fun u hu => one_le_degree he hu) D hp1

-- **Probability that an edge joins the round matching.** For a linear hypergraph `H` with all
-- degrees at most `D`, an edge `e ∈ H` and $0 \le p < 1$, $P(e \in \mathrm{roundMatching}) = p (1 -
-- p)^{|e| (D - 1)}$, whatever the degrees of the vertices of `e`.
theorem roundLaw_real_roundMatching [Fintype V] (hH : IsLinear H) {e : Finset V} (he : e ∈ H)
    {p D : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hD : ∀ v, (degree H v : ℝ) ≤ D) :
    (roundLaw H p D).real {ω | e ∈ roundMatching (selOf H ω) (firedOf H ω)} =
      p * (1 - p) ^ ((e.card : ℝ) * (D - 1)) := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1.le⟩
  rw [setOf_mem_roundMatching he, roundLaw,
    randomSubsetLaw_real_containsEvent_inter_avoidEvent _
      (disjoint_singleton_left.2 (inl_notMem_otherCoins he)),
    prod_singleton, coinProb_inl hp, prod_otherCoins hH he hp hp1 hD]

-- **Probability that an edge survives the round.** For a linear hypergraph `H` with all degrees at
-- most `D`, a nonempty edge `e ∈ H` and $0 \le p < 1$, $P(e \text{ survives}) = (1 - p)(1 - p)^{|e|
-- (D - 1)}$, whatever the degrees of the vertices of `e`.
theorem roundLaw_real_survives [Fintype V] (hH : IsLinear H) {e : Finset V} (he : e ∈ H)
    (hne : e.Nonempty) {p D : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) (hD : ∀ v, (degree H v : ℝ) ≤ D) :
    (roundLaw H p D).real {ω | e ∈ survivors H (selOf H ω) (firedOf H ω)} =
      (1 - p) * (1 - p) ^ ((e.card : ℝ) * (D - 1)) := by
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1.le⟩
  rw [setOf_mem_survivors he hne, roundLaw, randomSubsetLaw_real_avoidEvent,
    prod_insert (inl_notMem_otherCoins he), coinProb_inl hp, prod_otherCoins hH he hp hp1 hD]

end MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching
