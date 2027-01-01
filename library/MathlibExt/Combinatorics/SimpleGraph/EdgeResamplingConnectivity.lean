/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RandomGraphConnectivity
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Bernoulli
import MathlibExt.Probability.Combinatorics.FairRandomSubset
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Connectivity under edge resampling

Observe $G(n,p)$ twice. Independently for each possible edge, retain its original
bit or replace it with a fresh Bernoulli bit of the same density. Both marginal
graphs have the independent-edge law. A given edge is absent in both with
probability $b=(1-p)(1-\varepsilon p)$, where $\varepsilon$ is the refresh rate.

For a marked set of $k$ vertices, inspect only its edges to the complement.
Different marked vertices then see disjoint blocks of edges. The chance that
one vertex is exterior-isolated in either snapshot is $2(1-p)^{n-k}-b^{n-k}$;
in both it is $b^{n-k}$. Requiring the internal edges to be absent in both
snapshots gives a matching lower bound on each fixed binomial moment. An
alternating sieve gives the point probabilities, including the joint void
probability for isolates. The single-graph connectivity theorem transfers that
void limit to the event that both graphs are connected.

At $p=(\log n+c)/n$ and $\varepsilon\log n\to t$, the probability of joint
connectivity tends to $\exp[-e^{-c}(2-e^{-t})]$. No refresh, finite critical
refresh and fast refresh give different dependence between the two connectivity
indicators. This is not a monotone graph process or a hitting-time statement.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, §1.1, p. 10,
for the independent-edge model, and §4.1, proof of Theorem 4.1, p. 73, for
one-snapshot connectivity. The mixed isolation law and noise profile are derived here.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Topology unitInterval
open scoped ENNReal
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Probability.Combinatorics.RandomSubset
open MathlibExt.Combinatorics.SimpleGraph.RandomGraphIsolatedVertices
open MathlibExt.Combinatorics.SimpleGraph.RandomGraphConnectivityWanted
namespace MathlibExt.Combinatorics.EdgeResamplingConnectivity
variable {n : ℕ}

private abbrev B := Bool × Bool × Bool

private abbrev Ω (n : ℕ) := Pair n → B

private abbrev V (n : ℕ) := Finset (Fin n)

private abbrev coin (p : I) := bernoulliMeasure true false p

private abbrev one (p e : I) := (coin e).prod ((coin p).prod (coin p))

/-- **Independent edge refreshes.** Each possible edge gets three independent
bits: a refresh flag, its original bit, and an independent replacement bit.

Source: derived here from Frieze–Karoński's single-snapshot model,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
@[expose] public def law (n : ℕ) (p e : I) : Measure (Pair n → Bool × Bool × Bool) :=
  Measure.pi fun _ : Pair n ↦ (bernoulliMeasure true false e).prod
    ((bernoulliMeasure true false p).prod (bernoulliMeasure true false p))

/-- **The refresh law is a probability measure.** The product has total mass one,
including the empty product when there are no possible edges.

Source: product construction for Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public instance probability_law (p e : I) : IsProbabilityMeasure (law n p e) := by
  unfold law
  infer_instance

/-- **Read either snapshot.** The refreshed graph retains the original bit when
the refresh flag is false; otherwise it uses the independent replacement.

Source: coupling derived here for the model of Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
@[expose] public def snapshot (after : Bool) (w : Pair n → Bool × Bool × Bool) (i : Pair n) :=
  if after && (w i).1 then (w i).2.2 else (w i).2.1

private def readBit (s : Bool) (z : B) := if s && z.1 then z.2.2 else z.2.1

private def yes (s : Bool) (A : Finset (Pair n)) (w : Ω n) := ∀ i ∈ A, snapshot s w i = false

private abbrev Q (p : I) := 1 - (p : ℝ)

private abbrev D (p e : I) := (1 - (p : ℝ)) * (1 - (e : ℝ) * (p : ℝ))

private lemma expand (p e : I) (f : B → ℝ) : (∫ z, f z ∂one p e)=
    (e : ℝ) * ((p : ℝ) * ((p : ℝ) * f (true, true, true) + Q p * f (true, true, false)) + Q p *
        ((p : ℝ) * f (true, false, true) + Q p * f (true, false, false)))+
    Q e * ((p : ℝ) * ((p : ℝ) * f (false, true, true) + Q p * f (false, true, false)) + Q p *
        ((p : ℝ) * f (false, false, true) + Q p * f (false, false, false))) := by
  rw [integral_prod _ Integrable.of_finite]
  simp_rw [integral_prod _ Integrable.of_finite]
  simp only [integral_bernoulliMeasure, smul_eq_mul]

private lemma read_map (p e : I) (s : Bool) : (one p e).map (readBit s) = coin p := by
  apply Measure.ext_of_singleton
  intro b
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [Measure.map_apply (Measurable.of_discrete : Measurable (readBit s))
    (measurableSet_singleton _)]
  change (one p e).real _ = (coin p).real _
  rw [← integral_indicator_one (μ := one p e) (Set.toFinite _).measurableSet,
    ← integral_indicator_one (μ := coin p) (Set.toFinite _).measurableSet, expand,
    integral_bernoulliMeasure]
  cases s <;> cases b <;> simp [readBit, Q, smul_eq_mul] <;> ring

/-- **The two marginals are ordinary independent-edge graphs.** The copy may be
correlated with the original graph but still has independent Bernoulli edges.

Source: derived here for Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem snapshot_law (n : ℕ) (p e : I) (s : Bool) :
    (law n p e).map (snapshot s) = randomSubsetLaw (fun _ : Pair n ↦ p) := by
  change (Measure.pi (fun _ : Pair n ↦ one p e)).map (fun w i ↦ readBit s (w i)) = _
  have hm : ∀ _i : Pair n, AEMeasurable (readBit s) (one p e) :=
      fun _ ↦ Measurable.of_discrete.aemeasurable
  have : SigmaFinite ((one p e).map (readBit s)) := by
    rw [read_map]
    infer_instance
  rw [Measure.pi_map_pi hm]
  simp_rw [read_map]
  rfl

private lemma snapshot_prob (p e : I) (s : Bool) (A : Set (Pair n → Bool)) :
    (law n p e).real (snapshot s ⁻¹' A) = (randomSubsetLaw (fun _ : Pair n ↦ p)).real A := by
  rw [← snapshot_law n p e s]
  simp only [measureReal_def, Measure.map_apply (Measurable.of_discrete : Measurable (snapshot (n :=
    n) s)) (Set.toFinite A).measurableSet]

private def cell (a b : Prop) := {z : B | (a → readBit false z = false) ∧ (b → readBit true z =
    false)}

private lemma cell_prob (p e : I) (a b : Prop) [Decidable a] [Decidable b] :
    (one p e).real (cell a b) = if a ∧ b then D p e else if a ∨ b then Q p else 1 := by
  rw [← integral_indicator_one (Set.toFinite _).measurableSet, expand]
  by_cases h : a <;> by_cases k : b <;> simp [cell, h, k, readBit, Q, D] <;> ring

private lemma rect (p e : I) (A C : Finset (Pair n)) :
    (law n p e).real {w | yes false A w ∧ yes true C w} = ∏ i :
    Pair n, if i ∈ A ∩ C then D p e else if i ∈ A∪C then Q p else 1 := by
  have eq : {w : Ω n | yes false A w ∧ yes true C w} = Set.univ.pi (fun i ↦
      cell (i ∈ A) (i ∈ C)) := by
    ext w
    simp [yes, cell, snapshot, readBit, forall_and]
  rw [eq, measureReal_def, law, Measure.pi_pi, ENNReal.toReal_prod]
  simp only [← measureReal_def]
  simp_rw [cell_prob]
  simp only [mem_inter, mem_union]

private def touch (A : V n) := univ.filter (fun i : Pair n ↦ ∃ v ∈ A, v ∈ i.val)

private def Isol (s : Bool) (w : Ω n) (v : Fin n) := ∀ y, ¬ (pairGraph (snapshot s w)).Adj v y

private lemma forall_iso (s : Bool) (A : V n) (w : Ω n) :
    (∀ v ∈ A, Isol s w v) ↔ yes s (touch A) w := by
  have eq (v : Fin n) : Isol s w v ↔ ∀ i ∈ pairsAt v, snapshot s w i = false :=
      Set.ext_iff.mp (setOf_isolated_eq_avoidEvent v) _
  simp only [eq, yes, touch, mem_filter, mem_univ, true_and, pairsAt]
  constructor
  · intro h i ⟨v, hv, he⟩
    exact h v hv i (by simpa using he)
  · intro h v hv i he
    exact h i ⟨v, hv, by simpa using he⟩

/-- **Exact joint isolation of two prescribed sets.** Each edge meeting both
sets must be absent in both copies; one meeting just one set has only one
absence constraint. The vertex sets may overlap.

Source: derived here for Frieze–Karoński's
[§1.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem joint_isolation (p e : I) (A C : Finset (Fin n)) :
    (law n p e).real {w | (∀ v ∈ A, ∀ y, ¬ (pairGraph (snapshot false w)).Adj v y) ∧
      (∀ v ∈ C, ∀ y, ¬ (pairGraph (snapshot true w)).Adj v y)} =
      ∏ i : Pair n,
        let a := ∃ v ∈ A, v ∈ i.val
        let b := ∃ v ∈ C, v ∈ i.val
        if a ∧ b then (1 - (p : ℝ)) * (1 - (e : ℝ) * (p : ℝ))
        else if a ∨ b then 1 - (p : ℝ) else 1 := by
  change (law n p e).real {w | (∀ v ∈ A, Isol false w v) ∧ (∀ v ∈ C, Isol true w v)} = _
  simp_rw [forall_iso]
  rw [rect]
  simp [touch]

private def localOn (A : Finset (Pair n)) (E : Set (Ω n)) := ∀ x y :
    Ω n, (∀ i ∈ A, x i = y i) → (x ∈ E ↔ y ∈ E)

-- Disjoint edge supports make events independent, not merely pairwise uncorrelated.
private lemma independent {A C : Finset (Pair n)} (d : Disjoint A C) {E F : Set (Ω n)}
    (he : localOn A E) (hf : localOn C F) (p e : I) :
    (law n p e).real (E ∩ F) = (law n p e).real E * (law n p e).real F := by
  classical
  let restrict (A : Finset (Pair n)) (w : Ω n) (i : A) := w i.val
  let fill (A : Finset (Pair n)) (v : A → B) (i : Pair n) : B := if h :
      i ∈ A then v ⟨i, h⟩ else default
  have pre (A : Finset (Pair n)) (E : Set (Ω n)) (h : localOn A E) :
      E = restrict A ⁻¹' (fill A ⁻¹' E) := by
    ext w
    apply h
    intro i hi
    simp [fill, restrict, hi]
  have ii : iIndepFun (fun i (w : Ω n) ↦ w i) (law n p e) :=
      iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ measurable_id.aemeasurable)
  have h := ii.indepFun_finset A C d (fun _ ↦ Measurable.of_discrete)
  have mul := h.measure_inter_preimage_eq_mul (fill A ⁻¹' E) (fill C ⁻¹' F)
      (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
  change law n p e ((restrict A ⁻¹' _) ∩ (restrict C ⁻¹' _)) = law n p e (restrict A ⁻¹' _) *
      law n p e (restrict C ⁻¹' _) at mul
  rw [← pre A E he, ← pre C F hf] at mul
  exact (congrArg ENNReal.toReal mul).trans ENNReal.toReal_mul

private def both (s : Bool) (a b : Prop) := if s then a ∧ b else a ∨ b

private def quiet (s : Bool) (A : Finset (Pair n)) :=
    {w : Ω n | both s (yes false A w) (yes true A w)}

private lemma quiet_local (s) (A : Finset (Pair n)) : localOn A (quiet s A) := by
  intro x y h
  have eq (j : Bool) : yes j A x ↔ yes j A y := by
    unfold yes
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    simp only [snapshot, h i hi]
  change both s _ _ ↔ both s _ _
  rw [eq false, eq true]

private def extMass (s : Bool) (p e : I) (m : ℕ) := if s then D p e ^ m else 2 * Q p ^ m - D p e ^ m

private lemma quiet_prob (s : Bool) (p e : I) (A : Finset (Pair n)) :
    (law n p e).real (quiet s A) = extMass s p e A.card := by
  let L := {w : Ω n | yes false A w}
  let R := {w : Ω n | yes true A w}
  have z : (law n p e).real (L ∩ R) = (D p e) ^ A.card := by
    rw [show L ∩ R = {w | yes false A w ∧ yes true A w} from rfl, rect]
    simp (config := {contextual := true}) [prod_ite_mem]
  have l : (law n p e).real L = Q p ^ A.card := by
    have h := rect p e A ∅
    simpa [L, yes, prod_ite_mem] using h
  have r : (law n p e).real R = Q p ^ A.card := by
    have h := rect p e ∅ A
    simpa [R, yes, prod_ite_mem] using h
  cases s with
  | false =>
    change (law n p e).real (L∪R) = _
    have u := measureReal_union_add_inter (μ := law n p e) (s := L) (Set.toFinite R).measurableSet
    rw [l, r, z] at u
    unfold extMass
    dsimp
    linarith
  | true =>
    exact z

private def block (S : V n) (v : Fin n) := pairsAt v \ pairsIn S

private def outside (S T : V n) (s : Bool) := {w : Ω n | ∀ v ∈ T, w ∈ quiet s (block S v)}

private def supportE (S T : V n) := T.biUnion (block S)

private lemma out_local (S T : V n) (s : Bool) : localOn (supportE S T) (outside S T s) := by
  intro x y eq
  apply forall_congr'
  intro v
  apply forall_congr'
  intro h
  apply quiet_local
  intro i hi
  exact eq i (mem_biUnion.mpr ⟨v, h, hi⟩)

private lemma blocks_disj {S : V n} {u v : Fin n} (a : u ∈ S) (b : v ∈ S) (ne : u ≠ v) :
    Disjoint (block S u) (block S v) := by
  rw [Finset.disjoint_left]
  intro i hu hv
  obtain ⟨iu, no⟩ := mem_sdiff.mp hu
  have iv := (mem_sdiff.mp hv).1
  have hu' : u ∈ i.val := (mem_filter.mp iu).2
  have hv' : v ∈ i.val := (mem_filter.mp iv).2
  have eq : ({u, v} : V n) = i.val := eq_of_subset_of_card_le
    (by simpa [insert_subset_iff] using And.intro hu' hv') (by rw [i.2, card_pair ne])
  apply no
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  rw [← eq]
  simpa [insert_subset_iff] using And.intro a b

private lemma block_card {S : V n} {v : Fin n} (vS : v ∈ S) : (block S v).card = n - S.card := by
  let f (u : Fin n) (hu : u ∈ Sᶜ) : Pair n := ⟨{v, u}, card_pair (fun e ↦ mem_compl.mp hu (e ▸ vS))⟩
  have h : Sᶜ.card = (block S v).card := by
    apply card_bij f
    · intro u hu
      apply Finset.mem_sdiff.mpr
      constructor
      · simp [pairsAt, f]
      · simp [pairsIn, f, insert_subset_iff, vS, mem_compl.mp hu]
    · intro a ha b hb eq
      have ea : a ∈ (f b hb).val := eq ▸ (by simp [f] : a ∈ (f a ha).val)
      change a ∈ ({v, b} : V n) at ea
      rcases mem_insert.mp ea with rfl | h
      · exact (mem_compl.mp ha vS).elim
      · exact mem_singleton.mp h
    · intro i hi
      obtain ⟨iv, no⟩ := mem_sdiff.mp hi
      have vi := (mem_filter.mp iv).2
      obtain ⟨a, b, ne, eq⟩ := card_eq_two.mp i.2
      rw [eq, mem_insert, mem_singleton] at vi
      rcases vi with rfl | rfl
      · have out : b ∉ S := fun hb ↦ no (by simp [pairsIn, eq, insert_subset_iff, vS, hb])
        exact ⟨b, mem_compl.mpr out, Subtype.ext eq.symm⟩
      · have out : a ∉ S := fun ha ↦ no (by simp [pairsIn, eq, insert_subset_iff, vS, ha])
        exact ⟨a, mem_compl.mpr out, Subtype.ext (by rw [eq]; exact pair_comm ..)⟩
  simpa [card_compl] using h.symm

-- Different marked vertices see disjoint exterior blocks.
private lemma outside_prob (p e : I) (S T : V n) (sub : T ⊆ S) (s : Bool) :
    (law n p e).real (outside S T s) = (extMass s p e (n - S.card)) ^ T.card := by
  induction T using Finset.induction_on with
  | empty =>
    simp [outside]
  | @insert a T ha ih =>
    have aS := sub (mem_insert_self ..)
    have ts : T ⊆ S := fun _ h ↦ sub (mem_insert_of_mem h)
    have dis : Disjoint (block S a) (supportE S T) := by
      rw [Finset.disjoint_left]
      intro i hi hj
      obtain ⟨v, hv, h⟩ := mem_biUnion.mp hj
      exact Finset.disjoint_left.mp (blocks_disj aS (ts hv) (fun eq ↦ ha (eq ▸ hv))) hi h
    have eq : outside S (insert a T) s = quiet s (block S a) ∩ outside S T s := by
      ext
      simp [outside]
    rw [eq, independent dis (quiet_local s (block S a)) (out_local S T s), quiet_prob,
      block_card aS, ih ts, card_insert_of_notMem ha, pow_succ']

/-- **Vertices isolated in either snapshot, or in both.** With `common = false`
use the union, counting a vertex only once; with `common = true` use the intersection.

Source: derived here for Frieze–Karoński's
[§1.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
@[expose] public def isolatedLabels (common : Bool) (w : Pair n → Bool × Bool × Bool) :
    Finset (Fin n) :=
  univ.filter fun v ↦
    let A := ∀ i ∈ pairsAt v, snapshot false w i = false
    let B := ∀ i ∈ pairsAt v, snapshot true w i = false
    if common then A ∧ B else A ∨ B

private lemma member (s : Bool) (w : Ω n) (v) :
    v ∈ isolatedLabels s w ↔ both s (yes false (pairsAt v) w) (yes true (pairsAt v) w) := by
  cases s <;> simp [isolatedLabels, both, yes]

/-- **The counted labels are actual graph isolates.** The flag selects the logical
intersection or union of the two isolation events at the same named vertex.

Source: derived here for Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem isolatedLabels_spec (common : Bool) (w : Pair n → Bool × Bool × Bool) (v : Fin n) :
    let A := ∀ y, ¬ (pairGraph (snapshot false w)).Adj v y
    let B := ∀ y, ¬ (pairGraph (snapshot true w)).Adj v y
    v ∈ isolatedLabels common w ↔ if common then A ∧ B else A ∨ B := by
  have hv (s : Bool) : yes s (pairsAt v) w ↔ Isol s w v :=
    (Set.ext_iff.mp (setOf_isolated_eq_avoidEvent v) _).symm
  cases common <;> simp only [member, both, hv] <;> rfl

private lemma orderBoth (s : Bool) {a b a' b' : Prop} (ha : a → a') (hb : b → b') :
    both s a b → both s a' b' := by
  cases s <;> simp [both] <;> tauto

-- Ignoring the internal pairs gives an upper bound; clearing them in both
-- copies gives the lower bound without changing the exterior probabilities.
private lemma sandwich (p e : I) (S : V n) (s : Bool) :
    (D p e) ^ S.card.choose 2 * (extMass s p e (n - S.card)) ^ S.card ≤
        (law n p e).real {w | S ⊆ isolatedLabels s w} ∧
    (law n p e).real {w | S ⊆ isolatedLabels s w} ≤ (extMass s p e (n - S.card)) ^ S.card := by
  let inner := quiet true (pairsIn S)
  let out := outside S S s
  have dis : Disjoint (pairsIn S) (supportE S S) := by
    rw [Finset.disjoint_left]
    intro i h hj
    obtain ⟨v, _, hv⟩ := mem_biUnion.mp hj
    exact (mem_sdiff.mp hv).2 h
  have prob := independent dis (quiet_local true (pairsIn S)) (out_local S S s) p e
  rw [quiet_prob, extMass, card_pairsIn, outside_prob p e S S (Subset.rfl) s] at prob
  have upper : {w : Ω n | S ⊆ isolatedLabels s w} ⊆ out := by
    intro w hw v hv
    exact orderBoth s (fun h i hi ↦ h _ (mem_sdiff.mp hi).1) (fun h i hi ↦
        h _ (mem_sdiff.mp hi).1) ((member _ _ _).mp (hw hv))
  have lower : inner ∩ out ⊆ {w : Ω n | S ⊆ isolatedLabels s w} := by
    intro w ⟨a, b⟩ v hv
    have build (j : Bool) (ins : yes j (pairsIn S) w) (ext : yes j (block S v) w) :
        yes j (pairsAt v) w := by
      intro i hi
      by_cases hj : i ∈ pairsIn S
      · exact ins i hj
      · exact ext i (mem_sdiff.mpr ⟨hi, hj⟩)
    exact (member ..).mpr (orderBoth s (build false a.1) (build true a.2) (b v hv))
  exact ⟨prob ▸ measureReal_mono lower,
      by rw [← outside_prob p e S S (Subset.rfl) s]; exact measureReal_mono upper⟩

private def moment (n : ℕ) (p e : I) (s : Bool) (k : ℕ) :=
    ∫ w, ((isolatedLabels s w).card.choose k : ℝ) ∂law n p e

private lemma moment_bounds (n : ℕ) (p e : I) (s : Bool) (k : ℕ) :
    D p e ^ (k.choose 2) * ((n.choose k : ℝ) * extMass s p e (n - k) ^ k) ≤ moment n p e s k ∧
        moment n p e s k ≤ (n.choose k : ℝ) * extMass s p e (n - k) ^ k := by
  classical
  let K := (univ : V n).powersetCard k
  have count (w : Ω n) : ((isolatedLabels s w).card.choose k : ℝ) = ∑ A ∈ K,
      ({w : Ω n | A ⊆ isolatedLabels s w} : Set _).indicator 1 w := by
    have cert : K.filter (· ⊆ isolatedLabels s w) = (isolatedLabels s w).powersetCard k := by
      ext
      simp [K, and_comm]
    simp [Set.indicator_apply, cert]
  unfold moment
  simp_rw [count, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
    integral_indicator_one (Set.toFinite _).measurableSet]
  let prob (A : V n) := (law n p e).real {w | A ⊆ isolatedLabels s w}
  let u := extMass s p e (n - k) ^ k
  let b := D p e ^ (k.choose 2)
  have h (A : V n) (ha : A ∈ K) : b * u ≤ prob A ∧ prob A ≤ u := by
    have v := sandwich p e A s
    rw [(mem_powersetCard.mp ha).2] at v
    exact v
  have lo := sum_le_sum (s := K) (fun A hA ↦ (h A hA).1)
  have hi := sum_le_sum (s := K) (fun A hA ↦ (h A hA).2)
  simp only [sum_const, nsmul_eq_mul, K, card_powersetCard, card_univ, Fintype.card_fin] at lo hi
  change b * ((n.choose k : ℝ) * u) ≤ _ ∧ _ ≤ (n.choose k : ℝ) * u
  exact ⟨(by linarith only [lo] : b * ((n.choose k : ℝ) * u) ≤ ∑ A ∈ K, prob A), hi⟩

/-- **Finite bounds on isolate binomial moments.** For a marked $k$-set, first
ignore edges between its vertices. The exterior isolation events then use
disjoint edge blocks, with success probability $v$ per vertex. Restoring the
internal edges costs at most a factor $b^{\binom{k}{2}}$, where $b$ is the
chance that one edge is absent in both snapshots. At $k=1$ the bounds coincide.

Source: the two-snapshot bounds are derived here from the independent edges of
Frieze–Karoński, [§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem isolate_moment_bounds (n : ℕ) (p e : I) (common : Bool) (k : ℕ) :
    let m := n - k
    let b := (1 - (p : ℝ)) * (1 - (e : ℝ) * (p : ℝ))
    let v := if common then b ^ m else 2 * (1 - (p : ℝ)) ^ m - b ^ m
    let U := (n.choose k : ℝ) * v ^ k
    let mean := ∫ w, ((isolatedLabels common w).card.choose k : ℝ) ∂law n p e
    b ^ (k.choose 2) * U ≤ mean ∧ mean ≤ U := moment_bounds n p e common k

private def rate (s : Bool) (c θ : ℝ) := if s then Real.exp (-c) * θ else Real.exp (-c) * (2 - θ)

private lemma pzero {p : ℕ → I} {c : ℝ} (h : Tendsto (fun n : ℕ ↦ n *
    (p n : ℝ) - Real.log n) atTop (𝓝 c)) : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) := by
  have a := h.mul tendsto_one_div_atTop_nhds_zero_nat
  have b := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have z := a.add b
  simp only [mul_zero, add_zero] at z
  apply z.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change ((n : ℝ) * (p n : ℝ) - Real.log n) * (1 / n) + Real.log n / n = _
  field_simp
  ring

private lemma mass_limit {p e : ℕ → I} {c θ : ℝ} (h : Tendsto (fun n : ℕ ↦ n *
    (p n : ℝ) - Real.log n) atTop (𝓝 c))
    (u : Tendsto (fun n ↦ (1 - (e n : ℝ) * (p n : ℝ)) ^ n) atTop (𝓝 θ)) (s : Bool) (k : ℕ) :
        Tendsto (fun n ↦ moment n (p n) (e n) s k) atTop (𝓝 (rate s c θ ^ k / k.factorial)) := by
  let a (n : ℕ) := Q (p n)
  let b (n : ℕ) := 1 - (e n : ℝ) * (p n : ℝ)
  have b0 : Tendsto (fun n ↦ (e n : ℝ) * (p n : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ mul_nonneg (e n).2.1 (p n).2.1)
      (fun n ↦ mul_le_of_le_one_left (p n).2.1 (e n).2.2) (pzero h)
  have a1 : Tendsto a atTop (𝓝 1) := by
    simpa [a] using (tendsto_const_nhds (x := (1 : ℝ))).sub (pzero h)
  have b1 : Tendsto b atTop (𝓝 1) := by
    simpa [b] using (tendsto_const_nhds (x := (1 : ℝ))).sub b0
  have v := (tendsto_mul_one_sub_pow c (fun n ↦ (p n : ℝ)) h).mul a1
  have full : Tendsto (fun n : ℕ ↦ (n : ℝ) * a n ^ n) atTop (𝓝 (Real.exp (-c))) := by
    rw [mul_one] at v
    apply v.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    change (n : ℝ) * a n ^ (n - 1) * a n = _
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
  have left : Tendsto (fun n : ℕ ↦ (n : ℝ) * a n ^ (n - k)) atTop (𝓝 (Real.exp (-c))) := by
    have z := full.div (a1.pow k) (by simp)
    simp only [one_pow, div_one] at z
    apply z.congr'
    filter_upwards [eventually_ge_atTop k, a1.eventually_ne one_ne_zero] with n hn ne
    change (n : ℝ) * a n ^ n / a n ^ k = _
    rw [pow_sub₀ _ ne hn]
    ring
  have right : Tendsto (fun n ↦ b n ^ (n - k)) atTop (𝓝 θ) := by
    have z := u.div (b1.pow k) (by simp)
    simp only [one_pow, div_one] at z
    apply z.congr'
    filter_upwards [eventually_ge_atTop k, b1.eventually_ne one_ne_zero] with n hn ne
    exact (pow_sub₀ _ ne hn).symm
  have joint := left.mul right
  have wk : Tendsto (fun n : ℕ ↦ (n : ℝ) *
      extMass s (p n) (e n) (n - k)) atTop (𝓝 (rate s c θ)) := by
    cases s with
    | true =>
      apply joint.congr
      intro n
      simp [extMass, a, b, mul_pow, mul_assoc]
    | false =>
      have z := (left.const_mul 2).sub joint
      rw [show 2 * Real.exp (-c) - Real.exp (-c) * θ =
        rate false c θ by unfold rate; simp; ring] at z
      apply z.congr
      intro n
      simp [extMass, a, b, mul_pow]
      ring
  have up := tendsto_choose_mul_pow_atTop k wk
  have d1 := (a1.mul b1).pow (k.choose 2)
  have lo := d1.mul up
  simp only [one_mul, one_pow] at lo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo up (fun n ↦ (moment_bounds n _ _ s k).1)
      (fun n ↦ (moment_bounds n _ _ s k).2)

-- A shifted Bonferroni sum isolates the atom at r rather than just the void event.
private def sieve (r m x : ℕ) : ℝ :=
    ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (r + j).choose r * x.choose (r + j)

private lemma sieve_bound (r m x : ℕ) :
    sieve r (2 * m + 1) x ≤ (if x = r then 1 else 0) ∧ (if x = r then 1 else 0) ≤ sieve r (2 *
    m) x := by
  have fact (t : ℕ) : sieve r t x = x.choose r * ∑ j ∈ range (t + 1), (-1 : ℝ) ^ j *
      (x - r).choose j := by
    unfold sieve
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    have e := Nat.choose_mul (n := x) (k := r + j) (s := r) (by omega)
    rw [Nat.add_sub_cancel_left] at e
    have g := congrArg Nat.cast (α := ℕ) (β := ℝ) e
    push_cast at g
    linear_combination (-1 : ℝ) ^ j * g
  rw [fact, fact]
  rcases lt_trichotomy x r with h | rfl | h
  · simp [Nat.choose_eq_zero_of_lt h, h.ne]
  · simp [sum_range_succ', Nat.choose_zero_succ]
  · have step (j : ℕ) : (∑ t ∈ range (j + 1), (-1 : ℝ) ^ t * (x - r).choose t) = (-1 : ℝ) ^ j *
        (x - r - 1).choose j := by
      have eq : x - r = (x - r - 1) + 1 := by
        omega
      nth_rw 1 [eq]
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := x - r - 1) (m := j))
    rw [step, step, ite_eq_right (Ne.symm h.ne)]
    simp only [pow_add, pow_mul, even_two, Even.neg_pow, one_pow, pow_one, mul_neg, mul_one,
      neg_mul, one_mul, Left.neg_nonpos_iff]
    constructor <;> positivity

private def part (r m n : ℕ) (p e : I) (s : Bool) :=
    ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (r + j).choose r * moment n p e s (r + j)

private lemma bounds (r m n : ℕ) (p e : I) (s : Bool) :
    part r (2 * m + 1) n p e s ≤ (law n p e).real {w | (isolatedLabels s w).card = r} ∧
        (law n p e).real {w | (isolatedLabels s w).card = r} ≤ part r (2 * m) n p e s := by
  let X (w : Ω n) := (isolatedLabels s w).card
  have ex (m : ℕ) : part r m n p e s=∫ w, sieve r m (X w) ∂law n p e := by
    simp [sieve, part, X, moment, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
      integral_const_mul]
  let A := {w : Ω n | X w = r}
  have id (w : Ω n) : A.indicator (1 : Ω n → ℝ) w = (if X w = r then 1 else 0) := by
    simp [A, Set.indicator_apply]
  change _ ≤ (law n p e).real A ∧ _ ≤ _
  rw [ex, ex, ← integral_indicator_one (Set.toFinite A).measurableSet]
  constructor
  · apply integral_mono Integrable.of_finite Integrable.of_finite
    intro w
    rw [id]
    exact (sieve_bound ..).1
  · apply integral_mono Integrable.of_finite Integrable.of_finite
    intro w
    rw [id]
    exact (sieve_bound ..).2

private def atom (a : ℝ) (r : ℕ) := Real.exp (-a) * a ^ r / r.factorial

private lemma atom_limit {p e : ℕ → I} {c θ : ℝ} (h : Tendsto (fun n : ℕ ↦ n *
    (p n : ℝ) - Real.log n) atTop (𝓝 c))
    (u : Tendsto (fun n ↦ (1 - (e n : ℝ) * (p n : ℝ)) ^ n) atTop (𝓝 θ)) (s : Bool) (r : ℕ) :
        Tendsto (fun n ↦ (law n (p n) (e n)).real {w | (isolatedLabels s w).card =
        r}) atTop (𝓝 (atom (rate s c θ) r)) := by
  let a := rate s c θ
  let P (j : ℕ) := (a ^ r / r.factorial) * (∑ i ∈ range j, (-a) ^ i / i.factorial)
  have lim : Tendsto P atTop (𝓝 (atom a r)) := by
    have z := ((NormedSpace.expSeries_div_hasSum_exp (-a)).tendsto_sum_nat).const_mul (a ^ r /
        (r.factorial : ℝ))
    rw [← Real.exp_eq_exp_ℝ] at z
    have eq : atom a r = (a ^ r / (r.factorial : ℝ)) * Real.exp (-a) := by
      unfold atom
      ring
    rw [eq]
    exact z
  have fixed (m : ℕ) : Tendsto (fun n ↦ part r m n (p n) (e n) s) atTop (𝓝 (P (m + 1))) := by
    unfold P
    rw [mul_sum]
    apply tendsto_finsetSum
    intro j _
    have z := (mass_limit h u s (r + j)).const_mul ((-1 : ℝ) ^ j * (r + j).choose r)
    have factorial := Nat.choose_mul_factorial_mul_factorial (n := r + j) (k := r) (by omega)
    rw [Nat.add_sub_cancel_left] at factorial
    have eq : ((r + j).choose r : ℝ) * r.factorial * j.factorial = (r + j).factorial := by
      exact_mod_cast factorial
    have nz : (0 : ℝ) < (r + j).choose r := by
      exact_mod_cast Nat.choose_pos (by omega : r ≤ r + j)
    convert z using 1
    congr 1
    dsimp [a]
    rw [← eq, pow_add, neg_pow]
    field_simp
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_order.mp lim |>.1 b hb)
    filter_upwards [tendsto_order.mp (fixed (2 * m + 1)) |>.1 b (hm _ (by omega))] with n hn
    exact hn.trans_le (bounds ..).1
  · intro b hb
    obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_order.mp lim |>.2 b hb)
    filter_upwards [tendsto_order.mp (fixed (2 * m)) |>.2 b (hm _ (by omega))] with n hn
    exact (bounds ..).2.trans_lt hn

private def C (n : ℕ) (s : Bool) := {w : Ω n | (pairGraph (snapshot s w)).Connected}

private def N (n : ℕ) (s : Bool) := {w : Ω n | ∀ v, ∃ y, (pairGraph (snapshot s w)).Adj v y}

private lemma void_eq (n : ℕ) : {w : Ω n | (isolatedLabels false w).card = 0} =
    N n false ∩ N n true := by
  ext w
  have left : (isolatedLabels false w).card = 0 ↔ ∀ v, v ∉ isolatedLabels false w := by
    simp [Finset.ext_iff]
  change (isolatedLabels false w).card = 0 ↔ _
  simp only [left, isolatedLabels_spec, Bool.false_eq_true, ite_false, N, Set.mem_inter_iff,
    Set.mem_ofPred_eq, not_or, not_forall, not_not, forall_and]

private lemma marginal_C (n : ℕ) (p e : I) (s : Bool) :
    (law n p e).real (C n s) = (randomSubsetLaw (fun _ : Pair n ↦
    p)).real {w | (pairGraph w).Connected} := snapshot_prob (n :=
    n) p e s {w | (pairGraph w).Connected}

private lemma marginal_N (n : ℕ) (p e : I) (s : Bool) :
    (law n p e).real (N n s) = (randomSubsetLaw (fun _ : Pair n ↦ p)).real {w | ∀ v, ∃ y,
    (pairGraph w).Adj v y} := snapshot_prob (n := n) p e s {w | ∀ v, ∃ y, (pairGraph w).Adj v y}

private lemma sub_CN {n : ℕ} (hn : 2 ≤ n) (s : Bool) : C n s ⊆ N n s := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  intro w h
  exact (show (pairGraph (snapshot s w)).Connected from h).preconnected.exists_adj_of_nontrivial

-- Both connectedness events are contained in their no-isolate events for n ≥ 2.
-- The total error of replacing the intersection is at most the two marginal gaps.
private lemma paired {p e : ℕ → I} {c θ : ℝ} (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = (Real.log n + c) /
    n)
    (u : Tendsto (fun n ↦ (1 - (e n : ℝ) * (p n : ℝ)) ^ n) atTop (𝓝 θ)) :
    Tendsto (fun n ↦ (law n (p n) (e n)).real (C n false ∩ C n true)) atTop (𝓝
        (Real.exp (-rate false c θ))) := by
  let P n := law n (p n) (e n)
  have h := tendsto_mul_sub_log_of_eventually_eq c (fun n ↦ (p n : ℝ)) hp
  have va := atom_limit h u false 0
  simp only [void_eq, atom, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at va
  have con (s : Bool) : Tendsto (fun n ↦ (P n).real (C n s)) atTop (𝓝
      (Real.exp (-Real.exp (-c)))) := by
    simp only [P, marginal_C]
    exact tendsto_measureReal_connected c p hp
  have ni (s : Bool) : Tendsto (fun n ↦ (P n).real (N n s)) atTop (𝓝
      (Real.exp (-Real.exp (-c)))) := by
    simp only [P, marginal_N]
    exact tendsto_measureReal_no_isolated c p h
  have gap (s : Bool) : Tendsto (fun n ↦ (P n).real (N n s \ C n s)) atTop (𝓝 0) := by
    have z := (ni s).sub (con s)
    rw [sub_self] at z
    apply z.congr'
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [measureReal_sdiff (sub_CN hn s) (Set.toFinite _).measurableSet]
  have lo := va.sub ((gap false).add (gap true))
  rw [zero_add, sub_zero] at lo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo va
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have a := sub_CN hn false
    have b := sub_CN hn true
    have sub : (N n false ∩ N n true) \ (C n false ∩ C n true) ⊆ (N n false \ C n false) ∪
        (N n true \ C n true) := by
      intro w hw
      rcases hw with ⟨⟨l, r⟩, no⟩
      by_cases hc : w ∈ C n false
      · exact Or.inr ⟨r, fun hr ↦ no ⟨hc, hr⟩⟩
      · exact Or.inl ⟨l, hc⟩
    have z := (measureReal_mono (μ := P n) sub).trans (measureReal_union_le _ _)
    rw [measureReal_sdiff (Set.inter_subset_inter a b) (Set.toFinite _).measurableSet] at z
    change (P n).real _ - (_ + _) ≤ (P n).real _
    linarith only [z]
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact measureReal_mono (Set.inter_subset_inter (sub_CN hn false) (sub_CN hn true))

/-- **Both snapshots connected.** This is a joint event for two actual sampled
graphs, not the product of the marginal connectivity probabilities.

Source: joint event derived here from Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
@[expose] public def connectedPair (n : ℕ) (p e : I) := (law n p e).real
  {w | (pairGraph (snapshot false w)).Connected ∧ (pairGraph (snapshot true w)).Connected}

/-- **Different connectivity indicators.** Count either direction of change:
the refresh operation may delete an edge as well as add one.

Source: derived here from Frieze–Karoński's independent-edge model,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
@[expose] public def disagreement (n : ℕ) (p e : I) := (law n p e).real
  {w | ¬ ((pairGraph (snapshot false w)).Connected ↔ (pairGraph (snapshot true w)).Connected)}

/-- **Joint connectivity under edge resampling.** If $(1-\varepsilon_n p_n)^n\to\theta$
at the connectivity window $p_n=(\log n+c)/n$, the joint probability tends to
$\exp[-e^{-c}(2-\theta)]$. The disagreement probability tends to twice the
difference between the one-snapshot and joint limits.

Source: Frieze–Karoński,
[§4.1, proof of Theorem 4.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=83),
for connectivity in one graph; the joint law is derived here. -/
public theorem joint_connectivity (p e : ℕ → I) (c θ : ℝ)
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = (Real.log n + c) / n)
    (u : Tendsto (fun n ↦ (1 - (e n : ℝ) * (p n : ℝ)) ^ n) atTop (𝓝 θ)) :
    Tendsto (fun n ↦ connectedPair n (p n) (e n)) atTop
        (𝓝 (Real.exp (-(Real.exp (-c) * (2 - θ))))) ∧
    Tendsto (fun n ↦ disagreement n (p n) (e n)) atTop
      (𝓝 (2 * (Real.exp (-Real.exp (-c)) - Real.exp (-(Real.exp (-c) * (2 - θ)))))) := by
  have J := paired hp u
  refine ⟨J, ?_⟩
  have M := tendsto_measureReal_connected c p hp
  have L := (M.sub J).const_mul 2
  apply L.congr
  intro n
  let m := law n (p n) (e n)
  let a := C n false
  let b := C n true
  have eq : {w : Ω n | ¬ ((pairGraph (snapshot false w)).Connected ↔
      (pairGraph (snapshot true w)).Connected)} = (a \ (a ∩ b))∪(b \ (a ∩ b)) := by
    ext w
    change (¬ (w ∈ a ↔ w ∈ b)) ↔ (w ∈ a ∧ ¬ (w ∈ a ∧ w ∈ b)) ∨ (w ∈ b ∧ ¬ (w ∈ a ∧ w ∈ b))
    tauto
  have dis : Disjoint (a \ (a ∩ b)) (b \ (a ∩ b)) := by
    rw [Set.disjoint_left]
    intro w ⟨l, no⟩ ⟨r, _⟩
    exact no ⟨l, r⟩
  unfold disagreement
  rw [eq, measureReal_union dis (Set.toFinite _).measurableSet,
    measureReal_sdiff Set.inter_subset_left (Set.toFinite _).measurableSet,
    measureReal_sdiff Set.inter_subset_right (Set.toFinite _).measurableSet]
  dsimp only [a, b]
  rw [marginal_C, marginal_C]
  ring

/-- **Isolate count atoms in both snapshots and in their union.** Work in the
connectivity window $np_n-\log n\to c$ with retention limit $(1-\varepsilon_np_n)^n\to\theta$.
Taking `common = true` counts common isolates and gives Poisson mean $e^{-c}\theta$;
taking `common = false` counts distinct vertices isolated in either snapshot
and gives mean $e^{-c}(2-\theta)$. These are marginal count laws, not an
independence assertion. The zero-mean case is included.

Source: mixed isolation and atom limits derived here in the model of Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem isolate_atoms (p e : ℕ → I) (c θ : ℝ) (common : Bool) (k : ℕ)
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ) - Real.log n) atTop (𝓝 c))
    (u : Tendsto (fun n ↦ (1 - (e n : ℝ) * (p n : ℝ)) ^ n) atTop (𝓝 θ)) :
    let a := Real.exp (-c) * (if common then θ else 2 - θ)
    Tendsto (fun n ↦ (law n (p n) (e n)).real {w | (isolatedLabels common w).card = k})
      atTop (𝓝 (Real.exp (-a) * a ^ k / k.factorial)) := by
  cases common <;> exact atom_limit hp u _ k

private lemma threshold_ratio {p : ℕ → I} {c : ℝ} (h : Tendsto (fun n : ℕ ↦ n *
    (p n : ℝ) - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ n * (p n : ℝ) / Real.log n) atTop (𝓝 1) := by
  have z := (h.mul ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
      (𝕜 := ℝ))).add (tendsto_const_nhds (x := (1 : ℝ)))
  norm_num at z
  apply z.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have pos : (1 : ℝ) < n := by
    exact_mod_cast (show 1 < n by omega)
  change ((n : ℝ) * (p n : ℝ) - Real.log n) * (Real.log n)⁻¹ + 1 = _
  field_simp [(Real.log_pos pos).ne']
  ring

/-- **Finite refresh scale.** At $np_n-\log n\to c$, if $\varepsilon_n\log n\to t$,
the retention parameter in `joint_connectivity` and `isolate_atoms` tends to $e^{-t}$.
Thus even though a vanishing fraction of the edges is resampled for finite $t$,
the two connectivity indicators need not agree with probability tending to one.

Source: derived here from the [§1.1 model](https://www.math.cmu.edu/~af1p/Book.pdf#page=20)
of Frieze–Karoński. -/
public theorem finite_scale (p e : ℕ → I) (c t : ℝ)
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ) - Real.log n) atTop (𝓝 c))
    (he : Tendsto (fun n : ℕ ↦ (e n : ℝ) * Real.log n) atTop (𝓝 t)) :
    Tendsto (fun n ↦ (1 - (e n : ℝ) * (p n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-t))) := by
  have z := he.mul (threshold_ratio hp)
  rw [mul_one] at z
  simp only [sub_eq_add_neg]
  apply Real.tendsto_one_add_pow_exp_of_tendsto
  apply z.neg.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have pos : (1 : ℝ) < n := by
    exact_mod_cast (show 1 < n by omega)
  change - ((e n : ℝ) * Real.log n * ((n : ℝ) * (p n : ℝ) / Real.log n)) = _
  field_simp [(Real.log_pos pos).ne']

/-- **Fast refresh scale.** At $np_n-\log n\to c$, if $\varepsilon_n\log n\to\infty$,
the retention parameter tends to zero. The joint connectivity limit is then the
square of the one-snapshot limit; this is an asymptotic assertion only.

Source: derived here for Frieze–Karoński,
[§1.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=20). -/
public theorem fast_scale (p e : ℕ → I) (c : ℝ)
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ) - Real.log n) atTop (𝓝 c))
    (he : Tendsto (fun n : ℕ ↦ (e n : ℝ) * Real.log n) atTop atTop) :
    Tendsto (fun n ↦ (1 - (e n : ℝ) * (p n : ℝ)) ^ n) atTop (𝓝 0) := by
  have grow : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((e n : ℝ) * (p n : ℝ))) atTop atTop := by
    apply tendsto_atTop_mono' _ _ (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) he)
    filter_upwards [(threshold_ratio hp).eventually_const_lt (by norm_num : (1 / 2 : ℝ) < 1),
        eventually_ge_atTop 2] with n h hn
    have pos : (1 : ℝ) < n := by
      exact_mod_cast (show 1 < n by omega)
    have g := (lt_div_iff₀ (Real.log_pos pos)).mp h
    change _ ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left g.le (e n).2.1]
  apply squeeze_zero (fun n ↦ pow_nonneg (sub_nonneg.mpr ((mul_le_mul_of_nonneg_right (e n).2.2
      (p n).2.1).trans (by simpa using (p n).2.2))) _) _
      ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).comp grow)
  intro n
  rw [Function.comp_apply, Function.comp_apply]
  change _ ≤ Real.exp (-((n : ℝ) * ((e n : ℝ) * (p n : ℝ))))
  rw [← mul_neg, Real.exp_nat_mul]
  apply pow_le_pow_left₀ _ _ _
  · nlinarith [mul_le_mul_of_nonneg_right (e n).2.2 (p n).2.1, (p n).2.2]
  · linarith only [Real.add_one_le_exp (-((e n : ℝ) * (p n : ℝ)))]

/-- **Connectivity noise profile at finite refresh scale.** Work in the connectivity
window $p_n=(\log n+c)/n$ for all large $n$. Given $\varepsilon_n\log n\to t$, the retention
limit is $e^{-t}$; put $\lambda=e^{-c}$ and $J=e^{-\lambda(2-e^{-t})}$.
The joint connectivity probability tends to $J$ and disagreement tends to
$2(e^{-\lambda}-J)$. In particular the two indicators agree asymptotically
when $t=0$.

Source: derived here from the mixed isolation law and the one-snapshot result in
Frieze–Karoński, [§4.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=83). -/
public theorem finite_window (p e : ℕ → I) (c t : ℝ)
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = (Real.log n + c) / n)
    (he : Tendsto (fun n : ℕ ↦ (e n : ℝ) * Real.log n) atTop (𝓝 t)) :
    let g := Real.exp (-Real.exp (-c))
    let J := Real.exp (-(Real.exp (-c) * (2 - Real.exp (-t))))
    Tendsto (fun n ↦ connectedPair n (p n) (e n)) atTop (𝓝 J) ∧
      Tendsto (fun n ↦ disagreement n (p n) (e n)) atTop (𝓝 (2 * (g - J))) :=
  joint_connectivity p e c _ hp (finite_scale p e c t
    (tendsto_mul_sub_log_of_eventually_eq c (fun n ↦ (p n : ℝ)) hp) he)

/-- **Asymptotically independent connectivity indicators.** Work in the connectivity
window $p_n=(\log n+c)/n$ for all large $n$. If the refresh
probability times $\log n$ tends to infinity, joint connectivity tends to $g^2$
and disagreement tends to $2g(1-g)$, where $g$ is the one-snapshot limit.
The underlying graphs need not be independent.

Source: derived here; Frieze–Karoński [§4.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=83)
provides the one-snapshot connectivity result only. -/
public theorem fast_window (p e : ℕ → I) (c : ℝ)
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) = (Real.log n + c) / n)
    (he : Tendsto (fun n : ℕ ↦ (e n : ℝ) * Real.log n) atTop atTop) :
    let g := Real.exp (-Real.exp (-c))
    Tendsto (fun n ↦ connectedPair n (p n) (e n)) atTop (𝓝 (g ^ 2)) ∧
      Tendsto (fun n ↦ disagreement n (p n) (e n)) atTop (𝓝 (2 * g * (1 - g))) := by
  intro g
  have z := joint_connectivity p e c 0 hp (fast_scale p e c
    (tendsto_mul_sub_log_of_eventually_eq c (fun n ↦ (p n : ℝ)) hp) he)
  have eq : Real.exp (-(Real.exp (-c) * (2 - 0))) = g ^ 2 := by
    rw [show - (Real.exp (-c) * (2 - 0)) = -Real.exp (-c) + -Real.exp (-c) by ring, Real.exp_add]
    exact (pow_two g).symm
  rw [eq] at z
  exact ⟨z.1, (show 2 * g * (1 - g) = 2 * (g - g ^ 2) by ring) ▸ z.2⟩

end MathlibExt.Combinatorics.EdgeResamplingConnectivity
