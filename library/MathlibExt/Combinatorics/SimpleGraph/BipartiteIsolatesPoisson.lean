/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.RandomSubset
public import MathlibExt.Probability.BinomialPoissonLimit
public import Mathlib.Probability.Moments.Covariance
public import MathlibExt.Probability.TotalVariationDistance
import MathlibExt.Combinatorics.SimpleGraph.RandomGraphIsolatedVertices
import MathlibExt.Probability.Distributions.BinomialEventCount
import MathlibExt.Probability.TotalVariationDistancePMF
import MathlibExt.InformationTheory.MeasurePinsker
import MathlibExt.MeasureTheory.Function.ScheffeLemma
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The joint law of isolated rows and columns

The edges in an $m$-by-$n$ bipartite graph are independent Bernoulli variables. Left
isolation events use disjoint rows; right isolation events use disjoint columns. For
$m,n\ge 1$ and $0<p<1$ the two counts are dependent because a row and a column share
one cell; otherwise both counts are deterministic.

`decoupling` replaces each shared cell with two independent copies, one column at a
time within each row (the order does not matter). A replacement changes the probability
of a joint event by at most $2p(1-p)$ times the probability that all the other cells
in that row and column are absent. The resulting total variation bound equals twice
the covariance. In the balanced critical window it tends to zero; `critical_law` gives
total variation convergence to independent Poisson limits, and `critical_void` gives
the limiting probability that every vertex has a neighbor.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, authors' PDF of
December 8, 2026,
[§6.1, Theorem 6.1 and proof, pp. 98–100](https://www.math.cmu.edu/~af1p/Book.pdf#page=108).
The proof computes the bipartite void limit; the theorem on p. 98 states $c>0$. The finite
decoupling estimate and the joint law for arbitrary real $c$ are derived here. No perfect-matching
assertion is made in this module.
-/

open Finset MeasureTheory ProbabilityTheory Set Filter
open MathlibExt.Probability.Combinatorics.RandomSubset
open MathlibExt.Probability.TotalVariationDistance
open scoped unitInterval ENNReal NNReal Topology
noncomputable section
namespace MathlibExt.Combinatorics.BipartiteIsolates

variable {m n : ℕ}
local notation "E" => Fin m × Fin n
local notation "C" => Bool × Bool

/-- **Number of isolated vertices on the left.** Count the rows with no present edge.

Source: Frieze and Karoński, *Introduction to Random Graphs*,
[§6.1, pp. 98–100](https://www.math.cmu.edu/~af1p/Book.pdf#page=108). -/
@[expose] public def rows (w : E → Bool) : ℕ := (univ.filter fun i ↦ ∀ j, w (i, j) = false).card

/-- **Joint isolate count.** Count empty rows and empty columns in the same edge table.

Source: the two sides of the count in Frieze and Karoński,
[§6.1, proof of Theorem 6.1, p. 100](https://www.math.cmu.edu/~af1p/Book.pdf#page=110). -/
@[expose] public def counts (w : E → Bool) : ℕ × ℕ := (rows w, rows fun e ↦ w e.swap)

/-- **Probability that one line of length $k$ is empty.** With edge probability $p$,
all $k$ independent bits must be absent, including the empty product when $k=0$.

Source: Frieze and Karoński, [§6.1, p. 100](https://www.math.cmu.edu/~af1p/Book.pdf#page=110). -/
@[expose] public def emptyProb (p : I) (k : ℕ) : I :=
  ⟨(1 - (p : ℝ)) ^ k, pow_nonneg (sub_nonneg.mpr p.2.2) _,
    pow_le_one₀ (sub_nonneg.mpr p.2.2) (by linarith [p.2.1])⟩

private lemma line_law {α : Type*} [Fintype α] (e : (Fin m × Fin n) ≃ α) (p : I) :
    HasLaw (fun w : α → Bool ↦ rows (fun i ↦ w (e i))) (binomial m (emptyProb p n))
      (randomSubsetLaw fun _ : α ↦ p) := by
  classical
  let P := randomSubsetLaw (fun _ : α ↦ p)
  let A (i : Fin m) : Set (α → Bool) := {w | ∀ j, w (e (i, j)) = false}
  have joint (s : Finset (Fin m)) : P.real (⋂ i ∈ s, A i) = ((emptyProb p n : ℝ)) ^ s.card := by
    have eq : (⋂ i ∈ s, A i) = avoidEvent ((s ×ˢ (univ : Finset (Fin n))).map e.toEmbedding) := by
      ext w
      simp only [mem_iInter, mem_ofPred_eq, avoidEvent, mem_map_equiv, mem_product,
        Finset.mem_univ, and_true, A]
      constructor
      · intro h a ha; convert h (e.symm a).1 ha (e.symm a).2 using 1; simp
      · intro h i hi j; exact h _ (by simpa)
    rw [eq, randomSubsetLaw_real_avoidEvent]; simp [emptyProb, pow_mul, Nat.mul_comm]
  have single (i) : P.real (A i) = emptyProb p n := by simpa using joint {i}
  have ind : iIndepSet A P :=
    (iIndepSet_iff_meas_biInter (fun _ ↦ (Set.toFinite _).measurableSet)).mpr (fun s ↦ by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _)
      (ENNReal.prod_ne_top (fun _ _ ↦ measure_ne_top P _))).mp
    rw [ENNReal.toReal_prod]; change P.real _ = ∏ i ∈ s, P.real (A i)
    simp_rw [single]; rw [joint]; simp)
  have h := ind.hasLaw_ncard_binomial (fun _ ↦ (Set.toFinite _).measurableSet) single
  convert h using 1; funext w; simp [rows, A, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred]

/-- **Exact marginal laws of both isolate counts.** In an $m$-by-$n$ bipartite graph with each
possible edge present independently with probability $p$, the numbers of isolated left and right
vertices have binomial laws with parameters $(m,(1-p)^n)$ and $(n,(1-p)^m)$, respectively. These
are marginal laws, not a claim of independence between the two counts.

Source: derived here from independent edges in Frieze and Karoński,
[§6.1, pp. 98–100](https://www.math.cmu.edu/~af1p/Book.pdf#page=108). -/
public theorem marginals (m n : ℕ) (p : I) :
    HasLaw (fun w : Fin m × Fin n → Bool ↦ (counts w).1) (binomial m (emptyProb p n))
      (randomSubsetLaw fun _ ↦ p) ∧
    HasLaw (fun w : Fin m × Fin n → Bool ↦ (counts w).2) (binomial n (emptyProb p m))
      (randomSubsetLaw fun _ ↦ p) :=
  ⟨line_law (Equiv.refl _) p, line_law (Equiv.prodComm _ _) p⟩

private abbrev bit (p : I) := bernoulliMeasure true false p
private abbrev shared (p : I) := bernoulliMeasure (true, true) (false, false) p
private abbrev apart (p : I) := (bit p).prod (bit p)
private def cell {ι : Type*} [DecidableEq ι] (p : I) (S : Finset ι) (a : ι) : Measure C :=
  if a ∈ S then shared p else apart p
private instance {ι : Type*} [DecidableEq ι] (p : I) (S : Finset ι) (a : ι) :
    IsProbabilityMeasure (cell p S a) := by
  unfold cell; split <;> infer_instance
private def view (w : E → C) := (rows (fun i ↦ (w i).1), rows (fun j ↦ (w j.swap).2))
private def hybrid (A : Set (ℕ × ℕ)) (p : I) (S : Finset E) :=
  ∫ w, A.indicator (1 : ℕ × ℕ → ℝ) (view w) ∂Measure.pi (cell p S)

private lemma diag_map (p : I) : MeasurePreserving (fun b : Bool ↦ (b, b)) (bit p) (shared p) :=
  ⟨measurable_of_finite _, by rw [map_bernoulliMeasure]⟩

private lemma all_shared (A : Set (ℕ × ℕ)) (p : I) : hybrid (m := m) (n := n) A p univ =
    ((randomSubsetLaw fun _ : E ↦ p).map counts).real A := by
  have mp := measurePreserving_pi (fun _ : E ↦ bit p) (fun _ : E ↦ shared p) (fun _ ↦ diag_map p)
  rw [hybrid, show cell p (univ : Finset E) = fun _ ↦ shared p by funext; simp [cell], ← mp.map_eq,
    integral_map mp.aemeasurable (measurable_of_finite _).aestronglyMeasurable,
    ← integral_indicator_one (Set.to_countable A).measurableSet,
    integral_map (measurable_of_finite _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]; rfl

private lemma all_apart (A : Set (ℕ × ℕ)) (p : I) : hybrid (m := m) (n := n) A p ∅ =
    ((binomial m (emptyProb p n)).prod (binomial n (emptyProb p m))).real A := by
  let P := randomSubsetLaw (fun _ : E ↦ p)
  have ha := measurePreserving_arrowProdEquivProdArrow Bool Bool E (fun _ ↦ bit p) (fun _ ↦ bit p)
  change MeasurePreserving _ _ (P.prod P) at ha
  let f (w : E → Bool) := (counts w).1; let g (w : E → Bool) := (counts w).2
  have hp := Measure.map_prod_map P P (measurable_of_finite f) (measurable_of_finite g)
  have h := marginals m n p
  rw [hybrid, show cell p (∅ : Finset E) = fun _ ↦ apart p by funext; simp [cell],
    ← integral_indicator_one (Set.to_countable A).measurableSet, ← h.1.map_eq, ← h.2.map_eq, hp,
    integral_map (measurable_of_finite _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, ← ha.map_eq,
    integral_map ha.aemeasurable (measurable_of_finite _).aestronglyMeasurable]; rfl

private abbrev Rest {ι : Type*} (e : ι) := {j : ι // j ≠ e}
private def fill {ι β : Type*} [DecidableEq ι] (e : ι) (v : β) (u : Rest e → β) (j : ι) :=
  if h : j = e then v else u ⟨j, h⟩

-- Single out one cell in a finite product; the remaining cells keep their product law.
private lemma split_integral {ι : Type*} [Fintype ι] [DecidableEq ι] (K : ι → Measure C)
    [∀ i, IsProbabilityMeasure (K i)] (e : ι) (f : (ι → C) → ℝ) :
    (∫ w, f w ∂Measure.pi K) =
      ∫ u, ∫ a, f (fill e a u) ∂K e ∂Measure.pi (fun i : Rest e ↦ K i) := by
  let L := Measure.pi (fun i : Rest e ↦ K i)
  let build (z : C × (Rest e → C)) := fill e z.1 z.2
  have h : ((K e).prod L).map build = Measure.pi K := by
    apply Measure.ext_of_singleton; intro w
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
    have pre : build ⁻¹' {w} = ({w e} : Set C) ×ˢ {fun i : Rest e ↦ w i} := by
      ext ⟨v, u⟩; change (fill e v u = w) ↔ v = w e ∧ u = fun i : Rest e ↦ w i
      constructor
      · intro eq; exact ⟨by simpa [fill] using congrFun eq e,
        funext fun i ↦ by simpa [fill, i.2] using congrFun eq i.1⟩
      · rintro ⟨rfl, rfl⟩; funext i; by_cases eq : i = e <;> simp [fill, eq]
    rw [pre, Measure.prod_prod, Measure.pi_singleton, Measure.pi_singleton,
      Fintype.prod_eq_mul_prod_subtype_ne (fun i ↦ K i {w i}) e]
  rw [← h, integral_map (measurable_of_finite _).aemeasurable
      (measurable_of_finite _).aestronglyMeasurable,
    integral_prod_symm _ Integrable.of_finite]

private def vital (e : E) (u : Rest e → C) : Prop :=
  (∀ k : Rest e, k.1.1 = e.1 → (u k).1 = false) ∧ ∀ k : Rest e, k.1.2 = e.2 → (u k).2 = false

private lemma row_fixed (e : E) (u : Rest e → C) {a b : Bool}
    (live : ∃ k : Rest e, k.1.1 = e.1 ∧ (u k).1 = true) :
    rows (fill e a fun k ↦ (u k).1) = rows (fill e b fun k ↦ (u k).1) := by
  obtain ⟨⟨⟨i, j⟩, ne⟩, he, on⟩ := live; change i = e.1 at he; subst i
  have no (t : Bool) : ¬∀ y, fill e t (fun k ↦ (u k).1) (e.1, y) = false := by
    intro h; have := h j; simp [fill, ne, on] at this
  unfold rows; congr 1; apply filter_congr; intro x _; by_cases eq : x = e.1
  · subst x; simp [no]
  · have away (y : Fin n) : (x, y) ≠ e := fun h ↦ eq (congrArg Prod.fst h); simp [fill, away]

private lemma col_fixed (e : E) (u : Rest e → C) {a b : Bool}
    (live : ∃ k : Rest e, k.1.2 = e.2 ∧ (u k).2 = true) :
    rows (fun z ↦ fill e a (fun k ↦ (u k).2) z.swap)
      = rows (fun z ↦ fill e b (fun k ↦ (u k).2) z.swap) := by
  obtain ⟨⟨⟨i, j⟩, ne⟩, he, on⟩ := live; change j = e.2 at he; subst j
  have no (t : Bool) : ¬∀ x, fill e t (fun k ↦ (u k).2) (x, e.2) = false := by
    intro h; have := h i; simp [fill, ne, on] at this
  unfold rows; congr 1; apply filter_congr; intro y _; by_cases eq : y = e.2
  · subst y; simp [no]
  · have away (x : Fin m) : (x, y) ≠ e := fun h ↦ eq (congrArg Prod.snd h); simp [fill, away]

private lemma one_cell (e : E) (u : Rest e → C) (p : I) (A : Set (ℕ × ℕ)) :
    let f (v : C) := A.indicator (1 : ℕ × ℕ → ℝ) (view (fill e v u))
    |(∫ a, f a ∂shared p) - ∫ a, f a ∂apart p| ≤
      (2 * (p : ℝ) * (1 - p)) * {u | vital e u}.indicator 1 u := by
  classical
  intro f
  let l (a : Bool) := rows (fill e a fun k ↦ (u k).1)
  let r (b : Bool) := rows (fun z ↦ fill e b (fun k ↦ (u k).2) z.swap)
  have split (v : C) : view (fill e v u) = (l v.1, r v.2) := by
    unfold view l r; congr 1 <;> apply congrArg rows <;> funext i
    · by_cases h : i = e <;> simp [fill, h]
    · by_cases h : i.swap = e <;> simp [fill, h]
  have diff : (∫ a, f a ∂shared p) - ∫ a, f a ∂apart p =
      (p : ℝ) * (1 - p) *
        (f (true, true) + f (false, false) - f (true, false) - f (false, true)) := by
    rw [integral_bernoulliMeasure, integral_prod _ Integrable.of_finite]
    simp_rw [integral_bernoulliMeasure]; simp only [smul_eq_mul]; ring
  rw [diff, abs_mul, abs_of_nonneg (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2))]
  by_cases good : vital e u
  · simp only [Set.indicator_of_mem (s := {u | vital e u}) good, Pi.one_apply, mul_one]
    have lim (v) : f v ∈ Icc (0 : ℝ) 1 := by
      dsimp [f]; by_cases a : view (fill e v u) ∈ A <;> simp [Set.indicator, a]
    have ab : |f (true, true) + f (false, false) - f (true, false) - f (false, true)| ≤ 2 := by
      rw [abs_le]; constructor <;>
        linarith [(lim (true, true)).1, (lim (false, false)).1, (lim (true, false)).1,
          (lim (false, true)).1, (lim (true, true)).2, (lim (false, false)).2,
          (lim (true, false)).2, (lim (false, true)).2]
    calc _ ≤ (p : ℝ) * (1 - p) * 2 :=
          mul_le_mul_of_nonneg_left ab (mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2))
         _ = _ := by ring
  · have z : (f (true, true) + f (false, false) - f (true, false) - f (false, true)) = 0 := by
      simp only [f, split]; unfold vital at good; push Not at good
      by_cases h : ∀ k : Rest e, k.1.1 = e.1 → (u k).1 = false
      · have hc : ∃ k : Rest e, k.1.2 = e.2 ∧ (u k).2 = true := by simpa using good h
        rw [show r true = r false from col_fixed _ _ hc]; ring
      · push Not at h
        have hr : ∃ k : Rest e, k.1.1 = e.1 ∧ (u k).1 = true := by simpa using h
        rw [show l true = l false from row_fixed _ _ hr]; ring
    simp [z, Set.indicator, good]

private lemma cell_empty (p : I) (S : Finset E) (i : E) :
    (cell p S i).real {v | v.1 = false} = 1 - p ∧ (cell p S i).real {v | v.2 = false} = 1 - p := by
  have emp : (bit p).real {false} = 1 - p :=
    bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp) rfl
  by_cases h : i ∈ S
  · simp only [cell, ite_eq_left h]
    constructor <;> apply bernoulliMeasure_real_apply_of_notMem_of_mem p
      (Set.toFinite _).measurableSet (by decide) (by decide)
  · simp only [cell, ite_eq_right h]
    have a := measurePreserving_fst (μ := bit p) (ν := bit p)
    have b := measurePreserving_snd (μ := bit p) (ν := bit p)
    exact ⟨(a.hasLaw.measureReal_eq (p := fun x ↦ x = false) (measurableSet_singleton _)).trans emp,
      (b.hasLaw.measureReal_eq (p := fun x ↦ x = false) (measurableSet_singleton _)).trans emp⟩

private lemma vital_mass (p : I) (S : Finset E) (e : E) :
    (Measure.pi fun i : Rest e ↦ cell p S i.val).real {u | vital e u} =
      (1 - (p : ℝ)) ^ ((m - 1) + (n - 1)) := by
  classical
  let R := ({e.1} : Finset (Fin m)) ×ˢ (univ.erase e.2)
  let T := (univ.erase e.1) ×ˢ ({e.2} : Finset (Fin n))
  have row (k : Rest e) : k.val ∈ R ↔ k.val.1 = e.1 := by
    simp only [R, mem_product, Finset.mem_singleton, mem_erase, Finset.mem_univ, and_true]
    exact ⟨And.left, fun h ↦ ⟨h, fun a ↦ k.2 (Prod.ext h a)⟩⟩
  have col (k : Rest e) : k.val ∈ T ↔ k.val.2 = e.2 := by
    simp only [T, mem_product, Finset.mem_singleton, mem_erase, Finset.mem_univ, and_true]
    exact ⟨And.right, fun h ↦ ⟨fun a ↦ k.2 (Prod.ext a h), h⟩⟩
  let F (k : Rest e) := (if k.val ∈ R then {v : C | v.1 = false} else Set.univ) ∩
    (if k.val ∈ T then {v : C | v.2 = false} else Set.univ)
  have eq : {u | vital e u} = Set.univ.pi F := by
    ext u; simp only [Set.mem_ofPred_eq, vital, Set.mem_pi, Set.mem_univ, true_implies, F,
      Set.mem_inter_iff, row, col]
    constructor
    · intro h k; constructor <;> split_ifs with a <;>
        first | exact Set.mem_univ _ | exact h.1 k a | exact h.2 k a
    · intro h; constructor <;> intro k a
      · simpa [a] using (h k).1
      · simpa [a] using (h k).2
  let q := 1 - (p : ℝ); let W (i : E) := (if i ∈ R then q else 1) * (if i ∈ T then q else 1)
  have w0 : W e = 1 := by simp [W, R, T]
  have loc (k : Rest e) : (cell p S k.val).real (F k) = W k.val := by
    have a := cell_empty p S k.val
    by_cases r : k.val ∈ R <;> by_cases t : k.val ∈ T
    · exact (k.2 (Prod.ext ((row k).mp r) ((col k).mp t))).elim
    · simpa [F, W, r, t] using a.1
    · simpa [F, W, r, t] using a.2
    · simp [F, W, r, t]
  rw [eq, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  change (∏ k : Rest e, (cell p S k.val).real (F k)) = _; simp_rw [loc]
  have all := Fintype.prod_eq_mul_prod_subtype_ne W e; rw [w0, one_mul] at all; rw [← all]
  simp only [W, prod_mul_distrib, Fintype.prod_ite_mem, prod_const, R, T,
    card_product, Finset.card_singleton, one_mul, mul_one, card_erase_of_mem (Finset.mem_univ _),
    card_univ, Fintype.card_fin]
  rw [pow_add, mul_comm]

private lemma increment (p : I) (A : Set (ℕ × ℕ)) {S : Finset E} {e : E} (fresh : e ∉ S) :
    |hybrid A p (insert e S) - hybrid A p S| ≤
      2 * (p : ℝ) * (1 - p) * (1 - p) ^ ((m - 1) + (n - 1)) := by
  classical
  let L := Measure.pi fun i : Rest e ↦ cell p S i.val
  let F (u : Rest e → C) (a : C) := A.indicator (1 : ℕ × ℕ → ℝ) (view (fill e a u))
  have rest : (fun i : Rest e ↦ cell p (insert e S) i.val) = fun i : Rest e ↦ cell p S i.val := by
    funext i; simp [cell, i.2]
  simp only [hybrid, split_integral (cell p (insert e S)) e, split_integral (cell p S) e, rest,
    show cell p (insert e S) e = shared p by simp [cell],
    show cell p S e = apart p by simp [cell, fresh]]
  change |(∫ u, ∫ a, F u a ∂shared p ∂L) - ∫ u, ∫ a, F u a ∂apart p ∂L| ≤ _
  rw [← integral_sub Integrable.of_finite Integrable.of_finite]
  apply abs_integral_le_integral_abs.trans
  calc _ ≤ ∫ u, (2 * (p : ℝ) * (1 - p)) * {u | vital e u}.indicator 1 u ∂L :=
        integral_mono Integrable.of_finite Integrable.of_finite (fun u ↦ one_cell e u p A)
       _ = _ := by rw [integral_const_mul, integral_indicator_one (Set.toFinite _).measurableSet,
          vital_mass]

/-- **Decoupling isolated row and column counts.** Let $m,n\ge1$, and include each possible edge
independently with probability $p$. Write $q=1-p$. The total variation distance (supremum over
events) between the joint isolate-count law and the product of its binomial marginals is at most
$2mn p q^{m+n-1}$, including $p=0$ and $p=1$.

Source: finite shared-edge replacement estimate derived here for the bipartite model of
Frieze and Karoński, [§6.1, p. 98](https://www.math.cmu.edu/~af1p/Book.pdf#page=108). -/
public theorem decoupling (hm : 0 < m) (hn : 0 < n) (p : I) :
    totalVariationDist ((randomSubsetLaw fun _ : E ↦ p).map counts)
      ((binomial m (emptyProb p n)).prod (binomial n (emptyProb p m))) ≤
      2 * m * n * (p : ℝ) * (1 - p) ^ (m + n - 1) := by
  apply ciSup_le; rintro ⟨A, _⟩
  change |((randomSubsetLaw fun _ : E ↦ p).map counts).real A -
      ((binomial m (emptyProb p n)).prod (binomial n (emptyProb p m))).real A| ≤ _
  rw [← all_shared, ← all_apart]
  let c := 2 * (p : ℝ) * (1 - p) * (1 - p) ^ ((m - 1) + (n - 1))
  have bound (S : Finset E) : |hybrid A p S - hybrid A p (∅ : Finset E)| ≤ S.card * c := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert e S he ih =>
      rw [card_insert_of_notMem he, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ c]
      exact (abs_sub_le _ (hybrid A p S) _).trans (add_le_add (increment p A he) ih)
  apply (bound univ).trans_eq
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul,
    show m + n - 1 = (m - 1 + (n - 1)) + 1 by omega, pow_succ]
  dsimp [c]; ring

/-- **Prescribed isolated rows and columns.** Include each edge of an $m$-by-$n$ bipartite graph
independently with probability $p$. For any set $S$ of left vertices and any set $T$ of right
vertices, the probability that all vertices in $S$ and $T$ are isolated is
$(1-p)^{|S|n+(m-|S|)|T|}$. Vertices outside $S$ and $T$ may also be isolated.

Source: cylinder calculation derived here from Frieze and Karoński,
[§6.1, proof of Theorem 6.1, p. 100](https://www.math.cmu.edu/~af1p/Book.pdf#page=110). -/
public theorem prescribed (p : I) (s : Finset (Fin m)) (t : Finset (Fin n)) :
    (randomSubsetLaw (fun _ : E ↦ p)).real
      {w | (∀ i ∈ s, ∀ j, w (i, j) = false) ∧ ∀ j ∈ t, ∀ i, w (i, j) = false} =
      (1 - (p : ℝ)) ^ (s.card * n + (m - s.card) * t.card) := by
  let U := s ×ˢ (Finset.univ : Finset (Fin n)); let V := sᶜ ×ˢ t
  have eq : {w : E → Bool | (∀ i ∈ s, ∀ j, w (i, j) = false) ∧ ∀ j ∈ t, ∀ i, w (i, j) = false} =
      avoidEvent (U ∪ V) := by
    ext w; constructor
    · rintro ⟨a, b⟩ ⟨i, j⟩ h; rcases Finset.mem_union.mp h with h|h
      · exact a i (Finset.mem_product.mp h).1 j
      · exact b j (Finset.mem_product.mp h).2 i
    · intro h; constructor
      · intro i hi j
        exact h _ (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩))
      · intro j hj i; by_cases hi : i ∈ s
        · exact h _ (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩))
        · exact h _ (Finset.mem_union_right _
            (Finset.mem_product.mpr ⟨Finset.mem_compl.mpr hi, hj⟩))
  have dis : Disjoint U V := Finset.disjoint_left.mpr
    (fun _ x y ↦ (Finset.mem_compl.mp (Finset.mem_product.mp y).1) (Finset.mem_product.mp x).1)
  rw [eq, randomSubsetLaw_real_avoidEvent]
  simp [Finset.card_union_of_disjoint dis, U, V, Finset.card_compl]

/-- **Covariance across the two sides.** In an $m$-by-$n$ bipartite graph with $m,n\ge1$ and each
edge present independently with probability $p$, the covariance between the numbers of isolated
left and right vertices is $mn p(1-p)^{m+n-1}$. This is half the upper bound in `decoupling`.

Source: derived here from the shared-cell count for Frieze and Karoński's bipartite model,
[§6.1, pp. 98–100](https://www.math.cmu.edu/~af1p/Book.pdf#page=108). -/
public theorem count_covariance (hm : 0 < m) (hn : 0 < n) (p : I) :
    covariance (fun w : E → Bool ↦ ((counts w).1 : ℝ)) (fun w ↦ ((counts w).2 : ℝ))
      (randomSubsetLaw fun _ ↦ p) =
      m * n * (p : ℝ) * (1 - p) ^ (m + n - 1) := by
  classical
  let P := randomSubsetLaw (fun _ : E ↦ p)
  let A (i : Fin m) := {w : E → Bool | ∀ j, w (i, j) = false}
  let B (j : Fin n) := {w : E → Bool | ∀ i, w (i, j) = false}
  let L (i : Fin m) := (A i).indicator (1 : (E → Bool) → ℝ)
  let R (j : Fin n) := (B j).indicator (1 : (E → Bool) → ℝ)
  have r : (fun w : E → Bool ↦ ((counts w).1 : ℝ)) = fun w ↦ ∑ i, L i w := by
    funext w; simp [counts, rows, L, A, Set.indicator]
  have c : (fun w : E → Bool ↦ ((counts w).2 : ℝ)) = fun w ↦ ∑ j, R j w := by
    funext w; simp [counts, rows, R, B, Set.indicator]
  have l2 (s : Set (E → Bool)) : MemLp (s.indicator (1 : (E → Bool) → ℝ)) 2 P :=
    (memLp_const (1 : ℝ)).indicator (Set.to_countable s).measurableSet.nullMeasurableSet
  have ij (i : Fin m) (j : Fin n) : covariance (L i) (R j) P = (p : ℝ) * (1 - p) ^ (m + n - 1) := by
    rw [covariance_eq_sub (l2 _) (l2 _)]
    have prod : L i * R j = (A i ∩ B j).indicator 1 := by
      funext w; by_cases a : w ∈ A i <;> by_cases b : w ∈ B j <;>
        simp [L, R, Set.indicator, a, b]
    rw [prod, integral_indicator_one (Set.toFinite _).measurableSet]
    rw [integral_indicator_one (Set.toFinite _).measurableSet,
      integral_indicator_one (Set.toFinite _).measurableSet]
    have both : P.real (A i ∩ B j) = (1 - (p : ℝ)) ^ (n + (m - 1)) := by
      simpa [A, B, P, Set.ofPred_and] using prescribed p {i} {j}
    have a : P.real (A i) = (1 - (p : ℝ)) ^ n := by
      simpa [A, P] using prescribed p {i} (∅ : Finset (Fin n))
    have b : P.real (B j) = (1 - (p : ℝ)) ^ m := by
      simpa [B, P] using prescribed p (∅ : Finset (Fin m)) {j}
    rw [both, a, b, ← pow_add, show n + (m - 1) = m + n - 1 by omega,
      show n + m = (m + n - 1) + 1 by omega, pow_succ]; ring
  rw [r, c, covariance_fun_sum_fun_sum (fun i ↦ l2 (A i)) (fun j ↦ l2 (B j))]
  change (∑ i, ∑ j, covariance (L i) (R j) P) = _
  simp_rw [ij]; simp [mul_assoc]

-- Apply the existing Scheffé lemma with counting measure and the discrete TV identity.
private lemma atoms_tv {X : Type*} [Countable X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : ℕ → Measure X) (Q : Measure X) [∀ i, IsProbabilityMeasure (P i)] [IsProbabilityMeasure Q]
    (h : ∀ x, Tendsto (fun i ↦ (P i).real {x}) atTop (𝓝 (Q.real {x}))) :
    Tendsto (fun i ↦ totalVariationDist (P i) Q) atTop (𝓝 0) := by
  let mass (M : Measure X) (x : X) := M.real {x}
  have norm1 (M : Measure X) [IsProbabilityMeasure M] : eLpNorm (mass M) 1 Measure.count = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable _).aestronglyMeasurable,
      lintegral_count]
    simpa only [mass, Measure.toPMF_apply, measureReal_def, Real.eNorm_toReal (measure_ne_top _ _)]
      using M.toPMF.tsum_coe
  have conv := MeasureTheory.scheffe_lemma (μ := Measure.count)
    (f := fun i ↦ mass (P i)) (g := mass Q)
    (fun _ ↦ (measurable_of_countable _).aestronglyMeasurable)
    (by change eLpNorm (mass Q) 1 Measure.count < ⊤; rw [norm1]; simp) (ae_of_all _ h)
    (by simp only [norm1]; exact tendsto_const_nhds)
  have norm_diff (i : ℕ) : (eLpNorm (mass (P i) - mass Q) 1 Measure.count).toReal =
      2 * totalVariationDist (P i) Q := by
    have tv := (tvDist_toMeasure_eq_tsum_abs_sub (P i).toPMF Q.toPMF).2
    simp only [Measure.toPMF_toMeasure, Measure.toPMF_apply] at tv
    rw [← MathlibExt.InformationTheory.MeasurePinsker.tvDist_eq_two_mul_totalVariationDist, tv,
      eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable _).aestronglyMeasurable,
      lintegral_count, ENNReal.tsum_toReal_eq (fun _ ↦ eNorm_ne_top)]
    apply tsum_congr; intro x
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)]; rfl
  have lim := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp conv).div_const 2
  simp only [ENNReal.toReal_zero, zero_div, Function.comp_def, norm_diff] at lim
  simpa [mul_div_cancel_left₀] using lim

private lemma critical_scales (p : ℕ → I) (c : ℝ)
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ) - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ n * (emptyProb (p n) n : ℝ)) atTop (𝓝 (Real.exp (-c))) ∧
    Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) * n * p n * (1 - (p n : ℝ)) ^ (n + n - 1)) atTop (𝓝 0) := by
  have loglim := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have small : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) := by
    have l := (hp.mul tendsto_one_div_atTop_nhds_zero_nat).add loglim
    simp only [mul_zero, add_zero] at l; apply l.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_apply]; have nz : (n : ℝ) ≠ 0 := by positivity
    field_simp; ring
  have qlim : Tendsto (fun n ↦ 1 - (p n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub small
  have L := SimpleGraph.RandomGraphIsolatedVertices.tendsto_mul_one_sub_pow c
    (fun n ↦ (p n : ℝ)) hp
  have rate : Tendsto (fun n : ℕ ↦ n * (emptyProb (p n) n : ℝ)) atTop (𝓝 (Real.exp (-c))) := by
    have h := L.mul qlim; rw [mul_one] at h; apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change _ = n * (1 - (p n : ℝ)) ^ n; rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
  refine ⟨small, rate, ?_⟩
  have h := (((L.mul rate).mul small).const_mul 2); simp only [mul_zero] at h
  apply h.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
  change 2 * ((n * (1 - (p n : ℝ)) ^ (n - 1) * (n * (1 - (p n : ℝ)) ^ n)) * (p n : ℝ)) = _
  rw [show n + n - 1 = (n - 1) + n by omega, pow_add]; ring

/-- **Independent Poisson limits for the two isolate counts.** For each $n$, take a bipartite
graph with $n$ vertices on each side and each edge present independently with probability $p_n$.
If $np_n-\log n\to c$ for a real number $c$, the joint law of the numbers of isolated left and
right vertices converges in total variation to the product of two Poisson laws of mean $e^{-c}$.

Source: joint-law refinement derived here from the bipartite isolate calculation in
Frieze and Karoński,
[§6.1, proof of Theorem 6.1, p. 100](https://www.math.cmu.edu/~af1p/Book.pdf#page=110). -/
public theorem critical_law (c : ℝ) (p : ℕ → I)
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ) - Real.log n) atTop (𝓝 c)) :
    let r : ℝ≥0 := ⟨Real.exp (-c), (Real.exp_pos _).le⟩
    Tendsto (fun n : ℕ ↦ totalVariationDist
      ((randomSubsetLaw (fun _ : Fin n × Fin n ↦ p n)).map counts)
      ((poissonMeasure r).prod (poissonMeasure r))) atTop (𝓝 0) := by
  intro r
  let Z := poissonMeasure r
  let _ : IsProbabilityMeasure Z := inferInstanceAs (IsProbabilityMeasure (poissonMeasure r))
  obtain ⟨_, rate, err⟩ := critical_scales p c hp
  let B (n : ℕ) := binomial n (emptyProb (p n) n)
  let _ (n : ℕ) : IsProbabilityMeasure (B n) :=
    inferInstanceAs (IsProbabilityMeasure (binomial _ _))
  have single := tendsto_binomial_real_singleton_poisson (N := id)
    (r := ⟨Real.exp (-c), (Real.exp_pos _).le⟩)
    (tendsto_zero_of_tendsto_mul_atTop rate) rate
  have lim := atoms_tv (fun n ↦ (B n).prod (B n)) (Z.prod Z) (fun z ↦ by
    obtain ⟨a, b⟩ := z; simp_rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
    exact (single a).mul (single b))
  have upper := err.add lim; rw [zero_add] at upper
  apply squeeze_zero' (.of_forall fun _ ↦ totalVariationDist_nonneg) _ upper
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (totalVariationDist_triangle (ν := (B n).prod (B n))).trans
    (add_le_add (decoupling hn hn (p n)) le_rfl)

/-- **Critical joint point probabilities.** For each $n$, let each edge between two sets of $n$
vertices be present independently with probability $p_n$. Suppose $np_n-\log n\to c\in\mathbb{R}$
and write $\lambda=e^{-c}$. For any fixed nonnegative integers $a,b$, the probability of exactly
$a$ isolated left vertices and $b$ isolated right vertices tends to
$e^{-2\lambda}\lambda^{a+b}/(a!b!)$.

Source: joint extension derived here of Frieze and Karoński's void calculation,
[§6.1, p. 100](https://www.math.cmu.edu/~af1p/Book.pdf#page=110). -/
public theorem critical_atom (c : ℝ) (p : ℕ → I)
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ) - Real.log n) atTop (𝓝 c)) (a b : ℕ) :
    let l := Real.exp (-c)
    Tendsto (fun n : ℕ ↦ (randomSubsetLaw (fun _ : Fin n × Fin n ↦ p n)).real
      {w | counts w = (a, b)}) atTop
      (𝓝 (Real.exp (-2 * l) * l ^ (a + b) / (a.factorial * b.factorial))) := by
  intro l
  let r : ℝ≥0 := ⟨l, (Real.exp_pos _).le⟩
  let Z := poissonMeasure r
  let _ : IsProbabilityMeasure Z := inferInstanceAs (IsProbabilityMeasure (poissonMeasure r))
  have e : (Z.prod Z).real {(a, b)} =
      Real.exp (-2 * l) * l ^ (a + b) / (a.factorial * b.factorial) := by
    rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
    change (poissonMeasure r).real {a} * (poissonMeasure r).real {b} = _
    rw [ProbabilityTheory.poissonMeasure_real_singleton,
      ProbabilityTheory.poissonMeasure_real_singleton]
    change (Real.exp (-l) * l ^ a / a.factorial) * (Real.exp (-l) * l ^ b / b.factorial) = _
    rw [show - 2 * l = (-l) + (-l) by ring, Real.exp_add, pow_add]; ring
  rw [← e]; apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ dist_nonneg) _ (critical_law c p hp)
  intro n; rw [Real.dist_eq]
  have h := MathlibExt.InformationTheory.MeasurePinsker.abs_sub_le_totalVariationDist
    (μ := (randomSubsetLaw (fun _ : Fin n × Fin n ↦ p n)).map counts) (ν := Z.prod Z)
    (measurableSet_singleton (a, b))
  rw [map_measureReal_apply (measurable_of_finite _) (measurableSet_singleton _)] at h; exact h

/-- **No isolated vertices at the bipartite threshold.** Consider a bipartite graph with $n$
vertices on each side and each edge present independently with probability $p_n$. If $np_n-\log
n\to c$ for a real number $c$, the probability that every vertex has a neighbor tends to
$\exp(-2e^{-c})$. This is an isolate event, not a perfect-matching event.

Source: Frieze and Karoński,
[§6.1, proof of Theorem 6.1, pp. 98–100](https://www.math.cmu.edu/~af1p/Book.pdf#page=110),
for the void calculation. The theorem on p. 98 states $c>0$; the arbitrary-real-offset version
here follows from `critical_atom`. -/
public theorem critical_void (c : ℝ) (p : ℕ → I)
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ) - Real.log n) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ (randomSubsetLaw (fun _ : Fin n × Fin n ↦ p n)).real
      {w | (∀ i, ∃ j, w (i, j) = true) ∧ ∀ j, ∃ i, w (i, j) = true})
      atTop (𝓝 (Real.exp (-2 * Real.exp (-c)))) := by
  have eq {n : ℕ} (w : Fin n × Fin n → Bool) : counts w = (0, 0) ↔
      (∀ i, ∃ j, w (i, j) = true) ∧ ∀ j, ∃ i, w (i, j) = true := by
    simp [counts, rows, Prod.mk.injEq, Finset.filter_eq_empty_iff]
  simpa only [eq, Nat.zero_add, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
    one_mul, div_one] using critical_atom c p hp 0 0

end MathlibExt.Combinatorics.BipartiteIsolates
