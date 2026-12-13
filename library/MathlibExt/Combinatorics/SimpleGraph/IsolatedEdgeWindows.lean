/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RandomGraphIsolatedVertices
public import Mathlib.Probability.Distributions.Poisson.Basic
import MathlibExt.Combinatorics.SimpleGraph.RandomGraphNoIsolated
import MathlibExt.Probability.Combinatorics.SecondMomentMethod
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appearance and disappearance of isolated edge-components

An isolated edge is present and neither endpoint touches any other present edge. On the
event that a given pair is isolated, the unnormalized mass of each remaining graph is its
ordinary product-law mass times the probability of that event. Conditioning gives the
ordinary law on two fewer vertices if the event has positive probability. Summing the
unnormalized identity over the marked pair gives `deletion` even when the event is null.
Iteration gives `factorial_moments`.

There are two Poisson windows. When $n^2p$ tends to $a$, the limiting mean is $a/2$.
When $2np-\log n-\log\log n$ tends to $c$, the limiting mean is $e^{-c}/4$. Between
these windows an edge-component exists with high probability, and above the second
window it does not. Below the first window the appearance theorem applies with $a=0$.
The count is not monotone with respect to adding edges. The proof of the intervening
regimes compares the **means**, using their unimodality as functions of $p$.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, authors' PDF of
December 8, 2026, [§2.1, (2.2), p. 32](https://www.math.cmu.edu/~af1p/Book.pdf#page=42)
and [§5.3, Exercise 5.3.8, p. 92](https://www.math.cmu.edu/~af1p/Book.pdf#page=102).
The marked deletion identity and the two critical Poisson profiles are derived here.
-/

open MeasureTheory Filter Topology Finset
open MathlibExt.Probability.Combinatorics.SecondMomentMethod
open MathlibExt.Probability.Combinatorics.RandomSubset
     MathlibExt.Combinatorics.RamseyErdosLowerBound
open scoped unitInterval NNReal
noncomputable section
namespace MathlibExt.Combinatorics.IsolatedEdges

variable {n : ℕ}
local notation "Ω" n => Pair n → Bool
private abbrev G (n : ℕ) (p : I) := randomSubsetLaw (fun _ : Pair n ↦ p)

/-- **An isolated edge.** The marked unordered pair is present and every other pair
meeting it is absent. Thus its two endpoints form a connected component of order two.

Source: Frieze and Karoński, *Introduction to Random Graphs*,
[§5.3, Exercise 5.3.8, p. 92](https://www.math.cmu.edu/~af1p/Book.pdf#page=102). -/
@[expose] public def IsComponent (w : Ω n) (e : Pair n) : Prop :=
  w e = true ∧ ∀ f, f ≠ e → ¬ Disjoint f.val e.val → w f = false

private instance (w : Ω n) (e : Pair n) : Decidable (IsComponent w e) :=
  inferInstanceAs (Decidable (_ ∧ ∀ f, f ≠ e → ¬ Disjoint f.val e.val → w f = false))

/-- **Graph interpretation of an edge-component.** For distinct $x,y$, their unordered
pair is an isolated edge exactly when each of the two has the other as its only neighbor
in the ordinary simple graph. In particular a second edge incident to either endpoint
invalidates the event, unlike ordinary edge or subgraph containment.

Source: the isolated-edge exercise posed by Frieze and Karoński,
[§5.3, Exercise 5.3.8, p. 92](https://www.math.cmu.edu/~af1p/Book.pdf#page=102). -/
public theorem component_iff (w : Ω n) {x y : Fin n} (hxy : x ≠ y) :
    IsComponent w ⟨{x, y}, card_pair hxy⟩ ↔ (pairGraph w).Adj x y ∧
      (∀ z, (pairGraph w).Adj x z → z = y) ∧ ∀ z, (pairGraph w).Adj y z → z = x := by
  let e : Pair n := ⟨{x, y}, card_pair hxy⟩
  constructor
  · rintro ⟨on, h⟩; refine ⟨⟨hxy, on⟩, ?_, ?_⟩
    · rintro z ⟨hz, edge⟩; by_contra ne; let f : Pair n := ⟨{x, z}, card_pair hz⟩
      have fe : f ≠ e := by
        intro eq; have mem : z ∈ e.val := eq ▸ (show z ∈ f.val by simp [f])
        simp [e, hz.symm, ne] at mem
      have meet : ¬ Disjoint f.val e.val := not_disjoint_iff.mpr ⟨x, by simp [f], by simp [e]⟩
      exact Bool.noConfusion (edge.symm.trans (h f fe meet))
    · rintro z ⟨hz, edge⟩; by_contra ne; let f : Pair n := ⟨{y, z}, card_pair hz⟩
      have fe : f ≠ e := by
        intro eq; have mem : z ∈ e.val := eq ▸ (show z ∈ f.val by simp [f])
        simp [e, hz.symm, ne] at mem
      have meet : ¬ Disjoint f.val e.val := not_disjoint_iff.mpr ⟨y, by simp [f], by simp [e]⟩
      exact Bool.noConfusion (edge.symm.trans (h f fe meet))
  · rintro ⟨⟨_, on⟩, hx, hy⟩; refine ⟨on, ?_⟩; intro f ne meet
    obtain ⟨a, b, ab, eq⟩ := card_eq_two.mp f.2
    obtain ⟨z, ha, hb⟩ := not_disjoint_iff.mp meet
    by_contra! live
    have ed : (pairGraph w).Adj a b := ⟨ab,
      by simpa only [show (⟨{a, b}, card_pair ab⟩ : Pair n) = f from Subtype.ext eq.symm]
        using Bool.eq_true_of_not_eq_false live⟩
    simp only [eq, mem_insert, mem_singleton] at ha hb
    apply ne; apply Subtype.ext; rw [eq]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rw [hx _ ed]
    · rw [hy _ ed, pair_comm]
    · rw [hx _ ed.symm, pair_comm]
    · rw [hy _ ed.symm]

/-- **Number of isolated edges.** Each component of order two is counted once, through
its unordered pair rather than through its two possible orientations.

Source: the isolated-edge exercise posed by Frieze and Karoński,
[§5.3, Exercise 5.3.8, p. 92](https://www.math.cmu.edu/~af1p/Book.pdf#page=102). -/
@[expose] public def count (w : Ω n) :=
  (univ.filter fun e ↦ w e = true ∧ ∀ f, f ≠ e → ¬ Disjoint f.val e.val → w f = false).card

/-- **Isolated-edge intensity.** Multiply the number of unordered pairs by the chance
that their edge is present and all other incident edges are absent.

Source: edge-component specialization of Frieze and Karoński,
[§2.1, (2.2), p. 32](https://www.math.cmu.edu/~af1p/Book.pdf#page=42). -/
@[expose] public def intensity (n : ℕ) (p : I) : ℝ := n.choose 2 * (p : ℝ) * (1 - p) ^ (2 * (n - 2))

private def label (e : Pair (n + 2)) : Fin n ↪ Fin (n + 2) :=
  let f := (e.valᶜ.equivFinOfCardEq (show e.valᶜ.card = n by simp [card_compl, e.2])).symm
  f.toEmbedding.trans (Function.Embedding.subtype _)
private lemma labels (e : Pair (n + 2)) : univ.image (label e) = e.valᶜ := by
  ext x; simp only [mem_image, mem_univ, true_and]; constructor
  · rintro ⟨a, rfl⟩; exact ((e.valᶜ.equivFinOfCardEq _).symm a).property
  · intro hx; exact ⟨e.valᶜ.equivFinOfCardEq (by simp [card_compl, e.2]) ⟨x, hx⟩, by simp [label]⟩
private def liftPair (e : Pair (n + 2)) : Pair n ↪ Pair (n + 2) where
  toFun a := ⟨a.val.map (label e), by simp [a.2]⟩
  inj' := fun _ _ h ↦ Subtype.ext ((Finset.map_injective _ ) (congrArg Subtype.val h))
private lemma image_iff (e f : Pair (n + 2)) : (∃ a, liftPair e a = f) ↔ Disjoint f.val e.val := by
  rw [← le_compl_iff_disjoint_right, ← labels, subset_univ_image_iff]; constructor
  · rintro ⟨a, rfl⟩; exact ⟨a.val, (map_eq_image ..).symm⟩
  · rintro ⟨s, h⟩
    have eq : s.map (label e) = f.val := by rwa [map_eq_image]
    exact ⟨⟨s, by simpa [← eq] using f.2⟩, Subtype.ext eq⟩
private lemma self_out (e : Pair (n + 2)) : ¬ ∃ a, liftPair e a = e := by
  rw [image_iff, disjoint_self]; intro eq; have h := e.2; simp [eq] at h
private lemma lifted_dis (e : Pair (n + 2)) (a : Pair n) :
    Disjoint (liftPair e a).val e.val := (image_iff ..).mp ⟨a, rfl⟩
private lemma lift_disjoint (e : Pair (n + 2)) (a b : Pair n) :
    Disjoint (liftPair e a).val (liftPair e b).val ↔ Disjoint a.val b.val := disjoint_map _

private def grow (e : Pair (n + 2)) (v : Ω n) (f : Pair (n + 2)) :=
  if h : ∃ a, liftPair e a = f then v h.choose else decide (f = e)
private lemma grow_in (e : Pair (n + 2)) (v : Ω n) (a : Pair n) :
    grow e v (liftPair e a) = v a := by
  have h : ∃ b, liftPair e b = liftPair e a := ⟨a, rfl⟩
  rw [grow, dite_eq_left h, (liftPair e).injective h.choose_spec]
private lemma grow_self (e : Pair (n + 2)) (v : Ω n) : grow e v e = true := by
  rw [grow, dite_eq_right (self_out e)]; simp
private lemma grow_iso (e : Pair (n + 2)) (v : Ω n) : IsComponent (grow e v) e := by
  refine ⟨grow_self .., fun f h ne ↦ ?_⟩; simp [grow, mt (image_iff e f).mp ne, h]
private lemma grow_eq {e : Pair (n + 2)} {w : (Pair (n + 2) → Bool)} (h : IsComponent w e) :
    grow e (w ∘ liftPair e) = w := by
  funext f; by_cases hit : ∃ a, liftPair e a = f
  · obtain ⟨a, rfl⟩ := hit; exact grow_in ..
  · by_cases eq : f = e
    · subst f; exact (grow_self ..).trans h.1.symm
    · simp [grow, hit, eq, h.2 f eq (mt (image_iff ..).mpr hit)]
private lemma lift_iso (e : Pair (n + 2)) (v : Ω n) (a : Pair n) :
    IsComponent (grow e v) (liftPair e a) ↔ IsComponent v a := by
  constructor
  · rintro ⟨h, hn⟩; refine ⟨(grow_in ..).symm.trans h, fun b ne meet ↦ ?_⟩
    rw [← grow_in e v b]; exact hn _ ((liftPair e).injective.ne ne) (mt (lift_disjoint ..).mp meet)
  · rintro ⟨h, hn⟩; refine ⟨(grow_in ..).trans h, fun b ne meet ↦ ?_⟩
    by_cases hit : ∃ d, liftPair e d = b
    · obtain ⟨d, rfl⟩ := hit; rw [grow_in]
      exact hn _ (fun eq ↦ ne (congrArg _ eq)) (mt (lift_disjoint ..).mpr meet)
    · have be : b ≠ e := fun eq ↦ meet (eq ▸ (lifted_dis e a).symm)
      simp [grow, hit, be]
private lemma grow_count (e : Pair (n + 2)) (v : Ω n) : count (grow e v) = 1 + count v := by
  classical
  let s := univ.filter (IsComponent v)
  have out : e ∉ s.map (liftPair e) := fun h ↦ self_out e
    (by obtain ⟨a, _, ha⟩ := mem_map.mp h; exact ⟨a, ha⟩)
  have eq : univ.filter (IsComponent (grow e v)) = insert e (s.map (liftPair e)) := by
    ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, Finset.mem_map]; constructor
    · intro h; by_cases fe : f = e
      · exact Or.inl fe
      · have hit : ∃ a, liftPair e a = f := by
          by_contra nh; have acc := h.1; rw [grow, dite_eq_right nh] at acc; simp [fe] at acc
        obtain ⟨a, rfl⟩ := hit
        exact Or.inr ⟨a, mem_filter.mpr ⟨mem_univ _, (lift_iso ..).mp h⟩, rfl⟩
    · rintro (rfl | ⟨a, ha, rfl⟩)
      · exact grow_iso ..
      · exact (lift_iso ..).mpr (mem_filter.mp ha).2
  change (univ.filter (IsComponent (grow e v))).card = 1 + s.card
  rw [eq, card_insert_of_notMem out, card_map, Nat.add_comm]

private lemma grow_mass (e : Pair (n + 2)) (p : I) (v : Ω n) :
    (G (n + 2) p).real {grow e v} = ((p : ℝ) * (1 - p) ^ (2 * n)) * (G n p).real {v} := by
  classical
  let s := univ.map (liftPair e)
  let w (f : Pair (n + 2)) : ℝ := if grow e v f then p else 1 - p
  have ed : e ∈ sᶜ := mem_compl.mpr (fun h ↦ self_out e
    (by obtain ⟨a, _, eq⟩ := Finset.mem_map.mp h; exact ⟨a, eq⟩))
  have extp : ∏ f ∈ s, w f = (G n p).real {v} := by
    rw [randomSubsetLaw_real_singleton]; simp [s, w, prod_map, grow_in]
  have sz : (sᶜ.erase e).card = 2 * n := by
    rw [card_erase_of_mem ed, card_compl]
    simp only [s, card_map, card_univ, Fintype.card_finset_len, Fintype.card_fin]
    have h : (n + 2).choose 2 = n.choose 2 + 2 * n + 1 := by
      simp [Nat.choose_succ_succ', Nat.choose_one_right]; omega
    omega
  have off : ∏ f ∈ sᶜ.erase e, w f = (1 - (p : ℝ)) ^ (2 * n) := by
    rw [← sz, ← Finset.prod_const]; apply prod_congr rfl; intro f hf
    have out : ¬ ∃ a, liftPair e a = f := fun ⟨a, eq⟩ ↦
      (mem_compl.mp (mem_of_mem_erase hf)) (Finset.mem_map.mpr ⟨a, mem_univ _, eq⟩)
    dsimp only [w]; rw [grow, dite_eq_right out]; simp [ne_of_mem_erase hf]
  rw [randomSubsetLaw_real_singleton]; change ∏ f, w f = _
  rw [← prod_mul_prod_compl s w, extp, ← prod_erase_mul sᶜ w ed, off,
    show w e = (p : ℝ) by simp [w, grow_self]]; ring

private lemma marked (e : Pair (n + 2)) (p : I) (f : ℕ → ℝ) :
    (∫ w, if IsComponent w e then f (count w) else 0 ∂G (n + 2) p) =
    ((p : ℝ) * (1 - p) ^ (2 * n)) * ∫ v, f (1 + count v) ∂G n p := by
  classical
  let emb : (Ω n) ↪ ((Pair (n + 2) → Bool)) := ⟨grow e, fun u v h ↦ funext fun a ↦ by
    simpa only [grow_in] using congrFun h (liftPair e a)⟩
  have eq : univ.filter (fun w ↦ IsComponent w e) = univ.map emb := by
    ext w; simp only [mem_filter, mem_univ, true_and, Finset.mem_map]
    exact ⟨fun h ↦ ⟨_, grow_eq h⟩, fun ⟨a, ha⟩ ↦ ha ▸ grow_iso e a⟩
  rw [integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite, mul_sum]
  simp only [smul_eq_mul, mul_ite, mul_zero, ← sum_filter, eq, sum_map]
  apply sum_congr rfl; intro v _; change (G _ p).real {grow e v} * f (count (grow e v)) = _
  rw [grow_mass, grow_count]; ring

/-- **Size-bias deletion identity.** If $X_N$ is the number of isolated edges of
$G(N,p)$ and $N=n+2$, then $E[X_N f(X_N)]=E[X_N]E[f(1+X_n)]$ for every real test
function. On fixing a marked edge-component, each remaining graph contributes its ordinary
product-law weight times the probability of the marked event. No conditioning on a null
event or division is needed at $p=0$ or $p=1$.

Source: derived here from the component counting in Frieze and Karoński,
[§2.1, (2.2), p. 32](https://www.math.cmu.edu/~af1p/Book.pdf#page=42). -/
public theorem deletion (n : ℕ) (p : I) (f : ℕ → ℝ) :
    (∫ w : Pair (n + 2) → Bool, (count w : ℝ) * f (count w) ∂randomSubsetLaw (fun _ ↦ p)) =
      intensity (n + 2) p * ∫ v : Pair n → Bool, f (1 + count v) ∂randomSubsetLaw (fun _ ↦ p) := by
  classical
  have eq (w : Pair (n + 2) → Bool) : (count w : ℝ) * f (count w) =
      ∑ e, if IsComponent w e then f (count w) else 0 := by
    simp [count, IsComponent, ← sum_filter, nsmul_eq_mul]
  simp_rw [eq]; rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  simp_rw [marked]; simp [intensity, nsmul_eq_mul, mul_assoc]

private lemma small_zero (h : n ≤ 1) (w : Ω n) : count w = 0 := by
  have empty : IsEmpty (Pair n) := Fintype.card_eq_zero_iff.mp
    (by simp [Fintype.card_finset_len, Nat.choose_eq_zero_of_lt (by omega : n < 2)])
  simp [count]

/-- **Mean number of edge-components.** The expected count is
$\binom n2 p(1-p)^{2(n-2)}$; for fewer than two vertices the count vanishes.

Source: Frieze and Karoński,
[§2.1, (2.2), p. 32](https://www.math.cmu.edu/~af1p/Book.pdf#page=42), specialized here. -/
public theorem mean_count (n : ℕ) (p : I) :
    (∫ w : Pair n → Bool, (count w : ℝ) ∂randomSubsetLaw (fun _ ↦ p)) = intensity n p := by
  rcases n with _ | (_ | n)
  · simp [small_zero (n := 0) (by decide), intensity]
  · simp [small_zero (n := 1) (by decide), intensity]
  · simpa using deletion n p (fun _ ↦ 1)

private def moment (n : ℕ) (p : I) (k : ℕ) := ∫ w : Pair n → Bool, ((count w).choose k : ℝ) ∂G n p
private lemma moment_step (n k : ℕ) (p : I) :
    moment n p (k + 1) = intensity n p * moment (n - 2) p k / (k + 1) := by
  rcases n with _ | (_ | n)
  · simp [moment, small_zero (n := 0) (by decide), intensity, Nat.choose_zero_succ]
  · simp [moment, small_zero (n := 1) (by decide), intensity, Nat.choose_zero_succ]
  · have h := deletion n p (fun x ↦ ((x - 1).choose k : ℝ))
    have eq (x : ℕ) : (x : ℝ) * ((x - 1).choose k : ℝ) = (k + 1) * (x.choose (k + 1) : ℝ) := by
      cases x with
      | zero => simp [Nat.choose_zero_succ]
      | succ x => exact_mod_cast (Nat.add_one_mul_choose_eq x k).trans (Nat.mul_comm ..)
    simp_rw [eq, integral_const_mul, show ∀ x : ℕ, 1 + x - 1 = x by omega] at h
    rw [eq_div_iff (by positivity), mul_comm]; exact h

/-- **Exact factorial moments.** The $k$th falling-factorial moment of the count is
the product of the isolated-edge intensities at $n,n-2,\ldots,n-2(k-1)$, at the same $p$.
If there is no room for $k$ disjoint edges, at least one factor is zero. The binomial moment
is this product divided by $k!$.

Source: derived here by iterating deletion for a marked pair in the binomial graph. Compare
Frieze and Karoński, [§2.1, (2.2), p. 32](https://www.math.cmu.edu/~af1p/Book.pdf#page=42),
for the tree-component count. Their Theorem 2.8 concerns trees on at least three vertices
in the fixed-edge-count model, not this exact formula. -/
public theorem factorial_moments (n k : ℕ) (p : I) :
    (∫ w : Pair n → Bool, ((count w).choose k : ℝ) ∂randomSubsetLaw (fun _ ↦ p)) =
      (∏ j ∈ range k, intensity (n - 2 * j) p) / k.factorial := by
  change moment n p k = _; induction k generalizing n with
  | zero => simp [moment]
  | succ k ih =>
    rw [moment_step, ih, prod_range_succ', Nat.factorial_succ]; push_cast
    simp only [Nat.sub_zero, show ∀ j, n - 2 - 2 * j = n - 2 * (j + 1) by intro j; omega]
    simp only [div_eq_mul_inv, mul_inv_rev]; ring

private def mass (n : ℕ) (p : I) (k : ℕ) := (G n p).real {w | count w = k}
private lemma mass_step {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (p : I) :
    mass n p (k + 1) = intensity n p * mass (n - 2) p k / (k + 1) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩
  have h := deletion d p (fun x ↦ if x = k + 1 then 1 else 0)
  have a (w : Pair (d + 2) → Bool) : (count w : ℝ) * (if count w = k + 1 then 1 else 0) =
      (k + 1) * {w | count w = k + 1}.indicator (1 : (Pair (d + 2) → Bool) → ℝ) w := by
    by_cases eq : count w = k + 1 <;> simp [Set.indicator, eq]
  have b (w : Pair d → Bool) : (if 1 + count w = k + 1 then (1 : ℝ) else 0) =
      {w | count w = k}.indicator 1 w := by
    simp [Set.indicator, show 1 + count w = k + 1 ↔ count w = k by omega]
  simp_rw [a, b, integral_const_mul, integral_indicator_one (Set.toFinite _).measurableSet] at h
  rw [eq_div_iff (by positivity), mul_comm]; exact h

open MathlibExt.Combinatorics.SimpleGraph.RandomGraphConnectivityWanted
  (alternatingChoose alternating_bounds)

private lemma sieve (n m : ℕ) (p : I) :
    (∑ k ∈ range (2 * m + 2), (-1 : ℝ) ^ k * moment n p k) ≤ mass n p 0 ∧
    mass n p 0 ≤ ∑ k ∈ range (2 * m + 1), (-1 : ℝ) ^ k * moment n p k := by
  let A := {w : Pair n → Bool | count w = 0}
  have ex (d : ℕ) : (∫ w, alternatingChoose (count w) d ∂G n p) =
      ∑ k ∈ range (d + 1), (-1 : ℝ) ^ k * moment n p k := by
    simp [alternatingChoose, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
      integral_const_mul, moment]
  have z : ∀ w, A.indicator (1 : (Pair n → Bool) → ℝ) w = if count w = 0 then 1 else 0 := by
    simp [A, Set.indicator]
  change _ ≤ (G n p).real A ∧ (G n p).real A ≤ _
  rw [← ex (2 * m + 1), ← ex (2 * m), ← integral_indicator_one (Set.toFinite A).measurableSet]
  constructor
  · exact integral_mono Integrable.of_finite Integrable.of_finite
      (fun w ↦ (z w).symm ▸ (alternating_bounds (count w) m).1)
  · exact integral_mono Integrable.of_finite Integrable.of_finite
      (fun w ↦ (z w).symm ▸ (alternating_bounds (count w) m).2)

private lemma void_limit (p : ℕ → I) (d : ℕ → ℕ) (r : ℝ)
    (h : ∀ j, Tendsto (fun n ↦ intensity (d n - 2 * j) (p n)) atTop (𝓝 r)) :
    Tendsto (fun n ↦ mass (d n) (p n) 0) atTop (𝓝 (Real.exp (-r))) := by
  let S (m : ℕ) := ∑ k ∈ range m, (-r) ^ k / k.factorial
  have ser : Tendsto S atTop (𝓝 (Real.exp (-r))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-r)).tendsto_sum_nat
  have bm (k : ℕ) : Tendsto (fun n ↦ moment (d n) (p n) k) atTop (𝓝 (r ^ k / k.factorial)) := by
    simpa [moment, factorial_moments] using
      (tendsto_finsetProd (range k) (fun j _ ↦ h j)).div_const (k.factorial : ℝ)
  have trunc (m : ℕ) : Tendsto (fun n ↦ ∑ k ∈ range m, (-1 : ℝ) ^ k * moment (d n) (p n) k)
      atTop (𝓝 (S m)) := by
    apply tendsto_finsetSum; intro k _
    simpa [← mul_div_assoc, ← mul_pow] using (bm k).const_mul ((-1 : ℝ) ^ k)
  apply tendsto_order.mpr; constructor
  · intro a ha; obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_order.mp ser |>.1 a ha)
    filter_upwards [tendsto_order.mp (trunc (2 * m + 2)) |>.1 a (hm _ (by omega))] with n hn
    exact hn.trans_le (sieve ..).1
  · intro a ha; obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_order.mp ser |>.2 a ha)
    filter_upwards [tendsto_order.mp (trunc (2 * m + 1)) |>.2 a (hm _ (by omega))] with n hn
    exact (sieve ..).2.trans_lt hn

private lemma shifted_atoms (p : ℕ → I) (r : ℝ)
    (h : ∀ s, Tendsto (fun n ↦ intensity (n - s) (p n)) atTop (𝓝 r)) (s k : ℕ) :
    Tendsto (fun n ↦ mass (n - s) (p n) k) atTop (𝓝 (Real.exp (-r) * r ^ k / k.factorial)) := by
  induction k generalizing s with
  | zero =>
    simpa using void_limit p (fun n ↦ n - s) r
      (fun j ↦ by simpa [Nat.sub_sub] using h (s + 2 * j))
  | succ k ih =>
    have L := ((h s).mul (ih (s + 2))).div_const ((k : ℝ) + 1)
    have eq : r * (Real.exp (-r) * r ^ k / k.factorial) / ((k : ℝ) + 1) =
        Real.exp (-r) * r ^ (k + 1) / (k + 1).factorial := by
      rw [Nat.factorial_succ, pow_succ]; push_cast; simp only [div_eq_mul_inv, mul_inv_rev]; ring
    rw [eq] at L; apply L.congr'; filter_upwards [eventually_ge_atTop (s + 2)] with n hn
    rw [mass_step (by omega : 2 ≤ n - s), Nat.sub_sub]

private lemma shift_intensity (p : ℕ → I) {a : ℝ} (hp : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0))
    (ha : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * p n * (1 - p n) ^ (2 * n)) atTop (𝓝 a)) (s : ℕ) :
    Tendsto (fun n ↦ intensity (n - s) (p n)) atTop (𝓝 (a / 2)) := by
  have q : Tendsto (fun n ↦ 1 - (p n : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hp
  have ratio (t : ℕ) : Tendsto (fun n : ℕ ↦ 1 - (t : ℝ) * (1 / n)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat.const_mul (t : ℝ))
  have L := ((((ha.mul (ratio s)).mul (ratio (s + 1))).div_const 2).div
    (q.pow (2 * s + 4)) (by simp))
  simp only [mul_one, one_pow, div_one] at L; apply L.congr'
  filter_upwards [eventually_ge_atTop (s + 2), q.eventually_ne one_ne_zero] with n hn hq
  have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Pi.div_apply]
  rw [intensity, Nat.cast_choose_two, Nat.cast_sub (by omega : s ≤ n),
    show 2 * n = 2 * (n - s - 2) + (2 * s + 4) by omega, pow_add]
  push_cast; field_simp; ring

/-- **Finite first- and second-moment bounds.** The probability of at least one
isolated edge is at most its mean and at least the mean divided by one plus the
mean for two fewer vertices (at the same $p$). These bounds apply at $p=0,1$ too.

Source: derived here by applying the two moment methods to the edge-components in
Frieze and Karoński,
[§5.3, Exercise 5.3.8, p. 92](https://www.math.cmu.edu/~af1p/Book.pdf#page=102). -/
public theorem presence_bounds (n : ℕ) (p : I) :
    let A := (randomSubsetLaw (fun _ : Pair (n + 2) ↦ p)).real {w | 0 < count w}
    intensity (n + 2) p / (1 + intensity n p) ≤ A ∧ A ≤ intensity (n + 2) p := by
  intro A; let X (w : Pair (n + 2) → Bool) := (count w : ℝ)
  have mnon (k) : 0 ≤ intensity k p := by
    unfold intensity; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) p.2.1)
      (pow_nonneg (sub_nonneg.mpr p.2.2) _)
  have x0 : 0 ≤ᵐ[G (n + 2) p] X := ae_of_all _ (fun _ ↦ Nat.cast_nonneg _)
  have mean : (∫ w, X w ∂G (n + 2) p) = intensity (n + 2) p := mean_count ..
  have sq : (∫ w, X w ^ 2 ∂G (n + 2) p) = intensity (n + 2) p * (1 + intensity n p) := by
    have h := deletion n p (fun i ↦ (i : ℝ))
    simpa [X, pow_two, Nat.cast_add, integral_add (integrable_const _)
      Integrable.of_finite, mean_count] using h
  have m2 := sq_integral_le_integral_sq_mul_measureReal_pos x0
    ((memLp_two_iff_integrable_sq (measurable_of_finite X).aestronglyMeasurable).mpr
      Integrable.of_finite)
  have m1 := measureReal_one_le_le_integral x0 Integrable.of_finite
  rw [mean, sq] at m2; rw [mean] at m1
  have pos : {w | 0 < X w} = {w | 0 < count w} := by ext; simp [X]
  have ge : {w | 1 ≤ X w} = {w | 0 < count w} := by ext; simp [X, Nat.one_le_cast]; omega
  rw [pos] at m2; rw [ge] at m1; refine ⟨?_, m1⟩
  have d : 0 < 1 + intensity n p := by linarith [mnon n]
  rw [div_le_iff₀ d]; rcases (mnon (n + 2)).eq_or_lt with z | h
  · rw [← z]; exact mul_nonneg measureReal_nonneg d.le
  · apply (le_of_mul_le_mul_left (a := intensity (n + 2) p) _ h)
    change _ ≤ _ * A at m2; nlinarith only [m2]

private lemma sparse_scale (p : ℕ → I) {a : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * p n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * p n * (1 - p n) ^ (2 * n)) atTop (𝓝 a) := by
  have hi : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have np : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 0) := by
    have l := h.mul hi; rw [mul_zero] at l; apply l.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'; field_simp
  have hp := ProbabilityTheory.tendsto_zero_of_tendsto_mul_atTop np
  have low := (tendsto_const_nhds (x := (1 : ℝ))).sub (np.const_mul 2)
  simp only [mul_zero, sub_zero] at low
  have pw : Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ)) ^ (2 * n)) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds
      (.of_forall fun n ↦ ?_) (.of_forall fun n ↦ ?_)
    · have h := one_add_mul_le_pow (a := -(p n : ℝ)) (by linarith [(p n).2.2]) (2 * n)
      push_cast at h; rw [← sub_eq_add_neg] at h; linarith
    · exact pow_le_one₀ (sub_nonneg.mpr (p n).2.2) (by linarith [(p n).2.1])
  exact ⟨hp, by simpa using h.mul pw⟩

private lemma logRatio (k : ℕ) : Tendsto (fun n : ℕ ↦ Real.log n ^ k / n) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
    tendsto_natCast_atTop_atTop

private lemma correction (p : ℕ → I) (hp : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0))
    (sq : Tendsto (fun n : ℕ ↦ n * (p n : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ Real.exp (2 * n * ((p n : ℝ) + Real.log (1 - p n)))) atTop (𝓝 1) := by
  have hl := (sq.const_mul (-2)).div ((tendsto_const_nhds (x := (1 : ℝ))).sub hp) (by norm_num)
  simp only [mul_zero, zero_div] at hl
  have z : Tendsto (fun n : ℕ ↦ 2 * n * ((p n : ℝ) + Real.log (1 - p n))) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    · filter_upwards [hp.eventually (gt_mem_nhds one_pos)] with n hn
      have q : 0 < 1 - (p n : ℝ) := sub_pos.mpr hn; have a := Real.one_sub_inv_le_log_of_pos q
      change _ / (1 - (p n : ℝ)) ≤ _; rw [div_le_iff₀ q]
      have b := mul_le_mul_of_nonneg_right a q.le
      rw [sub_mul, inv_mul_cancel₀ q.ne', one_mul] at b
      nlinarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg n)]
    · filter_upwards [hp.eventually (gt_mem_nhds one_pos)] with n hn
      have a := Real.log_le_sub_one_of_pos (sub_pos.mpr hn)
      nlinarith only [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg n)]
  simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto _).comp z

private lemma dense_scale (p : ℕ → I) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ 2 * n * (p n : ℝ) - Real.log n - Real.log (Real.log n)) atTop (𝓝 c)) :
    Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * p n * (1 - p n) ^ (2 * n))
        atTop (𝓝 (Real.exp (-c) / 2)) := by
  let L (n : ℕ) := Real.log n; let x (n : ℕ) := n * (p n : ℝ)
  let w (n : ℕ) := 2 * x n - L n - Real.log (L n)
  have hw : Tendsto w atTop (𝓝 c) := by simpa [w, x, L, mul_assoc] using h
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ll : Tendsto (fun n ↦ Real.log (L n) / L n) atTop (𝓝 0) := by
    simpa only [one_mul, add_zero, pow_one, Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hl
  have inv := tendsto_inv_atTop_zero.comp hl
  have norm : Tendsto (fun n ↦ x n / L n) atTop (𝓝 (1 / 2 : ℝ)) := by
    have t := (((tendsto_const_nhds (x := (1 : ℝ))).add ll).add (hw.mul inv)).div_const 2
    simp only [add_zero, mul_zero] at t; apply t.congr'
    filter_upwards [hl.eventually_ne_atTop 0] with n hn
    dsimp [w]; field_simp; ring
  have hp : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) := by
    have t := norm.mul (logRatio 1); rw [mul_zero] at t; apply t.congr'
    filter_upwards [hl.eventually_ne_atTop 0, eventually_gt_atTop 0] with n hn hpos
    have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    change Real.log n ≠ 0 at hn; dsimp [x, L]; field_simp
  have sq : Tendsto (fun n : ℕ ↦ n * (p n : ℝ) ^ 2) atTop (𝓝 0) := by
    have t := (norm.pow 2).mul (logRatio 2); rw [mul_zero] at t; apply t.congr'
    filter_upwards [hl.eventually_ne_atTop 0, eventually_gt_atTop 0] with n hn hpos
    have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
    change Real.log n ≠ 0 at hn; dsimp [x, L]; field_simp
  have expw := (Real.continuous_exp.tendsto _).comp hw.neg
  have t := (norm.mul expw).mul (correction p hp sq)
  rw [mul_one, one_div, mul_comm, ← div_eq_mul_inv] at t
  refine ⟨hp, t.congr' ?_⟩
  filter_upwards [hl.eventually_gt_atTop 0, eventually_gt_atTop 0,
    hp.eventually (gt_mem_nhds one_pos)] with n hlp hn hlt
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn; have q : 0 < 1 - (p n : ℝ) := sub_pos.mpr hlt
  change (x n / L n) * Real.exp (-(w n)) * Real.exp (2 * n * ((p n : ℝ) + Real.log (1 - p n))) = _
  have arg : -w n + 2 * n * ((p n : ℝ) + Real.log (1 - p n)) =
      Real.log n + Real.log (L n) + (2 * n) * Real.log (1 - p n) := by
    dsimp [w, L, x]; ring
  rw [mul_assoc, ← Real.exp_add, arg, Real.exp_add, Real.exp_add,
    Real.exp_log hnp, Real.exp_log hlp,
    show (2 : ℝ) * n = ((2 * n : ℕ) : ℝ) by push_cast; rfl, Real.exp_nat_mul, Real.exp_log q]
  dsimp only [x]; field_simp [hlp.ne']

/-- **First Poisson window: appearance.** If $n^2 p_n\to a$, every fixed count $k$ of
isolated edges has limiting mass $e^{-a/2}(a/2)^k/k!$. This includes $a=0$.

Source: critical profile derived here for the sparse threshold in Frieze and Karoński,
[§5.3, Exercise 5.3.8, p. 92](https://www.math.cmu.edu/~af1p/Book.pdf#page=102);
[§2.1, (2.2), p. 32](https://www.math.cmu.edu/~af1p/Book.pdf#page=42). -/
public theorem appearance (p : ℕ → I) {a : ℝ≥0}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * p n) atTop (𝓝 (a : ℝ))) (k : ℕ) :
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | count w = k}) atTop
      (𝓝 ((ProbabilityTheory.poissonMeasure (a / 2)).real {k})) := by
  obtain ⟨hp, ha⟩ := sparse_scale p h
  simpa [mass, ProbabilityTheory.poissonMeasure_real_singleton] using
    shifted_atoms p ((a : ℝ) / 2) (shift_intensity p hp ha) 0 k

/-- **Second Poisson window: disappearance.** If $2np_n-\log n-\log\log n\to c$,
the fixed-count probabilities converge to those of a Poisson law of mean $e^{-c}/4$.
Adding another edge incident to either endpoint destroys isolation even when it leaves
the original edge in place.

Source: critical profile derived here for the upper threshold in Frieze and Karoński,
[§5.3, Exercise 5.3.8, p. 92](https://www.math.cmu.edu/~af1p/Book.pdf#page=102);
[§2.1, (2.2), p. 32](https://www.math.cmu.edu/~af1p/Book.pdf#page=42). -/
public theorem disappearance (p : ℕ → I) (c : ℝ)
    (h : Tendsto (fun n : ℕ ↦ 2 * n * (p n : ℝ) - Real.log n - Real.log (Real.log n)) atTop (𝓝 c))
    (k : ℕ) :
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | count w = k}) atTop
      (𝓝 ((ProbabilityTheory.poissonMeasure ⟨Real.exp (-c) / 4, by positivity⟩).real {k})) := by
  obtain ⟨hp, ha⟩ := dense_scale p c h
  have t := shifted_atoms p (Real.exp (-c) / 2 / 2) (shift_intensity p hp ha) 0 k
  rw [show Real.exp (-c) / 2 / 2 = Real.exp (-c) / 4 by ring] at t
  let r : ℝ≥0 := ⟨Real.exp (-c) / 4, by positivity⟩
  change Tendsto _ _ (𝓝 ((ProbabilityTheory.poissonMeasure r).real {k}))
  rw [ProbabilityTheory.poissonMeasure_real_singleton r k,
    show (r : ℝ) = Real.exp (-c) / 4 from rfl]
  simpa only [mass, G, Nat.sub_zero] using t

private lemma presence_of_zero {p : ℕ → I} {l : ℝ}
    (h : Tendsto (fun n ↦ mass n (p n) 0) atTop (𝓝 l)) :
    Tendsto (fun n ↦ (G n (p n)).real {w | 0 < count w}) atTop (𝓝 (1 - l)) := by
  apply ((tendsto_const_nhds (x := (1 : ℝ))).sub h).congr; intro n
  rw [show {w : Pair n → Bool | 0 < count w} = {w | count w = 0}ᶜ
    by ext; simp [Nat.pos_iff_ne_zero],
    probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]; rfl

/-- **Presence probabilities at both windows.** If $n^2p_n\to a\ge0$, the probability of
an isolated edge tends to $1-e^{-a/2}$. If $2np_n-\log n-\log\log n\to c$, it tends to
$1-\exp(-e^{-c}/4)$.

Source: both endpoint refinements derived here from the windows in Frieze and Karoński,
[§5.3, Exercise 5.3.8, p. 92](https://www.math.cmu.edu/~af1p/Book.pdf#page=102). -/
public theorem presence_windows (p : ℕ → I) (a : ℝ≥0) (c : ℝ) :
    let P (n : ℕ) := (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | 0 < count w}
    (Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * p n) atTop (𝓝 (a : ℝ)) →
      Tendsto P atTop (𝓝 (1 - Real.exp (-(a : ℝ) / 2)))) ∧
    (Tendsto (fun n : ℕ ↦ 2 * n * (p n : ℝ) - Real.log n - Real.log (Real.log n)) atTop (𝓝 c) →
      Tendsto P atTop (𝓝 (1 - Real.exp (-Real.exp (-c) / 4)))) := by
  constructor
  · intro h; apply presence_of_zero
    simpa [mass, G, ProbabilityTheory.poissonMeasure_real_singleton, neg_div] using
      appearance p h 0
  · intro h; apply presence_of_zero; have t := disappearance p c h 0
    let r : ℝ≥0 := ⟨Real.exp (-c) / 4, by positivity⟩
    change Tendsto _ _ (𝓝 ((ProbabilityTheory.poissonMeasure r).real {0})) at t
    rw [ProbabilityTheory.poissonMeasure_real_singleton r 0,
      show (r : ℝ) = Real.exp (-c) / 4 from rfl] at t
    simpa [mass, neg_div] using t

private lemma high_calibration (c : ℝ) : ∃ p : ℕ → I,
    (∀ᶠ n : ℕ in atTop, 2 * n * (p n : ℝ) = Real.log n + Real.log (Real.log n) + c) ∧
    (∀ᶠ n : ℕ in atTop, 1 ≤ n * (p n : ℝ)) := by
  let f (n : ℕ) := (Real.log n + Real.log (Real.log n) + c) / (2 * n)
  let p (n : ℕ) := Set.projIcc 0 1 zero_le_one (f n)
  have logtop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨p, ?_⟩
  have ev : ∀ᶠ n : ℕ in atTop, 2 * n * (p n : ℝ) =
      Real.log n + Real.log (Real.log n) + c ∧ 1 ≤ n * (p n : ℝ) := by
    have little := (logRatio 1).add (tendsto_one_div_atTop_nhds_zero_nat.const_mul c)
    simp only [mul_zero, add_zero, pow_one] at little
    filter_upwards [eventually_gt_atTop 0, logtop.eventually_ge_atTop (max 1 (2 - c)),
      (logRatio 1).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      little.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hL hlog hLc
    change max 1 (2 - c) ≤ Real.log n at hL
    have hl := le_trans (le_max_left ..) hL; have hc := le_trans (le_max_right ..) hL
    have hll := Real.log_nonneg hl; have upper := Real.log_le_self (by linarith : 0 ≤ Real.log n)
    have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    simp only [pow_one] at hlog; change Real.log n / n + c * (1 / n) < 1 / 2 at hLc
    have hb : Real.log n + c < (1 / 2) * (n : ℝ) :=
      (div_lt_iff₀ pos).mp (by simpa [add_div, div_eq_mul_inv, add_mul] using hLc)
    rw [div_lt_iff₀ pos] at hlog
    have hmem : f n ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
    have eq : (p n : ℝ) = f n := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hmem)
    rw [eq]; unfold f; constructor
    · field_simp
    · rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith [mul_nonneg (by linarith : 0 ≤
        Real.log n + Real.log (Real.log n) + c - 2) pos.le]
  exact ⟨ev.mono (fun _ h ↦ h.1), ev.mono (fun _ h ↦ h.2)⟩

private lemma low_calibration (a : ℝ≥0) :
    ∃ p : ℕ → I, ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 * p n = a := by
  refine ⟨fun n ↦ Set.projIcc 0 1 zero_le_one ((a : ℝ) / (n : ℝ) ^ 2), ?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (a + 1 : ℝ)] with n hn ha
  change (a : ℝ) + 1 ≤ n at ha; have pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmem : (a : ℝ) / (n : ℝ) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity,
    (div_le_one (by positivity)).mpr (by nlinarith [a.2, sq_nonneg ((n : ℝ) - 1)])⟩
  rw [Set.projIcc_of_mem zero_le_one hmem]; dsimp; field_simp

private lemma shape (k : ℕ) :
    MonotoneOn (fun x : ℝ ↦ x * (1 - x) ^ (k + 1)) (Set.Icc 0 (1 / ((k : ℝ) + 2))) ∧
    AntitoneOn (fun x : ℝ ↦ x * (1 - x) ^ (k + 1)) (Set.Icc (1 / ((k : ℝ) + 2)) 1) := by
  have dif (x : ℝ) : HasDerivAt (fun x : ℝ ↦ x * (1 - x) ^ (k + 1))
      ((1 - x) ^ k * (1 - ((k : ℝ) + 2) * x)) x := by
    convert! (hasDerivAt_id x).mul
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).pow (k + 1)) using 1
    simp [pow_succ]; ring
  have kp : 0 < (k : ℝ) + 2 := by positivity
  constructor
  · apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc ..) (by fun_prop)
      (fun x _ ↦ (dif x).hasDerivWithinAt)
    intro x hx; have h := (interior_subset hx).2; rw [le_div_iff₀ kp] at h
    apply mul_nonneg (pow_nonneg _ _) <;>
      nlinarith [Nat.cast_nonneg (α := ℝ) k, (interior_subset hx).1,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (interior_subset hx).1]
  · apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..) (by fun_prop)
      (fun x _ ↦ (dif x).hasDerivWithinAt)
    intro x hx; have h := (interior_subset hx).1; rw [div_le_iff₀ kp] at h
    exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (sub_nonneg.mpr (interior_subset hx).2) _)
      (by linarith)

private lemma switches {n : ℕ} (hn : 4 ≤ n) (p q : I) (hpq : p ≤ q) :
    ((2 * (n : ℝ) - 3) * (q : ℝ) ≤ 1 → intensity n p ≤ intensity n q) ∧
    (1 ≤ (2 * (n : ℝ) - 3) * (p : ℝ) → intensity n q ≤ intensity n p) := by
  let k := 2 * n - 5; have he : 2 * (n - 2) = k + 1 := by dsimp [k]; omega
  have kn : (k : ℝ) + 2 = 2 * n - 3 := by dsimp [k]; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have kp : 0 < (k : ℝ) + 2 := by positivity
  have hpq' : (p : ℝ) ≤ q := hpq
  simp only [intensity, he, mul_assoc]; constructor
  · intro h; rw [← kn, mul_comm, ← le_div_iff₀ kp] at h
    exact mul_le_mul_of_nonneg_left ((shape k).1 ⟨p.2.1, hpq'.trans h⟩ ⟨q.2.1, h⟩ hpq')
      (Nat.cast_nonneg _)
  · intro h; rw [← kn, mul_comm, ← div_le_iff₀ kp] at h
    exact mul_le_mul_of_nonneg_left ((shape k).2 ⟨h, p.2.2⟩ ⟨h.trans hpq', q.2.2⟩ hpq')
      (Nat.cast_nonneg _)

private lemma select_high {u : ℝ} (hu : 0 < u) : ∃ (q : ℕ → I) (c : ℝ),
    (∀ᶠ n : ℕ in atTop, 2 * n * (q n : ℝ) - Real.log n - Real.log (Real.log n) = c) ∧
    (∀ᶠ n : ℕ in atTop, 1 ≤ n * (q n : ℝ)) ∧ Tendsto (fun n ↦ intensity n (q n)) atTop (𝓝 u) ∧
    Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 0) := by
  let c := -Real.log (4 * u); obtain ⟨q, hq, hlarge⟩ := high_calibration c
  have he : ∀ᶠ n : ℕ in atTop, 2 * n * (q n : ℝ) - Real.log n - Real.log (Real.log n) = c :=
    hq.mono (fun n h ↦ by rw [h]; ring)
  have ⟨small, scale⟩ := dense_scale q c (tendsto_const_nhds.congr' (he.mono fun _ e ↦ e.symm))
  have t := shift_intensity q small scale 0
  have eq : Real.exp (-c) / 2 / 2 = u := by
    dsimp [c]; rw [neg_neg, Real.exp_log (by positivity)]; ring
  exact ⟨q, c, he, hlarge, by simpa [eq] using t, small⟩

private lemma from_bounds (n : ℕ) (hn : 2 ≤ n) (p : I) :
    intensity n p / (1 + intensity (n - 2) p) ≤ (G n p).real {w | 0 < count w} ∧
    (G n p).real {w | 0 < count w} ≤ intensity n p := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := ⟨n - 2, by omega⟩; exact presence_bounds d p

/-- **Above the disappearance window.** If $2np_n-\log n-\log\log n\to+\infty$,
the probability of any isolated edge tends to zero. It is the intensity, not the
component-presence event, that decreases past its mode.

Source: the isolated-edge exercise posed by Frieze and Karoński,
[§5.3, Exercise 5.3.8, p. 92](https://www.math.cmu.edu/~af1p/Book.pdf#page=102). -/
public theorem above_window (p : ℕ → I)
    (h : Tendsto (fun n : ℕ ↦ 2 * n * (p n : ℝ) - Real.log n - Real.log (Real.log n)) atTop atTop) :
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | 0 < count w})
      atTop (𝓝 0) := by
  apply tendsto_order.mpr; constructor
  · intro a ha; exact .of_forall fun n ↦ ha.trans_le measureReal_nonneg
  · intro b hb; obtain ⟨q, c, qeq, mode, qlim, _⟩ := select_high (u := b / 2) (by positivity)
    filter_upwards [eventually_ge_atTop 4, h.eventually_ge_atTop c, qeq, mode,
      qlim.eventually (gt_mem_nhds (show b / 2 < b by linarith))] with n hn hp hq hm ht
    have pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have n3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    have le : q n ≤ p n := by
      change (q n : ℝ) ≤ p n
      apply le_of_mul_le_mul_left (a := 2 * (n : ℝ)) _ (by positivity); linarith
    have down : 1 ≤ (2 * (n : ℝ) - 3) * q n := by
      nlinarith [mul_nonneg (sub_nonneg.mpr n3) (q n).2.1]
    exact ((from_bounds n (by omega) (p n)).2.trans
      ((switches hn (q n) (p n) le).2 down)).trans_lt ht

private lemma between_intensity (p : ℕ → I)
    (lo : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * p n) atTop atTop)
    (hi : Tendsto (fun n : ℕ ↦ 2 * n * (p n : ℝ) - Real.log n - Real.log (Real.log n))
      atTop atBot) :
    Tendsto (fun n ↦ intensity n (p n)) atTop atTop ∧ Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) := by
  have upper {u : ℝ} (hu : 0 < u) : ∃ q : ℕ → I, (∀ᶠ n in atTop, p n ≤ q n) ∧
      Tendsto (fun n ↦ intensity n (q n)) atTop (𝓝 u) ∧
      Tendsto (fun n ↦ (q n : ℝ)) atTop (𝓝 0) := by
    obtain ⟨q, c, eq, _, l, sm⟩ := select_high hu
    refine ⟨q, ?_, l, sm⟩
    filter_upwards [eq, hi.eventually_le_atBot c, eventually_gt_atTop 0] with n h hc hn
    change (p n : ℝ) ≤ q n
    apply le_of_mul_le_mul_left (a := 2 * (n : ℝ)) _ (by positivity); linarith
  constructor
  · apply tendsto_atTop.mpr; intro a
    let u := |a|+1; have up : 0 < u := by dsimp [u]; positivity
    have au : a < u := by dsimp [u]; linarith [le_abs_self a]
    obtain ⟨q, hq, lq, _⟩ := upper up
    let b : ℝ≥0 := ⟨2 * u, by positivity⟩; obtain ⟨r, hr⟩ := low_calibration b
    obtain ⟨sm, scale⟩ := sparse_scale r (a := (b : ℝ))
      (tendsto_const_nhds.congr' (hr.mono fun _ e ↦ e.symm))
    have lr := shift_intensity r sm scale 0
    simp only [Nat.sub_zero, show (b : ℝ) / 2 = u by change 2 * u / 2 = u; ring] at lr
    filter_upwards [eventually_ge_atTop 4, hq, hr, lo.eventually_ge_atTop (b : ℝ),
      lr.eventually (lt_mem_nhds au), lq.eventually (lt_mem_nhds au)]
      with n hn hq hr hlo hleft hright
    have pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have le : r n ≤ p n := by
      change (r n : ℝ) ≤ p n
      apply le_of_mul_le_mul_left (a := (n : ℝ) ^ 2) _ (by positivity); linarith
    rcases le_total ((2 * (n : ℝ) - 3) * (p n : ℝ)) 1 with up | down
    · exact hleft.le.trans ((switches hn _ _ le).1 up)
    · exact hright.le.trans ((switches hn _ _ hq).2 down)
  · obtain ⟨q, hq, _, small⟩ := upper zero_lt_one
    exact squeeze_zero' (.of_forall fun n ↦ (p n).2.1) hq small

/-- **Isolated edges between their two thresholds.** If $n^2p_n\to\infty$ while
$2np_n-\log n-\log\log n\to-\infty$, at least one isolated edge exists with probability
tending to one. This and the two zero-probability regimes describe a nonmonotone event.

Source: the isolated-edge exercise posed by Frieze and Karoński,
[§5.3, Exercise 5.3.8, p. 92](https://www.math.cmu.edu/~af1p/Book.pdf#page=102);
the proof compares the intensity at different probabilities for each fixed graph order. -/
public theorem between_windows (p : ℕ → I)
    (lo : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * p n) atTop atTop)
    (hi : Tendsto (fun n : ℕ ↦ 2 * n * (p n : ℝ) - Real.log n - Real.log (Real.log n))
      atTop atBot) :
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | 0 < count w})
      atTop (𝓝 1) := by
  obtain ⟨large, small⟩ := between_intensity p lo hi
  have qlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub small).pow 4
  simp only [sub_zero, one_pow] at qlim
  have lower := qlim.div ((qlim.mul large.inv_tendsto_atTop).add_const 1) (by norm_num)
  simp only [mul_zero, zero_add, div_one] at lower
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds _
    (.of_forall fun n ↦ measureReal_le_one)
  filter_upwards [large.eventually_gt_atTop 0, small.eventually (gt_mem_nhds one_pos),
    eventually_ge_atTop 4] with n hm hp hn
  let q := 1 - (p n : ℝ); let a := intensity n (p n); let b := intensity (n - 2) (p n)
  have qp : 0 < q := sub_pos.mpr hp; change 0 < a at hm
  have bn : 0 ≤ b := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (p n).2.1) (pow_nonneg qp.le _)
  have cmp : b * q ^ 4 ≤ a := by
    dsimp only [a, b, intensity]
    rw [mul_assoc, ← pow_add, show 2 * (n - 2 - 2) + 4 = 2 * (n - 2) by omega]
    have pp := (p n).2.1; gcongr; omega
  apply le_trans _ (from_bounds n (by omega) (p n)).1
  change q ^ 4 / (q ^ 4 * a⁻¹ + 1) ≤ a / (1 + b)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]; field_simp
  nlinarith [mul_le_mul_of_nonneg_left cmp hm.le]

/-- **Both critical scalings are realized by edge probabilities.** For any lower
parameter $a\ge 0$ and upper offset $c$, there are unit-interval sequences equal to
the nominal critical scales eventually; no assumptions on the first finitely many
sizes or on the sign of $c$ are necessary.

Source: nonvacuity of the two profiles derived here for Frieze and Karoński,
[§5.3, Exercise 5.3.8, p. 92](https://www.math.cmu.edu/~af1p/Book.pdf#page=102). -/
public theorem window_sequences (a : ℝ≥0) (c : ℝ) : ∃ p q : ℕ → I,
    (∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 * p n = a) ∧
    ∀ᶠ n : ℕ in atTop, 2 * n * (q n : ℝ) = Real.log n + Real.log (Real.log n) + c := by
  obtain ⟨p, hp⟩ := low_calibration a; obtain ⟨q, hq, _⟩ := high_calibration c
  exact ⟨p, q, hp, hq⟩

end MathlibExt.Combinatorics.IsolatedEdges
