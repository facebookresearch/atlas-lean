/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RandomGraphIsolatedVertices
import MathlibExt.Probability.Combinatorics.FairRandomSubset
import MathlibExt.Probability.Combinatorics.SecondMomentMethod
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Distributions.Poisson.PoissonLimitThm
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First stars and the maximum-degree window

In the independent-edge graph $G(n,p_n)$, for fixed $d\ge2$ and finite $a$ with
$n^{d+1}p_n^d\to a$, a vertex of degree at least $d$ is
usually the center of an isolated star. Distinct such components
have disjoint supports. Mark one, remove its vertices, and factor the product
measure on the untouched pairs. Iterating gives exact falling factorial moments;
in particular, edges between two marked supports incur the absence cost only once.

The probability of any non-isolated copy is bounded by the difference of the first moments.
This vanishes at the stated scale, so all the star and vertex counts share the
same Poisson law. Its zero atom gives the maximum-degree profile. At $d=1$ the
center is not unique: instead count all edges and exclude wedges to get twice a
Poisson variable for the number of degree-one or nonisolated vertices.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, §3.1,
Theorem 3.2(i)–(ii), (3.5)–(3.7), pp. 59–60, for the exact-degree laws; §2.1, proof of
Theorem 2.3, pp. 29–30, for isolated two-stars. The general component count,
four-count comparison and maximum-degree reduction are derived here.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Finset unitInterval
open MathlibExt.Probability.Combinatorics.RandomSubset
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Probability.Combinatorics.SecondMomentMethod
namespace MathlibExt.Combinatorics.FirstStarWindow
variable {n : ℕ}
local notation "V" => Fin n
local notation "Ω" => Pair n → Bool

private abbrev G (n : ℕ) (p : I) := randomSubsetLaw (fun _ : Pair n ↦ p)

private abbrev Pat (n : ℕ) := Σ _ : Fin n, Finset (Fin n)

private def support (a : Pat n) := insert a.1 a.2

private def cand (R : Finset V) (d : ℕ) : Finset (Pat n) :=
  R.sigma fun i ↦ (R.erase i).powersetCard d

private lemma valid {R : Finset V} {d} {a : Pat n} (h : a ∈ cand R d) :
    a.1 ∈ R ∧ a.2 ⊆ R ∧ a.1 ∉ a.2 ∧ a.2.card = d := by
  obtain ⟨v, s⟩ := a
  obtain ⟨m, h⟩ := mem_sigma.mp h
  obtain ⟨ss, c⟩ := mem_powersetCard.mp h
  exact ⟨m, ss.trans (erase_subset ..), fun v ↦ notMem_erase _ _ (ss v), c⟩

private lemma mem_cand {R : Finset V} {d} {a : Pat n} :
    a ∈ cand R d ↔ support a ⊆ R ∧ a.1 ∉ a.2 ∧ a.2.card = d := by
  constructor
  · intro h
    obtain ⟨v, s, n, c⟩ := valid h
    exact ⟨insert_subset v s, n, c⟩
  · rintro ⟨sub, n, c⟩
    exact mem_sigma.mpr ⟨sub (mem_insert_self ..),
      mem_powersetCard.mpr ⟨fun j hj ↦ mem_erase.mpr
        ⟨fun eq ↦ n (eq ▸ hj), sub (mem_insert_of_mem hj)⟩, c⟩⟩

private lemma size_supp {R : Finset V} {d} {a : Pat n} (h : a ∈ cand R d) :
    (support a).card = d + 1 := by
  rw [support, card_insert_of_notMem (valid h).2.2.1, (valid h).2.2.2]

private lemma cand_card (R : Finset V) (d : ℕ) :
    (cand R d).card = R.card * (R.card - 1).choose d := by
  rw [cand, card_sigma]
  calc _ = ∑ _i ∈ R, (R.card - 1).choose d :=
         sum_congr rfl fun i hi ↦ by rw [card_powersetCard, card_erase_of_mem hi]
       _ = _ := by simp

private def edge (i j : V) (h : i ≠ j) : Pair n := ⟨{i, j}, card_pair h⟩

private def req (a : Pat n) := (pairsIn (support a)).filter fun e ↦ a.1 ∈ e.val

private def touch (R : Finset V) (a : Pat n) := pairsIn R \ pairsIn (R \ support a)

private def Live (w : Ω) (a : Pat n) := w ∈ containsEvent (req a)

private def Iso (R : Finset V) (w : Ω) (a : Pat n) := Live w a ∧ w ∈ avoidEvent (touch R a \ req a)

private instance (R : Finset V) (w : Ω) (a : Pat n) : Decidable (Iso R w a) :=
  inferInstanceAs (Decidable ((∀ e ∈ req a, w e = true) ∧
    ∀ e ∈ touch R a \ req a, w e = false))

private def cnt (R : Finset V) (d : ℕ) (w : Ω) := (cand R d).filter (Iso R w) |>.card

private lemma inside {R : Finset V} {e : Pair n} : e ∈ pairsIn R ↔ e.val ⊆ R := by
  simp [pairsIn]

private lemma in_req {a : Pat n} {e : Pair n} : e ∈ req a ↔ e.val ⊆ support a ∧ a.1 ∈ e.val := by
  simp [req, inside]

private lemma in_touch {R : Finset V} {a : Pat n} {e : Pair n} :
    e ∈ touch R a ↔ e.val ⊆ R ∧ ¬ Disjoint e.val (support a) := by
  simp only [touch, Finset.mem_sdiff, inside]
  constructor
  · rintro ⟨s, out⟩
    exact ⟨s, fun dis ↦ out (fun i hi ↦ Finset.mem_sdiff.mpr
      ⟨s hi, fun h ↦ disjoint_left.mp dis hi h⟩)⟩
  · rintro ⟨s, meet⟩
    exact ⟨s, fun sub ↦ meet (disjoint_left.mpr (fun i hi ↦ (Finset.mem_sdiff.mp (sub hi)).2))⟩

private lemma req_sub {R : Finset V} {d} {a : Pat n} (h : a ∈ cand R d) : req a ⊆ touch R a := by
  intro e he
  obtain ⟨s, v⟩ := in_req.mp he
  exact in_touch.mpr ⟨s.trans (mem_cand.mp h).1, not_disjoint_iff.mpr ⟨_, v, mem_insert_self ..⟩⟩

private lemma req_pair {a : Pat n} {j : V} (ne : a.1 ≠ j) (hj : j ∈ a.2) :
    edge a.1 j ne ∈ req a :=
  in_req.mpr ⟨by simp [edge, support, insert_subset_iff, singleton_subset_iff, hj], by simp [edge]⟩

private lemma edge_inj {i j k : V} {hj : i ≠ j} {hk : i ≠ k} (e : edge i j hj = edge i k hk) :
    j = k := by
  have h : ({i, j} : Finset V) = {i, k} := congrArg Subtype.val e
  have m : j ∈ ({i, k} : Finset V) := h ▸ mem_insert_of_mem (mem_singleton_self _)
  simpa [Ne.symm hj] using m

private lemma req_card {R : Finset V} {d} {a : Pat n} (h : a ∈ cand R d) : (req a).card = d := by
  rw [←(valid h).2.2.2]
  symm
  apply card_bij (fun j hj ↦ edge a.1 j (fun eq ↦ (valid h).2.2.1 (eq ▸ hj)))
  · intro j hj
    exact req_pair _ hj
  · intro i hi j hj eq
    exact edge_inj eq
  · intro e he
    obtain ⟨ss, mem⟩ := in_req.mp he
    obtain ⟨x, y, xy, hxy⟩ := card_eq_two.mp e.2
    rw [hxy, mem_insert, mem_singleton] at mem
    rcases mem with eq | eq
    · refine ⟨y, ?_, Subtype.ext (by simp [edge, hxy, eq])⟩
      have k := ss (hxy ▸ mem_insert_of_mem (mem_singleton_self y))
      rcases mem_insert.mp k with k | k
      · exact (xy (eq.symm.trans k.symm)).elim
      · exact k
    · refine ⟨x, ?_, Subtype.ext (by simp [edge, hxy, eq, pair_comm])⟩
      have k := ss (hxy ▸ mem_insert_self x {y})
      rcases mem_insert.mp k with k | k
      · exact (xy (k.trans eq)).elim
      · exact k

private lemma touch_card {R : Finset V} {d} {a : Pat n} (h : a ∈ cand R d) :
    (touch R a).card = R.card.choose 2 - (R.card - (d + 1)).choose 2 := by
  rw [touch, card_sdiff_of_subset (fun e he ↦ inside.mpr ((inside.mp he).trans sdiff_subset)),
    card_pairsIn, card_pairsIn, card_sdiff_of_subset (mem_cand.mp h).1, size_supp h]

private lemma forced {R : Finset V} {a : Pat n} {w : Ω} (h : Iso R w a) {e : Pair n}
    (ss : e.val ⊆ R) (meet : ¬ Disjoint e.val (support a)) (on : w e = true) : e ∈ req a := by
  by_contra no
  exact Bool.false_ne_true
    ((h.2 e (Finset.mem_sdiff.mpr ⟨in_touch.mpr ⟨ss, meet⟩, no⟩)).symm.trans on)

-- A live star meeting an isolated star is forced onto the same center and leaves.
-- A leaf cannot be a second center when d ≥ 2, since it has only one live neighbor.

private lemma collision {R : Finset V} {d} {a b : Pat n} {w : Ω} (hd : 2 ≤ d)
    (ha : a ∈ cand R d) (hb : b ∈ cand R d) (iso : Iso R w a) (live : Live w b)
    (meet : ¬ Disjoint (support a) (support b)) : b = a := by
  let A := support a
  let leg (j) (hj : j ∈ b.2) := edge b.1 j (show b.1 ≠ j from fun e ↦ (valid hb).2.2.1 (e ▸ hj))
  have pin (j) (hj : j ∈ b.2) (m : b.1 ∈ A ∨ j ∈ A) :
      (leg j hj).val ⊆ A ∧ a.1 ∈ (leg j hj).val := by
    apply in_req.mp
    apply forced iso ((in_req.mp (req_pair _ hj)).1.trans (mem_cand.mp hb).1) _
      (live _ (req_pair _ hj))
    apply not_disjoint_iff.mpr
    rcases m with l | l
    · exact ⟨b.1, by simp [edge], l⟩
    · exact ⟨j, by simp [edge], l⟩
  have center : b.1 ∈ A := by
    obtain ⟨j, ja, jb⟩ := not_disjoint_iff.mp meet
    rcases mem_insert.mp jb with rfl | jl
    · exact ja
    · exact (pin j jl (Or.inr ja)).1 (by simp [leg, edge])
  have same : b.1 = a.1 := by
    by_contra no
    have sub : b.2 ⊆ {a.1} := by
      intro j hj
      have m := (pin j hj (Or.inl center)).2
      simpa [leg, edge, Ne.symm no, eq_comm] using m
    have z := card_le_card sub
    rw [card_singleton, (valid hb).2.2.2] at z
    omega
  have leaves : b.2 ⊆ a.2 := by
    intro j hj
    have sub := (pin j hj (Or.inl center)).1
    have m := sub (show j ∈ (leg j hj).val by simp [leg, edge])
    rcases mem_insert.mp m with eq | l
    · exact ((valid hb).2.2.1 (by rwa [same, ← eq])).elim
    · exact l
  have eq := eq_of_subset_of_card_le leaves (by rw [(valid ha).2.2.2, (valid hb).2.2.2])
  cases a
  cases b
  congr 1

private lemma restricted {R : Finset V} {d} {a b : Pat n} {w : Ω}
    (hb : b ∈ cand (R \ support a) d) (iso : Iso R w a) :
    Iso (R \ support a) w b ↔ Iso R w b := by
  have sub := (mem_cand.mp hb).1
  constructor
  · rintro ⟨live, off⟩
    refine ⟨live, ?_⟩
    intro e he
    obtain ⟨touchB, notB⟩ := Finset.mem_sdiff.mp he
    obtain ⟨sr, mb⟩ := in_touch.mp touchB
    by_cases meet : Disjoint e.val (support a)
    · apply off
      exact Finset.mem_sdiff.mpr ⟨in_touch.mpr ⟨fun i hi ↦ Finset.mem_sdiff.mpr
        ⟨sr hi, fun h ↦ disjoint_left.mp meet hi h⟩, mb⟩, notB⟩
    · apply iso.2
      apply Finset.mem_sdiff.mpr
      refine ⟨in_touch.mpr ⟨sr, meet⟩, ?_⟩
      intro reqA
      obtain ⟨j, je, jb⟩ := not_disjoint_iff.mp mb
      exact (Finset.mem_sdiff.mp (sub jb)).2 ((in_req.mp reqA).1 je)
  · rintro ⟨live, off⟩
    refine ⟨live, ?_⟩
    intro e he
    obtain ⟨touchB, no⟩ := Finset.mem_sdiff.mp he
    obtain ⟨ss, meet⟩ := in_touch.mp touchB
    exact off e (Finset.mem_sdiff.mpr ⟨in_touch.mpr ⟨ss.trans sdiff_subset, meet⟩, no⟩)

private lemma drop {R : Finset V} {d} {a : Pat n} {w : Ω} (hd : 2 ≤ d) (ha : a ∈ cand R d)
    (iso : Iso R w a) : cnt R d w = cnt (R \ support a) d w + 1 := by
  let C := (cand R d).filter (Iso R w)
  change C.card = _
  have ina : a ∈ C := mem_filter.mpr ⟨ha, iso⟩
  have e : C.erase a = (cand (R \ support a) d).filter (Iso (R \ support a) w) := by
    ext b
    constructor
    · intro hb
      obtain ⟨ne, ok⟩ := mem_erase.mp hb
      obtain ⟨bc, bi⟩ := mem_filter.mp ok
      have dis : Disjoint (support a) (support b) := by
        by_contra hit
        exact ne (collision hd ha bc iso bi.1 hit)
      have validB := mem_cand.mp bc
      have c : b ∈ cand (R \ support a) d :=
        mem_cand.mpr ⟨fun j hj ↦ Finset.mem_sdiff.mpr
          ⟨validB.1 hj, fun ja ↦ disjoint_left.mp dis ja hj⟩, validB.2⟩
      exact mem_filter.mpr ⟨c, (restricted c iso).mpr bi⟩
    · intro hb
      obtain ⟨c, bi⟩ := mem_filter.mp hb
      have v := mem_cand.mp c
      refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨mem_cand.mpr ⟨v.1.trans sdiff_subset, v.2⟩,
        (restricted c iso).mp bi⟩⟩
      rintro rfl
      exact (Finset.mem_sdiff.mp (v.1 (mem_insert_self ..))).2 (mem_insert_self ..)
  rw [← card_erase_add_one ina, e]
  rfl

-- Functions of disjoint finite blocks of mutually independent Bernoulli coordinates under `G n p`
-- are independent.

private def Local (D : Finset (Pair n)) (F : Ω → ℝ) := ∀ a b, (∀ i ∈ D, a i = b i) → F a = F b

private lemma block (p : I) {D H : Finset (Pair n)} {F J : Ω → ℝ}
    (dis : Disjoint D H) (hf : Local D F) (hj : Local H J) :
    (∫ w, F w * J w ∂G n p) = (∫ w, F w ∂G n p) * (∫ w, J w ∂G n p) := by
  let patch (s : Finset (Pair n)) (w : s → Bool) (i : Pair n) :=
    if h : i ∈ s then w ⟨i, h⟩ else false
  have pull (s : Finset (Pair n)) (U : Ω → ℝ) (h : Local s U) :
      U = (U ∘ patch s) ∘ (fun w : Ω ↦ fun i : s ↦ w i) :=
    funext fun w ↦ h _ _ (fun j hj ↦ by simp [patch, hj])
  have ind := (iIndepFun_randomSubsetLaw (fun _ : Pair n ↦ p)).indepFun_finset D H dis
    (fun i ↦ measurable_pi_apply i)
  have h : IndepFun F J (G n p) := by
    rw [pull D F hf, pull H J hj]
    exact ind.comp (measurable_of_finite _) (measurable_of_finite _)
  exact h.integral_fun_mul_eq_mul_integral
    (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable

private def mark (A : Set Ω) (w : Ω) : ℝ := A.indicator 1 w

private lemma local_mark {D : Finset (Pair n)} {A : Set Ω}
    (h : ∀ w z, (∀ i ∈ D, w i = z i) → (w ∈ A ↔ z ∈ A)) : Local D (mark A) := by
  intro w z eq
  by_cases e : w ∈ A <;> simp [mark, Set.indicator, e, (h w z eq).mp, mt (h w z eq).mpr]

private lemma flag (D : Finset (Pair n)) (b : Bool) : Local D (mark {w | ∀ e ∈ D, w e = b}) := by
  apply local_mark
  intro w z eq
  change (∀ e ∈ D, w e = b) ↔ ∀ e ∈ D, z e = b
  constructor <;> intro a i hi <;> simpa [← eq i hi] using a i hi

private lemma int_mark (p : I) (A : Set Ω) : (∫ w, mark A w ∂G n p) = (G n p).real A :=
  integral_indicator_one (Set.toFinite _).measurableSet

private lemma iso_eq {R : Finset V} {d} {a : Pat n} (ha : a ∈ cand R d) {w z : Ω}
    (eq : ∀ e ∈ touch R a, w e = z e) : Iso R w a ↔ Iso R z a := by
  have on (e) (he : e ∈ req a) := eq e (req_sub ha he)
  constructor <;> rintro ⟨l, o⟩ <;> constructor
  · intro e he
    rw [← on e he]
    exact l _ he
  · intro e he
    rw [← eq e (Finset.mem_sdiff.mp he).1]
    exact o _ he
  · intro e he
    rw [on e he]
    exact l _ he
  · intro e he
    rw [eq e (Finset.mem_sdiff.mp he).1]
    exact o _ he

private lemma local_cnt (R : Finset V) (d : ℕ) {w z : Ω} (eq : ∀ e ∈ pairsIn R, w e = z e) :
    cnt R d w = cnt R d z := by
  unfold cnt
  congr 1
  apply filter_congr
  intro a ha
  exact iso_eq ha fun e he ↦ eq e (Finset.mem_sdiff.mp he).1

/-- **Mean number of isolated centered stars.** In the independent-edge graph $G(N,p)$,
there are $N\binom{N-1}{d}$ choices for a center and an unordered leaf set. The $d$ spokes
must be present and every other edge touching those $d+1$ vertices must be absent. For $d=1$,
this convention distinguishes the two centers of an isolated edge.

Source: general star-component calculation derived here from Frieze–Karoński,
[§2.1, proof of Theorem 2.3, p. 29](https://www.math.cmu.edu/~af1p/Book.pdf#page=39). -/
@[expose] public def intensity (N d : ℕ) (p : I) : ℝ :=
  N * ((N - 1).choose d : ℝ) * (p : ℝ) ^ d *
    (1 - (p : ℝ)) ^ (N.choose 2 - (N - (d + 1)).choose 2 - d)

private def probMark (N d : ℕ) (p : I) :=
  (p : ℝ) ^ d *
    (1 - (p : ℝ)) ^ (N.choose 2 - (N - (d + 1)).choose 2 - d)

private lemma marked_prob {R : Finset V} {d} {a : Pat n} (ha : a ∈ cand R d) (p : I) :
    (G n p).real {w | Iso R w a} = probMark R.card d p := by
  let U := req a
  let Z := touch R a \ U
  have h := block p (show Disjoint U Z from disjoint_sdiff_self_right) (flag U true) (flag Z false)
  have eq (w : Ω) : mark {w | Iso R w a} w = mark (containsEvent U) w * mark (avoidEvent Z) w := by
    by_cases on : w ∈ containsEvent U <;> by_cases off : w ∈ avoidEvent Z <;>
      simp_all [mark, Set.indicator, Iso, Live, U, Z]
  rw [← int_mark]
  simp_rw [eq]
  change (∫ w, mark {w | ∀ e ∈ U, w e = true} w * mark {w | ∀ e ∈ Z, w e = false} w ∂G n p) = _
  rw [h]
  change (∫ w, mark (containsEvent U) w ∂G n p) * (∫ w, mark (avoidEvent Z) w ∂G n p) = _
  rw [int_mark, int_mark, randomSubsetLaw_real_containsEvent, randomSubsetLaw_real_avoidEvent,
    prod_const, prod_const]
  dsimp only [U, Z]
  rw [card_sdiff_of_subset (req_sub ha), touch_card ha, req_card ha]
  rfl

private lemma marked_int {R : Finset V} {d} {a : Pat n} (hd : 2 ≤ d) (ha : a ∈ cand R d)
    (p : I) (f : ℕ → ℝ) :
    (∫ w, if Iso R w a then f (cnt R d w) else 0 ∂G n p) =
      probMark R.card d p * (∫ w, f (cnt (R \ support a) d w + 1) ∂G n p) := by
  have eq (w : Ω) : (if Iso R w a then f (cnt R d w) else 0) =
      mark {w | Iso R w a} w * f (cnt (R \ support a) d w + 1) := by
    by_cases h : Iso R w a <;> simp [mark, Set.indicator, h, drop hd ha]
  simp_rw [eq]
  rw [block p (D := touch R a) (H := pairsIn (R \ support a)) disjoint_sdiff_self_left
    (local_mark (fun w z e ↦ iso_eq ha e)) (fun w z e ↦ by rw [local_cnt _ _ e]),
    int_mark, marked_prob ha]

private lemma recur {R : Finset V} {d k : ℕ} (hd : 2 ≤ d) (p : I) :
    (∫ w, ((cnt R d w).descFactorial (k + 1) : ℝ) ∂G n p) =
      ∑ a ∈ cand R d, probMark R.card d p *
        (∫ w, ((cnt (R \ support a) d w).descFactorial k : ℝ) ∂G n p) := by
  have eq (w : Ω) : ((cnt R d w).descFactorial (k + 1) : ℝ) =
      ∑ a ∈ cand R d, if Iso R w a then (((cnt R d w) - 1).descFactorial k : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    change _ = (cnt R d w : ℝ) * _
    cases h : cnt R d w with
    | zero => simp
    | succ b =>
      rw [Nat.succ_descFactorial_succ]
      simp only [Nat.cast_mul, Nat.add_one_sub_one]
  simp_rw [eq]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  apply sum_congr rfl
  intro a ha
  simpa using marked_int hd ha p (fun m ↦ ((m - 1).descFactorial k : ℝ))

private def moments (N d : ℕ) (p : I) (k : ℕ) := ∏ j ∈ range k, intensity (N - j * (d + 1)) d p

private lemma fac {d : ℕ} (hd : 2 ≤ d) (p : I) (k : ℕ) (R : Finset V) :
    (∫ w, ((cnt R d w).descFactorial k : ℝ) ∂G n p) = moments R.card d p k := by
  induction k generalizing R with
  | zero => simp [moments]
  | succ k ih =>
    rw [recur hd]
    have e (a) (ha : a ∈ cand R d) : (R \ support a).card = R.card - (d + 1) := by
      rw [card_sdiff_of_subset (mem_cand.mp ha).1, size_supp ha]
    rw [sum_congr rfl (fun a ha ↦ by rw [ih, e a ha])]
    rw [sum_const, nsmul_eq_mul, cand_card]
    unfold moments
    rw [prod_range_succ']
    simp only [Nat.zero_mul, Nat.sub_zero, Nat.add_mul, Nat.one_mul, Nat.sub_sub]
    unfold intensity probMark
    push_cast
    ring_nf

/-- **Centered $d$-stars.** A copy is a center and an unordered choice of $d$
actual neighbors. Extra edges are allowed. At $d=1$ every edge has two centers.

Source: centered-copy convention used here to compare with the exact-degree count in
Frieze–Karoński, [§3.1, Theorem 3.2(ii), p. 60](https://www.math.cmu.edu/~af1p/Book.pdf#page=70). -/
@[expose] public def stars (d : ℕ) (w : Ω) : ℕ := by
  classical exact ∑ i, ((pairGraph w).degree i).choose d
/-- **Isolated stars with specified center.** Count choices of $d$ unordered leaves
outside the center with every spoke present and no other edge touching the support.
For $d\ge2$ the center of a star component is unique; for $d=1$ this count is oriented.

Source: generalization derived here from the isolated two-star count in Frieze–Karoński,
[§2.1, proof of Theorem 2.3, p. 29](https://www.math.cmu.edu/~af1p/Book.pdf#page=39). -/
public def isolated (d : ℕ) (w : Ω) := cnt univ d w
/-- **Vertices with degree at least $d$.** Count vertices, not choices of leaves.

Source: maximum-degree reduction derived here in the appearance window of
Frieze–Karoński, [§3.1, Theorem 3.2(ii)](https://www.math.cmu.edu/~af1p/Book.pdf#page=70). -/
@[expose] public def high (d : ℕ) (w : Ω) : ℕ := by
  classical exact (univ.filter (fun i ↦ d ≤ (pairGraph w).degree i)).card
/-- **Vertices with degree exactly $d$.** This need not be monotone under edge addition.

Source: Frieze–Karoński,
[§3.1, (3.5) and Theorem 3.2(ii)](https://www.math.cmu.edu/~af1p/Book.pdf#page=69). -/
@[expose] public def exactCount (d : ℕ) (w : Ω) : ℕ := by
  classical exact (univ.filter (fun i ↦ (pairGraph w).degree i = d)).card

open scoped Classical in
private lemma live_iff {a : Pat n} {R : Finset V} {d} (h : a ∈ cand R d) (w : Ω) :
    Live w a ↔ a.2 ⊆ (pairGraph w).neighborFinset a.1 := by
  constructor
  · intro l j hj
    let ne : a.1 ≠ j := fun e ↦ (valid h).2.2.1 (e ▸ hj)
    exact ((pairGraph w).mem_neighborFinset _ _).mpr ⟨ne, l (edge a.1 j ne) (req_pair ne hj)⟩
  · intro sub e he
    obtain ⟨ss, mem⟩ := in_req.mp he
    obtain ⟨x, y, xy, eq⟩ := card_eq_two.mp e.2
    have sy : y ∈ support a := ss (eq ▸ mem_insert_of_mem (mem_singleton_self y))
    have sx : x ∈ support a := ss (eq ▸ mem_insert_self x {y})
    rw [eq, mem_insert, mem_singleton] at mem
    rcases mem with m | m
    · have leaf : y ∈ a.2 := (mem_insert.mp sy).resolve_left (fun k ↦ xy (m.symm.trans k.symm))
      obtain ⟨ne, on⟩ := ((pairGraph w).mem_neighborFinset _ _).mp (sub leaf)
      have z : edge a.1 y ne = e := Subtype.ext (by simp [edge, m, eq])
      exact z ▸ on
    · have leaf : x ∈ a.2 := (mem_insert.mp sx).resolve_left (fun k ↦ xy (k.trans m))
      obtain ⟨ne, on⟩ := ((pairGraph w).mem_neighborFinset _ _).mp (sub leaf)
      have z : edge a.1 x ne = e := Subtype.ext (by simp [edge, m, eq, pair_comm])
      exact z ▸ on
open scoped Classical in
private lemma neighbor_eq {a : Pat n} {d} (h : a ∈ cand univ d) {w : Ω}
    (iso : Iso univ w a) : a.2 = (pairGraph w).neighborFinset a.1 := by
  apply Subset.antisymm ((live_iff h w).mp iso.1)
  intro j hj
  obtain ⟨ne, on⟩ := ((pairGraph w).mem_neighborFinset _ _).mp hj
  have e : edge a.1 j ne ∈ req a := forced iso (subset_univ _)
    (not_disjoint_iff.mpr ⟨a.1, by simp [edge], mem_insert_self ..⟩) on
  have s := (in_req.mp e).1 (show j ∈ (edge a.1 j ne).val by simp [edge])
  exact (mem_insert.mp s).resolve_left (Ne.symm ne)
open scoped Classical in
private lemma iso_graph {a : Pat n} {d : ℕ} (ha : a ∈ cand univ d) (w : Ω) :
    Iso univ w a ↔ a.2 = (pairGraph w).neighborFinset a.1 ∧
      ∀ j ∈ a.2, ∀ k, (pairGraph w).Adj j k → k = a.1 := by
  constructor
  · intro iso
    refine ⟨neighbor_eq ha iso, ?_⟩
    rintro j hj k ⟨ne, on⟩
    have meet : ¬ Disjoint (edge j k ne).val (support a) :=
      not_disjoint_iff.mpr ⟨j, by simp [edge], mem_insert_of_mem hj⟩
    have m := (in_req.mp (forced iso (subset_univ _) meet on)).2
    have eq := (mem_insert.mp m).resolve_left (fun e ↦ (valid ha).2.2.1 (e ▸ hj))
    exact (mem_singleton.mp eq).symm
  · rintro ⟨nb, leaf⟩
    refine ⟨(live_iff ha w).mpr nb.le, ?_⟩
    intro e he
    obtain ⟨ht, no⟩ := Finset.mem_sdiff.mp he
    obtain ⟨v, ve, vs⟩ := not_disjoint_iff.mp (in_touch.mp ht).2
    obtain ⟨x, y, ne, pair⟩ := card_eq_two.mp e.2
    by_contra! on
    have live : (pairGraph w).Adj x y := ⟨ne, by
      rw [show (⟨{x, y}, card_pair ne⟩ : Pair n) = e from Subtype.ext pair.symm]
      exact Bool.eq_true_of_not_eq_false on⟩
    have pin (i j : V) (hi : i ∈ support a) (adj : (pairGraph w).Adj i j) :
        {i, j} ⊆ support a ∧ a.1 ∈ ({i, j} : Finset V) := by
      rcases mem_insert.mp hi with eq | l
      · subst i
        have m : j ∈ a.2 := nb ▸ ((pairGraph w).mem_neighborFinset _ _).mpr adj
        simp [support, insert_subset_iff, singleton_subset_iff, m]
      · rw [leaf i l j adj]; simp [support, insert_subset_iff, singleton_subset_iff, l]
    apply no; apply in_req.mpr; rw [pair, mem_insert, mem_singleton] at ve
    rcases ve with h | h
    · subst v; simpa only [pair] using pin x y vs live
    · subst v; simpa only [pair, pair_comm y x] using pin y x vs live.symm

open scoped Classical in
/-- **Graph interpretation of isolated stars.** A center has exactly $d$ neighbors
and every neighbor has only the center as a neighbor. The $d$ leaves are thus
forced by the graph; the count agrees exactly with the count of these centers.

Source: general component interpretation derived here from Frieze–Karoński,
[§2.1, proof of Theorem 2.3](https://www.math.cmu.edu/~af1p/Book.pdf#page=39). -/
public theorem isolated_eq_centers (d : ℕ) (w : Ω) :
    isolated d w = (univ.filter fun i ↦ (pairGraph w).degree i = d ∧
      ∀ j, (pairGraph w).Adj i j → ∀ k, (pairGraph w).Adj j k → k = i).card := by
  classical
  apply card_bij (fun a _ ↦ a.1)
  · intro a ha
    obtain ⟨c, iso⟩ := mem_filter.mp ha; obtain ⟨e, l⟩ := (iso_graph c w).mp iso
    refine mem_filter.mpr ⟨mem_univ _, ?_, fun j adj ↦ l j ?_⟩
    · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← e]; exact (valid c).2.2.2
    · rw [e]; exact ((pairGraph w).mem_neighborFinset _ _).mpr adj
  · intro a ha b hb same
    obtain ⟨c, iso⟩ := mem_filter.mp ha; obtain ⟨c', iso'⟩ := mem_filter.mp hb
    have eq := neighbor_eq c iso; rw [same, ← neighbor_eq c' iso'] at eq
    cases a; cases b; congr 1
  · intro i hi; obtain ⟨deg, leaves⟩ := (mem_filter.mp hi).2
    let b : Pat n := ⟨i, (pairGraph w).neighborFinset i⟩
    have c : b ∈ cand univ d := mem_cand.mpr ⟨subset_univ _, by simp [b], by simpa [b] using deg⟩
    exact ⟨b, mem_filter.mpr ⟨c, (iso_graph c w).mpr
      ⟨rfl, fun j hj ↦ leaves j (((pairGraph w).mem_neighborFinset _ _).mp hj)⟩⟩, rfl⟩

open scoped Classical in
private lemma count_eq (d : ℕ) (w : Ω) : stars d w = ((cand univ d).filter (Live w)).card := by
  classical
  unfold cand
  rw [filter_sigma, card_sigma]
  apply sum_congr rfl
  intro i _
  have eq : (((univ.erase i).powersetCard d).filter (fun l ↦ Live w ⟨i, l⟩)) =
      ((pairGraph w).neighborFinset i).powersetCard d := by
    ext l
    constructor
    · intro hl
      obtain ⟨hs, live⟩ := mem_filter.mp hl
      have c : (⟨i, l⟩ : Pat n) ∈ cand univ d := mem_sigma.mpr ⟨mem_univ _, hs⟩
      exact mem_powersetCard.mpr ⟨(live_iff c w).mp live, (mem_powersetCard.mp hs).2⟩
    · intro hl
      obtain ⟨sub, sz⟩ := mem_powersetCard.mp hl
      have c : (⟨i, l⟩ : Pat n) ∈ cand univ d :=
        mem_cand.mpr ⟨subset_univ _, fun hi ↦ (pairGraph w).loopless.irrefl _
          (((pairGraph w).mem_neighborFinset _ _).mp (sub hi)), sz⟩
      exact mem_filter.mpr ⟨(mem_sigma.mp c).2, (live_iff c w).mpr sub⟩
  rw [eq, card_powersetCard, SimpleGraph.card_neighborFinset_eq_degree]

private lemma chain_counts (d : ℕ) (w : Ω) :
    isolated d w ≤ exactCount d w ∧ exactCount d w ≤ high d w ∧ high d w ≤ stars d w := by
  classical
  constructor
  · apply card_le_card_of_injOn (fun a : Pat n ↦ a.1)
    · intro a ha
      obtain ⟨c, i⟩ := mem_filter.mp ha
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← neighbor_eq c i]
      exact (valid c).2.2.2
    · intro a ca b cb same
      obtain ⟨ca, ia⟩ := mem_filter.mp ca
      obtain ⟨cb, ib⟩ := mem_filter.mp cb
      have ea := neighbor_eq ca ia
      have eb := neighbor_eq cb ib
      change a.1 = b.1 at same
      rw [same, ← eb] at ea
      cases a
      cases b
      congr 1
  · constructor
    · exact card_le_card (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.ge⟩)
    · change (univ.filter _).card ≤ ∑ i, ((pairGraph w).degree i).choose d
      rw [show (univ.filter (fun i ↦ d ≤ (pairGraph w).degree i)).card =
        ∑ i, if d ≤ (pairGraph w).degree i then (1 : ℕ) else 0 by simp]
      apply sum_le_sum
      intro i _
      split_ifs with h
      · exact Nat.choose_pos h
      · exact Nat.zero_le _

/-- **All-star first moment.** In $G(n,p)$ with independent edges, the expected number
of centered $d$-stars is $n\binom{n-1}{d}p^d$. Extra edges are allowed. At $d=1$ the two
choices of center count each edge twice.

Source: direct star count in the setting of Frieze–Karoński,
[§2.1, proof of Theorem 2.3](https://www.math.cmu.edu/~af1p/Book.pdf#page=39). -/
public theorem mean_stars (n d : ℕ) (p : I) :
    (∫ w, (stars d w : ℝ) ∂randomSubsetLaw (fun _ : Pair n ↦ p)) =
      n * ((n - 1).choose d : ℝ) * (p : ℝ) ^ d := by
  classical
  have e (w : Pair n → Bool) : (stars d w : ℝ) =
      ∑ a ∈ cand univ d, mark (containsEvent (req a)) w := by
    rw [count_eq]
    simp [mark, Live, Set.indicator_apply]
    congr 1
  simp_rw [e]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  simp_rw [int_mark, randomSubsetLaw_real_containsEvent, prod_const]
  rw [sum_congr rfl (fun a ha ↦ congrArg (fun k : ℕ ↦ (p : ℝ) ^ k) (req_card ha))]
  simp [cand_card]

/-- **Isolated-star factorial moments.** In $G(n,p)$ with independent edges and $d\ge2$,
the $k$th falling factorial moment of the isolated $d$-star count is the product of
`intensity (n − j*(d+1)) d p` for $0\le j<k$, with natural-number subtraction. Each tuple
is ordered; each marked star uses a different set of $d+1$ vertices. This includes $k=0$
(the empty product), insufficient vertices, and $p=0,1$.

Source: marked-component iteration derived here from Frieze–Karoński,
[§2.1, proof of Theorem 2.3, pp. 29–30](https://www.math.cmu.edu/~af1p/Book.pdf#page=40),
which considers pairs of isolated two-stars. -/
public theorem factorial_moments (n d k : ℕ) (hd : 2 ≤ d) (p : I) :
    (∫ w, ((isolated d w).descFactorial k : ℝ) ∂randomSubsetLaw (fun _ : Pair n ↦ p)) =
      ∏ j ∈ range k, intensity (n - j * (d + 1)) d p := by
      simpa [moments, isolated] using fac hd p k (univ : Finset (Fin n))

-- Asymptotics of each mark after deleting a fixed number of earlier supports.

private lemma choose_ratio (d : ℕ) (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    Tendsto (fun n ↦ ((m n).choose d : ℝ) * (1 / (m n : ℝ)) ^ d) atTop
      (𝓝 (1 / (d.factorial : ℝ))) := by
  have one : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / (n : ℝ))) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
  simpa only [Function.comp_def, one_pow] using
    (ProbabilityTheory.tendsto_choose_mul_pow_atTop d one).comp hm

private lemma offset (s : ℕ) : Tendsto (fun n : ℕ ↦ ((n - s : ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat (s : ℝ))
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop s, eventually_gt_atTop 0] with n hn hp
  rw [Nat.cast_sub hn]
  field_simp

private def Scale (p : ℕ → I) (d : ℕ) (a : ℝ) :=
  Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (d + 1) * (p n : ℝ) ^ d) atTop (𝓝 a)

private lemma small {p : ℕ → I} {d : ℕ} (hd : 0 < d) {a : ℝ} (h : Scale p d a) :
    Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 0) := by
  have z : Tendsto (fun n : ℕ ↦ (n * (p n : ℝ)) ^ d) atTop (𝓝 0) := by
    have e := (show Tendsto _ _ _ from h).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [mul_zero] at e
    apply e.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    change (n : ℝ) ^ (d + 1) * (p n : ℝ) ^ d * (1 / n) = _
    rw [mul_pow, pow_succ]
    field_simp
  have dp : 0 < (d : ℝ)⁻¹ := by
    positivity
  have e := ((Real.continuous_rpow_const dp.le).tendsto (0 : ℝ)).comp z
  simpa only [Function.comp_def,
    Real.pow_rpow_inv_natCast (mul_nonneg (Nat.cast_nonneg _) (p _).2.1) hd.ne',
    Real.zero_rpow dp.ne'] using e

private def bulk (N d : ℕ) (p : I) : ℝ := N * ((N - 1).choose d : ℝ) * (p : ℝ) ^ d

private lemma bulk_lim {p : ℕ → I} {d : ℕ} {a : ℝ} (h : Scale p d a) (s : ℕ) :
    Tendsto (fun n ↦ bulk (n - s) d (p n)) atTop (𝓝 (a / d.factorial)) := by
  have f := choose_ratio d (fun n ↦ n - (s + 1)) (tendsto_sub_atTop_nat _)
  have e := (((show Tendsto _ _ _ from h).mul (offset s)).mul ((offset (s + 1)).pow d)).mul f
  simp only [mul_one, one_pow, mul_one_div] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop (s + 1)] with n hn
  have nz : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have mz : ((n - (s + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [bulk]
  rw [Nat.sub_sub, pow_succ]
  simp only [div_pow, one_pow]
  field_simp

private lemma pairs_diff (N k : ℕ) : N.choose 2 - (N - k).choose 2 ≤ k * N := by
  induction k generalizing N with
  | zero => simp
  | succ k ih =>
    cases N with
    | zero => simp
    | succ N =>
      have e := ih N
      rw [Nat.succ_sub_succ, Nat.choose_succ_succ', Nat.choose_one_right, Nat.succ_mul]
      change N + N.choose 2 - (N - k).choose 2 ≤ k * (N + 1) + (N + 1)
      rw [Nat.mul_succ]
      omega

private lemma isolation_factor {p : ℕ → I} {d : ℕ} (hd : 0 < d) {a : ℝ} (h : Scale p d a) (s : ℕ) :
    Tendsto (fun n ↦ (1 - (p n : ℝ)) ^ ((n - s).choose 2 - ((n - s) - (d + 1)).choose 2 - d))
      atTop (𝓝 1) := by
  have z := (tendsto_const_nhds (x := (1 : ℝ))).sub ((small hd h).const_mul ((d + 1 : ℕ) : ℝ))
  simp only [mul_zero, sub_zero] at z
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' z tendsto_const_nhds
    (.of_forall fun n ↦ ?_) (.of_forall fun n ↦ ?_)
  · let t := (n - s).choose 2 - (n - s - (d + 1)).choose 2 - d
    have le : t ≤ (d + 1) * n :=
      (Nat.sub_le ..).trans ((pairs_diff _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le n s)))
    have v := one_add_mul_le_pow (a := -(p n : ℝ)) (by linarith [(p n).2.2]) t
    rw [← sub_eq_add_neg] at v
    have cast : (t : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * n := by
      exact_mod_cast le
    change 1 - ((d + 1 : ℕ) : ℝ) * (n * (p n : ℝ)) ≤ _
    nlinarith only [v, mul_le_mul_of_nonneg_right cast (p n).2.1]
  · exact pow_le_one₀ (sub_nonneg.mpr (p n).2.2) (by linarith [(p n).2.1])

private lemma int_lim {p : ℕ → I} {d : ℕ} (hd : 0 < d) {a : ℝ} (h : Scale p d a) (s : ℕ) :
    Tendsto (fun n ↦ intensity (n - s) d (p n)) atTop (𝓝 (a / d.factorial)) := by
  simpa only [intensity, bulk, mul_one] using (bulk_lim h s).mul (isolation_factor hd h s)

private lemma choose_mom {p : ℕ → I} {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (h : Scale p d a) (k : ℕ) :
    Tendsto (fun n ↦ ∫ w, ((isolated d w).choose k : ℝ) ∂G n (p n)) atTop
      (𝓝 ((a / d.factorial) ^ k / k.factorial)) := by
  have all := tendsto_finsetProd (range k) (fun j _ ↦ int_lim (by omega : 0 < d) h (j * (d + 1)))
  have v := all.div_const (k.factorial : ℝ)
  simp only [prod_const, card_range] at v
  apply v.congr
  intro n
  rw [← factorial_moments n d k hd]
  simp_rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, integral_const_mul]
  field_simp

private lemma loss {p : ℕ → I} {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (h : Scale p d a) :
    Tendsto (fun n ↦ (G n (p n)).real {w | isolated d w ≠ stars d w}) atTop (𝓝 0) := by
  have l := (bulk_lim h 0).sub (int_lim (by omega : 0 < d) h 0)
  simp only [Nat.sub_zero, sub_self] at l
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
  let μ := G n (p n)
  let F (w : Pair n → Bool) : ℝ := stars d w - isolated d w
  have le (w : Pair n → Bool) : isolated d w ≤ stars d w :=
    (chain_counts d w).1.trans ((chain_counts d w).2.1.trans (chain_counts d w).2.2)
  have eq : {w : Pair n → Bool | isolated d w ≠ stars d w} = {w | 1 ≤ F w} := by
    ext w
    change isolated d w ≠ stars d w ↔ (1 : ℝ) ≤ (stars d w : ℝ) - (isolated d w : ℝ)
    rw [le_sub_iff_add_le]
    norm_cast
    have := le w
    omega
  have no : 0 ≤ᵐ[μ] F := .of_forall fun w ↦ sub_nonneg.mpr (by exact_mod_cast le w)
  have m := measureReal_one_le_le_integral
    no Integrable.of_finite
  have one := factorial_moments n d 1 hd (p n)
  simp only [Nat.descFactorial_one, prod_range_one, Nat.zero_mul, Nat.sub_zero] at one
  rw [eq]
  apply m.trans_eq
  change (∫ w, (stars d w : ℝ) - (isolated d w : ℝ) ∂μ) = _
  rw [integral_sub Integrable.of_finite Integrable.of_finite, mean_stars, one]
  rfl

-- Shifted Bonferroni bounds recover every Poisson mass, not just the void probability.

private def slice (r k m : ℕ) : ℝ :=
  ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (k + j).choose k * r.choose (k + j)

private lemma slice_formula (r k m : ℕ) :
    slice r k m = (r.choose k : ℝ) * ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (r - k).choose j := by
  rw [slice, mul_sum]
  apply sum_congr rfl
  intro j _
  have e := Nat.choose_mul (n := r) (k := k + j) (s := k) (by omega)
  simp only [Nat.add_sub_cancel_left] at e
  have h : (r.choose (k + j) : ℝ) * (k + j).choose k = r.choose k * ((r - k).choose j : ℝ) := by
    exact_mod_cast e
  linear_combination (-1 : ℝ) ^ j * h

private lemma slice_bounds (r k m : ℕ) :
    slice r k (2 * m + 1) ≤ (if r = k then 1 else 0) ∧
      (if r = k then 1 else 0) ≤ slice r k (2 * m) := by
  rcases lt_trichotomy r k with lt | rfl | gt
  · have z (j) : r.choose (k + j) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [slice, z, lt.ne]
  · simp [slice_formula (k := r) (r := r) _, sum_range_succ', Nat.choose_zero_succ]
  · let l := r - k - 1
    have e : r - k = l + 1 := by
      dsimp [l]
      omega
    have f (u : ℕ) : (∑ j ∈ range (u + 1), (-1 : ℝ) ^ j * (r - k).choose j) =
        (-1 : ℝ) ^ u * l.choose u := by
      rw [e]
      exact_mod_cast (Int.alternating_sum_range_choose_eq_choose (n := l) (m := u))
    simp only [slice_formula _ _ _, f, ite_eq_right (Ne.symm gt.ne), pow_add, pow_mul]
    norm_num
    constructor <;> positivity

private abbrev Stat := (n : ℕ) → (Pair n → Bool) → ℕ

private def moment (X : Stat) (n k : ℕ) (p : I) := ∫ w, ((X n w).choose k : ℝ) ∂G n p

private def mass (Y : Stat) (n k : ℕ) (p : I) := (G n p).real {w | Y n w = k}

private def trunc (Y : Stat) (n k m : ℕ) (p : I) :=
  ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * (k + j).choose k * moment Y n (k + j) p

private lemma mass_bounds (Y : Stat) (n k m : ℕ) (p : I) :
    trunc Y n k (2 * m + 1) p ≤ mass Y n k p ∧
      mass Y n k p ≤ trunc Y n k (2 * m) p := by
  let μ := G n p
  let X (w : Pair n → Bool) := Y n w
  have val (j) : (∫ w, slice (X w) k j ∂μ) = trunc Y n k j p := by
    simp [slice, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
      integral_const_mul, trunc, moment, μ, X]
  let E := {w | X w = k}
  have point (w) : E.indicator (1 : (Pair n → Bool) → ℝ) w = if X w = k then 1 else 0 := by
    simp [E, Set.indicator]
  change _ ≤ μ.real E ∧ μ.real E ≤ _
  rw [← val, ← val, ← integral_indicator_one (Set.toFinite E).measurableSet]
  constructor
  · exact integral_mono Integrable.of_finite Integrable.of_finite
      (fun w ↦ (point w).symm ▸ (slice_bounds (X w) k m).1)
  · exact integral_mono Integrable.of_finite Integrable.of_finite
      (fun w ↦ (point w).symm ▸ (slice_bounds (X w) k m).2)

private lemma sieve (Y : Stat) (p : ℕ → I) (a : ℝ)
    (bm : ∀ j, Tendsto (fun n ↦ moment Y n j (p n)) atTop (𝓝 (a ^ j / j.factorial))) (k : ℕ) :
    Tendsto (fun n ↦ mass Y n k (p n)) atTop (𝓝 (Real.exp (-a) * a ^ k / k.factorial)) := by
  let S (m : ℕ) := (∑ j ∈ range m, (-a) ^ j / j.factorial) * (a ^ k / k.factorial)
  have ser : Tendsto S atTop (𝓝 (Real.exp (-a) * a ^ k / k.factorial)) := by
    rw [mul_div_assoc, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-a)).tendsto_sum_nat.mul_const _
  have part (m) : Tendsto (fun n ↦ trunc Y n k m (p n)) atTop (𝓝 (S (m + 1))) := by
    unfold S trunc
    rw [sum_mul]
    apply tendsto_finsetSum
    intro j _
    have e := (bm (k + j)).const_mul ((-1 : ℝ) ^ j * (k + j).choose k)
    have fact : ((k + j).choose k : ℝ) * k.factorial * j.factorial = (k + j).factorial := by
      exact_mod_cast (show (k + j).choose k * k.factorial * j.factorial = (k + j).factorial by
        simpa only [Nat.add_sub_cancel_left]
          using Nat.choose_mul_factorial_mul_factorial (show k ≤ k + j by omega))
    change Tendsto _ _ (𝓝 ((-1 : ℝ) ^ j * (k + j).choose k *
      (a ^ (k + j) / (k + j).factorial))) at e
    convert! e using 2
    rw [pow_add, neg_eq_neg_one_mul a, mul_pow]
    field_simp
    rw [← fact]
    ring
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_order.mp ser |>.1 b hb)
    filter_upwards [tendsto_order.mp (part (2 * m + 1)) |>.1 b (hm _ (by omega))] with n hn
    exact hn.trans_le (mass_bounds Y n k m (p n)).1
  · intro b hb
    obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_order.mp ser |>.2 b hb)
    filter_upwards [tendsto_order.mp (part (2 * m)) |>.2 b (hm _ (by omega))] with n hn
    exact (mass_bounds Y n k m (p n)).2.trans_lt hn


private lemma transfer {p : ℕ → I} (A B D : (n : ℕ) → Set (Pair n → Bool)) (r : ℝ)
    (h : Tendsto (fun n ↦ (G n (p n)).real (A n)) atTop (𝓝 r))
    (z : Tendsto (fun n ↦ (G n (p n)).real (D n)) atTop (𝓝 0))
    (eq : ∀ n w, w ∉ D n → (w ∈ A n ↔ w ∈ B n)) :
    Tendsto (fun n ↦ (G n (p n)).real (B n)) atTop (𝓝 r) := by
  have lo := h.sub z
  have hi := h.add z
  rw [sub_zero] at lo
  rw [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (.of_forall fun n ↦ ?_) (.of_forall fun n ↦ ?_)
  · apply sub_le_iff_le_add.mpr
    apply (measureReal_mono _ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    intro w hw
    by_cases b : w ∈ D n
    · exact Or.inr b
    · exact Or.inl ((eq n w b).mp hw)
  · apply (measureReal_mono _ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    intro w hw
    by_cases b : w ∈ D n
    · exact Or.inr b
    · exact Or.inl ((eq n w b).mpr hw)

/-- **First stars are isolated with high probability.** In the independent-edge graph
$G(n,p_n)$, suppose $n^{d+1}p_n^d\to a$ for fixed $d\ge2$ and finite $a$. With probability
tending to one, the counts of isolated $K_{1,d}$ components, vertices of degree exactly $d$,
vertices of degree at least $d$, and centered $d$-stars are equal. This includes $a=0$.

Source: derived here by comparing mean all-star and isolated-star counts, extending
Frieze–Karoński's two-star argument in
[§2.1, p. 29](https://www.math.cmu.edu/~af1p/Book.pdf#page=39). -/
public theorem counts_agree (p : ℕ → I) (d : ℕ) (hd : 2 ≤ d) (a : ℝ)
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (d + 1) * (p n : ℝ) ^ d) atTop (𝓝 a)) :
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real
      {w | isolated d w = exactCount d w ∧ exactCount d w = high d w ∧
        high d w = stars d w}) atTop (𝓝 1) := by
  have e := (tendsto_const_nhds (x := (1 : ℝ))).sub (loss hd h)
  rw [sub_zero] at e
  apply e.congr
  intro n
  let D := {w : Pair n → Bool | isolated d w ≠ stars d w}
  have comp := measureReal_compl (μ := G n (p n)) (s := D) (Set.toFinite D).measurableSet
  simp only [probReal_univ] at comp
  rw [← comp]
  congr 1
  ext w
  change (¬ (isolated d w ≠ stars d w)) ↔
    isolated d w = exactCount d w ∧ exactCount d w = high d w ∧ high d w = stars d w
  obtain ⟨c, b, e⟩ := chain_counts d w
  omega

/-- **Poisson appearance law for four star statistics.** In the independent-edge graph
$G(n,p_n)$, let $d\ge2$ be fixed and $n^{d+1}p_n^d\to a$ with finite $a$. For every $k$,
the probability of count $k$ tends to the Poisson$(a/d!)$ mass at $k$, for each of: isolated
$K_{1,d}$ components, vertices of degree $d$, vertices of degree at least $d$, and centered
$d$-stars. The zero-intensity limit is concentrated at zero.

Source: Frieze–Karoński,
[§3.1, Theorem 3.2(i)–(ii), p. 60](https://www.math.cmu.edu/~af1p/Book.pdf#page=70)
for the exact-degree count (their positive-scale parameter satisfies $a=c^d$). The transfer
to the other three statistics is derived here. -/
public theorem first_star_laws (p : ℕ → I) (d : ℕ) (hd : 2 ≤ d) (a : ℝ)
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (d + 1) * (p n : ℝ) ^ d) atTop (𝓝 a)) (k : ℕ) :
    let r := a / d.factorial
    let P (X : (n : ℕ) → (Pair n → Bool) → ℕ) :=
      Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | X n w = k}) atTop
        (𝓝 (Real.exp (-r) * r ^ k / k.factorial))
    P (fun _ ↦ isolated d) ∧ P (fun _ ↦ exactCount d) ∧ P (fun _ ↦ high d) ∧
      P (fun _ ↦ stars d) := by
  intro r P
  have iso : P (fun _ ↦ isolated d) := sieve _ p r (choose_mom hd h) k
  have lift (X : Stat) (eq : ∀ n w, isolated d w = stars d w → X n w = isolated d w) : P X := by
    apply transfer (fun _ ↦ {w | isolated d w = k}) _ (fun _ ↦ {w | isolated d w ≠ stars d w}) _
      iso (loss hd h)
    intro n w ok
    change isolated d w = k ↔ X n w = k
    rw [eq n w (not_ne_iff.mp ok)]
  refine ⟨iso, lift _ ?_, lift _ ?_, lift _ ?_⟩ <;> intro n w e <;>
    obtain ⟨h₁, h₂, h₃⟩ := chain_counts d w <;> omega

open scoped Classical in
/-- **First maximum-degree crossing.** In the independent-edge graph $G(n,p_n)$, for
fixed $d\ge2$ and $n^{d+1}p_n^d\to a$ with finite $a$, the probability that the maximum
degree is strictly below $d$ tends to $\exp(-a/d!)$.

Source: zero-atom reduction derived here from Frieze–Karoński,
[§3.1, Theorem 3.2(ii), p. 60](https://www.math.cmu.edu/~af1p/Book.pdf#page=70). -/
public theorem max_degree_window (p : ℕ → I) (d : ℕ) (hd : 2 ≤ d) (a : ℝ)
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (d + 1) * (p n : ℝ) ^ d) atTop (𝓝 a)) :
    Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real
      {w | (pairGraph w).maxDegree < d}) atTop (𝓝 (Real.exp (-(a / d.factorial)))) := by
  classical
  have t := (first_star_laws p d hd a h 0).2.2.1
  simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at t
  apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  let : NeZero n := ⟨hn.ne'⟩
  congr 1
  ext w
  change high d w = 0 ↔ _
  rw [high, card_eq_zero, filter_eq_empty_iff]
  simp only [mem_univ, true_implies, not_le, Set.mem_ofPred_eq]
  obtain ⟨v, hv⟩ := (pairGraph w).exists_maximal_degree_vertex
  exact ⟨fun h ↦ hv ▸ @h v, fun h i ↦ ((pairGraph w).degree_le_maxDegree i).trans_lt h⟩

-- In the exceptional one-spoke case use all independent edges, counted once.

private def edges (w : Ω) := (univ.filter fun e ↦ w e = true).card

private lemma hands (w : Ω) : stars 1 w = 2 * edges w := by
  classical
  have eq : (pairGraph w).edgeFinset.card = edges w := by
    apply card_bij (fun e he ↦ (⟨e.toFinset, (pairGraph w).card_toFinset_mem_edgeFinset ⟨e, he⟩⟩
      : Pair n))
    · intro e he
      obtain ⟨x, y⟩ := e
      obtain ⟨ne, on⟩ := (show (pairGraph w).Adj x y from (pairGraph w).mem_edgeFinset.mp he)
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      convert! on using 2
      exact Subtype.ext Sym2.toFinset_mk_eq
    · intro a ha b hb e
      have eq : a.toFinset = b.toFinset := congrArg Subtype.val e
      apply SetLike.ext
      intro i
      simpa only [Sym2.mem_toFinset] using (show i ∈ a.toFinset ↔ i ∈ b.toFinset from eq ▸ Iff.rfl)
    · intro e he
      obtain ⟨x, y, xy, eq⟩ := card_eq_two.mp e.2
      have adj : (pairGraph w).Adj x y := ⟨xy, by
        rw [show (⟨{x, y}, card_pair xy⟩ : Pair n) = e from Subtype.ext eq.symm]
        exact (mem_filter.mp he).2⟩
      refine ⟨Sym2.mk x y, (pairGraph w).mem_edgeFinset.mpr adj,
        Subtype.ext (Sym2.toFinset_mk_eq.trans eq.symm)⟩
  simpa [stars, ← eq] using (pairGraph w).sum_degrees_eq_twice_card_edges

private lemma edge_moment (n k : ℕ) (p : I) :
    moment (fun _ ↦ edges) n k p = (n.choose 2).choose k * (p : ℝ) ^ k := by
  classical
  let D := (univ : Finset (Pair n)).powersetCard k
  have e (w : Pair n → Bool) : ((edges w).choose k : ℝ) = ∑ s ∈ D, mark (containsEvent s) w := by
    have u : D.filter (fun s ↦ w ∈ containsEvent s) =
        (univ.filter fun j ↦ w j = true).powersetCard k := by
      ext s
      simp [D, mem_powersetCard, containsEvent, subset_iff, mem_filter, and_comm]
    simp [mark, Set.indicator_apply, u, edges]
  unfold moment
  simp_rw [e]
  rw [integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
  simp_rw [int_mark, randomSubsetLaw_real_containsEvent, prod_const]
  rw [sum_congr rfl (fun s hs ↦ congrArg (fun j : ℕ ↦ (p : ℝ) ^ j) (mem_powersetCard.mp hs).2)]
  simp [Fintype.card_finset_len]

private lemma edge_limit {p : ℕ → I} {a : ℝ} (h : Scale p 1 a) (k : ℕ) :
    Tendsto (fun n ↦ (G n (p n)).real {w | edges w = k}) atTop
      (𝓝 (Real.exp (-(a / 2)) * (a / 2) ^ k / k.factorial)) := by
  apply sieve (fun _ ↦ edges) p (a / 2) _ k
  intro j
  have ht : Tendsto (fun n : ℕ ↦ n.choose 2) atTop atTop := by
    apply tendsto_atTop_mono' _ _ tendsto_id
    filter_upwards [eventually_ge_atTop 3] with n hn
    change n ≤ _
    rw [Nat.choose_two_right]
    have z := Nat.mul_le_mul_left n (show 2 ≤ n - 1 by omega)
    omega
  have ratio := choose_ratio j _ ht
  have z : Tendsto (fun n : ℕ ↦ (n.choose 2 : ℝ) * (p n : ℝ)) atTop (𝓝 (a / 2)) := by
    have t := ((show Tendsto _ _ _ from h).sub (small (by decide : 0 < 1) h)).div_const 2
    rw [sub_zero] at t
    apply t.congr
    intro n
    rw [Nat.cast_choose_two]
    dsimp
    ring
  have e := ratio.mul (z.pow j)
  rw [one_div_mul_eq_div] at e
  apply e.congr'
  filter_upwards [ht.eventually_ne_atTop 0] with n hn
  rw [edge_moment, mul_assoc, ← mul_pow]
  have nz : (n.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp

private def wedge (n : ℕ) : Set (Pair n → Bool) := {w | 0 < stars 2 w}

private lemma no_wedge {p : ℕ → I} {a : ℝ} (h : Scale p 1 a) :
    Tendsto (fun n ↦ (G n (p n)).real (wedge n)) atTop (𝓝 0) := by
  have s : Scale p 2 0 := by
    have v := (show Tendsto _ _ _ from h).mul (small (by decide : 0 < 1) h)
    rw [mul_zero] at v
    apply v.congr
    intro n
    ring
  have m := bulk_lim s 0
  simp only [Nat.sub_zero, zero_div] at m
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds m
    (.of_forall fun _ ↦ measureReal_nonneg) (.of_forall fun n ↦ ?_)
  have x := measureReal_one_le_le_integral
    (μ := G n (p n)) (X := fun w ↦ (stars 2 w : ℝ))
    (.of_forall fun w ↦ Nat.cast_nonneg _) Integrable.of_finite
  rw [mean_stars] at x
  exact (show wedge n = {w | (1 : ℝ) ≤ stars 2 w} by
    ext w; change 0 < stars 2 w ↔ (1 : ℝ) ≤ stars 2 w; norm_cast) ▸ x

private lemma on_matching {w : Ω} (h : w ∉ wedge n) :
    high 1 w = 2 * edges w ∧ exactCount 1 w = 2 * edges w := by
  classical
  have z : (∑ i, ((pairGraph w).degree i).choose 2) = 0 := Nat.eq_zero_of_not_pos h
  have le (i) : (pairGraph w).degree i ≤ 1 := by
    have t := (sum_eq_zero_iff_of_nonneg
      (fun (j : V) _ ↦ Nat.zero_le (((pairGraph w).degree j).choose 2))).mp z i (mem_univ _)
    by_contra! b
    exact (Nat.choose_pos b).ne' t
  rw [← hands]
  have eq : high 1 w = stars 1 w := by
    unfold high stars
    simp only [Nat.choose_one_right]
    have h (i) : (if 1 ≤ (pairGraph w).degree i then 1 else 0) = (pairGraph w).degree i := by
      split_ifs <;> have := le i <;> omega
    rw [← sum_congr rfl (fun i _ ↦ h i)]
    simp
  refine ⟨eq, Eq.trans ?_ eq⟩
  unfold exactCount high
  congr 1
  apply filter_congr
  intro i _
  have := le i
  omega

/-- **The degree-one exception.** In the independent-edge graph $G(n,p_n)$, suppose
$n^2p_n\to a$ with finite $a$. For both the nonisolated-vertex and exact-degree-one counts,
the limiting mass at $2j$ is the Poisson$(a/2)$ mass at $j$; every odd atom tends to zero.
The limit is twice a Poisson$(a/2)$ variable; for $a>0$ this is not Poisson$(a)$.

Source: Frieze–Karoński,
[§3.1, Theorem 3.2(ii), p. 60](https://www.math.cmu.edu/~af1p/Book.pdf#page=70).
The cited result concerns vertices of degree one. Its extension to nonisolated vertices is
derived here by counting all edges and ruling out two incident edges with high probability. -/
public theorem degree_one_law (p : ℕ → I) (a : ℝ)
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (p n : ℝ)) atTop (𝓝 a)) (j : ℕ) :
    ∀ X : (n : ℕ) → (Pair n → Bool) → ℕ, X ∈ [fun _ ↦ high 1, fun _ ↦ exactCount 1] →
      Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | X n w = 2 * j}) atTop
        (𝓝 (Real.exp (-(a / 2)) * (a / 2) ^ j / j.factorial)) ∧
      Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real {w | X n w = 2 * j + 1}) atTop
        (𝓝 0) := by
  intro X hx
  have sc : Scale p 1 a := by
    simpa only [Scale, pow_one] using h
  have on (n w) (hw : w ∉ wedge n) : X n w = 2 * edges w := by
    rcases List.mem_cons.mp hx with e | e
    · exact e ▸ (on_matching hw).1
    · exact List.mem_singleton.mp e ▸ (on_matching hw).2
  constructor
  · apply transfer (fun _ ↦ {w | edges w = j}) _ wedge _ (edge_limit sc j) (no_wedge sc)
    intro n w hw
    change edges w = j ↔ X n w = 2 * j
    rw [on n w hw]
    omega
  · apply transfer (fun n ↦ (∅:Set (Pair n → Bool))) _ wedge _ (by simp) (no_wedge sc)
    intro n w hw
    change False ↔ X n w = 2 * j + 1
    rw [on n w hw]
    refine ⟨False.elim, fun h ↦ ?_⟩
    have e := congrArg (· % 2) h
    simp [Nat.add_mod] at e

end MathlibExt.Combinatorics.FirstStarWindow
