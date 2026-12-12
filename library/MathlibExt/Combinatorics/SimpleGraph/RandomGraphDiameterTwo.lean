/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RamseyErdosLowerBound
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import MathlibExt.Probability.Combinatorics.SecondMomentMethod
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# The diameter-two threshold in the binomial random graph

A distant pair has neither its direct edge nor a common neighbor. At an outside vertex,
two distinct pairs jointly forbid two possible two-edge paths. Their union uses three edges if
the pairs overlap and four if they do not. Independence across outside vertices, not
independence of the pairs, controls the second moment. The two sides of the threshold
are separated by the sign of the diverging offset $np^2-2\log n$; at a finite offset we
identify the limiting mean, not the limiting probability.

Reference: A. Frieze and M. Karoński, *Introduction to Random Graphs*, authors’ PDF dated
8 December 2026, §7.1, Theorem 7.1 and (7.3)–(7.4), pp. 127–130, and §15.3, p. 334.
They credit J. D. Burtin, *Extremal metric characteristics of a random graph*, I–II
(1974–1975), and B. Bollobás, *The diameter of random graphs* (1981). Their Theorem 7.1
also gives a critical-window law, which is not needed for this two-moment proof.
-/

noncomputable section

namespace MathlibExt.Combinatorics.SimpleGraph.RandomGraphDiameterTwo

open MeasureTheory ProbabilityTheory _root_.SimpleGraph Finset Filter Real unitInterval
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Probability.Combinatorics.RandomSubset
open MathlibExt.Probability.Combinatorics.SecondMomentMethod
open scoped Topology

variable {n : ℕ}
local notation "Gμ[" n ", " p "]" => randomSubsetLaw (fun _ : Pair n ↦ p)
private abbrev Ω (n : ℕ) := Pair n → Bool

/-- **Pairs at distance greater than two.** The pair is not an edge, and no vertex is
adjacent to both its endpoints. This includes pairs in different components.

Source: A. Frieze and M. Karoński, *Introduction to Random Graphs*, authors' PDF of
8 December 2026, [§7.1, Theorem 7.1, pp. 127–130](https://www.math.cmu.edu/~af1p/Book.pdf#page=137),
specialized to two steps. -/
@[expose] public def farPair (e : Pair n) : Set (Pair n → Bool) :=
  {w | w e = false ∧ ¬ ∃ z, ∀ v ∈ e.val, (pairGraph w).Adj z v}

private def spokes (U : Finset (Fin n)) (v : Fin n) : Finset (Pair n) :=
  univ.filter fun e ↦ ∃ i ∈ U, e.val = {v, i}
private lemma mem_spokes {U : Finset (Fin n)} {v : Fin n} {e : Pair n} :
    e ∈ spokes U v ↔ ∃ i ∈ U, e.val = {v, i} := by simp [spokes]
private lemma spoke_card {U : Finset (Fin n)} {v : Fin n} (out : v ∉ U) :
    (spokes U v).card = U.card := by
  let f (i : U) : Pair n := ⟨{v, i.val}, card_pair (fun h ↦ out (h ▸ i.property))⟩
  have inj : Function.Injective f := by
    intro i j h; have e := congrArg Subtype.val h
    change ({v, i.val} : Finset _) = {v, j.val} at e
    have mem : i.val ∈ ({v, j.val} : Finset _) := e ▸ (mem_insert_of_mem (mem_singleton_self _))
    exact Subtype.ext
      ((mem_insert.mp mem).resolve_left (fun h ↦ out (h ▸ i.property)) |> mem_singleton.mp)
  have eq : spokes U v = univ.image f := by
    ext e; rw [mem_spokes, mem_image]; constructor
    · rintro ⟨i, hi, he⟩; exact ⟨⟨i, hi⟩, mem_univ _, Subtype.ext he.symm⟩
    · rintro ⟨i, _, rfl⟩; exact ⟨i.val, i.property, rfl⟩
  rw [eq, card_image_of_injective _ inj]; simp
private lemma spoke_union (A B : Finset (Fin n)) (v : Fin n) :
    spokes A v ∪ spokes B v = spokes (A ∪ B) v := by ext; simp only [mem_union, mem_spokes]; aesop
private lemma spoke_disj {U : Finset (Fin n)} {v z : Fin n} (vz : v ≠ z) (vU : v ∉ U) :
    Disjoint (spokes U v) (spokes U z) := by
  apply Finset.disjoint_left.mpr; intro e he h'
  obtain ⟨i, _, hi⟩ := mem_spokes.mp he; obtain ⟨j, hj, ej⟩ := mem_spokes.mp h'
  have mem : v ∈ ({z, j} : Finset _) := (hi.symm.trans ej) ▸ mem_insert_self v {i}
  exact vU (mem_singleton.mp ((mem_insert.mp mem).resolve_left vz) ▸ hj)
private lemma contains_spokes {U : Finset (Fin n)} {v : Fin n} (out : v ∉ U) (w : Ω n) :
    w ∈ containsEvent (spokes U v) ↔ ∀ i ∈ U, (pairGraph w).Adj v i := by
  constructor
  · intro h i hi; have ne : v ≠ i := fun e ↦ out (e ▸ hi)
    exact ⟨ne, h _ (mem_spokes.mpr ⟨i, hi, rfl⟩)⟩
  · intro h e he; obtain ⟨i, hi, eq⟩ := mem_spokes.mp he; obtain ⟨ne, on⟩ := h i hi
    rwa [show e = ⟨{v, i}, card_pair ne⟩ from Subtype.ext eq]

-- Factor events on disjoint edge-coordinate sets, even if the events within each group
-- use complements or unions. A candidate outside vertex uses only its edges to the targets.
private def Reads {α : Type*} (s : Finset α) (E : Set (α → Bool)) : Prop :=
  ∀ w w', (∀ i ∈ s, w i = w' i) → (w ∈ E ↔ w' ∈ E)
private lemma reads_inter {α : Type*} [Fintype α] (p : α → I)
    {S T : Finset α} {E F : Set (α → Bool)} (e : Reads S E) (f : Reads T F) (d : Disjoint S T) :
    (randomSubsetLaw p).real (E ∩ F) = (randomSubsetLaw p).real E * (randomSubsetLaw p).real F := by
  classical
  let lift (s : Finset α) (x : s → Bool) (i : α) := if h : i ∈ s then x ⟨i, h⟩ else false
  have rep {s : Finset α} {B : Set (α → Bool)} (h : Reads s B) :
      B = s.restrict ⁻¹' ((lift s) ⁻¹' B) := by
    ext w; exact h w _ fun i hi ↦ by simp [lift, hi, Finset.restrict]
  have ind : iIndepFun (fun i (w : α → Bool) ↦ w i) (randomSubsetLaw p) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have hh :=
    (ind.indepFun_finset S T d (fun i ↦ measurable_pi_apply i)).measure_inter_preimage_eq_mul
    ((lift S) ⁻¹' E) ((lift T) ⁻¹' F) (Set.toFinite _).measurableSet (Set.toFinite _).measurableSet
  change randomSubsetLaw p ((S.restrict ⁻¹' _) ∩ (T.restrict ⁻¹' _)) =
    randomSubsetLaw p (S.restrict ⁻¹' ((lift S) ⁻¹' E)) *
      randomSubsetLaw p (T.restrict ⁻¹' ((lift T) ⁻¹' F)) at hh
  rw [← rep e, ← rep f] at hh; exact (congrArg ENNReal.toReal hh).trans ENNReal.toReal_mul
private lemma blocks {α ι : Type*} [Fintype α] (p : α → I)
    (s : Finset ι) (D : ι → Finset α) (F : ι → Set (α → Bool)) (S : Finset α) (E : Set (α → Bool))
    (rE : Reads S E) (rF : ∀ i ∈ s, Reads (D i) (F i)) (dS : ∀ i ∈ s, Disjoint (D i) S)
    (dd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (D i) (D j)) :
    (randomSubsetLaw p).real (E ∩ ⋂ i ∈ s, F i) =
      (randomSubsetLaw p).real E * ∏ i ∈ s, (randomSubsetLaw p).real (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let B := E ∩ ⋂ j ∈ s, F j
    have b : Reads (S ∪ s.biUnion D) B := by
      intro w w' eq; change (_ ∧ _) ↔ (_ ∧ _); simp only [Set.mem_iInter]; apply and_congr
      · exact rE _ _ fun k hk ↦ eq k (mem_union_left _ hk)
      · apply forall_congr'; intro j; apply forall_congr'; intro hj
        exact rF j (mem_insert_of_mem hj) _ _ fun k hk ↦
          eq k (mem_union_right _ (mem_biUnion.mpr ⟨j, hj, hk⟩))
    have dis : Disjoint (D i) (S ∪ s.biUnion D) := by
      apply Finset.disjoint_left.mpr; intro k hk h; rcases mem_union.mp h with h|h
      · exact Finset.disjoint_left.mp (dS i (mem_insert_self ..)) hk h
      · obtain ⟨j, hj, kj⟩ := mem_biUnion.mp h
        exact Finset.disjoint_left.mp
          (dd i (mem_insert_self ..) j (mem_insert_of_mem hj)
            (ne_of_mem_of_not_mem hj hi).symm) hk kj
    have eq : E ∩ (⋂ j ∈ insert i s, F j) = F i ∩ B := by ext; simp [B]; tauto
    rw [eq, reads_inter p (rF i (mem_insert_self ..)) b dis, prod_insert hi]
    rw [show (randomSubsetLaw p).real B = _ from ih (fun j h ↦ rF j (mem_insert_of_mem h))
      (fun j h ↦ dS j (mem_insert_of_mem h))
      (fun j h k hk ↦ dd j (mem_insert_of_mem h) k (mem_insert_of_mem hk))]; ring
private lemma reads_no {α : Type*} {S T : Finset α} (sub : T ⊆ S) : Reads S (containsEvent T)ᶜ := by
  intro w w' eq; apply not_congr; change (∀ i ∈ T, w i = true) ↔ ∀ i ∈ T, w' i = true
  exact forall₂_congr fun i hi ↦ by rw [eq i (sub hi)]

private lemma far_eq (e : Pair n) :
    farPair e = avoidEvent {e} ∩ ⋂ v ∈ e.valᶜ, (containsEvent (spokes e.val v))ᶜ := by
  ext w; simp only [farPair, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_compl_iff, mem_compl,
    avoidEvent, mem_singleton, forall_eq, not_exists]; apply and_congr_right; intro _; constructor
  · intro h v hv; exact fun inc ↦ h v ((contains_spokes hv w).mp inc)
  · intro h v; by_cases hv : v ∈ e.val
    · intro yes; exact (pairGraph w).loopless.irrefl v (yes v hv)
    · exact fun yes ↦ h v hv ((contains_spokes hv w).mpr yes)

/-- **One pair's exact failure probability.** For any two-element vertex set in $G(n,p)$,
its endpoints are farther than two apart with probability $(1-p)(1-p^2)^{n-2}$.

Source: two-step specialization proved here of the distance count used by Frieze and Karoński,
[§7.1, Theorem 7.1](https://www.math.cmu.edu/~af1p/Book.pdf#page=137). -/
public theorem farPair_mass (p : I) (e : Pair n) :
    Gμ[n, p].real (farPair e) = (1 - (p : ℝ)) * (1 - (p : ℝ) ^ 2) ^ (n - 2) := by
  classical
  rw [far_eq]
  have h := blocks (fun _ : Pair n ↦ p) e.valᶜ (spokes e.val)
    (fun v ↦ (containsEvent (spokes e.val v))ᶜ) {e} (avoidEvent {e})
    (fun w w' eq ↦ by simp [avoidEvent, eq e (by simp)]) (fun _ _ ↦ reads_no (Subset.rfl))
    (fun v hv ↦ disjoint_singleton_right.mpr fun he ↦ by
      obtain ⟨a, _, z⟩ := mem_spokes.mp he; exact mem_compl.mp hv (z ▸ mem_insert_self v {a}))
    (fun v hv _ _ ne ↦ spoke_disj ne (mem_compl.mp hv))
  rw [h, randomSubsetLaw_real_avoidEvent]; simp only [prod_singleton]
  congr 1
  have eq v (hv : v ∈ e.valᶜ) :
      Gμ[n, p].real (containsEvent (spokes e.val v))ᶜ = 1 - (p : ℝ) ^ 2 := by
    rw [probReal_compl_eq_one_sub (Set.toFinite _).measurableSet,
      randomSubsetLaw_real_containsEvent, prod_const, spoke_card (mem_compl.mp hv), e.property]
  rw [prod_congr rfl eq, prod_const, card_compl, e.property, Fintype.card_fin]

private lemma outside_pair (p : I) (e f : Pair n) {v : Fin n} (hv : v ∉ e.val ∪ f.val) :
    Gμ[n, p].real ((containsEvent (spokes e.val v))ᶜ ∩ (containsEvent (spokes f.val v))ᶜ) =
      1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ (e.val ∪ f.val).card := by
  let A := containsEvent (spokes e.val v); let B := containsEvent (spokes f.val v)
  have h := measureReal_union_add_inter (μ := Gμ[n, p]) (s := A) (t := B)
    (Set.toFinite _).measurableSet
  have q (U : Finset (Fin n)) (out : v ∉ U) :
      Gμ[n, p].real (containsEvent (spokes U v)) = (p : ℝ) ^ U.card := by
    rw [randomSubsetLaw_real_containsEvent, prod_const, spoke_card out]
  change Gμ[n, p].real (Aᶜ ∩ Bᶜ) = _
  rw [← Set.compl_union, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  have qa : Gμ[n, p].real A = (p : ℝ) ^ 2 :=
    (q _ (fun h ↦ hv (mem_union_left _ h))).trans (by rw [e.property])
  have qb : Gμ[n, p].real B = (p : ℝ) ^ 2 :=
    (q _ (fun h ↦ hv (mem_union_right _ h))).trans (by rw [f.property])
  have qab : Gμ[n, p].real (A ∩ B) = (p : ℝ) ^ (e.val ∪ f.val).card := by
    rw [containsEvent_inter, spoke_union, q _ hv]
  linarith

/-- **Joint obstruction from outside two pairs.** For pairs with $k$ distinct endpoints,
the probability both are farther apart than two is at most $(1-2p^2+p^k)^{n-k}$.
At each outside vertex this factor is exact; the inequality discards the constraints on
the internal edges. Distinct intersecting pairs have $k=3$, disjoint ones $k=4$.

Source: finite two-step bound proved here for the joint-event estimates of Frieze and
Karoński, [§7.1, (7.4), p. 130](https://www.math.cmu.edu/~af1p/Book.pdf#page=140). -/
public theorem farPair_joint_le (p : I) (e f : Pair n) :
    let k := (e.val ∪ f.val).card
    Gμ[n, p].real (farPair e ∩ farPair f) ≤ (1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ k) ^ (n - k) := by
  classical
  let U := e.val ∪ f.val
  let B v := (containsEvent (spokes e.val v))ᶜ ∩ (containsEvent (spokes f.val v))ᶜ
  have h := blocks (fun _ : Pair n ↦ p) Uᶜ (spokes U) B ∅ Set.univ (fun _ _ _ ↦ Iff.rfl)
    (fun i _ w w' eq ↦ and_congr
      (reads_no (show spokes e.val i ⊆ spokes U i from
        spoke_union _ _ _ ▸ subset_union_left) _ _ eq)
      (reads_no (show spokes f.val i ⊆ spokes U i from
        spoke_union _ _ _ ▸ subset_union_right) _ _ eq))
    (fun _ _ ↦ disjoint_empty_right _) (fun _ hi _ _ ne ↦ spoke_disj ne (mem_compl.mp hi))
  rw [Set.univ_inter, probReal_univ, one_mul] at h
  calc
    _ ≤ Gμ[n, p].real (⋂ v ∈ Uᶜ, B v) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro w hw; simp only [Set.mem_iInter]; intro v hv
      rw [far_eq, far_eq f] at hw
      exact ⟨(Set.mem_iInter₂.mp hw.1.2 v
          (mem_compl.mpr (fun h ↦ mem_compl.mp hv (mem_union_left _ h)))),
        (Set.mem_iInter₂.mp hw.2.2 v
          (mem_compl.mpr (fun h ↦ mem_compl.mp hv (mem_union_right _ h))))⟩
    _ = _ := by
      rw [h, prod_congr rfl (fun v hv ↦ outside_pair p e f (mem_compl.mp hv)),
        prod_const, card_compl, Fintype.card_fin]

private lemma joint_uniform (p : I) {e f : Pair n} (ne : e ≠ f) :
    Gμ[n, p].real (farPair e ∩ farPair f) ≤ (1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 3) ^ (n - 4) := by
  let k := (e.val ∪ f.val).card
  have lo : 3 ≤ k := by
    by_contra! h
    have eq : e.val = e.val ∪ f.val := eq_of_subset_of_card_le subset_union_left
      (by rw [e.property]; omega)
    have eq' : f.val = e.val ∪ f.val := eq_of_subset_of_card_le subset_union_right
      (by rw [f.property]; omega)
    exact ne (Subtype.ext (eq.trans eq'.symm))
  have hi : k ≤ 4 := by simpa [k, e.property, f.property] using card_union_le e.val f.val
  have bound : (p : ℝ) ^ k ≤ (p : ℝ) ^ 3 := pow_le_pow_of_le_one p.2.1 p.2.2 lo
  have pos : 0 ≤ 1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ k := by
    have ez := pow_le_pow_of_le_one p.2.1 p.2.2 hi
    nlinarith [sq_nonneg (1 - (p : ℝ) ^ 2)]
  have le1 : 1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 3 ≤ 1 := by
    nlinarith [pow_le_pow_of_le_one p.2.1 p.2.2 (show 2 ≤ 3 by decide), sq_nonneg (p : ℝ)]
  exact (farPair_joint_le p e f).trans ((pow_le_pow_left₀ pos
      (by linarith : 1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ k
        ≤ 1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 3) _).trans
    (pow_le_pow_of_le_one (by linarith) le1 (by omega)))

private lemma far_dist (x y : Fin n) (ne : x ≠ y) (w : Ω n) :
    w ∈ farPair ⟨{x, y}, card_pair ne⟩ ↔ 2 < (pairGraph w).edist x y := by
  rw [two_lt_edist_iff]; simp only [farPair, Set.mem_ofPred_eq]
  have adj : (pairGraph w).Adj x y ↔ w ⟨{x, y}, card_pair ne⟩ = true :=
    ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨ne, h⟩⟩
  rw [adj, Set.eq_empty_iff_forall_notMem]; simp [mem_commonNeighbors, adj_comm, not_exists, ne]
/-- **Diameter-two criterion by unordered pairs.** Extended diameter is at most two
exactly when there is no distant pair; in particular no connectedness hypothesis can
silently exclude disconnected graphs.

Source: graph-distance definition used by Frieze and Karoński,
[§7.1, p. 127](https://www.math.cmu.edu/~af1p/Book.pdf#page=137). -/
public theorem ediam_le_two_iff (w : Pair n → Bool) :
    (pairGraph w).ediam ≤ 2 ↔ ∀ e : Pair n, w ∉ farPair e := by
  rw [ediam_le_iff]; constructor
  · intro h e; obtain ⟨x, y, ne, eq⟩ := card_eq_two.mp e.property
    rw [show e = ⟨{x, y}, card_pair ne⟩ from Subtype.ext eq, far_dist x y ne w]
    exact not_lt.mpr (h x y)
  · intro h x y; by_cases ne : x = y
    · subst y; simp
    · exact not_lt.mp (mt (far_dist x y ne w).mpr (h _))

/-- **Expected number of pairs beyond two steps.** The mean count is $\binom n2$ times
the one-pair failure probability, including disconnected pairs.

Source: direct finite-size count for the first-moment argument in Frieze and Karoński,
[§7.1, pp. 129–130](https://www.math.cmu.edu/~af1p/Book.pdf#page=139). -/
public theorem mean_farPair_count (n : ℕ) (p : I) :
    (∫ w, count (farPair (n := n)) w ∂Gμ[n, p]) =
      (n.choose 2 : ℝ) * ((1 - (p : ℝ)) * (1 - (p : ℝ) ^ 2) ^ (n - 2)) := by
  rw [integral_count _ (fun _ ↦ (Set.toFinite _).measurableSet)]
  simp [expectedCount, farPair_mass, Fintype.card_finset_len]

/-- **Finite first- and second-moment bounds on the diameter.** Write $N=\binom n2$,
$q=(1-p)(1-p^2)^{\max(n-2,0)}$, and $r=(1-2p^2+p^3)^{\max(n-4,0)}$. The probability of diameter
above two is at most $Nq$. If $Nq>0$, the probability of diameter at most two is at most
$1/(Nq)+r/q^2-1$. A pair in different components forces failure; on an empty vertex set the
extended diameter is zero.

Source: finite bounds derived here from the moment methods of Frieze and Karoński,
[§32.1, Lemmas 32.2 and 32.4, pp. 701–702](https://www.math.cmu.edu/~af1p/Book.pdf#page=711)
and their distant-pair count in §7.1. -/
public theorem diameter_two_bounds (n : ℕ) (p : I) :
    let N := (n.choose 2 : ℝ)
    let q := (1 - (p : ℝ)) * (1 - (p : ℝ) ^ 2) ^ (n - 2)
    let r := (1 - 2 * (p : ℝ) ^ 2 + (p : ℝ) ^ 3) ^ (n - 4)
    Gμ[n, p].real {w | 2 < (pairGraph w).ediam} ≤ N * q ∧ (0 < N * q →
      Gμ[n, p].real {w | (pairGraph w).ediam ≤ 2} ≤ 1 / (N * q) + r / q ^ 2 - 1) := by
  classical
  intro N q r
  let X := count (farPair (n := n))
  have E := mean_farPair_count n p; change (∫ w, X w ∂Gμ[n, p]) = N * q at E
  have Z : {w : Ω n | (pairGraph w).ediam ≤ 2} = {w | X w = 0} := by
    ext w; rw [Set.mem_ofPred_eq, ediam_le_two_iff]
    change _ ↔ ∑ i, (farPair i).indicator (fun _ ↦ (1 : ℝ)) w = 0
    rw [sum_eq_zero_iff_of_nonneg (fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) w)]
    simp [Set.indicator_apply]
  have C : (Fintype.card (Pair n) : ℝ) = N := by simp [N, Fintype.card_finset_len]
  constructor
  · have sub : {w : Ω n | 2 < (pairGraph w).ediam} ⊆ ⋃ i ∈ (univ : Finset (Pair n)), farPair i := by
      intro w hw; by_contra h; simp only [Set.mem_iUnion, not_exists] at h
      exact not_lt.mpr ((ediam_le_two_iff w).mpr (fun e ↦ h e (mem_univ _))) hw
    refine (measureReal_mono sub (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le _ _).trans ?_)
    simp only [farPair_mass, sum_const, card_univ, nsmul_eq_mul, C]; rfl
  · intro pos
    have qpos : 0 < q := by exact pos_of_mul_pos_right pos (by positivity : 0 ≤ N)
    have Npos := pos_of_mul_pos_left pos qpos.le
    have rp : 0 ≤ r := by
      dsimp [r]; apply pow_nonneg
      nlinarith [sq_nonneg (1 - (p : ℝ) ^ 2),
        pow_le_pow_of_le_one p.2.1 p.2.2 (show 3 ≤ 4 by decide)]
    have Ei : ∫ w, X w ^ 2 ∂Gμ[n, p] ≤ N * q + N ^ 2 * r := by
      rw [show (∫ w, X w ^ 2 ∂Gμ[n, p]) = _ from
        integral_count_sq (μ := Gμ[n, p]) (farPair (n := n))
          (fun _ ↦ (Set.toFinite _).measurableSet)]
      calc
        _ ≤ ∑ i : Pair n, ∑ j : Pair n, ((if i = j then q else 0) + r) := by
          apply sum_le_sum; intro i _; apply sum_le_sum; intro j _; by_cases eq : i = j
          · subst j; simp only [Set.inter_self, farPair_mass, ite_true]
            exact le_add_of_nonneg_right rp
          · simpa only [eq, ite_false, zero_add] using joint_uniform p eq
        _ = _ := by simp [sum_add_distrib, nsmul_eq_mul]; ring
    have mem : MemLp X 2 Gμ[n, p] :=
      (memLp_two_iff_integrable_sq (measurable_of_finite X).aestronglyMeasurable).mpr
        Integrable.of_finite
    rw [Z]; have h := measureReal_eq_zero_le_variance_div_sq mem (E ▸ pos.ne')
    rw [variance_eq_sub mem, E] at h
    calc
      _ ≤ _ := h
      _ ≤ (N * q + N ^ 2 * r - (N * q) ^ 2) / (N * q) ^ 2 := by
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact sub_le_sub_right Ei _
      _ = _ := by field_simp

private abbrev qval (n : ℕ) (x : ℝ) := (1 - x) * (1 - x ^ 2) ^ (n - 2)
private abbrev rval (n : ℕ) (x : ℝ) := (1 - 2 * x ^ 2 + x ^ 3) ^ (n - 4)
private lemma exp_bound (k : ℕ) {x : ℝ} (h : 0 ≤ 1 + x) : (1 + x) ^ k ≤ exp (k * x) := by
  rw [exp_nat_mul]; exact pow_le_pow_left₀ h (by linarith [add_one_le_exp x]) _
private lemma q_upper {n : ℕ} (hn : 2 ≤ n) (p : I) :
    qval n (p : ℝ) ≤ exp (-(n : ℝ) * (p : ℝ) ^ 2 + 2 * (p : ℝ) ^ 2) := by
  let x := (p : ℝ)
  have hx : 0 ≤ 1 - x ^ 2 := by nlinarith [p.2.1, p.2.2, mul_nonneg p.2.1 (sub_nonneg.mpr p.2.2)]
  calc
    _ ≤ (1 - x ^ 2) ^ (n - 2) := mul_le_of_le_one_left (pow_nonneg hx _) (by linarith [p.2.1])
    _ ≤ _ := by
      convert exp_bound (n - 2) (x := -x ^ 2) (by linarith) using 1
      push_cast [Nat.cast_sub hn]; dsimp [x]; ring_nf
private lemma q_lower (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (small : x ≤ 1 / 2) :
    (1 - x) * exp (-(n : ℝ) * x ^ 2 - 2 * n * x ^ 4) ≤ qval n x := by
  have xu : x ^ 2 ≤ 1 / 2 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr small)]
  have hpos : 0 < 1 - x ^ 2 := by linarith
  have logbd : -x ^ 2 - 2 * x ^ 4 ≤ log (1 - x ^ 2) := by
    apply le_trans _ (one_sub_inv_le_log_of_pos hpos)
    field_simp [hpos]
    nlinarith [mul_nonneg (sq_nonneg (x ^ 2)) (show 0 ≤ 1 - 2 * x ^ 2 by linarith)]
  apply mul_le_mul_of_nonneg_left _ (by linarith); calc
    _ ≤ exp (n * log (1 - x ^ 2)) := by
      apply exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left logbd (Nat.cast_nonneg (α := ℝ) n)]
    _ = (1 - x ^ 2) ^ n := by rw [exp_nat_mul, exp_log hpos]
    _ ≤ _ := pow_le_pow_of_le_one hpos.le (by nlinarith [sq_nonneg x]) (Nat.sub_le ..)
private lemma r_upper {n : ℕ} (hn : 4 ≤ n) (p : I) :
    rval n p ≤ exp (-(2 * n : ℝ) * (p : ℝ) ^ 2 + 8 * (p : ℝ) ^ 2 + n * (p : ℝ) ^ 3) := by
  let x := (p : ℝ)
  have h : 0 ≤ 1 + (-2 * x ^ 2 + x ^ 3) := by
    nlinarith [sq_nonneg (1 - x ^ 2), pow_le_pow_of_le_one p.2.1 p.2.2 (show 3 ≤ 4 by decide)]
  calc
    _ = (1 + (-2 * x ^ 2 + x ^ 3)) ^ (n - 4) := by dsimp [rval, x]; ring_nf
    _ ≤ _ := (exp_bound _ h).trans (exp_le_exp.mpr
      (by rw [Nat.cast_sub hn]; push_cast; dsimp [x]; nlinarith [pow_nonneg p.2.1 3]))
private lemma choose_factor {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 / 4 ≤ n.choose 2 ∧ (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
  have pos : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Nat.cast_choose_two]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr pos) (Nat.cast_nonneg (α := ℝ) n)]

private lemma np_small (p : ℕ → I) (K : ℝ)
    (h : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (p n : ℝ) ^ 2 ≤ K * log n) :
    Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 3) atTop (𝓝 0) := by
  have logpow (k : ℕ) : Tendsto (fun n : ℕ ↦ (log (n : ℝ)) ^ k / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have p2 : Tendsto (fun n : ℕ ↦ (p n : ℝ) ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n : ℕ ↦ sq_nonneg (p n : ℝ)) _
      (by simpa using (logpow 1).const_mul K)
    filter_upwards [h, eventually_gt_atTop 0] with n he hn
    have pos : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [← mul_div_assoc, le_div_iff₀ pos]; linarith
  have np : Tendsto (fun n : ℕ ↦ ((n : ℝ) * (p n : ℝ) ^ 3) ^ 2) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n : ℕ ↦ sq_nonneg ((n : ℝ) * (p n : ℝ) ^ 3)) _
      (by simpa using (logpow 3).const_mul (K ^ 3))
    filter_upwards [h, eventually_gt_atTop 0] with n he hn
    have pos : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [← mul_div_assoc, le_div_iff₀ pos]
    nlinarith only [pow_le_pow_left₀ (mul_nonneg pos.le (sq_nonneg _)) he 3]
  exact ⟨by simpa [sqrt_sq (p _).2.1] using p2.sqrt,
    by simpa [sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (p _).2.1 3))] using np.sqrt⟩

private lemma scaled_q (p : ℕ → I) (hp : Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (𝓝 0))
    (hc : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 3) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ exp ((n : ℝ) * (p n : ℝ) ^ 2) * qval n (p n)) atTop (𝓝 1) := by
  have fourth : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 4) atTop (𝓝 0) := by
    simpa only [pow_succ _ 3, ← mul_assoc, mul_zero] using hc.mul hp
  have lower : Tendsto (fun n : ℕ ↦ (1 - (p n : ℝ)) * exp (-(2 * ((n : ℝ) * (p n : ℝ) ^ 4))))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using (tendsto_const_nhds.sub hp).mul
      (continuous_exp.continuousAt.tendsto.comp (fourth.const_mul 2).neg)
  have upper : Tendsto (fun n : ℕ ↦ exp (2 * (p n : ℝ) ^ 2)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using
      (continuous_exp.continuousAt.tendsto.comp ((hp.pow 2).const_mul 2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  · filter_upwards [hp.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n small
    have h := mul_le_mul_of_nonneg_left (q_lower n (p n).2.1 small)
      (exp_pos ((n : ℝ) * (p n : ℝ) ^ 2)).le
    convert h using 1; rw [mul_left_comm (exp _) (1 - _) (exp _), ← exp_add]; ring_nf
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h := mul_le_mul_of_nonneg_left (q_upper hn (p n)) (exp_pos ((n : ℝ) * (p n : ℝ) ^ 2)).le
    convert h using 1; rw [← exp_add]; ring_nf

/-- **Upper side of the diameter-two threshold.** If $np_n^2-2\log n\to+\infty$, then
with probability tending to one every two vertices are joined in at most two steps.
There is no sparseness hypothesis on the supercritical sequence.

Source: Frieze and Karoński, authors' PDF,
[§7.1, Theorem 7.1, p. 127](https://www.math.cmu.edu/~af1p/Book.pdf#page=137)
and §15.3, p. 334, for the diameter threshold; the first-moment argument here is for $d=2$.
The source credits J. D. Burtin (1974, 1975) and B. Bollobás (1981). -/
public theorem diameter_two_above (p : ℕ → I)
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2 - 2 * log n) atTop atTop) :
    Tendsto (fun n : ℕ ↦ Gμ[n, p n].real {w | (pairGraph w).ediam ≤ 2}) atTop (𝓝 1) := by
  have fail : Tendsto (fun n : ℕ ↦ Gμ[n, p n].real {w | 2 < (pairGraph w).ediam}) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) _
      (by simpa using (tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul (exp 2))
    filter_upwards [eventually_ge_atTop 2] with n hn
    have pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have sq : (p n : ℝ) ^ 2 ≤ 1 := by
      nlinarith [(p n).2.1, (p n).2.2, mul_nonneg (p n).2.1 (sub_nonneg.mpr (p n).2.2)]
    apply (diameter_two_bounds n (p n)).1.trans
    calc
      _ ≤ (n : ℝ) ^ 2 * exp (-(n : ℝ) * (p n : ℝ) ^ 2 + 2 * (p n : ℝ) ^ 2) :=
        mul_le_mul (choose_factor hn).2 (q_upper hn _)
          (mul_nonneg (sub_nonneg.mpr (p n).2.2) (pow_nonneg (sub_nonneg.mpr sq) _)) (sq_nonneg _)
      _ = exp (2 * log n + (-(n : ℝ) * (p n : ℝ) ^ 2 + 2 * (p n : ℝ) ^ 2)) := by
        rw [exp_add (2 * log n), two_mul (log _), exp_add (log _) (log _), exp_log pos]; ring
      _ ≤ _ := by rw [← exp_add]; apply exp_le_exp.mpr; linarith
  have eq (n : ℕ) : Gμ[n, p n].real {w | (pairGraph w).ediam ≤ 2} =
      1 - Gμ[n, p n].real {w | 2 < (pairGraph w).ediam} := by
    rw [← probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]; congr 1; ext; simp
  simpa only [eq, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub fail

private lemma exp_two_log {n : ℕ} (hn : 0 < n) : exp (2 * log (n : ℝ)) = (n : ℝ) ^ 2 := by
  rw [two_mul, exp_add, exp_log (Nat.cast_pos.mpr hn)]; ring

/-- **Lower side of the diameter-two threshold.** If $2\log n-np_n^2\to+\infty$, the
probability that every pair has distance at most two tends to zero. Disjoint endpoint
pairs are not treated as independent: the outside-vertex estimate controls their joint
probability as well as that for pairs sharing an endpoint.

Source: threshold in Frieze and Karoński, authors' PDF,
[§7.1, Theorem 7.1, p. 127](https://www.math.cmu.edu/~af1p/Book.pdf#page=137) and §15.3,
p. 334, after Burtin and Bollobás. The two-moment proof here is specific to two steps. -/
public theorem diameter_two_below (p : ℕ → I)
    (h : Tendsto (fun n : ℕ ↦ 2 * log n - (n : ℝ) * (p n : ℝ) ^ 2) atTop atTop) :
    Tendsto (fun n ↦ Gμ[n, p n].real {w | (pairGraph w).ediam ≤ 2}) atTop (𝓝 0) := by
  obtain ⟨hp, hc⟩ := np_small p 2 (by filter_upwards [h.eventually_ge_atTop 0] with n hn; linarith)
  let D (n : ℕ) := exp ((n : ℝ) * (p n : ℝ) ^ 2) * qval n (p n)
  have hD : Tendsto D atTop (𝓝 1) := scaled_q p hp hc
  let err (n : ℕ) := exp (8 * (p n : ℝ) ^ 2 + n * (p n : ℝ) ^ 3)
  have he : Tendsto err atTop (𝓝 1) := by
    simpa [err, Function.comp_def] using continuous_exp.continuousAt.tendsto.comp
      (((hp.pow 2).const_mul 8).add hc)
  let invMean (n : ℕ) := 4 * exp (-(2 * log n - (n : ℝ) * (p n : ℝ) ^ 2)) / D n
  have hm : Tendsto invMean atTop (𝓝 0) := by
    simpa [invMean, Function.comp_def, Pi.div_def] using
      (((tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul 4).div hD one_ne_zero)
  have maxlim : Tendsto (fun n ↦ invMean n + err n / (D n) ^ 2 - 1) atTop (𝓝 0) := by
    simpa using (hm.add (he.div (hD.pow 2) (by norm_num))).sub (tendsto_const_nhds (x := (1 : ℝ)))
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) _ maxlim
  filter_upwards [eventually_ge_atTop 4, hD.eventually_const_lt zero_lt_one] with n hn hd
  let x : ℝ := p n
  have hn' : 0 < n := by omega
  have qpos : 0 < qval n x := pos_of_mul_pos_right hd (exp_pos _).le
  have Npos : 0 < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (show 2 ≤ n by omega)
  have positive := mul_pos Npos qpos
  apply ((diameter_two_bounds n (p n)).2 positive).trans
  apply sub_le_sub_right; apply add_le_add
  · change 1 / ((n.choose 2 : ℝ) * qval n x) ≤ 4 * exp (-(2 * log n - (n : ℝ) * x ^ 2)) / D n
    rw [neg_sub, exp_sub, exp_two_log hn', div_le_div_iff₀ positive hd, one_mul]
    dsimp only [D]; change exp ((n : ℝ) * x ^ 2) * qval n x ≤ _
    have bound := (choose_factor (show 2 ≤ n by omega)).1
    have z : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
    rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos z)]
    nlinarith only [mul_nonneg (mul_nonneg (exp_pos ((n : ℝ) * x ^ 2)).le qpos.le)
      (sub_nonneg.mpr bound)]
  · change rval n x / (qval n x) ^ 2 ≤ err n / (D n) ^ 2
    rw [div_le_div_iff₀ (sq_pos_of_pos qpos) (sq_pos_of_pos hd)]; dsimp only [D]; rw [mul_pow]
    rw [← mul_assoc]; apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have r := mul_le_mul_of_nonneg_right (r_upper hn (p n)) (sq_nonneg (exp ((n : ℝ) * x ^ 2)))
    apply r.trans
    change exp (-(2 * n : ℝ) * x ^ 2 + 8 * x ^ 2 + n * x ^ 3) * exp ((n : ℝ) * x ^ 2) ^ 2
      ≤ exp (8 * x ^ 2 + n * x ^ 3)
    rw [← exp_nat_mul, ← exp_add]; apply exp_le_exp.mpr; push_cast; linarith

/-- **Mean number of distant pairs in the critical window.** If $np_n^2-2\log n\to s$,
the expected number of unordered pairs at distance greater than two tends to $e^{-s}/2$.
This is a first-moment limit, not convergence in law of the count.

Source: Frieze and Karoński,
[§7.1, p. 130, before (7.3)](https://www.math.cmu.edu/~af1p/Book.pdf#page=140),
with $d=2$ and $c=e^{-s}$. Their count excludes paths of length $d$; excluding direct
edges as well has the same limit, as proved here for varying offsets. -/
public theorem critical_mean (p : ℕ → I) {s : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2 - 2 * log n) atTop (𝓝 s)) :
    Tendsto (fun n ↦ ∫ w, count (farPair (n := n)) w ∂Gμ[n, p n]) atTop (𝓝 (exp (-s) / 2)) := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨hp, hc⟩ := np_small p 3 (by
    filter_upwards [h.eventually_le_const (lt_add_one s),
      hlog.eventually_ge_atTop (s + 1)] with n a b
    change s + 1 ≤ log n at b; linarith)
  have bins : Tendsto (fun n : ℕ ↦ (n.choose 2 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 (1 / 2 : ℝ)) := by
    have h' :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat).div_const 2
    simp only [sub_zero] at h'; apply h'.congr'; filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Nat.cast_choose_two]; have ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'; field_simp
  have ex : Tendsto (fun n : ℕ ↦ exp (-((n : ℝ) * (p n : ℝ) ^ 2 - 2 * log n)))
    atTop (𝓝 (exp (-s))) :=
    continuous_exp.continuousAt.tendsto.comp h.neg
  have H := (bins.mul ex).mul (scaled_q p hp hc)
  rw [mul_one, show (1 / 2 : ℝ) * exp (-s) = exp (-s) / 2 by ring] at H
  refine H.congr' ?_; filter_upwards [eventually_gt_atTop 0] with n hn
  rw [mean_farPair_count]
  rw [neg_sub, exp_sub, exp_two_log hn]
  field_simp [(exp_pos _).ne', (Nat.cast_pos (α := ℝ)).mpr hn |>.ne']

/-- **Sharp multiplicative threshold.** If $np_n^2/\log n$ tends to $c<2$ then the
probability of diameter at most two tends to zero; if it tends to $c>2$ the probability
tends to one. Thus the edge-probability scale is $\sqrt{2\log n/n}$, not merely a threshold
up to constant factors. No probability limit at $c=2$ is asserted by this statement.

Source: Frieze and Karoński, [§15.3, p. 334](https://www.math.cmu.edu/~af1p/Book.pdf#page=344),
referring to §7.1, Theorem 7.1 (Burtin, 1974–1975; Bollobás, 1981). -/
public theorem sharp_threshold (p : ℕ → I) {c : ℝ}
    (h : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ 2 / log n) atTop (𝓝 c)) :
    let prob := fun n ↦ Gμ[n, p n].real {w | (pairGraph w).ediam ≤ 2}
    (c < 2 → Tendsto prob atTop (𝓝 0)) ∧ (2 < c → Tendsto prob atTop (𝓝 1)) := by
  intro prob
  have loglim := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have cancel (n : ℕ) (hn : 2 ≤ n) :
      ((n : ℝ) * (p n : ℝ) ^ 2 / log n) * log n = (n : ℝ) * (p n : ℝ) ^ 2 := by
    exact div_mul_cancel₀ _ (log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
  constructor
  · intro hc; apply diameter_two_below
    have H := (tendsto_const_nhds.sub h).pos_mul_atTop (sub_pos.mpr hc) loglim
    refine H.congr' ?_; filter_upwards [eventually_ge_atTop 2] with n hn
    change (2 - _) * log n = _; rw [sub_mul, cancel n hn]
  · intro hc; apply diameter_two_above
    have H := (h.sub tendsto_const_nhds).pos_mul_atTop (sub_pos.mpr hc) loglim
    refine H.congr' ?_; filter_upwards [eventually_ge_atTop 2] with n hn
    change (_ - 2) * log n = _; rw [sub_mul, cancel n hn]

end MathlibExt.Combinatorics.SimpleGraph.RandomGraphDiameterTwo
