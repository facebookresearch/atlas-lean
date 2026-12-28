/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.ExtraSlot
public import MathlibExt.Combinatorics.FourFiveColouring.PromotionRejection
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-! A higher conflict at a sibling whose required raw bits do not include the promotion mark. -/

@[expose] public section

namespace FourFiveColouring

namespace MarkedHigher

open Finset FiniteNibble MarkedTriangleIncidence AlternatingSquare TrackedRows DuplicateDiagrams
open GroupedMoment OneRoundMarginal HistoryUnion unitInterval

/-- **A row with two distinguished labels.** A tag is $(U,(g,b))$, consisting of a finite label
set $U$, a candidate marked slot $g$ and a candidate sibling $b$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
abbrev Tag (E : Type*) := Finset E × (E × E)

/-- **Choosing distinct marked and sibling slots.** For each row $U\in J$ choose an ordered pair
of distinct elements of its slot set $T(U)$ and attach that ordered pair to $U$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def tags {E : Type*} [DecidableEq E] (J : Finset (Finset E)) (T : Finset E → Finset E) :=
  J.biUnion fun U => (T U).offDiag.image fun p => (U,p)

/-- **Conditions for a marked row tag.** A triple $(U,g,b)$ is a tag if and only if $U\in J$, both
$g,b$ belong to $T(U)$ and $g\ne b$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem mem_tags {E : Type*} [DecidableEq E] {J : Finset (Finset E)} {T : Finset E → Finset E}
    {z : Tag E} : z ∈ tags J T ↔ z.1 ∈ J ∧ z.2.1 ∈ T z.1 ∧ z.2.2 ∈ T z.1 ∧ z.2.1 ≠ z.2.2 := by
  rcases z with ⟨U,g,b⟩; simp [tags,mem_offDiag,and_assoc]

private theorem incidence {E : Type*} [DecidableEq E] (J : Finset (Finset E))
    (T : Finset E → Finset E)
    (m : ℕ) (h : ∀ U ∈ J, (T U).card ≤ m) (x : E) :
    ((tags J T).filter (fun z => z.2.1 = x)).card ≤ (J.filter fun U => x ∈ T U).card * m ∧
    ((tags J T).filter (fun z => z.2.2 = x)).card ≤ (J.filter fun U => x ∈ T U).card * m := by
  classical
  let A := J.filter fun U => x ∈ T U
  have bound (f : Finset E → E → Tag E) :
      (A.biUnion (fun U => (T U).image (f U))).card ≤ A.card * m :=
    card_biUnion_le_card_mul _ _ _ (fun U hu => card_image_le.trans (h U (mem_filter.mp hu).1))
  constructor
  · refine (card_le_card ?_).trans (bound (fun U b => (U,x,b)))
    rintro ⟨U,g,b⟩ hz
    obtain ⟨hz,eq⟩ := mem_filter.mp hz
    obtain ⟨hU,hg,hb,_⟩ := mem_tags.mp hz
    change g = x at eq
    exact mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨hU,eq ▸ hg⟩,mem_image.mpr ⟨b,hb,by simp [eq]⟩⟩
  · refine (card_le_card ?_).trans (bound (fun U g => (U,g,x)))
    rintro ⟨U,g,b⟩ hz
    obtain ⟨hz,eq⟩ := mem_filter.mp hz
    obtain ⟨hU,hg,hb,_⟩ := mem_tags.mp hz
    change b = x at eq
    exact mem_biUnion.mpr ⟨U,mem_filter.mpr ⟨hU,eq ▸ hb⟩,mem_image.mpr ⟨g,hg,by simp [eq]⟩⟩

private theorem owner_sum {E : Type*} [DecidableEq E] (J : Finset (Tag E)) (H : Finset E)
    (hI : ∀ i ∈ J, i.2.2 ∈ H) (f : E → ℝ) :
    (∑ i ∈ J, f i.2.2) = ∑ b ∈ H, ((J.filter (fun i => i.2.2 = b)).card : ℝ) * f b := by
  rw [← sum_fiberwise_of_maps_to hI (fun i => f i.2.2)]
  refine sum_congr rfl fun b _ => ?_
  calc
    _ = ∑ _i ∈ J with _i.2.2 = b, f b := sum_congr rfl fun i hi => congrArg f (mem_filter.mp hi).2
    _ = _ := by simp

/-- **Higher-conflict cost of an extra distinct mark.** For a matching on $n\geq2$ vertices with
at most $n$ colours, a root at grade $j=0,1$, size $k=3,4$, and independent rate $q$ with
$qD\leq1$, put $U=9W$ for row count $W$ and $P$ equal to three times the slot cap. The completed
tagged count reaches the logarithmic degree-$k$ cutoff with budgets $qU(qD)^{k-1}$ and
$q(U+PkD)/n+kP$ with probability at most $n^{-10}$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem tail {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    [Fintype (Label V C)] (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 2 ≤ Fintype.card V) (e : Label V C)
    (j : ℕ) (hj : j ≤ 1) (k : ℕ) (h3 : 3 ≤ k) (h4 : k ≤ 4) (q : I)
    (hsmall : (q : ℝ) * ResidualProfile.D (Fintype.card V) ≤ 1) :
    let n := Fintype.card V
    let J := stratum B M H e j
    let I₀ := tags J (slots e M)
    let d := ResidualProfile.D n
    let F := ResidualProfile.family (chart V C).support (system B) M H k
    let W := fun z : Tag (Label V C) => ExtraSlot.attach z.2.1 (HigherCharge.others F z.2.2)
    let U := 9 * (J.card : ℝ)
    let P := 3 * (slotCap n j : ℝ)
    mass (atom q) (fun ω => cutoff k (SharedAsymptotic.order n) (q * (U * ((q : ℝ) * d) ^ (k - 1)))
      (q * ((U + P * k * d) / n) + k * P) ≤ count I₀ W (fun _ => 1) (raw ω)) ≤
        1 / (n : ℝ) ^ 10 := by
  classical
  intro n J I₀ d F W U P
  let T := slots e M
  let v (b : Label V C) := ((I₀.filter (fun z => z.2.2 = b)).card : ℝ)
  have posn : 0 < n := by dsimp [n]; omega
  have sz (S : Finset (Label V C)) (hs : S ∈ J) : (T S).card ≤ 3 := by
    rw [show (T S).card = 3-j from slot_card hs]; omega
  have hI (z : Tag (Label V C)) (hz : z ∈ I₀) : z.2.2 ∈ H := by
    obtain ⟨hJ,_,hb,_⟩ := mem_tags.mp hz
    exact (mem_filter.mp hJ).2.2.2 hb
  have capI : I₀.card ≤ J.card * 9 := by
    apply card_biUnion_le_card_mul
    intro S hs
    refine card_image_le.trans ?_
    rw [offDiag_card]
    exact (Nat.sub_le ..).trans (Nat.mul_le_mul (sz S hs) (sz S hs))
  have capBoth (x : Label V C) : ((I₀.filter (fun z => z.2.1 = x)).card : ℝ) ≤ P ∧ v x ≤ P := by
    have inc := incidence J T 3 sz x
    have h := Nat.mul_le_mul_right 3 (slot_bound B M H hm hk posn e x j (by omega))
    have h' := h.trans_eq (Nat.mul_comm ..)
    constructor
    · dsimp only [P]; exact_mod_cast inc.1.trans h'
    · dsimp only [v,P]; exact_mod_cast inc.2.trans h'
  have tot : ∑ b ∈ H, v b ≤ U := by
    have hh := card_eq_sum_card_fiberwise (f := fun z : Tag (Label V C) => z.2.2) (s := I₀) hI
    dsimp only [v,U]; exact_mod_cast hh ▸ capI.trans_eq (Nat.mul_comm ..)
  have budgets := HigherCharge.budgets B M H hm hk posn H v (fun _ _ => Nat.cast_nonneg _) tot
    (fun x _ => (capBoth x).2) (show 0 ≤ P by dsimp [P]; positivity) k h3 h4 q.2.1 hsmall
  let G := fun z : Tag (Label V C) => HigherCharge.others F z.2.2
  have eq (S : Finset (Label V C)) : linkMass I₀ G (fun _ => 1) S =
      linkMass H (HigherCharge.others F) v S := by
    simpa only [linkMass,one_mul,G,v] using owner_sum I₀ H hI
      (fun x => (((HigherCharge.others F x).filter (S ⊆ ·)).card : ℝ))
  have uni (z : Tag (Label V C)) (_ : z ∈ I₀) (S : Finset (Label V C)) (hs : S ∈ G z) :
      S.card = k - 1 := by
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hs
    rw [card_erase_of_mem (mem_filter.mp hA).2,
      ResidualProfile.uniform _ _ _ _ _ (mem_filter.mp hA).1]
  have cols (x : Label V C) : (∑ z ∈ I₀ with z.2.1 = x, (1:ℝ)) ≤ P := by simpa using (capBoth x).1
  have p₀ : 0 ≤ P := by dsimp [P]; positivity
  have u₀ : 0 ≤ U := by dsimp [U]; positivity
  have t := ExtraSlot.tail I₀ G (fun z => z.2.1) (fun _ => 1) (fun _ _ => zero_le_one) uni
    zero_le_one p₀ (show 0 ≤ (U + P * k * d) / n by positivity)
    (show 0 ≤ U * ((q : ℝ) * d) ^ (k - 1) by have hq := q.2.1; positivity) q.2.1 raw (atom q)
    (fun _ => MeasureTheory.measureReal_nonneg) (raw_law q) cols
    (fun z _ t ht => HigherCharge.owner_normal B M H hm hk posn k h3 h4 q.2.1 hsmall z.2.2 t ht)
    (by rw [eq]; exact budgets.1) (fun T ht htk => by rw [eq]; exact budgets.2 T ht htk)
    (SharedAsymptotic.order n)
  have hk' : k - 1 + 1 = k := by omega
  simp only [hk',mul_one] at t
  exact t.trans (SharedAsymptotic.failure_le hn)

end MarkedHigher

attribute [inherit_doc MarkedHigher.tags] MarkedHigher.tags.eq_1

end FourFiveColouring
