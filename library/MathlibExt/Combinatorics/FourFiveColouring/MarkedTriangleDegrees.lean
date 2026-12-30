/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.RandomSubset
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Ring

/-!
# First moments for marked triangle gadgets

A triangle with marked vertex `a`, primary colour `i` and base colour `j` requires the three
copies of colour `i` and the two unmarked copies of colour `j` to be present, but the marked
copy of colour `j` to be absent. The copy-rooted degree omits its root from the presence test;
on outcomes retaining the root this is the actual count. This allows concentration around a
single mean without mixing in outcomes on which the root is absent.
-/

@[expose] public section

namespace FourFiveColouring

namespace MarkedTriangleDegrees

open Finset MeasureTheory unitInterval
open MathlibExt.Probability.Combinatorics.RandomSubset

/-- **Indicator of a retention pattern.** For a set $S$ of required coordinates and one excluded
coordinate $z$, take the indicator that every element of $S$ is retained but not every element of
$S\cup\{z\}$ is retained.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
noncomputable def pattern {E : Type*} [DecidableEq E] (S : Finset E) (z : E) (ω : E → Bool) : ℝ :=
  (containsEvent S \ containsEvent (insert z S)).indicator 1 ω

private theorem mean_pattern {E : Type*} [Fintype E] [DecidableEq E] (r : I)
    (S : Finset E) (z : E) (hz : z ∉ S) :
    (∫ ω, pattern S z ω ∂randomSubsetLaw (fun _ => r)) = (r : ℝ) ^ S.card * (1 - r) := by
  have hsub : containsEvent (insert z S) ⊆ containsEvent S := fun _ h a ha =>
    h a (mem_insert_of_mem ha)
  unfold pattern
  rw [integral_indicator_one ((measurableSet_containsEvent S).diff
      (measurableSet_containsEvent (insert z S))),
    measureReal_sdiff hsub (measurableSet_containsEvent _), randomSubsetLaw_real_containsEvent,
    randomSubsetLaw_real_containsEvent, prod_const, prod_const, card_insert_of_notMem hz, pow_succ]
  ring

/-- **Required copies of a triangle.** For vertex set $T$, mark $a$ and colours $i,j$, the
required copies are $(T\times\{i\})\cup((T\setminus\{a\})\times\{j\})$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
def keptCopies {V C : Type*} [DecidableEq V] [DecidableEq C]
    (T : Finset V) (a : V) (i j : C) : Finset (V × C) :=
  T ×ˢ {i} ∪ (T.erase a) ×ˢ {j}

private theorem absent_not_kept {V C : Type*} [DecidableEq V] [DecidableEq C]
    (T : Finset V) (a : V) {i j : C} (hij : i ≠ j) : (a,j) ∉ keptCopies T a i j := by
  simp [keptCopies, hij]

private theorem kept_card {V C : Type*} [DecidableEq V] [DecidableEq C]
    {T : Finset V} {a : V} {i j : C} (hT : T.card = 3) (ha : a ∈ T) (hij : i ≠ j) :
    (keptCopies T a i j).card = 5 := by
  have hdis : Disjoint (T ×ˢ {i}) ((T.erase a) ×ˢ {j}) := by
    rw [disjoint_left]
    intro x hx hx'
    exact hij (((mem_singleton.mp (mem_product.mp hx).2).symm).trans
      (mem_singleton.mp (mem_product.mp hx').2))
  rw [keptCopies, card_union_of_disjoint hdis, card_product, card_product, card_singleton,
    card_singleton, card_erase_of_mem ha, hT]

/-- **Graph and copy coordinates of a label.** For $T,a,i,j$, take the disjoint union of
$\binom{T}{2}$ and the required copies in colours $i$ and $j$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
def gadgetSupport {V C : Type*} [DecidableEq V] [DecidableEq C]
    (T : Finset V) (a : V) (i j : C) : Finset (Finset V ⊕ (V × C)) :=
  (T.powersetCard 2).disjSum (keptCopies T a i j)

/-- **Eight coordinates of a valid marked triangle.** If $|T|=3$, $a\in T$ and $i\ne j$, the
support of $(T,a,i,j)$ has exactly eight coordinates.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem card_gadgetSupport {V C : Type*} [DecidableEq V] [DecidableEq C]
    {T : Finset V} {a : V} {i j : C} (hT : T.card = 3) (ha : a ∈ T) (hij : i ≠ j) :
    (gadgetSupport T a i j).card = 8 := by
  rw [gadgetSupport, card_disjSum, card_powersetCard, kept_card hT ha hij, hT]
  decide

private def slice {V C : Type*} [DecidableEq V] [DecidableEq C] (S : Finset (V × C)) (i : C) :=
  (S.image Prod.fst).filter fun v => (v,i) ∈ S

private theorem kept_slice {V C : Type*} [DecidableEq V] [DecidableEq C]
    (T : Finset V) (a : V) {i j : C} (hij : i ≠ j) (q : C) :
    slice (keptCopies T a i j) q = if q = i then T else if q = j then T.erase a else ∅ := by
  ext v
  have hm (S : Finset (V × C)) : v ∈ slice S q ↔ (v,q) ∈ S := by
    simp only [slice, mem_filter]
    exact ⟨And.right, fun h => ⟨mem_image.mpr ⟨(v,q), h, rfl⟩,h⟩⟩
  rw [hm]
  simp only [keptCopies, mem_union, mem_product, mem_singleton]
  split_ifs <;> grind only [notMem_empty]

/- The support of a valid gadget uniquely determines the triangle, its mark, and both colours. -/
private theorem gadgetSupport_identifies {V C : Type*} [DecidableEq V] [DecidableEq C]
    {T U : Finset V} {a b : V} {i j g h : C} (hT : T.card = 3) (hU : U.card = 3)
    (ha : a ∈ T) (hb : b ∈ U) (hij : i ≠ j) (hgh : g ≠ h)
    (hs : gadgetSupport T a i j = gadgetSupport U b g h) : T = U ∧ a = b ∧ i = g ∧ j = h := by
  have hk := (disjSum_inj.mp hs).2
  have hf (q : C) := congrArg (slice · q) hk
  simp only [kept_slice _ _ hij, kept_slice _ _ hgh] at hf
  have hi : i = g := by
    by_contra hn
    have hc := congrArg card (hf i)
    simp only [ite_true, ite_eq_right hn] at hc
    by_cases hih : i = h
    · rw [ite_eq_left hih, hT, card_erase_of_mem hb, hU] at hc
      contradiction
    · rw [ite_eq_right hih, hT, card_empty] at hc
      contradiction
  subst g
  have hTU : T = U := by simpa using hf i
  subst U
  have hj : j = h := by
    by_contra hn
    have hc := congrArg card (hf j)
    simp [Ne.symm hij, hn, card_erase_of_mem ha, hT] at hc
  subst h
  have he : T.erase a = T.erase b := by simpa [Ne.symm hij] using hf j
  exact ⟨rfl, (erase_inj T ha).mp he, rfl, rfl⟩

/-- **Initial degree probe for a graph edge.** For a vertex set $B$, sum the retention indicators
over choices $w\notin B$, marks $a\in B\cup\{w\}$, and ordered distinct colours $i,j$. Each
indicator requires all specified copies on $B\cup\{w\}$ and excludes $(a,j)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
noncomputable def edgeDegree {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B : Finset V) (ω : V × C → Bool) : ℝ :=
  ∑ w ∈ univ \ B, ∑ a ∈ insert w B, ∑ i : C, ∑ j ∈ univ.erase i,
    pattern (keptCopies (insert w B) a i j) (a,j) ω

/-- **Expected degree of a graph edge.** For a two-element set $B$ on $n$ vertices with $k$
colours under independent retention at $r\in[0,1]$, the mean graph-edge probe is
$3(n-2)k(k-1)r^5(1-r)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem mean_edgeDegree {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B : Finset V) (hB : B.card = 2) (r : I) :
    (∫ ω, edgeDegree (C := C) B ω ∂randomSubsetLaw (fun _ => r)) =
      ((Fintype.card V - 2 : ℕ) : ℝ) * 3 * Fintype.card C * ((Fintype.card C - 1 : ℕ) : ℝ) *
        (r : ℝ) ^ 5 * (1 - r) := by
  simp only [edgeDegree, integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  let v : ℝ := (r : ℝ) ^ 5 * (1 - r)
  calc
    _ = ∑ w ∈ univ \ B, (3 : ℝ) * Fintype.card C * ((Fintype.card C - 1 : ℕ) : ℝ) * v := by
      refine sum_congr rfl fun w hw => ?_
      have hT : (insert w B).card = 3 := by rw [card_insert_of_notMem (mem_sdiff.mp hw).2, hB]
      calc
        _ = ∑ _a ∈ insert w B, ∑ i : C, ∑ _j ∈ univ.erase i, v := by
          refine sum_congr rfl fun a ha => sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
          have hij := Ne.symm (mem_erase.mp hj).1
          rw [mean_pattern _ _ _ (absent_not_kept _ _ hij), kept_card hT ha hij]
        _ = _ := by simp [sum_const, card_erase_of_mem, hT]; ring
    _ = _ := by simp [sum_const, card_sdiff_of_subset (subset_univ B), hB, v]; ring

private theorem contains_update {E : Type*} [DecidableEq E] {S : Finset E} {o : E} {ω : E → Bool} :
    Function.update ω o true ∈ containsEvent S ↔ ω ∈ containsEvent (S.erase o) := by
  constructor
  · intro h a ha
    have h₁ := h a (mem_erase.mp ha).2
    simpa [Function.update_of_ne (mem_erase.mp ha).1] using h₁
  · intro h a ha
    by_cases hh : a = o
    · subst a; simp
    · simpa [Function.update_of_ne hh] using h a (mem_erase.mpr ⟨hh,ha⟩)

private theorem pattern_update {E : Type*} [DecidableEq E] (S : Finset E) {o b : E}
    (h : o ≠ b) (ω : E → Bool) :
    pattern S b (Function.update ω o true) = pattern (S.erase o) b ω := by
  classical
  simp only [pattern, Set.indicator_apply, Set.mem_sdiff, contains_update, Pi.one_apply,
    erase_insert_of_ne (Ne.symm h)]

/-- **Initial degree probe for a vertex-colour copy.** For $(x,i)$ sum over unordered pairs of
vertices outside $x$ and colours $j\ne i$. On the resulting triangle, count retained labels with
primary colour $i$ at any mark or secondary colour $i$ at a mark other than $x$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
noncomputable def copyDegree {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (x : V) (i : C) (ω : V × C → Bool) : ℝ :=
  ∑ U ∈ (univ.erase x).powersetCard 2, ∑ j ∈ univ.erase i,
    ((∑ a ∈ insert x U, pattern (keptCopies (insert x U) a i j) (a,j) ω) +
      ∑ a ∈ U, pattern (keptCopies (insert x U) a j i) (a,i) ω)

/-- **Forcing the root copy before counting.** To evaluate the probe at $(x,i)$, first set its
retention bit to true, leave all other bits unchanged, and take the resulting copy-degree count.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
noncomputable def copyProbe {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (x : V) (i : C) (ω : V × C → Bool) : ℝ := copyDegree x i (Function.update ω (x,i) true)

/-- **The forced probe at a retained copy.** If the retention bit of $(x,i)$ is already true, the
forced copy probe equals the actual copy-degree count.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem copyProbe_eq_of_retained {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (x : V) (i : C) (ω : V × C → Bool) (h : ω (x, i) = true) :
    copyProbe x i ω = copyDegree x i ω := by rw [copyProbe, ← h, Function.update_eq_self]

private theorem mean_probe_term {E : Type*} [Fintype E] [DecidableEq E] (r : I)
    {S : Finset E} {o b : E} (hb : b ∉ S) (ho : o ∈ S) (hS : S.card = 5) :
    (∫ ω, pattern S b (Function.update ω o true) ∂randomSubsetLaw (fun _ => r)) =
      (r : ℝ) ^ 4 * (1 - r) := by
  have hne : o ≠ b := fun h => hb (h ▸ ho)
  simp_rw [pattern_update _ hne]
  rw [mean_pattern _ _ _ (fun hh => hb (mem_erase.mp hh).2), card_erase_of_mem ho, hS]

/-- **Expected degree at a forced copy.** On $n$ vertices with $k$ colours and independent
retention probability $r\in[0,1]$, the forced probe at a specified copy has mean
$5\binom{n-1}{2}(k-1)r^4(1-r)$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§4, Theorem 4.1 and proof of Theorem 4.2)][joosMubayi2024] for the application; the formulation
here is derived. -/
theorem mean_copyProbe {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (x : V) (i : C) (r : I) :
    (∫ ω, copyProbe x i ω ∂randomSubsetLaw (fun _ => r)) =
      5 * (((Fintype.card V - 1).choose 2 : ℕ) : ℝ) * ((Fintype.card C - 1 : ℕ) : ℝ) *
        (r : ℝ) ^ 4 * (1 - r) := by
  simp only [copyProbe, copyDegree, integral_finsetSum _ (fun _ _ => Integrable.of_finite),
    integral_add Integrable.of_finite Integrable.of_finite]
  let v : ℝ := (r : ℝ) ^ 4 * (1 - r)
  calc
    _ = ∑ _U ∈ (univ.erase x).powersetCard 2, ((Fintype.card C - 1 : ℕ) : ℝ) * (5 * v) := by
      refine sum_congr rfl fun U hU => ?_
      obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hU
      have hx : x ∉ U := fun h => notMem_erase x univ (hsub h)
      have hT : (insert x U).card = 3 := by rw [card_insert_of_notMem hx, hcard]
      calc
        _ = ∑ _j ∈ univ.erase i, 5 * v := by
          refine sum_congr rfl fun j hj => ?_
          have hji := (mem_erase.mp hj).1
          have h₁ (a : V) (ha : a ∈ insert x U) :
              (∫ ω, pattern (keptCopies (insert x U) a i j) (a,j) (Function.update ω (x,i) true)
                ∂randomSubsetLaw (fun _ => r)) = v := by
            apply mean_probe_term r (absent_not_kept _ _ (Ne.symm hji)) _
              (kept_card hT ha (Ne.symm hji))
            exact mem_union_left _ (mem_product.mpr ⟨mem_insert_self ..,mem_singleton_self i⟩)
          have h₂ (a : V) (ha : a ∈ U) :
              (∫ ω, pattern (keptCopies (insert x U) a j i) (a,i) (Function.update ω (x,i) true)
                ∂randomSubsetLaw (fun _ => r)) = v := by
            apply mean_probe_term r (absent_not_kept _ _ hji) _
              (kept_card hT (mem_insert_of_mem ha) hji)
            have hxa : x ≠ a := fun h => hx (h.symm ▸ ha)
            exact mem_union_right _ (mem_product.mpr ⟨mem_erase.mpr
              ⟨hxa, mem_insert_self ..⟩,mem_singleton_self i⟩)
          rw [sum_congr rfl h₁, sum_congr rfl h₂]
          simp [hT, hcard]
          ring
        _ = _ := by simp [card_erase_of_mem]
    _ = _ := by simp [card_erase_of_mem, v]; ring

end MarkedTriangleDegrees

attribute [inherit_doc MarkedTriangleDegrees.keptCopies] MarkedTriangleDegrees.keptCopies.eq_1
attribute [inherit_doc MarkedTriangleDegrees.pattern] MarkedTriangleDegrees.pattern.eq_1
attribute [inherit_doc MarkedTriangleDegrees.copyProbe] MarkedTriangleDegrees.copyProbe.eq_1
attribute [inherit_doc MarkedTriangleDegrees.gadgetSupport] MarkedTriangleDegrees.gadgetSupport.eq_1
attribute [inherit_doc MarkedTriangleDegrees.edgeDegree] MarkedTriangleDegrees.edgeDegree.eq_1
attribute [inherit_doc MarkedTriangleDegrees.copyDegree] MarkedTriangleDegrees.copyDegree.eq_1

end FourFiveColouring
