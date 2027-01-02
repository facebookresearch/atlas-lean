/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.ClosePairs
public import MathlibExt.Combinatorics.Erdos625.NearComplete
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Real

private abbrev Γ (n : ℕ) := SimpleGraph (Fin n)
private abbrev Family (n : ℕ) := Finset (Finset (Fin n))
private abbrev F (n : ℕ) (m : Multiset ℕ) := (univ : Finset (Fin n)).profileFamilies m
private abbrev sizes {n : ℕ} (P : Family n) := P.val.map Finset.card
private abbrev out {n : ℕ} (L : Family n) := (univ : Finset (Fin n)) \ L.biUnion id
private abbrev hom {n : ℕ} (P : Family n) (G : Γ n) := ∀ S ∈ P, G.IsIndepSet S ∨ G.IsClique S
private abbrev good {n : ℕ} (b a : ℕ) (P : Family n) (G : Γ n) :=
  hom P G ∧ passesBlockTests P b a G
private abbrev W {n : ℕ} (b a : ℕ) (m : Multiset ℕ) (G : Γ n) := {P : F n m // good b a P.val G}
private noncomputable abbrev prob {n : ℕ} (p : Γ n → Prop) :=
  (Nat.card (Subtype p) : ℝ) / Nat.card (Γ n)
private abbrev f (m : Multiset ℕ) := (m.map (fun u => u.choose 2)).sum

/-- **Residual collision pairs.** For two block systems $P,Q$ on a shared finite vertex set, put
$g(P,Q)=\sum_{S\in P,T\in Q}\binom{|S\cap T|}{2}$. With disjoint blocks within each system
this counts edges constrained by both, and the same formula applies on the remaining vertices
after common blocks have been removed.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The formula above defines the version used here. -/
@[expose] public def jointPairCount {V : Type*} [DecidableEq V] (P Q : Finset (Finset V)) :=
  ∑ S ∈ P, ∑ T ∈ Q, (S ∩ T).card.choose 2

private theorem sizes_union {n : ℕ} {P Q : Family n} (h : Disjoint P Q) :
    sizes (P ∪ Q) = sizes P + sizes Q := by
  change ((P ∪ Q).val.map card) = _
  rw [← disjUnion_eq_union P Q h, disjUnion_val, Multiset.map_add]

private theorem selected {n : ℕ} {m : Multiset ℕ} (P : F n m) {L : Family n} (h : L ⊆ P.val) :
    L ∈ (univ : Finset (Fin n)).profileFamilies (sizes L) :=
  ⟨rfl, fun S hS => P.property.2.1 S (h hS), P.property.2.2.subset h⟩

private theorem remove_common {n : ℕ} {l r : Multiset ℕ} (P : F n (l + r)) (L : F n l)
    (h : L.val ⊆ P.val) : P.val \ L.val ∈ (out L.val).profileFamilies r := by
  have he := sizes_union (P := L.val) (Q := P.val \ L.val) disjoint_sdiff
  rw [union_sdiff_of_subset h, show sizes P.val = _ from P.property.1,
    show sizes L.val = _ from L.property.1] at he
  refine ⟨add_left_cancel he.symm, ?_, P.property.2.2.subset sdiff_subset⟩
  intro S hS
  obtain ⟨hs, hn⟩ := mem_sdiff.mp hS
  refine ⟨(P.property.2.1 S hs).1, fun x hx => mem_sdiff.mpr ⟨mem_univ _, ?_⟩⟩
  rintro hxL
  obtain ⟨B, hB, hxb⟩ := mem_biUnion.mp hxL
  have hne : S ≠ B := fun he => hn (he ▸ hB)
  exact Finset.disjoint_left.mp (P.property.2.2 hs (h hB) hne) hx hxb

private theorem remaining_size {n : ℕ} {l : Multiset ℕ} (L : F n l) :
    (out L.val).card = n - l.sum := by
  rw [out, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_biUnion L.property.2.2]
  exact congrArg (n - ·) (congrArg Multiset.sum L.property.1)

private abbrev Res {n : ℕ} {l : Multiset ℕ} (L : F n l) (r : Multiset ℕ) :=
  (out L.val).profileFamilies r

private theorem cross {n : ℕ} {l r : Multiset ℕ} (L : F n l) (A : Res L r)
    {S T : Finset (Fin n)} (hs : S ∈ L.val) (ht : T ∈ A.val) : Disjoint S T := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hsub := (A.property.2.1 T ht).2 hy
  exact (mem_sdiff.mp hsub).2 (mem_biUnion.mpr ⟨S, hs, hx⟩)

private theorem blocks_disjoint {n : ℕ} {l r : Multiset ℕ} (L : F n l) (A : Res L r) :
    Disjoint L.val A.val := Finset.disjoint_left.mpr fun S hS hA => by
  obtain ⟨x, hx⟩ := (L.property.2.1 S hS).1
  exact Finset.disjoint_left.mp (cross L A hS hA) hx hx

private def attach_common {n : ℕ} {l r : Multiset ℕ} (L : F n l) (A : Res L r) : F n (l + r) :=
  ⟨L.val ∪ A.val, (sizes_union (blocks_disjoint L A)).trans (congrArg₂ (· + ·)
    L.property.1 A.property.1),
    fun S hS => by
      rcases mem_union.mp hS with h | h
      · exact L.property.2.1 _ h
      · exact ⟨(A.property.2.1 _ h).1, subset_univ _⟩,
    fun S hS T hT hne => by
      rcases mem_union.mp hS with hS | hS <;> rcases mem_union.mp hT with hT | hT
      · exact L.property.2.2 hS hT hne
      · exact cross L A hS hT
      · exact (cross L A hT hS).symm
      · exact A.property.2.2 hS hT hne⟩

private theorem shared_collision {n : ℕ} {l r : Multiset ℕ} (L : F n l) (A B : Res L r) :
    jointPairCount (L.val ∪ A.val) B.val = jointPairCount A.val B.val := by
  unfold jointPairCount
  rw [sum_union (blocks_disjoint L A)]
  suffices hz : (∑ S ∈ L.val, ∑ T ∈ B.val, (S ∩ T).card.choose 2) = 0 by rw [hz, zero_add]
  refine sum_eq_zero fun S hS => sum_eq_zero fun T hT => ?_
  simp only [Finset.disjoint_iff_inter_eq_empty.mp (cross L B hS hT), card_empty,
    Nat.choose_zero_succ]

private theorem prob_union {n : ℕ} {l r : Multiset ℕ} (L : F n l) (A B : Res L r) :
    prob (hom (L.val ∪ A.val ∪ B.val)) ≤
      (2 : ℝ) ^ (l.card + 2 * r.card) * (((2 : ℝ) ^ f l)⁻¹ * (((2 : ℝ) ^ f r)⁻¹)^2) *
        2 ^ jointPairCount A.val B.val := by
  classical
  let P := attach_common L A
  have deq : (fun x y : Fin n => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Fin n)) := Subsingleton.elim ..
  have h := joint_probability_block_overlap P.val B.val P.property.2.2 B.property.2.2
  have hh := joint_homogeneous_probability_le P.val B.val
  simp only [Fintype.card_eq_nat_card] at hh
  dsimp only at h
  rw [deq] at h hh
  rw [fixed_profile_probability P, fixed_profile_probability B] at h
  change _ = (2 : ℝ) ^ jointPairCount P.val B.val * ((2 : ℝ) ^ f (l + r))⁻¹ * (2 ^ f r)⁻¹ at h
  rw [show jointPairCount P.val B.val = _ from shared_collision L A B] at h
  have hp : P.val.card = (l + r).card := by
    have hc := congrArg Multiset.card P.property.1; rw [Multiset.card_map] at hc; exact hc
  have hb : B.val.card = r.card := by
    have hc := congrArg Multiset.card B.property.1; rw [Multiset.card_map] at hc; exact hc
  have hle : P.val.card + B.val.card - (P.val ∩ B.val).card ≤ l.card + 2 * r.card := by
    rw [hp, hb, Multiset.card_add]; omega
  have heq : (2 : ℝ) ^ f (l + r) = 2 ^ f l * 2 ^ f r := by
    simp only [f, Multiset.map_add, Multiset.sum_add, pow_add]
  rw [h, heq] at hh
  apply hh.trans
  calc
    _ ≤ 2 ^ (l.card + 2 * r.card) *
        ((2 : ℝ) ^ jointPairCount A.val B.val * (2 ^ f l * 2 ^ f r)⁻¹ * (2 ^ f r)⁻¹) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hle) (by positivity)
    _ = _ := by rw [mul_inv]; ring

private abbrev Rel (n : ℕ) := Family n → Family n → Prop
private abbrev region {n : ℕ} (l : Multiset ℕ) (R : Rel n) (P Q : Family n) :=
  let L := P ∩ Q
  sizes L = l ∧ R (P \ L) (Q \ L)

private abbrev Codes (n : ℕ) (l r : Multiset ℕ) := Σ L : F n l, Res L r × Res L r
private abbrev permitted {n : ℕ} {l r : Multiset ℕ} (R : Rel n) (x : Codes n l r) :=
  R x.2.1.val x.2.2.val
private abbrev united {n : ℕ} {l r : Multiset ℕ} (x : Codes n l r) :=
  x.1.val ∪ x.2.1.val ∪ x.2.2.val

private abbrev Domain {n : ℕ} (a b : ℕ) (l r : Multiset ℕ) (R : Rel n) (G : Γ n) :=
  Σ P : W b a (l + r) G, {Q : W b a (l + r) G // region l R P.val.val Q.val.val}

private def pack {n a b : ℕ} {l r : Multiset ℕ} {R : Rel n} {G : Γ n}
    (x : Domain a b l r R G) : Codes n l r :=
  let P := x.1.val
  let Q := x.2.val.val
  let L := P.val ∩ Q.val
  have hf := selected P (L := L) inter_subset_left
  let T : F n l := ⟨L, x.2.property.1, hf.2⟩
  ⟨T, ⟨P.val \ L, remove_common P T inter_subset_left⟩,
    ⟨Q.val \ L, remove_common Q T inter_subset_right⟩⟩

private theorem packing_injective {n a b : ℕ} {l r : Multiset ℕ} {R : Rel n} {G : Γ n} :
    Function.Injective (pack : Domain a b l r R G → Codes n l r) := by
  let dec (w : Codes n l r) := (w.1.val ∪ w.2.1.val, w.1.val ∪ w.2.2.val)
  have hdec (x : Domain a b l r R G) : dec (pack x) = (x.1.val.val, x.2.val.val.val) :=
    Prod.ext (union_sdiff_of_subset inter_subset_left) (union_sdiff_of_subset inter_subset_right)
  intro x y he
  have h := (hdec x).symm.trans ((congrArg dec he).trans (hdec y))
  have hfst : x.1 = y.1 := Subtype.ext (Subtype.ext (congrArg Prod.fst h))
  apply Sigma.ext hfst
  obtain ⟨P,Q⟩ := x
  obtain ⟨P',Q'⟩ := y
  dsimp only at hfst; subst P'
  exact heq_of_eq (Subtype.ext (Subtype.ext (Subtype.ext (congrArg Prod.snd h))))

private theorem packing_hits {n a b : ℕ} {l r : Multiset ℕ} {R : Rel n} {G : Γ n}
    (x : Domain a b l r R G) : permitted R (pack x) ∧ hom (united (pack x)) G := by
  refine ⟨x.2.property.2, fun S hS => ?_⟩
  let P := x.1.val.val
  let Q := x.2.val.val.val
  change S ∈ ((P ∩ Q) ∪ P \ (P ∩ Q)) ∪ Q \ (P ∩ Q) at hS
  rw [union_sdiff_of_subset inter_subset_left] at hS
  rcases mem_union.mp hS with h | h
  · exact x.1.property.1 S h
  · exact x.2.val.property.1 S (mem_sdiff.mp h).1

open scoped Classical in
private theorem pointwise {n a b : ℕ} (G : Γ n) (l r : Multiset ℕ) (R : Rel n) :
    (∑ P : W b a (l + r) G,
      (Nat.card {Q : W b a (l + r) G // region l R P.val.val Q.val.val} : ℝ)) ≤
      Nat.card {x : Codes n l r // permitted R x ∧ hom (united x) G} := by
  classical
  let enc (x : Domain a b l r R G) : {x : Codes n l r // permitted R x ∧ hom (united x) G} :=
    ⟨pack x, packing_hits x⟩
  have bound := Nat.card_le_card_of_injective enc
    (fun _ _ h => packing_injective (congrArg Subtype.val h))
  change Nat.card (Σ P : W b a (l + r) G,
    {Q : W b a (l + r) G // region l R P.val.val Q.val.val}) ≤ _ at bound
  rw [Nat.card_sigma] at bound
  exact_mod_cast bound

private noncomputable abbrev base (l r : Multiset ℕ) : ℝ :=
  (2 : ℝ) ^ (l.card + 2 * r.card) * (((2 : ℝ) ^ f l)⁻¹ * (((2 : ℝ) ^ f r)⁻¹) ^ 2)

open scoped Classical in
private noncomputable def shuffleSum {n : ℕ} {l : Multiset ℕ} (L : F n l) (r : Multiset ℕ)
    (R : Rel n) : ℝ := ∑ t : Res L r × Res L r,
  if R t.1.val t.2.val then (2 : ℝ) ^ jointPairCount t.1.val t.2.val else 0

private theorem swap_sum {Ω I : Type*} [Fintype Ω] [Fintype I] (p : I → Ω → Prop) :
    (∑ G : Ω, (Nat.card {i : I // p i G} : ℝ)) = ∑ i : I, (Nat.card {G : Ω // p i G} : ℝ) := by
  classical
  have h : (∑ G : Ω, Nat.card {i : I // p i G}) = ∑ i : I, Nat.card {G : Ω // p i G} := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]; rw [sum_comm]
  exact_mod_cast h

open scoped Classical in
private theorem weight_reduction {n : ℕ} (b a : ℕ) (l r : Multiset ℕ) (R : Rel n) :
    goodPairMoment n b a (l + r) (region l R) ≤ base l r * ∑ L : F n l, shuffleSum L r R := by
  classical
  let p (x : Codes n l r) (G : Γ n) := permitted R x ∧ hom (united x) G
  let g (x : Codes n l r) :=
    if permitted R x then (2 : ℝ) ^ jointPairCount x.2.1.val x.2.2.val else 0
  have hpt (x : Codes n l r) : prob (p x) ≤ base l r * g x := by
    by_cases hx : permitted R x
    · simp only [p, hx, true_and, g, ite_true]
      exact prob_union x.1 x.2.1 x.2.2
    · simp only [p, hx, false_and, g, ite_false, mul_zero, prob, Nat.card_of_isEmpty,
        Nat.cast_zero, zero_div, le_rfl]
  have hbe : (∑ x : Codes n l r, g x) = ∑ L : F n l, shuffleSum L r R := by
    rw [Fintype.sum_sigma]; rfl
  calc
    _ ≤ (∑ G : Γ n, (Nat.card {x : Codes n l r // p x G} : ℝ)) / Nat.card (Γ n) := by
      unfold goodPairMoment; dsimp only
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact sum_le_sum fun G _ => pointwise G l r R
    _ = ∑ x : Codes n l r, prob (p x) := by rw [swap_sum p, sum_div]
    _ ≤ ∑ x : Codes n l r, base l r * g x := sum_le_sum fun x _ => hpt x
    _ = _ := by rw [← mul_sum, hbe]

private theorem card_weight {V : Type*} [Finite V] (s : Finset V) (m : Multiset ℕ) (h0 : 0 ∉ m)
    (hfit : m.sum ≤ s.card) : (Nat.card (s.profileFamilies m) : ℝ) * ((2 : ℝ) ^ f m)⁻¹ =
      profileMean s.card m := by
  let sym := (m.map Nat.factorial).prod * ∏ u ∈ m.toFinset, (m.count u).factorial
  let rest := (s.card - m.sum).factorial
  have hc := s.card_profileFamilies_mul m h0 hfit
  have hcount : (Nat.card (s.profileFamilies m) : ℝ) * (sym : ℝ) * rest = s.card.factorial := by
    exact_mod_cast hc
  have hm := mean_profile_count (univ : Finset (Fin s.card)) m h0 (by simpa using hfit)
  simp only [card_univ, Fintype.card_fin] at hm
  change profileMean s.card m = s.card.factorial / ((sym : ℝ) * rest * 2 ^ f m) at hm
  have hi : 0 < (m.map Nat.factorial).prod := Multiset.prod_pos fun x hx => by
    obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hx; exact Nat.factorial_pos _
  have hj : 0 < ∏ u ∈ m.toFinset, (m.count u).factorial := prod_pos fun _ _ => Nat.factorial_pos _
  have hD : 0 < (sym : ℝ) * rest * 2 ^ f m := by dsimp only [sym, rest]; positivity
  rw [hm, eq_div_iff hD.ne', ← hcount]
  field_simp

open scoped Classical in
/-- **Mean residual overlap multiplier.** On a finite vertex set $s$ let $F$ be the unordered
block families of profile $r$ contained in $s$. For a relation $R$ on families, average
$1_{R(P,Q)}2^{g(P,Q)}$ over two independently and uniformly chosen indices $P,Q\in F$, where
$g$ counts common internal edges. If $F$ is empty, the numerator is an empty sum and the
normalizer $|F|^2$ is zero, so the quotient is zero. An empty size multiset, in contrast,
is realized by the empty family. Independence here concerns the indices, not the graph events.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The formula above defines the version used here. -/
@[expose] public noncomputable def residualPairWeight {V : Type*} [Fintype V] [DecidableEq V]
    (s : Finset V) (r : Multiset ℕ) (R : Finset (Finset V) → Finset (Finset V) → Prop) : ℝ :=
  let F := s.profileFamilies r
  (∑ t : F × F, if R t.1.val t.2.val then (2 : ℝ) ^ jointPairCount t.1.val t.2.val else 0) /
    (Nat.card F : ℝ) ^ 2

private theorem positive {n : ℕ} {m : Multiset ℕ} (h0 : 0 ∉ m) (hf : m.sum ≤ n) :
    0 < profileMean n m := by
  have h := mean_profile_count (univ : Finset (Fin n)) m h0 (by simpa using hf)
  change 0 < profileMeanOn (univ : Finset (Fin n)) m; rw [h]
  have hi : 0 < (m.map Nat.factorial).prod := Multiset.prod_pos fun x hx => by
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hx; exact Nat.factorial_pos _
  have hj : 0 < ∏ u ∈ m.toFinset, (m.count u).factorial := prod_pos fun _ _ => Nat.factorial_pos _
  positivity

private theorem reduce_to_means {n b a : ℕ} {l r : Multiset ℕ} (R : Rel n) (hl : 0 ∉ l)
    (hr : 0 ∉ r) (hf : l.sum + r.sum ≤ n) {T : ℝ}
    (h : ∀ L : F n l, residualPairWeight (out L.val) r R ≤ T) :
    goodPairMoment n b a (l + r) (region l R) ≤
      T * (2 : ℝ) ^ (l.card + 2 * r.card) * profileMean n l * (profileMean (n - l.sum) r)^2 := by
  classical
  let s := n - l.sum
  let M := profileMean s r
  let hL := ((2 : ℝ) ^ f l)⁻¹
  let hR := ((2 : ℝ) ^ f r)⁻¹
  let pow := (2 : ℝ) ^ (l.card + 2 * r.card)
  have hfit : r.sum ≤ s := by dsimp only [s]; omega
  have hM : 0 < M := positive hr hfit
  have hs (L : F n l) : base l r * shuffleSum L r R ≤ T * pow * hL * M ^ 2 := by
    let N := (Nat.card (Res L r) : ℝ)
    have hN : N * hR = M := by
      have hm := card_weight (out L.val) r hr ((remaining_size L).symm ▸ hfit)
      rw [remaining_size] at hm; exact hm
    have hp : 0 < N := pos_of_mul_pos_left (hN.symm ▸ hM) (by dsimp only [hR]; positivity)
    have hh := h L
    change shuffleSum L r R / N ^ 2 ≤ T at hh
    have hmul := (div_le_iff₀ (sq_pos_of_pos hp)).mp hh
    calc
      _ ≤ base l r * (T * N ^ 2) :=
        mul_le_mul_of_nonneg_left hmul (by dsimp only [base]; positivity)
      _ = _ := by rw [← hN]; change pow * (hL * hR ^ 2) * _ = _; ring
  have hcount := card_weight (univ : Finset (Fin n)) l hl
    (by simpa using (show l.sum ≤ n by omega))
  simp only [card_univ, Fintype.card_fin] at hcount
  change (Nat.card (F n l) : ℝ) * hL = profileMean n l at hcount
  apply (weight_reduction b a l r R).trans
  rw [Finset.mul_sum]
  apply (sum_le_sum fun L _ => hs L).trans_eq
  rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, ← hcount]
  change _ = T * pow * _ * M ^ 2; ring

/-- **Region with a specified common subprofile.** Fix a multiset of sizes $l$ and a relation
$R$ on block families. This relation on $P,Q$ requires their identical blocks $L=P\cap Q$ to
have size multiset $l$ and the remaining two families $P\setminus L,Q\setminus L$ to satisfy $R$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The formula above defines the version used here. -/
@[expose] public def commonProfileRegion {n : ℕ} (l : Multiset ℕ)
    (R : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → Prop)
    (P Q : Finset (Finset (Fin n))) : Prop :=
  let L := P ∩ Q
  L.val.map Finset.card = l ∧ R (P \ L) (Q \ L)

/-- **Good second moment at a fixed common profile.** Let $l,r$ be multisets of positive sizes
with $\sum l+\sum r\le n$, and $B=\prod_u\binom{l_u+r_u}{l_u}$. Consider good homogeneous
pairs of profile $l+r$ sharing exactly profile $l$, whose residual families satisfy $R$. Assume
the residual overlap average of $1_R 2^g$ is at most $T$ off each realization of $l$. Write
$M(n,l)$ for the ordinary profile mean, $k=|l+r|$ and $U=2^kM(n,l+r)$. The pair contribution
divided by $U^2$ is at most $T B^2/(2^{|l|}M(n,l))$. If the good mean is at least $U/2$,
division by its square instead costs at most a further factor of four. The bound keeps the
residual overlap multiplier in the same graph.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
Here the common classes are removed before the joint residual weight is bounded. -/
public theorem good_common_profile_bound {n : ℕ} (b a : ℕ) (l r : Multiset ℕ)
    (R : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → Prop) (hl : 0 ∉ l) (hr : 0 ∉ r)
    (hf : l.sum + r.sum ≤ n) {T : ℝ} (hT : 0 ≤ T)
    (h : ∀ L : (univ : Finset (Fin n)).profileFamilies l,
      residualPairWeight (univ \ L.val.biUnion id) r R ≤ T) :
    let U := (2 : ℝ) ^ (l + r).card * profileMean n (l + r)
    let Z := goodProfileMean n b a (l + r)
    let S := goodPairMoment n b a (l + r) (commonProfileRegion l R)
    let H := (profileMarkings l r : ℝ) ^ 2 / (2 ^ l.card * profileMean n l)
    S / U ^ 2 ≤ T * H ∧ (U / 2 ≤ Z → S / Z ^ 2 ≤ 4 * T * H) := by
  intro U Z S H
  let M := profileMean n (l + r)
  let C := profileMean n l
  let Y := profileMean (n - l.sum) r
  let B := (profileMarkings l r : ℝ)
  have hM : 0 < M := positive (by simp [hl,hr]) (by simpa only [Multiset.sum_add] using hf)
  have hC : 0 < C := positive hl (by omega)
  have hU : 0 < U := mul_pos (by positivity) hM
  have hden : 0 < (2 : ℝ) ^ l.card * C := mul_pos (by positivity) hC
  have hmark : C * Y = B * M := profileMean_marking n l r hl hr hf
  have hS := reduce_to_means (b := b) (a := a) R hl hr hf h
  change S ≤ T * (2 : ℝ) ^ (l.card + 2 * r.card) * C * Y^2 at hS
  have hcoeff : H * U ^ 2 = (2 : ℝ) ^ (l.card + 2 * r.card) * C * Y^2 := by
    change B ^ 2 / (2 ^ l.card * C) * (2 ^ (l + r).card * M)^2 = _
    rw [Multiset.card_add, pow_add, pow_add, mul_comm 2 r.card, pow_mul, div_mul_eq_mul_div,
      div_eq_iff hden.ne']
    linear_combination -(((2 : ℝ)^l.card * 2^r.card)^2) * (C * Y + B * M) * hmark
  have hfirst : S ≤ T * H * U ^ 2 := by
    rw [mul_assoc, hcoeff]; simpa only [mul_assoc] using hS
  refine ⟨(div_le_iff₀ (sq_pos_of_pos hU)).mpr hfirst, fun hz => ?_⟩
  have hZ : 0 < Z := (half_pos hU).trans_le hz
  have hH : 0 ≤ T * H := mul_nonneg hT (div_nonneg (sq_nonneg _) hden.le)
  apply (div_le_iff₀ (sq_pos_of_pos hZ)).mpr
  apply hfirst.trans
  have hu2 := pow_le_pow_left₀ hU.le (show U ≤ 2 * Z by linarith) 2
  nlinarith only [mul_le_mul_of_nonneg_left hu2 hH]

end SimpleGraph.BoundedColoring
