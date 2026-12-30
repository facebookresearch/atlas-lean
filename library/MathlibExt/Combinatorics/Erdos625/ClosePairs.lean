/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.MomentTransfer
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Real

/-- **Vertices outside common blocks.** For two block families $P,Q$ on $n$ vertices, this is
$n-|\bigcup_{A\in P\cap Q}A|$. For two partitions it counts the vertices whose blocks differ.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, (6.2) and Lemmas 6.3–6.5)][heckelPanagiotou2024],
for three ranges of ordinary-coloring pairs.
The formula above defines the version used here. -/
@[expose] public def outsideCommon {n : ℕ} (P Q : Finset (Finset (Fin n))) : ℕ :=
  n - ((P ∩ Q).biUnion id).card

private abbrev F (n : ℕ) (m : Multiset ℕ) := (univ : Finset (Fin n)).profileFamilies m

private theorem assigned {n : ℕ} {m : Multiset ℕ} (hm : m.sum = n) (P : F n m) (x : Fin n) :
    ∃ S ∈ P.val, x ∈ S := by
  have h : P.val.biUnion id = univ := by
    apply eq_univ_of_card
    rw [card_biUnion P.property.2.2, Fintype.card_fin]
    exact (congrArg Multiset.sum P.property.1).trans hm
  have hx : x ∈ P.val.biUnion id := by rw [h]; exact mem_univ _
  exact mem_biUnion.mp hx

private noncomputable def blk {n : ℕ} {m : Multiset ℕ} (hm : m.sum = n) (P : F n m) (x : Fin n) :=
  (assigned hm P x).choose

private theorem blk_eq {n : ℕ} {m : Multiset ℕ} (hm : m.sum = n) {P : F n m} {S : Finset (Fin n)}
    (hS : S ∈ P.val) {x : Fin n} (hx : x ∈ S) : blk hm P x = S := by
  have hb := (assigned hm P x).choose_spec
  by_contra h
  exact Finset.disjoint_left.mp (P.property.2.2 hb.1 hS h) hb.2 hx

private noncomputable def lab {n : ℕ} {m : Multiset ℕ} (hm : m.sum = n) (P : F n m) (x : Fin n) :=
  (blk hm P x).min' ⟨x, (assigned hm P x).choose_spec.2⟩

private theorem lab_in {n : ℕ} {m : Multiset ℕ} (hm : m.sum = n) (P : F n m) (x : Fin n) :
    lab hm P x ∈ blk hm P x := min'_mem ..

private theorem fiber {n : ℕ} {m : Multiset ℕ} {hm : m.sum = n} {P : F n m} {x v : Fin n} :
    v ∈ blk hm P x ↔ lab hm P v = lab hm P x := by
  constructor
  · intro hv
    have h : blk hm P v = blk hm P x := blk_eq hm (assigned hm P x).choose_spec.1 hv
    simp only [lab, h]
  · intro h
    have hy : lab hm P v ∈ blk hm P x := h ▸ lab_in hm P x
    have he : blk hm P v = blk hm P x :=
      (blk_eq hm (assigned hm P v).choose_spec.1 (lab_in hm P v)).symm.trans
        (blk_eq hm (assigned hm P x).choose_spec.1 hy)
    rw [← he]; exact (assigned hm P v).choose_spec.2

private theorem lab_inj {n : ℕ} {m : Multiset ℕ} (hm : m.sum = n) :
    Function.Injective (lab hm : F n m → Fin n → Fin n) := by
  intro P Q he
  have hsub {P Q : F n m} (he : lab hm P = lab hm Q) : P.val ⊆ Q.val := by
    intro S hS
    obtain ⟨v, hv⟩ := (P.property.2.1 S hS).1
    have hb : blk hm P v = blk hm Q v := by
      ext x
      rw [fiber (hm := hm) (P := P) (x := v), fiber (hm := hm) (P := Q) (x := v), he]
    rw [← blk_eq hm hS hv, hb]
    exact (assigned hm Q v).choose_spec.1
  exact Subtype.ext (Finset.Subset.antisymm (hsub he) (hsub he.symm))

private theorem agree_shared {n : ℕ} {m : Multiset ℕ} (hm : m.sum = n) (P Q : F n m) {v : Fin n}
    (hv : v ∈ (P.val ∩ Q.val).biUnion id) : lab hm P v = lab hm Q v := by
  obtain ⟨S, hS, hx⟩ := mem_biUnion.mp hv
  have h : blk hm P v = blk hm Q v := (blk_eq hm (mem_inter.mp hS).1 hx).trans
    (blk_eq hm (mem_inter.mp hS).2 hx).symm
  simp only [lab, h]

private abbrev Code (n s : ℕ) := Σ U : (univ : Finset (Fin n)).powersetCard s, U.val → Fin n

/-- **Partners differing on at most a prescribed number of vertices.** Let $P$ be an unordered
partition of $n$ labeled vertices of size profile $m$, where $\sum m=n$. For $0\le s\le n$ the
number of partitions $Q$ of the same profile with at most $s$ vertices outside the common blocks
is at most $\binom ns n^s$. Recording the least vertex of each block makes the encoding
independent of any ordering of equal-sized classes.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, (6.2) and Lemmas 6.3–6.5)][heckelPanagiotou2024],
for three ranges of ordinary-coloring pairs.
The bounds here use an encoding by vertices outside identical blocks. -/
public theorem close_partner_count {n s : ℕ} {m : Multiset ℕ} (hm : m.sum = n) (hs : s ≤ n)
    (P : (univ : Finset (Fin n)).profileFamilies m) :
    Nat.card {Q : (univ : Finset (Fin n)).profileFamilies m // outsideCommon P.val Q.val ≤ s} ≤
      n.choose s * n ^ s := by
  classical
  let I := {Q : F n m // outsideCommon P.val Q.val ≤ s}
  let exc (Q : I) := ((P.val ∩ Q.val.val).biUnion id)ᶜ
  have hE (Q : I) : (exc Q).card ≤ s := by
    simpa only [exc, card_compl, Fintype.card_fin, outsideCommon] using Q.property
  choose U hU hc using fun Q : I => exists_superset_card_eq (hE Q) (show s ≤ Fintype.card (Fin n)
    by simpa only [Fintype.card_fin] using hs)
  let enc (Q : I) : Code n s := ⟨⟨U Q, mem_powersetCard.mpr ⟨subset_univ _, hc Q⟩⟩,
    fun v => lab hm Q.val v.val⟩
  let dec (t : Code n s) (v : Fin n) := if h : v ∈ t.1.val then t.2 ⟨v, h⟩ else lab hm P v
  have hrec (Q : I) : dec (enc Q) = lab hm Q.val := by
    funext v
    by_cases hv : v ∈ U Q
    · simp [dec, enc, hv]
    · simp only [dec, enc, dite_eq_right hv]
      apply agree_shared
      by_contra h
      exact hv (hU Q (mem_compl.mpr h))
  have hinj : Function.Injective enc := by
    intro Q Q' h
    exact Subtype.ext (lab_inj hm ((hrec Q).symm.trans ((congrArg dec h).trans (hrec Q'))))
  have hbound := Nat.card_le_card_of_injective enc hinj
  refine hbound.trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    fun U : (univ : Finset (Fin n)).powersetCard s => (mem_powersetCard.mp U.property).2,
    sum_const, card_univ, card_powersetCard, nsmul_eq_mul, Nat.cast_id]

open scoped Classical in
/-- **Contribution of a region to the good second moment.** Given a size multiset $m$, cutoffs
$b,a$ and a relation $R$ on block families, take the uniform mean of the number of ordered
pairs $(P,Q)$ of good homogeneous families of that profile in the same graph with $R(P,Q)$.
With $R$ unrestricted this counts the square of the good count, including the diagonal.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, (6.2) and Lemmas 6.3–6.5)][heckelPanagiotou2024],
for three ranges of ordinary-coloring pairs.
The formula above defines the version used here. -/
@[expose] public noncomputable def goodPairMoment (n b a : ℕ) (m : Multiset ℕ)
    (R : Finset (Finset (Fin n)) → Finset (Finset (Fin n)) → Prop) : ℝ :=
  let W (G : SimpleGraph (Fin n)) := {P : (univ : Finset (Fin n)).profileFamilies m //
    (∀ S ∈ P.val, G.IsIndepSet S ∨ G.IsClique S) ∧ passesBlockTests P.val b a G}
  (∑ G, ∑ P : W G, (Nat.card {Q : W G // R P.val.val Q.val.val} : ℝ)) /
    Nat.card (SimpleGraph (Fin n))

private abbrev W {n : ℕ} (b a : ℕ) (m : Multiset ℕ) (G : SimpleGraph (Fin n)) :=
  {P : F n m // (∀ S ∈ P.val, G.IsIndepSet S ∨ G.IsClique S) ∧ passesBlockTests P.val b a G}

/-- **All good pairs give the second moment.** With no restriction on the ordered pair, the
pair contribution of profile $m$ with cutoffs $b,a$ is the uniform mean of the squared good count.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, (6.2) and Lemmas 6.3–6.5)][heckelPanagiotou2024],
for three ranges of ordinary-coloring pairs. -/
public theorem goodPairMoment_all (n b a : ℕ) (m : Multiset ℕ) :
    goodPairMoment n b a m (fun _ _ => True) = goodProfileSecond n b a m := by
  classical
  unfold goodPairMoment goodProfileSecond
  dsimp only
  apply congrArg (fun x : ℝ => x / (Nat.card (SimpleGraph (Fin n)) : ℝ))
  apply Finset.sum_congr rfl
  intro G hG
  change (∑ _ : W b a m G, (Nat.card {_x : W b a m G // True} : ℝ)) =
    (Nat.card (W b a m G) : ℝ) ^ 2
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv (fun _ : W b a m G => True.intro))]
  simp only [sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card, pow_two]

/-- **Second moment from pairs close to the diagonal.** For a complete profile $m$ on $n$
vertices and $0\le s\le n$, the contribution of pairs with at most $s$ vertices outside common
blocks is at most $\mathbb E Z\binom ns n^s$, where $Z$ counts good cocolorings. Both members
of the pair are counted in the same graph; the estimate does not assert any independence.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, (6.2) and Lemmas 6.3–6.5)][heckelPanagiotou2024],
for three ranges of ordinary-coloring pairs.
The bounds here use an encoding by vertices outside identical blocks. -/
public theorem close_pair_moment {n s : ℕ} (b a : ℕ) (m : Multiset ℕ) (hm : m.sum = n)
    (hs : s ≤ n) : goodPairMoment n b a m (fun P Q => outsideCommon P Q ≤ s) ≤
      goodProfileMean n b a m * (n.choose s * n ^ s : ℕ) := by
  classical
  let L := n.choose s * n ^ s
  have hsingle (G : SimpleGraph (Fin n)) (P : W b a m G) :
      Nat.card {Q : W b a m G // outsideCommon P.val.val Q.val.val ≤ s} ≤ L := by
    let f (Q : {Q : W b a m G // outsideCommon P.val.val Q.val.val ≤ s}) :
        {Q : F n m // outsideCommon P.val.val Q.val ≤ s} := ⟨Q.val.val, Q.property⟩
    have hi := Nat.card_le_card_of_injective f
      (fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)))
    exact hi.trans (close_partner_count hm hs P.val)
  have hG (G : SimpleGraph (Fin n)) :
      (∑ P : W b a m G, (Nat.card {Q : W b a m G // outsideCommon P.val.val Q.val.val ≤ s} : ℝ)) ≤
        (goodProfileCount b a m G : ℝ) * L := by
    apply (sum_le_sum fun P _ => (show _ ≤ (L : ℝ) by exact_mod_cast hsingle G P)).trans_eq
    simp only [sum_const, card_univ, nsmul_eq_mul, goodProfileCount, Nat.card_eq_fintype_card]
  unfold goodPairMoment goodProfileMean
  rw [div_mul_eq_mul_div, sum_mul]
  exact div_le_div_of_nonneg_right (sum_le_sum fun G _ => hG G) (Nat.cast_nonneg _)

/-- **Normalized contribution in the innermost similar range.** Let $Z$ count the good
cocolorings of a complete profile on $n>1$ labeled vertices, with test cutoffs $b,a$. If
$\mathbb E Z\ge\exp(\eta n/\log n)$ for a real $\eta$ and $0\le s\le n$ satisfies
$4s(\log n)^2\le\eta n$, the contribution of all pairs with at most $s$ vertices outside common
blocks, divided by $(\mathbb E Z)^2$, is at most $\exp(-\eta n/(2\log n))$.
The hypotheses allow $\eta=s=0$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6, (6.2) and Lemmas 6.3–6.5)][heckelPanagiotou2024],
for three ranges of ordinary-coloring pairs.
The bounds here use an encoding by vertices outside identical blocks. -/
public theorem close_pair_fraction {n s : ℕ} (b a : ℕ) (m : Multiset ℕ) (hm : m.sum = n)
    (hn : 1 < n) (hs : s ≤ n) {η : ℝ} (hscale : 4 * s * (log n) ^ 2 ≤ η * n)
    (hmean : exp (η * n / log n) ≤ goodProfileMean n b a m) :
    goodPairMoment n b a m (fun P Q => outsideCommon P Q ≤ s) / (goodProfileMean n b a m) ^ 2 ≤
      exp (-(η * n / (2 * log n))) := by
  let x := η * n / (2 * log n)
  let Z := goodProfileMean n b a m
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx : 0 < log n := log_pos (by exact_mod_cast hn)
  have hZ : 0 < Z := (exp_pos _).trans_le hmean
  have h2 : 2 * x = η * n / log n := by dsimp only [x]; ring
  have hE : exp x ≤ exp (-x) * Z := calc
    _ = exp (-x) * exp (2 * x) := by rw [← exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (h2 ▸ hmean) (exp_pos _).le
  have hpow : (n : ℝ) ^ s * n ^ s ≤ exp x := by
    rw [← exp_log (pow_pos hn' s), ← exp_add, log_pow, exp_le_exp]
    apply (le_div_iff₀ (by positivity : 0 < 2 * log n)).mpr
    nlinarith only [hscale]
  have hcnt : ((n.choose s * n ^ s : ℕ) : ℝ) ≤ exp x := by
    rw [Nat.cast_mul, Nat.cast_pow]
    exact (mul_le_mul_of_nonneg_right (show (n.choose s : ℝ) ≤ (n : ℝ) ^ s by
      exact_mod_cast Nat.choose_le_pow n s) (by positivity)).trans hpow
  apply (div_le_iff₀ (sq_pos_of_pos hZ)).mpr
  refine (close_pair_moment b a m hm hs).trans ?_
  calc
    _ ≤ Z * (exp (-x) * Z) := mul_le_mul_of_nonneg_left (hcnt.trans hE) hZ.le
    _ = _ := by ring

end SimpleGraph.BoundedColoring
