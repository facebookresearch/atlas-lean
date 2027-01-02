/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.ThresholdScale
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset Real Filter Topology

/-- **Least size-bounded coloring number.** For a finite labeled graph $G$ and a positive integer
$t$, this is the minimum number $b_t(G)$ of colors in a proper coloring in which no class has more
than $t$ vertices. For $t=0$ the same infimum of natural numbers is used, taking value zero if
there is no such coloring.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§1, (1.6))][heckelPanagiotou2024],
for the bounded first-moment crossing.
The formula above defines the version used here. -/
@[expose] public noncomputable def boundedNumber {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℕ) : ℕ :=
  sInf {l : ℕ | ∃ C : G.Coloring (Fin l), ∀ i, (C.colorClass i).ncard ≤ t}

private abbrev Profiles (k t : ℕ) := ((Icc 1 t).sym k : Finset (Sym ℕ k))

private abbrev Witness {n : ℕ} (G : SimpleGraph (Fin n)) (k t : ℕ) :=
  Σ p : Profiles k t, {P : (univ : Finset (Fin n)).profileFamilies p.val.val //
    p.val.val.sum = n ∧ ∀ B ∈ P.val, G.IsIndepSet B}

private theorem sums_eq {X : Type*} (I J : Fintype X) (f : X → ℝ) :
    (@Finset.univ X I).sum f = (@Finset.univ X J).sum f := by rw [Subsingleton.elim I J]

private theorem mean_witness (n k t : ℕ) :
    (∑ G : SimpleGraph (Fin n), (Nat.card (Witness G k t) : ℝ)) / Nat.card (SimpleGraph (Fin n)) =
      expected n k t := by
  classical
  have hc (G : SimpleGraph (Fin n)) : (Nat.card (Witness G k t) : ℝ) =
      ∑ p ∈ Profiles k t, if p.val.sum = n then
        (Nat.card {P : (univ : Finset (Fin n)).profileFamilies p.val //
          ∀ B ∈ P.val, G.IsIndepSet B} : ℝ) else 0 := by
    rw [← sum_coe_sort, Witness, Nat.card_sigma, Nat.cast_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases hh : p.val.val.sum = n
    · simp only [hh, true_and, ite_true]
    · simp only [hh, false_and, ite_false, Nat.card_of_isEmpty, Nat.cast_zero]
  simp_rw [hc]
  rw [sum_comm, sum_div, expected]
  refine sum_congr rfl fun p _ => ?_
  by_cases hh : p.val.sum = n
  · simp only [hh, ite_true, profileMean, profileMeanOn]
    apply congrArg (fun v : ℝ => v / Nat.card (SimpleGraph (Fin n)))
    exact sums_eq _ _ _
  · simp only [ite_eq_right hh, sum_const_zero, zero_div]

private noncomputable def fiber {V A : Type*} [Fintype V] (f : V → A) (i : A) : Finset V :=
  open scoped Classical in univ.filter (fun v => f v = i)

private theorem mem_fiber {V A : Type*} [Fintype V] {f : V → A} {i : A} {v : V} :
    v ∈ fiber f i ↔ f v = i := by classical simp [fiber]

private theorem fibers_injective {V A : Type*} [Fintype V] {f : V → A}
    (hf : Function.Surjective f) : Function.Injective (fiber f) := by
  intro i j he
  obtain ⟨x, hx⟩ := hf i
  exact hx.symm.trans (mem_fiber.mp (he ▸ (mem_fiber.mpr hx)))

private theorem pack {n k t : ℕ} {A : Type*} [Fintype A] {G : SimpleGraph (Fin n)}
    (f : Fin n → A) (hf : Function.Surjective f) (hc : Fintype.card A = k)
    (hcol : ∀ a, G.IsIndepSet (fiber f a)) (hs : ∀ a, (fiber f a).card ≤ t) :
    ∃ w : Witness G k t, ∀ B : Finset (Fin n), B ∈ w.2.val.val ↔ ∃ i, fiber f i = B := by
  classical
  let P := univ.image (fiber f)
  have hmem (B : Finset (Fin n)) : B ∈ P ↔ ∃ i, fiber f i = B := by simp [P]
  have nonempty (B : Finset (Fin n)) (hB : B ∈ P) : B.Nonempty := by
    obtain ⟨i, rfl⟩ := (hmem _).mp hB
    obtain ⟨v, hv⟩ := hf i
    exact ⟨v, mem_fiber.mpr hv⟩
  have hdis : (P : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro B hB C hC hne
    obtain ⟨i, rfl⟩ := (hmem _).mp hB
    obtain ⟨j, rfl⟩ := (hmem _).mp hC
    exact Finset.disjoint_left.mpr fun _ hu hv =>
      hne (congrArg (fiber f) ((mem_fiber.mp hu).symm.trans (mem_fiber.mp hv)))
  have hcov : P.biUnion id = univ := by
    refine eq_univ_of_forall fun v => mem_biUnion.mpr ⟨fiber f (f v), (hmem _).mpr ⟨_, rfl⟩, ?_⟩
    exact mem_fiber.mpr rfl
  let p : Sym ℕ k := ⟨P.val.map Finset.card, by
    rw [Multiset.card_map]
    change (univ.image (fiber f)).card = k
    rw [card_image_of_injective _ (fibers_injective hf), card_univ, hc]⟩
  have hp : p ∈ Profiles k t := by
    apply mem_sym_iff.mpr
    intro u hu
    obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp (show u ∈ P.val.map Finset.card from hu)
    obtain ⟨i, rfl⟩ := (hmem _).mp hB
    exact mem_Icc.mpr ⟨card_pos.mpr (nonempty _ hB), hs i⟩
  refine ⟨⟨⟨p, hp⟩, ⟨⟨P, rfl, fun B hB => ⟨nonempty B hB, subset_univ _⟩, hdis⟩, ?_, ?_⟩⟩, hmem⟩
  · change ∑ B ∈ P, B.card = n
    simpa only [card_biUnion hdis, id_eq, card_univ, Fintype.card_fin] using
      congrArg Finset.card hcov
  · intro B hB
    obtain ⟨i, rfl⟩ := (hmem _).mp hB
    exact hcol i

private theorem many_from_slots {n k t : ℕ} {G : SimpleGraph (Fin n)} {A : Type*} [Fintype A]
    (f : Fin n → A) (hf : Function.Surjective f) (hcol : ∀ i, G.IsIndepSet (fiber f i))
    (hs : ∀ i, (fiber f i).card ≤ t) (ht : 0 < t) (hr : Fintype.card A ≤ k) (hk : k < n) :
    k - Fintype.card A + 1 ≤ Nat.card (Witness G k t) := by
  classical
  let p := Function.surjInv hf
  have hp : Function.RightInverse p f := Function.rightInverse_surjInv hf
  let pool : Finset (Fin n) := (univ.image p)ᶜ
  have hpool : pool.card = n - Fintype.card A := by
    simp only [pool, card_compl, card_image_of_injective _ hp.injective, card_univ,
      Fintype.card_fin]
  obtain ⟨D, hD, hcount⟩ := exists_subset_card_eq (s := pool)
    (show k - Fintype.card A + 1 ≤ pool.card by rw [hpool]; omega)
  have hpin (i : A) : p i ∉ D := fun hi =>
    (mem_compl.mp (hD hi)) (mem_image_of_mem p (mem_univ i))
  have mk (x : D) : ∃ w : Witness G k t, {x.val} ∉ w.2.val.val ∧
      ∀ y ∈ D, y ≠ x.val → {y} ∈ w.2.val.val := by
    let H := D.erase x.val
    have hnH (i : A) : p i ∉ H := fun hh => hpin i (mem_of_mem_erase hh)
    let g (v : Fin n) : A ⊕ H := if hv : v ∈ H then .inr ⟨v, hv⟩ else .inl (f v)
    have hgp (i : A) : g (p i) = .inl i := by simp [g, hnH i, hp i]
    have hg : Function.Surjective g := by
      rintro (i | y)
      · exact ⟨p i, hgp i⟩
      · exact ⟨y.val, by simp [g, y.property]⟩
    have hright (y : H) : fiber g (.inr y) = {y.val} := by
      ext v
      rw [mem_fiber, mem_singleton]
      by_cases hv : v ∈ H
      · simp [g, hv, Subtype.ext_iff]
      · have hne : v ≠ y.val := fun he => hv (he ▸ y.property)
        simp [g, hv, hne]
    have hleft (i : A) : fiber g (.inl i) ⊆ fiber f i := by
      intro v hv
      have he := mem_fiber.mp hv
      by_cases hvH : v ∈ H
      · simp [g, hvH] at he
      · exact mem_fiber.mpr (by simpa [g, hvH] using he)
    have hgc : Fintype.card (A ⊕ H) = k := by
      rw [Fintype.card_sum, Fintype.card_coe, card_erase_of_mem x.property, hcount]; omega
    obtain ⟨w, hw⟩ := pack g hg hgc (fun i => by
      rcases i with i | y
      · exact fun _ ha _ hb hne => hcol i (hleft i ha) (hleft i hb) hne
      · rw [hright]; simp) (fun i => by
      rcases i with i | y
      · exact (card_le_card (hleft i)).trans (hs i)
      · rw [hright, card_singleton]; omega)
    refine ⟨w, ?_, fun y hy hne => ?_⟩
    · intro hsingle
      obtain ⟨i, hi⟩ := (hw _).mp hsingle
      have hx : g x.val = i := mem_fiber.mp (hi ▸ mem_singleton_self x.val)
      have he : g (p (f x.val)) = g x.val := by rw [hgp]; simp [g, H]
      have hpx := mem_fiber.mpr (he.trans hx)
      rw [hi, mem_singleton] at hpx
      exact hpin _ (hpx ▸ x.property)
    · exact (hw _).mpr ⟨.inr ⟨y, mem_erase.mpr ⟨hne, hy⟩⟩, hright _⟩
  choose W hno hall using mk
  have hinj : Function.Injective W := by
    intro x y he
    by_contra hne
    exact hno x (he ▸ hall y x.val x.property (fun hv => hne (Subtype.ext hv)))
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, hcount] using
    Nat.card_le_card_of_injective W hinj

private theorem slots_of_bounded {n t : ℕ} (G : SimpleGraph (Fin n)) (ht : 0 < t) :
    ∃ C : G.Coloring (Fin (boundedNumber G t)), ∀ i, (C.colorClass i).ncard ≤ t := by
  apply Nat.sInf_mem (s := {l : ℕ | ∃ C : G.Coloring (Fin l), ∀ i, (C.colorClass i).ncard ≤ t})
  let C : G.Coloring (Fin n) := Coloring.mk id (fun h => h.ne)
  refine ⟨n, C, fun i => ?_⟩
  have he : C.colorClass i = {i} := rfl
  rw [he, Set.ncard_singleton]; exact ht

private theorem bound_witness {n k t : ℕ} (G : SimpleGraph (Fin n)) (ht : 0 < t)
    (hk : k < n) (hb : boundedNumber G t ≤ k) :
    k - boundedNumber G t + 1 ≤ Nat.card (Witness G k t) := by
  classical
  obtain ⟨C, hC⟩ := slots_of_bounded G ht
  let f := Set.rangeFactorization (C : Fin n → Fin (boundedNumber G t))
  have hsub (i : Set.range (C : Fin n → Fin (boundedNumber G t))) :
      (fiber f i : Set (Fin n)) ⊆ C.colorClass i.val :=
    fun v hv => congrArg Subtype.val (mem_fiber.mp hv)
  have hr : Fintype.card (Set.range (C : Fin n → Fin (boundedNumber G t))) ≤ boundedNumber G t := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _
      (Subtype.val_injective (p := (· ∈ Set.range (C : Fin n → Fin (boundedNumber G t)))))
  have he := many_from_slots (G := G) f Set.rangeFactorization_surjective
    (fun i _ ha _ hb hne => C.isIndepSet_colorClass i.val (hsub i ha) (hsub i hb) hne) (fun i => by
      simpa only [Set.ncard_coe_finset] using (Set.ncard_le_ncard (hsub i)).trans (hC i.val))
    ht (hr.trans hb) hk
  exact le_trans (by omega) he

/-- **Unordered first-moment threshold.** For nonnegative integers $n,t$, this is the least
nonnegative integer $k$ for which the expected number of proper unordered partitions of the
uniform graph on $n$ labeled vertices into exactly $k$ nonempty classes of size at most $t$ is at
least one. The value is zero if there is no such $k$; for positive $t$ the singleton partition
ensures existence.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§1, (1.6))][heckelPanagiotou2024]. This is the paper’s threshold for unordered bounded
colorings in the independent-edge model, extended by zero when the defining set is empty. -/
@[expose] public noncomputable def threshold (n t : ℕ) : ℕ := sInf {k | 1 ≤ expected n k t}

private theorem expected_singletons (n : ℕ) {t : ℕ} (ht : 0 < t) : 1 ≤ expected n n t := by
  classical
  rw [← mean_witness, le_div_iff₀ (by exact_mod_cast (Nat.card_pos (α := SimpleGraph (Fin n))))]
  have hcard (G : SimpleGraph (Fin n)) : 1 ≤ Nat.card (Witness G n t) := by
    have hf (i : Fin n) : fiber id i = {i} := by ext x; rw [mem_fiber, mem_singleton, id_eq]
    obtain ⟨w, _⟩ := pack (G := G) (t := t) id Function.surjective_id (Fintype.card_fin n)
      (fun i => by rw [hf]; simp) (fun i => by rw [hf, card_singleton]; omega)
    have instW : Nonempty (Witness G n t) := ⟨w⟩
    exact Nat.card_pos
  calc
    _ = ∑ _ : SimpleGraph (Fin n), (1 : ℝ) := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := sum_le_sum fun G _ => by exact_mod_cast hcard G

private theorem below_threshold {n k t : ℕ} (hk : k < threshold n t) : expected n k t < 1 := by
  by_contra! he
  exact hk.not_ge (Nat.sInf_le (s := {l | 1 ≤ expected n l t}) he)

private theorem threshold_le_vertices (n : ℕ) {t : ℕ} (ht : 0 < t) : threshold n t ≤ n :=
  Nat.sInf_le (s := {l | 1 ≤ expected n l t}) (expected_singletons n ht)

open scoped Classical in
private theorem sum_card_p {X : Type*} [Fintype X] (p : X → Prop) :
    Nat.card {x // p x} = ∑ x, if p x then 1 else 0 := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]

/-- **Lower tail of the bounded chromatic number below its first-moment threshold.** For a
uniformly random simple graph on $n$ labeled vertices and integers $t,d\ge1$, let $b_t$ be the
least number of proper color classes of size at most $t$. Let $K$ be the least $k$ for which the
mean number of unordered proper $k$-partitions with this size bound is at least one. Then
$\Pr[b_t+d\le K]\le 1/d$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§1, (1.6))][heckelPanagiotou2024],
for the bounded first-moment crossing.
The finite threshold comparisons are derived here without assuming global monotonicity.
The counting argument retains one vertex of each old color while choosing new singleton classes. -/
public theorem bounded_lower_tail_threshold (n : ℕ) {t d : ℕ} (ht : 0 < t) (hd : 0 < d) :
    (Nat.card {G : SimpleGraph (Fin n) // boundedNumber G t + d ≤ threshold n t} : ℝ) /
      Nat.card (SimpleGraph (Fin n)) ≤ 1 / d := by
  classical
  let K := threshold n t
  let p := fun G : SimpleGraph (Fin n) => boundedNumber G t + d ≤ K
  by_cases hK : K = 0
  · have hem : IsEmpty {G // p G} := ⟨fun ⟨G, hp⟩ => by
      change boundedNumber G t + d ≤ K at hp; omega⟩
    change (Nat.card {G // p G} : ℝ) / _ ≤ _
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_div]; positivity
  have hk : K - 1 < n := lt_of_lt_of_le (by omega : K - 1 < K) (threshold_le_vertices n ht)
  have hbelow := below_threshold (show K - 1 < K by omega)
  have point (G : SimpleGraph (Fin n)) :
      d * (if p G then 1 else 0) ≤ Nat.card (Witness G (K - 1) t) := by
    split_ifs with hp
    · change boundedNumber G t + d ≤ K at hp
      rw [mul_one]
      exact (show d ≤ K - 1 - boundedNumber G t + 1 by omega).trans
        (bound_witness G ht hk (by omega))
    · simp
  have hn : d * Nat.card {G // p G} ≤
      ∑ G : SimpleGraph (Fin n), Nat.card (Witness G (K - 1) t) := by
    rw [sum_card_p p, mul_sum]
    apply sum_le_sum
    intro G _
    convert! point G
  have hr : (d : ℝ) * Nat.card {G // p G} ≤
      ∑ G : SimpleGraph (Fin n), (Nat.card (Witness G (K - 1) t) : ℝ) := by
    exact_mod_cast hn
  have hD : (0 : ℝ) < Nat.card (SimpleGraph (Fin n)) := by exact_mod_cast Nat.card_pos
  have hprob := (div_le_div_of_nonneg_right hr hD.le).trans
    ((mean_witness n (K - 1) t).trans_le hbelow.le)
  rw [div_le_iff₀ hD, one_mul] at hprob
  rw [div_le_div_iff₀ hD (by exact_mod_cast hd), one_mul]
  exact (mul_comm ..).le.trans hprob

/-- **Finite chromatic lower tail at the bounded-coloring threshold.** Let $G$ be uniformly
random on $n$ labeled vertices, and let $t,d$ be positive integers. If $K$ is the least number of
classes for which the expected number of unordered $t$-bounded proper colorings is at least one,
then $\Pr[\chi(G)+2d\le K]\le(1+\mu_{t+1})/d$, where
$\mu_{t+1}=\binom n{t+1}2^{-\binom{t+1}2}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§1, (1.6))][heckelPanagiotou2024],
for the bounded first-moment crossing.
The finite threshold comparisons are derived here without assuming global monotonicity. -/
public theorem chromatic_lower_tail_threshold (n : ℕ) {t d : ℕ} (ht : 0 < t) (hd : 0 < d) :
    (Nat.card {G : SimpleGraph (Fin n) // G.chromaticNumber.toNat + 2 * d ≤ threshold n t} : ℝ) /
      Nat.card (SimpleGraph (Fin n)) ≤ (1 + setMean n (t + 1)) / d := by
  classical
  let K := threshold n t
  by_cases hK : d ≤ K
  · have he (G : SimpleGraph (Fin n)) : G.chromaticNumber.toNat + 2 * d ≤ K ↔
        G.chromaticNumber.toNat + d ≤ K - d := by omega
    have hb (G : SimpleGraph (Fin n)) :
        boundedNumber G t ≤ K - d ↔ boundedNumber G t + d ≤ K := by omega
    rw [Nat.card_congr (Equiv.subtypeEquivRight he), add_div]
    refine (prob_chromatic_add_le_of_bounded (V := Fin n) ht hd (K - d)).trans (add_le_add ?_ ?_)
    · change (Nat.card {G : SimpleGraph (Fin n) // boundedNumber G t ≤ K - d} : ℝ) / _ ≤ _
      rw [Nat.card_congr (Equiv.subtypeEquivRight hb)]
      exact bounded_lower_tail_threshold n ht hd
    · simp [setMean]
  · have hem : IsEmpty {G : SimpleGraph (Fin n) // G.chromaticNumber.toNat + 2 * d ≤ K} :=
      ⟨fun ⟨_, hp⟩ => by omega⟩
    change (Nat.card {G : SimpleGraph (Fin n) // G.chromaticNumber.toNat + 2 * d ≤ K} : ℝ) / _ ≤ _
    rw [Nat.card_of_isEmpty, Nat.cast_zero, zero_div]
    unfold setMean; positivity

/-- **First crossing of the unordered first moment.** For nonnegative $n$ and positive $t$ the
least $k$ with $E_{n,k,t}\ge1$ is at most $n$, attains the inequality, and is at most every
other index satisfying the inequality. All smaller indices have first moment less than one.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§1, (1.6))][heckelPanagiotou2024],
for the bounded first-moment crossing.
The finite threshold comparisons are derived here without assuming global monotonicity. -/
public theorem threshold_first_crossing (n : ℕ) {t : ℕ} (ht : 0 < t) :
    threshold n t ≤ n ∧ 1 ≤ expected n (threshold n t) t ∧
      (∀ k, 1 ≤ expected n k t → threshold n t ≤ k) ∧
      ∀ k < threshold n t, expected n k t < 1 :=
  ⟨threshold_le_vertices n ht, Nat.sInf_mem (s := {l | 1 ≤ expected n l t})
    ⟨n, expected_singletons n ht⟩, fun _ he => Nat.sInf_le (s := {l | 1 ≤ expected n l t}) he,
    fun _ he => below_threshold he⟩

end SimpleGraph.BoundedColoring
