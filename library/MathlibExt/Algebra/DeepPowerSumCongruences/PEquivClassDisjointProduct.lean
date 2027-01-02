/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.DeepPowerSumCongruences.PEquivClass
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Multiset.Filter

/-!
# Disjoint products of $p$-equivalence class sums

Recovering each component by filtering parts according to their $p$-free roots gives the
unique factorization of classes in Anni–Ghitza–Medvedovsky, INTEGERS 24 (2024), A46, Lemma 34.
-/

namespace MetaMathlibExt

open Multiset

private abbrev PartsEquiv (p : ℕ) := Relation.EqvGen (IsPSplitting p)

/-- A part belongs to the component of `s` if it is a power of `p` times a part of `s`. -/
private def hasRoot (p : ℕ) (s : Multiset ℕ) (a : ℕ) : Prop :=
  ∃ u ∈ s, ∃ k : ℕ, a = p ^ k * u

private theorem hasRoot_self {p a : ℕ} {s : Multiset ℕ} (ha : a ∈ s) : hasRoot p s a :=
  ⟨a, ha, 0, by simp⟩

private theorem hasRoot_mul_iff {p : ℕ} (hp : 0 < p) {s : Multiset ℕ}
    (hs : ∀ a ∈ s, ¬ p ∣ a) (a : ℕ) : hasRoot p s (p * a) ↔ hasRoot p s a := by
  constructor
  · rintro ⟨u, hu, _ | k, h⟩
    · have he : p * a = u := by simpa only [pow_zero, one_mul] using h
      exact (hs u hu (he ▸ Nat.dvd_mul_right p a)).elim
    · refine ⟨u, hu, k, Nat.eq_of_mul_eq_mul_left hp ?_⟩
      simpa [pow_succ', Nat.mul_assoc] using h
  · rintro ⟨u, hu, k, rfl⟩
    exact ⟨u, hu, k + 1, by rw [pow_succ', Nat.mul_assoc]⟩

private theorem partsEquiv_sum {p : ℕ} {s t : Multiset ℕ} (h : PartsEquiv p s t) :
    s.sum = t.sum := by
  induction h with
  | rel s t h =>
    obtain ⟨u, -, hu, rfl⟩ := h
    have he := congrArg Multiset.sum (Multiset.cons_erase hu)
    simpa [Multiset.sum_add, Multiset.sum_replicate, Nat.add_comm] using he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem partsEquiv_add_right {p : ℕ} {s t : Multiset ℕ} (h : PartsEquiv p s t)
    (r : Multiset ℕ) : PartsEquiv p (s + r) (t + r) := by
  induction h with
  | rel s t h =>
    obtain ⟨u, hu, hut, rfl⟩ := h
    apply Relation.EqvGen.rel
    refine ⟨u, hu, Multiset.mem_add.mpr (Or.inl hut), ?_⟩
    rw [Multiset.erase_add_left_pos _ hut]
    ac_rfl
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private theorem partsEquiv_add {p : ℕ} {a b s t : Multiset ℕ}
    (ha : PartsEquiv p a s) (hb : PartsEquiv p b t) : PartsEquiv p (a + b) (s + t) :=
  Relation.EqvGen.trans _ _ _ (partsEquiv_add_right ha b)
    (by simpa [add_comm] using partsEquiv_add_right hb s)

/-- Filtering by a predicate constant along each $p$-splitting preserves equivalence. -/
private theorem partsEquiv_filter {p : ℕ} (q : ℕ → Prop) [DecidablePred q]
    (hq : ∀ u, q (p * u) ↔ q u) {s t : Multiset ℕ} (h : PartsEquiv p s t) :
    PartsEquiv p (s.filter q) (t.filter q) := by
  induction h with
  | rel s t h =>
    obtain ⟨u, hu, hut, rfl⟩ := h
    have he := congrArg (Multiset.filter q) (Multiset.cons_erase hut)
    rw [Multiset.filter_add]
    by_cases hqu : q u
    · rw [Multiset.filter_cons_of_pos _ ((hq u).mpr hqu)] at he
      have hrep : (Multiset.replicate p u).filter q = Multiset.replicate p u :=
        Multiset.filter_eq_self.mpr fun a ha => (Multiset.eq_of_mem_replicate ha).symm ▸ hqu
      rw [hrep]
      exact Relation.EqvGen.rel _ _ ⟨u, hu, Multiset.mem_filter.mpr ⟨hut, (hq u).mpr hqu⟩,
        by rw [← he, Multiset.erase_cons_head]⟩
    · rw [Multiset.filter_cons_of_neg _ (mt (hq u).mp hqu)] at he
      have hrep : (Multiset.replicate p u).filter q = 0 :=
        Multiset.filter_eq_nil.mpr fun a ha => (Multiset.eq_of_mem_replicate ha).symm ▸ hqu
      rw [hrep, add_zero, he]
      exact Relation.EqvGen.refl _
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

private theorem filter_eq_zero_of_partsEquiv {p : ℕ} {q : ℕ → Prop} [DecidablePred q]
    (hq : ∀ u, q (p * u) ↔ q u) {n : ℕ} {a : n.Partition} {s : Multiset ℕ}
    (h : PartsEquiv p a.parts s) (hs : s.filter q = 0) : a.parts.filter q = 0 := by
  have hsum := partsEquiv_sum (partsEquiv_filter q hq h)
  rw [hs, Multiset.sum_zero] at hsum
  exact Multiset.filter_eq_nil.mpr fun u hu hqu =>
    (Nat.ne_of_gt (a.parts_pos hu))
      (Multiset.sum_eq_zero_iff.mp hsum u (Multiset.mem_filter.mpr ⟨hu, hqu⟩))

private theorem mem_pEquivClass_iff {p : ℕ} {s : Multiset ℕ} {a : s.sum.Partition} :
    a ∈ pEquivClass p s ↔ PartsEquiv p a.parts s := by
  simp [pEquivClass]

private def joinPartition {s t : Multiset ℕ} (a : s.sum.Partition × t.sum.Partition) :
    (s + t).sum.Partition where
  parts := a.1.parts + a.2.parts
  parts_pos h := (Multiset.mem_add.mp h).elim a.1.parts_pos a.2.parts_pos
  parts_sum := by rw [Multiset.sum_add, Multiset.sum_add, a.1.parts_sum, a.2.parts_sum]

private def classDen (s : Multiset ℕ) : ℕ :=
  ∏ a ∈ s.toFinset, a ^ s.count a * (s.count a).factorial

private theorem classDen_add {s t : Multiset ℕ} (h : ∀ a ∈ s, a ∉ t) :
    classDen (s + t) = classDen s * classDen t := by
  have hdis : Disjoint s.toFinset t.toFinset :=
    Finset.disjoint_left.mpr fun a ha hb =>
      h a (Multiset.mem_toFinset.mp ha) (Multiset.mem_toFinset.mp hb)
  have hsupp : (s + t).toFinset = s.toFinset ∪ t.toFinset := by
    ext a
    simp
  rw [classDen, hsupp, Finset.prod_union hdis, classDen, classDen]
  congr 1
  · refine Finset.prod_congr rfl fun a ha => ?_
    rw [Multiset.count_add,
      Multiset.count_eq_zero_of_notMem (h a (Multiset.mem_toFinset.mp ha)), add_zero]
  · refine Finset.prod_congr rfl fun a ha => ?_
    have hnot : a ∉ s := fun hs => h a hs (Multiset.mem_toFinset.mp ha)
    rw [Multiset.count_add, Multiset.count_eq_zero_of_notMem hnot, zero_add]

private noncomputable def classWeight (σ : Type*) [Fintype σ] {n : ℕ} (a : n.Partition) :
    MvPolynomial σ ℚ :=
  ((-1 : ℚ) ^ (n - a.parts.card) / (classDen a.parts : ℚ)) •
    (a.parts.map (MvPolynomial.psum σ ℚ)).prod

private theorem classWeight_join (σ : Type*) [Fintype σ] {s t : Multiset ℕ}
    (a : s.sum.Partition × t.sum.Partition) (h : ∀ u ∈ a.1.parts, u ∉ a.2.parts) :
    classWeight σ (joinPartition a) = classWeight σ a.1 * classWeight σ a.2 := by
  have hcard {n : ℕ} (b : n.Partition) : b.parts.card ≤ n := by
    simpa [b.parts_sum] using Multiset.card_nsmul_le_sum (a := 1) fun _ hu => b.parts_pos hu
  have hexp : (s + t).sum - (a.1.parts + a.2.parts).card =
      (s.sum - a.1.parts.card) + (t.sum - a.2.parts.card) := by
    have h₁ := hcard a.1
    have h₂ := hcard a.2
    rw [Multiset.sum_add, Multiset.card_add]
    omega
  simp only [classWeight, joinPartition, hexp, classDen_add h, Nat.cast_mul, pow_add,
    Multiset.map_add, Multiset.prod_add, ← div_mul_div_comm, Algebra.smul_def, map_mul]
  ac_rfl

/-- A $0$-splitting only deletes zero parts. -/
private theorem partsEquiv_zero_filter {s t : Multiset ℕ} (h : PartsEquiv 0 s t) :
    s.filter (· ≠ 0) = t.filter (· ≠ 0) := by
  induction h with
  | rel s t h =>
    obtain ⟨u, -, hu, rfl⟩ := h
    rw [Nat.zero_mul] at hu ⊢
    have he := congrArg (Multiset.filter (· ≠ 0)) (Multiset.cons_erase hu)
    rw [Multiset.filter_cons_of_neg _ (fun h => h rfl)] at he
    rw [Multiset.replicate_zero, add_zero, he]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- For $p = 0$ the class of a zero-free multiset is a singleton. -/
private theorem pEquivClass_zero_eq {s : Multiset ℕ} (hs : ∀ a ∈ s, a ≠ 0) :
    pEquivClass 0 s = {⟨s, fun h => Nat.pos_of_ne_zero (hs _ h), rfl⟩} := by
  ext μ
  rw [mem_pEquivClass_iff, Finset.mem_singleton]
  constructor
  · intro h
    apply Nat.Partition.ext
    have := partsEquiv_zero_filter h
    rwa [Multiset.filter_eq_self.mpr (fun a ha => (μ.parts_pos ha).ne'),
      Multiset.filter_eq_self.mpr hs] at this
  · rintro rfl
    exact Relation.EqvGen.refl _

private theorem classSum_mul (σ : Type*) [Fintype σ] {p : ℕ} {s t : Multiset ℕ}
    (hs : ∀ a ∈ s, ¬ p ∣ a) (ht : ∀ a ∈ t, ¬ p ∣ a) (hst : ∀ a ∈ s, a ∉ t) :
    pEquivClassSum σ p (s + t) = pEquivClassSum σ p s * pEquivClassSum σ p t := by
  classical
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hs0 : ∀ a ∈ s, a ≠ 0 := fun a ha h0 => hs a ha (by rw [h0])
    have ht0 : ∀ a ∈ t, a ≠ 0 := fun a ha h0 => ht a ha (by rw [h0])
    have hst0 : ∀ a ∈ s + t, a ≠ 0 := fun a ha =>
      (Multiset.mem_add.mp ha).elim (hs0 a) (ht0 a)
    change ∑ a ∈ pEquivClass 0 (s + t), classWeight σ a =
      (∑ a ∈ pEquivClass 0 s, classWeight σ a) * (∑ b ∈ pEquivClass 0 t, classWeight σ b)
    rw [pEquivClass_zero_eq hst0, pEquivClass_zero_eq hs0, pEquivClass_zero_eq ht0,
      Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
    exact classWeight_join σ (⟨s, fun h => Nat.pos_of_ne_zero (hs0 _ h), rfl⟩,
      ⟨t, fun h => Nat.pos_of_ne_zero (ht0 _ h), rfl⟩) hst
  let q := hasRoot p s
  have hq : ∀ u, q (p * u) ↔ q u := hasRoot_mul_iff hp hs
  have hleft : s.filter q = s := Multiset.filter_eq_self.mpr fun _ ha => hasRoot_self ha
  have hright : t.filter q = 0 := Multiset.filter_eq_nil.mpr fun a ha hqa => by
    obtain ⟨u, hu, _ | k, he⟩ := hqa
    · have hau : a = u := by simpa only [pow_zero, one_mul] using he
      exact hst u hu (hau ▸ ha)
    · apply ht a ha
      rw [he, pow_succ', Nat.mul_assoc]
      exact Nat.dvd_mul_right ..
  have hleft' : s.filter (fun a => ¬ q a) = 0 :=
    Multiset.filter_eq_nil.mpr fun _ ha hn => hn (hasRoot_self ha)
  have hright' : t.filter (fun a => ¬ q a) = t :=
    Multiset.filter_eq_self.mpr (Multiset.filter_eq_nil.mp hright)
  have recover {a : s.sum.Partition} {b : t.sum.Partition}
      (ha : a ∈ pEquivClass p s) (hb : b ∈ pEquivClass p t) :
      (a.parts + b.parts).filter q = a.parts ∧
        (a.parts + b.parts).filter (fun u => ¬ q u) = b.parts := by
    have ha' := filter_eq_zero_of_partsEquiv (fun u => not_congr (hq u))
      (mem_pEquivClass_iff.mp ha) hleft'
    have hb' := filter_eq_zero_of_partsEquiv hq (mem_pEquivClass_iff.mp hb) hright
    exact ⟨by simpa [ha', hb'] using Multiset.filter_add_not q a.parts,
      by simpa [ha', hb'] using Multiset.filter_add_not q b.parts⟩
  change ∑ a ∈ pEquivClass p (s + t), classWeight σ a =
    (∑ a ∈ pEquivClass p s, classWeight σ a) * (∑ b ∈ pEquivClass p t, classWeight σ b)
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij joinPartition ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp ha
    exact mem_pEquivClass_iff.mpr
      (partsEquiv_add (mem_pEquivClass_iff.mp hl) (mem_pEquivClass_iff.mp hr))
  · intro a ha b hb h
    obtain ⟨ha₁, ha₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp ha)
    obtain ⟨hb₁, hb₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hb)
    have he := congrArg Nat.Partition.parts h
    change a.1.parts + a.2.parts = b.1.parts + b.2.parts at he
    obtain ⟨hla, hra⟩ := recover ha₁ ha₂
    obtain ⟨hlb, hrb⟩ := recover hb₁ hb₂
    have hl := congrArg (Multiset.filter q) he
    have hr := congrArg (Multiset.filter fun u => ¬ q u) he
    rw [hla, hlb] at hl
    rw [hra, hrb] at hr
    exact Prod.ext (Nat.Partition.ext hl) (Nat.Partition.ext hr)
  · intro a ha
    have he := mem_pEquivClass_iff.mp (Finset.mem_coe.mp ha)
    have hl := partsEquiv_filter q hq he
    have hr := partsEquiv_filter (fun u => ¬ q u) (fun u => not_congr (hq u)) he
    rw [Multiset.filter_add, hleft, hright, add_zero] at hl
    rw [Multiset.filter_add, hleft', hright', zero_add] at hr
    let l : s.sum.Partition := ⟨a.parts.filter q,
      fun hu => a.parts_pos (Multiset.mem_of_mem_filter hu), partsEquiv_sum hl⟩
    let r : t.sum.Partition := ⟨a.parts.filter (fun u => ¬ q u),
      fun hu => a.parts_pos (Multiset.mem_of_mem_filter hu), partsEquiv_sum hr⟩
    exact ⟨(l, r), Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨mem_pEquivClass_iff.mpr hl, mem_pEquivClass_iff.mpr hr⟩),
      Nat.Partition.ext (Multiset.filter_add_not q a.parts)⟩
  · intro a ha
    obtain ⟨hl, hr⟩ := Finset.mem_product.mp ha
    refine (classWeight_join σ a fun u hu hv => ?_).symm
    obtain ⟨hleft, hright⟩ := recover hl hr
    have hmem : u ∈ (a.1.parts + a.2.parts).filter q := by rwa [hleft]
    have hmem' : u ∈ (a.1.parts + a.2.parts).filter (fun v => ¬ q v) := by rwa [hright]
    exact (Multiset.of_mem_filter hmem') (Multiset.of_mem_filter hmem)

private theorem classSum_prod_counts (σ : Type*) [Fintype σ] {p : ℕ}
    (s : Multiset ℕ) (hs : ∀ a ∈ s, ¬ p ∣ a) :
    pEquivClassSum σ p s =
      ∏ u ∈ s.toFinset, pEquivClassSum σ p (Multiset.replicate (s.count u) u) := by
  classical
  generalize hF : s.toFinset = F
  induction F using Finset.induction_on generalizing s with
  | empty =>
    have he : s = 0 := Multiset.eq_zero_of_forall_notMem fun a ha => by
      have := Multiset.mem_toFinset.mpr ha
      simp [hF] at this
    subst s
    simp [pEquivClassSum_zero]
  | @insert a F ha ih =>
    let r := s.filter (fun u => ¬ a = u)
    have hsplit : Multiset.replicate (s.count a) a + r = s := by
      rw [← Multiset.filter_eq]
      exact Multiset.filter_add_not (a = ·) s
    have hr : r.toFinset = F := by
      ext u
      simp only [r, Multiset.mem_toFinset, Multiset.mem_filter, ← Multiset.mem_toFinset (s := s),
        hF, Finset.mem_insert]
      constructor
      · rintro ⟨hu | hu, hne⟩
        · exact (hne hu.symm).elim
        · exact hu
      · exact fun hu => ⟨Or.inr hu, fun he => ha (he ▸ hu)⟩
    have hsa : a ∈ s := Multiset.mem_toFinset.mp (by simp [hF])
    have hsr : ∀ u ∈ r, ¬ p ∣ u := fun u hu => hs u (Multiset.mem_of_mem_filter hu)
    calc
      pEquivClassSum σ p s =
          pEquivClassSum σ p (Multiset.replicate (s.count a) a) * pEquivClassSum σ p r := by
        conv_lhs => rw [← hsplit]
        exact classSum_mul σ (fun u hu => (Multiset.eq_of_mem_replicate hu).symm ▸ hs a hsa) hsr
          (fun u hu hv => Multiset.of_mem_filter hv (Multiset.eq_of_mem_replicate hu).symm)
      _ = _ := by
        rw [ih r hsr hr, Finset.prod_insert ha]
        congr 1
        refine Finset.prod_congr rfl fun u hu => ?_
        rw [show r.count u = s.count u from Multiset.count_filter_of_pos (fun he => ha (he ▸ hu))]

/-- **Multiplicativity of $g_\lambda$ over disjoint parts.** Let $p$ be a natural number, $\sigma$ a
finite set of variables, and for a multiset $\lambda$ of parts let $g_\lambda$ be its
$p$-equivalence class sum in $\mathbb{Q}[x_i : i \in \sigma]$. Let $\lambda$ and $\mu$ be multisets
of natural numbers, none of whose elements is divisible by $p$ (so no part is $0$), with no part in
common. Then $g_{\lambda + \mu} = g_\lambda \, g_\mu$, where $\lambda + \mu$ is the union of
$\lambda$ and $\mu$ counted with multiplicity. Moreover
$g_\lambda = \prod_u g_{(u)^{r_u(\lambda)}}$, the product over the distinct parts $u$ of $\lambda$,
where $r_u(\lambda)$ is the number of times $u$ occurs in $\lambda$ and $(u)^r$ is the multiset of
$r$ copies of $u$.

Lemma 34 is stated for a prime $p$; that is the special case of a prime $p$ here. Primality is not
needed: for $p = 0$ the classes of $\lambda$, $\mu$ and $\lambda + \mu$ are singletons, and for
$p = 1$ the hypotheses force $\lambda = \mu = \emptyset$.

Source: S. Anni, A. Ghitza and A. Medvedovsky, *Elementary Symmetric Functions and Deep Power-Sum
Congruences*, INTEGERS 24 (2024), Article A46, Lemma 34 (`integers-2024-A46-lem-34`). -/
public theorem pEquivClassSum_add_of_disjoint (σ : Type*) [Fintype σ] {p : ℕ}
    {s t : Multiset ℕ} (hs : ∀ a ∈ s, ¬ p ∣ a) (ht : ∀ a ∈ t, ¬ p ∣ a)
    (hst : ∀ a ∈ s, a ∉ t) :
    pEquivClassSum σ p (s + t) = pEquivClassSum σ p s * pEquivClassSum σ p t ∧
      pEquivClassSum σ p s =
        ∏ u ∈ s.toFinset, pEquivClassSum σ p (Multiset.replicate (s.count u) u) :=
  ⟨classSum_mul σ hs ht hst, classSum_prod_counts σ s hs⟩

end MetaMathlibExt
