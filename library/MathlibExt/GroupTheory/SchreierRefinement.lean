/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.RelSeries
public import MathlibExt.GroupTheory.ZassenhausButterfly
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Schreier refinement theorem

## Main statements

* `WantedExt.GroupTheory.SchreierRefinementWanted.schreier_refinement`.
-/

namespace WantedExt.GroupTheory.SchreierRefinementWanted

variable {G : Type*} [Group G]

-- The terms of a series of length `n`, continued by `⊥` past the last term.
private def extend (n : ℕ) (f : Fin (n + 1) → Subgroup G) (i : ℕ) : Subgroup G :=
  if h : i ≤ n then f ⟨i, Nat.lt_succ_of_le h⟩ else ⊥

private theorem extend_of_le {n : ℕ} (f : Fin (n + 1) → Subgroup G) {i : ℕ} (hi : i ≤ n) :
    extend n f i = f ⟨i, Nat.lt_succ_of_le hi⟩ :=
  dite_eq_left hi

private theorem extend_of_lt {n : ℕ} (f : Fin (n + 1) → Subgroup G) {i : ℕ} (hi : n < i) :
    extend n f i = ⊥ :=
  dite_eq_right (by omega)

private theorem extend_step {n : ℕ} {f : Fin (n + 1) → Subgroup G}
    (hf : ∀ i : Fin n, f i.succ ≤ f i.castSucc ∧ ((f i.succ).subgroupOf (f i.castSucc)).Normal)
    (i : ℕ) :
    extend n f (i + 1) ≤ extend n f i ∧
      ((extend n f (i + 1)).subgroupOf (extend n f i)).Normal := by
  by_cases hi : i < n
  · rw [extend_of_le f (by omega : i + 1 ≤ n), extend_of_le f hi.le]
    exact hf ⟨i, hi⟩
  · rw [extend_of_lt f (by omega : n < i + 1), Subgroup.bot_subgroupOf]
    exact ⟨bot_le, inferInstance⟩

private theorem extend_normal {n : ℕ} {f : Fin (n + 1) → Subgroup G} (hf : ∀ i, (f i).Normal)
    (i : ℕ) : (extend n f i).Normal := by
  by_cases hi : i ≤ n
  · rw [extend_of_le f hi]
    exact hf _
  · rw [extend_of_lt f (by omega)]
    infer_instance

-- The refinement of `s` by `t`: block `a`, of length `m`, runs from `s a` down to `s (a + 1)`
-- through the terms `s (a + 1) ⊔ (s a ⊓ t b)`.
private def refined (s t : ℕ → Subgroup G) (m k : ℕ) : Subgroup G :=
  s (k / m + 1) ⊔ (s (k / m) ⊓ t (k % m))

private theorem refined_zero {s t : ℕ → Subgroup G} (hs0 : s 0 = ⊤) (ht0 : t 0 = ⊤) (m : ℕ) :
    refined s t m 0 = ⊤ := by
  simp [refined, hs0, ht0]

private theorem refined_mul {s t : ℕ → Subgroup G} {m : ℕ} (hm : 0 < m)
    (hs : ∀ i, s (i + 1) ≤ s i) (ht0 : t 0 = ⊤) (i : ℕ) : refined s t m (i * m) = s i := by
  rw [refined, Nat.mul_div_cancel i hm, Nat.mul_mod_left, ht0, inf_top_eq, sup_eq_right.mpr (hs i)]

private theorem refined_succ {s t : ℕ → Subgroup G} {m : ℕ} (hm : 0 < m)
    (hs : ∀ i, s (i + 1) ≤ s i) (ht0 : t 0 = ⊤) (htm : t m = ⊥) (k : ℕ) :
    refined s t m (k + 1) = s (k / m + 1) ⊔ (s (k / m) ⊓ t (k % m + 1)) := by
  have hk : k + 1 = (k % m + 1) + m * (k / m) := by
    have := Nat.mod_add_div k m
    omega
  rw [refined, hk, Nat.add_mul_div_left _ _ hm, Nat.add_mul_mod_self_left]
  rcases Nat.lt_or_ge (k % m + 1) m with h | h
  · rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, zero_add]
  · have he : k % m + 1 = m := le_antisymm (Nat.mod_lt k hm) h
    rw [he, Nat.div_self hm, Nat.mod_self, ht0, htm, inf_top_eq, inf_bot_eq, sup_bot_eq,
      add_comm 1 (k / m), sup_eq_right.mpr (hs _)]

private theorem refined_step {s t : ℕ → Subgroup G} {m : ℕ} (hm : 0 < m)
    (hs : ∀ i, s (i + 1) ≤ s i ∧ ((s (i + 1)).subgroupOf (s i)).Normal)
    (ht : ∀ j, t (j + 1) ≤ t j ∧ ((t (j + 1)).subgroupOf (t j)).Normal)
    (ht0 : t 0 = ⊤) (htm : t m = ⊥) (k : ℕ) :
    refined s t m (k + 1) ≤ refined s t m k ∧
      ((refined s t m (k + 1)).subgroupOf (refined s t m k)).Normal := by
  rw [refined_succ hm (fun i ↦ (hs i).1) ht0 htm]
  have := (hs (k / m)).2
  have := (ht (k % m)).2
  exact ⟨sup_le_sup_left (inf_le_inf_left _ (ht _).1) _,
    (Subgroup.zassenhaus_butterfly (hs (k / m)).1 (ht (k % m)).1).choose⟩

private theorem refined_normal {s t : ℕ → Subgroup G} (hs : ∀ i, (s i).Normal)
    (ht : ∀ j, (t j).Normal) (m k : ℕ) : (refined s t m k).Normal := by
  have := hs (k / m + 1)
  have := hs (k / m)
  have := ht (k % m)
  unfold refined
  infer_instance

-- Factor `k = a * m + b` of the refinement of `s` by `t` is isomorphic to factor
-- `l = b * n + a` of the refinement of `t` by `s`, by the butterfly lemma.
private theorem refined_factor {s t : ℕ → Subgroup G} {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hs : ∀ i, s (i + 1) ≤ s i ∧ ((s (i + 1)).subgroupOf (s i)).Normal)
    (ht : ∀ j, t (j + 1) ≤ t j ∧ ((t (j + 1)).subgroupOf (t j)).Normal)
    (hs0 : s 0 = ⊤) (ht0 : t 0 = ⊤) (hsn : s n = ⊥) (htm : t m = ⊥)
    {k : ℕ} (hk : k < n * m) {l : ℕ} (hl : l = k / m + n * (k % m))
    (h₁ : ((refined s t m (k + 1)).subgroupOf (refined s t m k)).Normal)
    (h₂ : ((refined t s n (l + 1)).subgroupOf (refined t s n l)).Normal) :
    (Nontrivial (refined s t m k ⧸ (refined s t m (k + 1)).subgroupOf (refined s t m k)) ↔
      Nontrivial (refined t s n l ⧸ (refined t s n (l + 1)).subgroupOf (refined t s n l))) ∧
    Nonempty (refined s t m k ⧸ (refined s t m (k + 1)).subgroupOf (refined s t m k) ≃*
      refined t s n l ⧸ (refined t s n (l + 1)).subgroupOf (refined t s n l)) := by
  have ha : k / m < n := (Nat.div_lt_iff_lt_mul hm).mpr hk
  have hlb : l / n = k % m := by rw [hl, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt ha, zero_add]
  have hla : l % n = k / m := by rw [hl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  have := (hs (k / m)).2
  have := (ht (k % m)).2
  revert h₁ h₂
  rw [refined_succ hm (fun i ↦ (hs i).1) ht0 htm k, refined_succ hn (fun j ↦ (ht j).1) hs0 hsn l,
    refined, refined, hlb, hla, inf_comm (t (k % m)), inf_comm (t (k % m))]
  intro _ _
  let e := Subgroup.zassenhausButterflyEquiv (hs (k / m)).1 (ht (k % m)).1
  exact ⟨e.toEquiv.nontrivial_congr, ⟨e⟩⟩

/-- **Schreier refinement theorem.** Let $G$ be a group. A subnormal series is a finite
chain $G = G_0 \supseteq \cdots \supseteq G_n = 1$ with each $G_{i+1}$ normal in $G_i$;
repeated terms are allowed, and its factors are $G_i/G_{i+1}$. A refinement is a subnormal
series containing every original term. Two series are equivalent when there is a bijection
between their nontrivial factor occurrences under which corresponding factors are isomorphic.
Any two subnormal series of $G$ have equivalent refinements. The same holds for normal series,
whose terms are all normal in $G$, with refinements that are normal series.

Sources: J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 6, "Subnormal Series", p. 87,
https://www.jmilne.org/math/CourseNotes/GT.pdf; R. Gardner, *Modern Algebra*, Section II.8,
Lemma II.8.8 and Theorem II.8.10,
https://faculty.etsu.edu/gardnerr/5410/Beamer-Proofs/Proofs-II-8.pdf. -/
public theorem schreier_refinement (G : Type*) [Group G] (normal : Bool) :
    let r : SetRel (Subgroup G) (Subgroup G) :=
      {p | p.2 ≤ p.1 ∧ (p.2.subgroupOf p.1).Normal}
    let Series := {S : RelSeries r // S.head = ⊤ ∧ S.last = ⊥ ∧
      (normal = true → ∀ i : Fin (S.length + 1), (S i).Normal)}
    let factor := fun (S : Series) (i : Fin S.val.length) =>
      S.val i.castSucc ⧸ (S.val i.succ).subgroupOf (S.val i.castSucc)
    let nontrivial := fun (S : Series) =>
      {i : Fin S.val.length // Nontrivial (factor S i)}
    ∀ S T : Series, ∃ S' T' : Series,
      (∀ i : Fin (S.val.length + 1), ∃ j : Fin (S'.val.length + 1), S'.val j = S.val i) ∧
      (∀ i : Fin (T.val.length + 1), ∃ j : Fin (T'.val.length + 1), T'.val j = T.val i) ∧
      ∃ e : nontrivial S' ≃ nontrivial T', ∀ i : nontrivial S',
        letI := (S'.val.step i.val).2
        letI := (T'.val.step (e i).val).2
        Nonempty (factor S' i.val ≃* factor T' (e i).val) := by
  intro r Series factor nontrivial S T
  let s := extend S.val.length ⇑S.val
  let t := extend T.val.length ⇑T.val
  have hs : ∀ i, s (i + 1) ≤ s i ∧ ((s (i + 1)).subgroupOf (s i)).Normal :=
    extend_step fun i ↦ S.val.step i
  have ht : ∀ j, t (j + 1) ≤ t j ∧ ((t (j + 1)).subgroupOf (t j)).Normal :=
    extend_step fun j ↦ T.val.step j
  have hs0 : s 0 = ⊤ := (extend_of_le _ (Nat.zero_le _)).trans S.2.1
  have ht0 : t 0 = ⊤ := (extend_of_le _ (Nat.zero_le _)).trans T.2.1
  have hsn : s S.val.length = ⊥ := (extend_of_le _ le_rfl).trans S.2.2.1
  have htm : t T.val.length = ⊥ := (extend_of_le _ le_rfl).trans T.2.2.1
  have hsval (i : Fin (S.val.length + 1)) : s i = S.val i := extend_of_le _ (Nat.le_of_lt_succ i.2)
  have htval (j : Fin (T.val.length + 1)) : t j = T.val j := extend_of_le _ (Nat.le_of_lt_succ j.2)
  have pos {a b : ℕ} (k : Fin (a * b)) : 0 < a ∧ 0 < b :=
    ⟨Nat.pos_of_ne_zero fun h ↦ by simp [h] at k; exact k.elim0,
      Nat.pos_of_ne_zero fun h ↦ by simp [h] at k; exact k.elim0⟩
  have degenerate (h : S.val.length = 0 ∨ T.val.length = 0) : Subsingleton (Subgroup G) := by
    apply subsingleton_of_bot_eq_top
    rcases h with h | h
    · rw [← hs0, ← hsn, h]
    · rw [← ht0, ← htm, h]
  have hN (hnormal : normal = true) : (∀ i, (s i).Normal) ∧ ∀ j, (t j).Normal :=
    ⟨extend_normal (S.2.2.2 hnormal), extend_normal (T.2.2.2 hnormal)⟩
  let S' : Series := ⟨⟨S.val.length * T.val.length, fun k ↦ refined s t T.val.length k,
      fun k ↦ refined_step (pos k).2 hs ht ht0 htm k⟩,
    refined_zero hs0 ht0 _,
    by
      change refined s t T.val.length (S.val.length * T.val.length) = ⊥
      rcases Nat.eq_zero_or_pos T.val.length with h | h
      · exact (degenerate (Or.inr h)).elim _ _
      · rw [refined_mul h (fun i ↦ (hs i).1) ht0, hsn],
    fun hnormal k ↦ refined_normal (hN hnormal).1 (hN hnormal).2 _ _⟩
  let T' : Series := ⟨⟨T.val.length * S.val.length, fun k ↦ refined t s S.val.length k,
      fun k ↦ refined_step (pos k).2 ht hs hs0 hsn k⟩,
    refined_zero ht0 hs0 _,
    by
      change refined t s S.val.length (T.val.length * S.val.length) = ⊥
      rcases Nat.eq_zero_or_pos S.val.length with h | h
      · exact (degenerate (Or.inl h)).elim _ _
      · rw [refined_mul h (fun j ↦ (ht j).1) hs0, htm],
    fun hnormal k ↦ refined_normal (hN hnormal).2 (hN hnormal).1 _ _⟩
  let σ : Fin (S.val.length * T.val.length) ≃ Fin (T.val.length * S.val.length) :=
    finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)
  refine ⟨S', T', fun i ↦ ?_, fun j ↦ ?_, σ.subtypeEquiv fun k ↦
      (refined_factor (pos k).2 (pos k).1 hs ht hs0 ht0 hsn htm k.2 rfl
        (S'.val.step k).2 (T'.val.step (σ k)).2).1,
    fun i ↦ (refined_factor (pos i.val).2 (pos i.val).1 hs ht hs0 ht0 hsn htm i.val.2 rfl
      (S'.val.step i.val).2 (T'.val.step (σ i.val)).2).2⟩
  · rcases Nat.eq_zero_or_pos T.val.length with h | h
    · exact ⟨0, (degenerate (Or.inr h)).elim _ _⟩
    · refine ⟨⟨i * T.val.length,
        Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.2))⟩, ?_⟩
      change refined s t T.val.length (i * T.val.length) = S.val i
      rw [refined_mul h (fun i ↦ (hs i).1) ht0, hsval]
  · rcases Nat.eq_zero_or_pos S.val.length with h | h
    · exact ⟨0, (degenerate (Or.inl h)).elim _ _⟩
    · refine ⟨⟨j * S.val.length,
        Nat.lt_succ_of_le (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.2))⟩, ?_⟩
      change refined t s S.val.length (j * S.val.length) = T.val j
      rw [refined_mul h (fun j ↦ (ht j).1) hs0, htval]

end WantedExt.GroupTheory.SchreierRefinementWanted
