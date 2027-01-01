/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finsupp.Order
public import Mathlib.Algebra.Group.Commute.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Data.Finsupp.Lex
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Order.WellFoundedSet

/-!
# Increasing renamings of marked monomials

A list represents a polynomial with coefficients modulo three by repetition. Each term has
four marked indices and two families of exponents. Higman's lemma applies to the columns,
including the unused columns between marked indices.
-/

namespace EquivariantMonomials

noncomputable section

local notation "E" => ℕ →₀ ℕ
local notation "T" => (ℕ × ℕ × ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ →₀ ℕ)

private def move (f : ℕ ↪o ℕ) (p q : E) (t : T) : T :=
  ((f t.1.1, f t.1.2.1, f t.1.2.2.1, f t.1.2.2.2),
    t.2.1.embDomain f.toEmbedding + p, t.2.2.embDomain f.toEmbedding + q)

private abbrev Key := ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ Colex (ℕ →₀ ℕ) ×ₗ Colex (ℕ →₀ ℕ)

private def key (t : T) : Key :=
  toLex (t.1.1, toLex (t.1.2.1, toLex (t.1.2.2.1, toLex (t.1.2.2.2,
    toLex (toColex t.2.1, toColex t.2.2)))))

private lemma key_inj : Function.Injective key := by
  rintro ⟨⟨a, b, c, d⟩, p, q⟩ ⟨⟨a', b', c', d'⟩, p', q'⟩ h
  simpa [key, and_assoc] using h

private lemma colex_mono (f : ℕ ↪o ℕ) (p a b : E) (h : toColex a < toColex b) :
    toColex (a.embDomain f.toEmbedding + p) < toColex (b.embDomain f.toEmbedding + p) := by
  obtain ⟨i, hi, hlt⟩ := Finsupp.Colex.lt_iff.mp h
  apply Finsupp.Colex.lt_iff.mpr
  refine ⟨f.toEmbedding i, ?_, ?_⟩
  · intro j hj
    by_cases h : j ∈ Set.range f.toEmbedding
    · obtain ⟨k, rfl⟩ := h
      simp only [ofColex_toColex, Finsupp.add_apply, Finsupp.embDomain_apply_self]
      exact congrArg (· + p _) (hi k (f.lt_iff_lt.mp hj))
    · simp only [ofColex_toColex, Finsupp.add_apply, Finsupp.embDomain_of_notMem_range _ _ _ h]
  · simp only [ofColex_toColex, Finsupp.add_apply, Finsupp.embDomain_apply_self]
    exact Nat.add_lt_add_right hlt _

private lemma move_lt (f : ℕ ↪o ℕ) (p q : E) {a b : T} (h : key a < key b) :
    key (move f p q a) < key (move f p q b) := by
  simp only [key, move, Prod.Lex.toLex_lt_toLex, f.lt_iff_lt, f.injective.eq_iff] at h ⊢
  rcases h with h | ⟨h, h' | ⟨h', h'' | ⟨h'', h''' | ⟨h''', h₁ | ⟨h₁, h₂⟩⟩⟩⟩⟩
  · exact .inl h
  · exact .inr ⟨h, .inl h'⟩
  · exact .inr ⟨h, .inr ⟨h', .inl h''⟩⟩
  · exact .inr ⟨h, .inr ⟨h', .inr ⟨h'', .inl h'''⟩⟩⟩
  · exact .inr ⟨h, .inr ⟨h', .inr ⟨h'', .inr ⟨h''', .inl (colex_mono f p _ _ h₁)⟩⟩⟩⟩
  · refine .inr ⟨h, .inr ⟨h', .inr ⟨h'', .inr ⟨h''', .inr ⟨?_, colex_mono f q _ _ h₂⟩⟩⟩⟩⟩
    rw [show a.2.1 = b.2.1 from h₁]

private lemma embed_list {α : Type} [Preorder α] {a b : List α}
    (h : List.SublistForall₂ (· ≤ ·) a b) :
    ∃ f : ℕ ↪o ℕ, ∀ i (hi : i < a.length), ∃ hj : f i < b.length, a[i] ≤ b[f i] := by
  induction h with
  | nil => exact ⟨OrderEmbedding.ofStrictMono id strictMono_id, by simp⟩
  | @cons a b l k hab _ ih =>
    obtain ⟨f, hf⟩ := ih
    let g : ℕ → ℕ := fun n => Nat.casesOn n 0 (fun i => f i + 1)
    have hg : StrictMono g := by
      apply strictMono_nat_of_lt_succ
      rintro (_ | i)
      · exact Nat.zero_lt_succ _
      · exact Nat.succ_lt_succ (f.strictMono (Nat.lt_succ_self i))
    refine ⟨OrderEmbedding.ofStrictMono g hg, ?_⟩
    rintro (_ | i) hi
    · exact ⟨Nat.zero_lt_succ _, hab⟩
    · obtain ⟨hj, h⟩ := hf i (Nat.lt_of_succ_lt_succ hi)
      exact ⟨Nat.succ_lt_succ hj, h⟩
  | cons_right _ ih =>
    obtain ⟨f, hf⟩ := ih
    let g : ℕ → ℕ := fun n => f n + 1
    have hg : StrictMono g := fun _ _ h => Nat.succ_lt_succ (f.strictMono h)
    refine ⟨OrderEmbedding.ofStrictMono g hg, fun i hi => ?_⟩
    obtain ⟨hj, h⟩ := hf i hi
    exact ⟨Nat.succ_lt_succ hj, h⟩

private abbrev Column := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

private def column (t : T) (i : ℕ) : Column :=
  (if t.1.1 = i then 1 else 0, if t.1.2.1 = i then 1 else 0,
   if t.1.2.2.1 = i then 1 else 0, if t.1.2.2.2 = i then 1 else 0, t.2.1 i, t.2.2 i)

private lemma marked_embedding (a : ℕ → T) :
    ∃ i j, i < j ∧ ∃ (f : ℕ ↪o ℕ) (p q : E), move f p q (a i) = a j := by
  classical
  let s (t : T) := {t.1.1, t.1.2.1, t.1.2.2.1, t.1.2.2.2} ∪ (t.2.1.support ∪ t.2.2.support)
  let n (t : T) := (s t).sup id + 1
  let l (t : T) := List.ofFn fun i : Fin (n t) => column t i.val
  have hw := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂
    (α := Column) (· ≤ ·) (Set.partiallyWellOrderedOn_univ_iff.mpr WellQuasiOrderedLE.wqo)
  obtain ⟨i, j, hij, h⟩ := hw (fun i => ⟨l (a i), fun _ _ => Set.mem_univ _⟩)
  obtain ⟨f, hf⟩ := embed_list (a := l (a i)) (b := l (a j)) h
  have hc (x) (hx : x ∈ s (a i)) : column (a i) x ≤ column (a j) (f x) := by
    obtain ⟨_, hh⟩ := hf x (by simpa [l, n] using Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))
    simpa only [l, List.getElem_ofFn] using hh
  have h₁ := (hc (a i).1.1 (by simp [s])).1
  have h₂ := (hc (a i).1.2.1 (by simp [s])).2.1
  have h₃ := (hc (a i).1.2.2.1 (by simp [s])).2.2.1
  have h₄ := (hc (a i).1.2.2.2 (by simp [s])).2.2.2.1
  simp [column] at h₁ h₂ h₃ h₄
  have emb (u v : E) (hu : ∀ x ∈ u.support, u x ≤ v (f x)) :
      u.embDomain f.toEmbedding ≤ v := by
    intro y
    by_cases hy : y ∈ Set.range f.toEmbedding
    · obtain ⟨x, rfl⟩ := hy
      rw [Finsupp.embDomain_apply_self]
      by_cases hx : x ∈ u.support
      · exact hu x hx
      · simp [Finsupp.notMem_support_iff.mp hx]
    · simp [Finsupp.embDomain_of_notMem_range _ _ _ hy]
  obtain ⟨p, hp⟩ := exists_add_of_le (emb (a i).2.1 (a j).2.1
    (fun x hx => (hc x (by simp [s, hx])).2.2.2.2.1))
  obtain ⟨q, hq⟩ := exists_add_of_le (emb (a i).2.2 (a j).2.2
    (fun x hx => (hc x (by simp [s, hx])).2.2.2.2.2))
  refine ⟨i, j, hij, f, p, q, ?_⟩
  have mark {x y : ℕ} (h : 1 ≤ if x = y then 1 else 0) : x = y := by
    split at h <;> first | assumption | omega
  simp only [move, ← hp, ← hq, ← mark h₁, ← mark h₂, ← mark h₃, ← mark h₄]

variable {ι : Type} {H : ℕ → Type} [∀ n, Group (H n)] (v : ∀ n, ι → T → H n)

private def vanishes (n : ℕ) (l : List T) : Prop := ∀ i, (l.map (v n i)).prod = 1

private lemma commute_prod (hc : ∀ n i a b, Commute (v n i a) (v n i b))
    (n : ℕ) (i : ι) (a : T) (l : List T) : Commute (v n i a) (l.map (v n i)).prod := by
  apply Commute.list_prod_right
  intro x hx
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
  exact hc n i a b

private lemma inv_prod (hc : ∀ n i a b, Commute (v n i a) (v n i b))
    (he : ∀ n i a, (v n i a) ^ 3 = 1) (n : ℕ) (i : ι) (l : List T) :
    (l.map (v n i)).prod * (l.map (v n i)).prod = (l.map (v n i)).prod⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← sq, ← pow_succ]
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons, (commute_prod v hc n i a l).mul_pow,
      he, ih, one_mul]

private lemma separate (hc : ∀ n i a b, Commute (v n i a) (v n i b))
    (he : ∀ n i a, (v n i a) ^ 3 = 1) (a : T) (l : List T) (hl : ∀ b ∈ l, key b ≤ key a) :
    ∃ (s : List T) (k : ℕ), k < 3 ∧ (∀ b ∈ s, key b < key a) ∧ ∀ n i,
      (l.map (v n i)).prod = v n i a ^ k * (s.map (v n i)).prod := by
  induction l with
  | nil => exact ⟨[], 0, by decide, by simp, by simp⟩
  | cons b l ih =>
    obtain ⟨s, k, hk, hlt, hv⟩ := ih (fun c h => hl c (List.mem_cons_of_mem _ h))
    rcases (hl b List.mem_cons_self).lt_or_eq with h | h
    · refine ⟨b :: s, k, hk, List.forall_mem_cons.mpr ⟨h, hlt⟩, fun n i => ?_⟩
      simp only [List.map_cons, List.prod_cons, hv]
      exact ((hc n i b a).pow_right k).left_comm _
    · obtain rfl := key_inj h
      by_cases hk' : k = 2
      · subst k
        refine ⟨s, 0, by decide, hlt, fun n i => ?_⟩
        rw [List.map_cons, List.prod_cons, hv, ← mul_assoc, ← pow_succ', he, pow_zero]
      · refine ⟨s, k + 1, by omega, hlt, fun n i => ?_⟩
        rw [List.map_cons, List.prod_cons, hv, pow_succ', mul_assoc]

-- Choose a witness with smallest possible largest term. Its leading multiplicity is one
-- or two modulo three. In the latter case invert the whole product to normalize it to one.
private lemma leading (hc : ∀ n i a b, Commute (v n i a) (v n i b))
    (he : ∀ n i a, (v n i a) ^ 3 = 1) (n m : ℕ)
    (h : ∃ l, vanishes v m l ∧ ¬vanishes v n l) :
    ∃ a l, (∀ b ∈ l, key b < key a) ∧ vanishes v m (a :: l) ∧ ¬vanishes v n (a :: l) ∧
      ∀ s, (∀ b ∈ s, key b < key a) → vanishes v m s → vanishes v n s := by
  classical
  let B : Set Key := {k | ∃ l, (∀ b ∈ l, key b ≤ k) ∧ vanishes v m l ∧ ¬vanishes v n l}
  have bound (l) (hm : vanishes v m l) (hn : ¬vanishes v n l) :
      ∃ a ∈ l, key a ∈ B ∧ ∀ b ∈ l, key b ≤ key a := by
    have hl : l ≠ [] := by rintro rfl; exact hn (by simp [vanishes])
    let S := (l.map key).toFinset
    have hs : S.Nonempty := by
      obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil l hl
      exact ⟨key b, List.mem_toFinset.mpr (List.mem_map_of_mem hb)⟩
    obtain ⟨a, ha, he⟩ := List.mem_map.mp (List.mem_toFinset.mp (S.max'_mem hs))
    have hb (b) (h : b ∈ l) : key b ≤ key a := by
      rw [he]
      exact Finset.le_max' _ _ (List.mem_toFinset.mpr (List.mem_map_of_mem h))
    exact ⟨a, ha, ⟨l, hb, hm, hn⟩, hb⟩
  obtain ⟨l, hm, hn⟩ := h
  obtain ⟨b, _, hb, _⟩ := bound l hm hn
  obtain ⟨k, ⟨u, hu, hum, hun⟩, hmin⟩ := wellFounded_lt.has_min B ⟨key b, hb⟩
  obtain ⟨a, ha, _, hau⟩ := bound u hum hun
  have minimal (s) (hs : ∀ b ∈ s, key b < key a) (hsm : vanishes v m s) : vanishes v n s := by
    by_contra hsn
    obtain ⟨b, hb, hB, _⟩ := bound s hsm hsn
    exact hmin _ hB ((hs b hb).trans_le (hu a ha))
  obtain ⟨s, t, ht, hlt, hv⟩ := separate v hc he a u hau
  have cases_t : t = 0 ∨ t = 1 ∨ t = 2 := by omega
  rcases cases_t with rfl | rfl | rfl
  · simp only [vanishes, hv, pow_zero, one_mul] at hum hun
    exact (hun (minimal s hlt hum)).elim
  · refine ⟨a, s, hlt, ?_, ?_, minimal⟩
    · simpa only [vanishes, hv, pow_one, List.map_cons, List.prod_cons] using hum
    · simpa only [vanishes, hv, pow_one, List.map_cons, List.prod_cons] using hun
  · have heq (j) : vanishes v j u ↔ vanishes v j (a :: (s ++ s)) := by
      simp only [vanishes, hv, List.map_cons, List.prod_cons, List.map_append, List.prod_append,
        inv_prod v hc he]
      apply forall_congr'
      intro i
      have h2 : v j i a ^ 2 = (v j i a)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← pow_succ, he]
      rw [h2, inv_mul_eq_one, mul_inv_eq_one]
    refine ⟨a, s ++ s, ?_, (heq m).mp hum, mt (heq n).mpr hun, minimal⟩
    exact fun b hb => hlt b (or_self_iff.mp (List.mem_append.mp hb))

/-- An increasing sequence of kernels on four-marked monomials stabilizes if it is closed
under increasing renamings and common monomial shifts, and each evaluation has commuting
values of exponent dividing three. Lists encode sums by repeated terms. -/
public theorem stabilize (hc : ∀ n i a b, Commute (v n i a) (v n i b))
    (he : ∀ n i a, (v n i a) ^ 3 = 1)
    (hm : ∀ n m, n ≤ m → ∀ l : List T, (∀ i, (l.map (v n i)).prod = 1) →
      ∀ i, (l.map (v m i)).prod = 1)
    (hs : ∀ n (l : List T), (∀ i, (l.map (v n i)).prod = 1) →
      ∀ (f : ℕ ↪o ℕ) (p q : E) i, (l.map (fun t => v n i
        ((f t.1.1, f t.1.2.1, f t.1.2.2.1, f t.1.2.2.2),
          t.2.1.embDomain f.toEmbedding + p, t.2.2.embDomain f.toEmbedding + q))).prod = 1) :
    ∃ n, ∀ m ≥ n, ∀ l : List T, (∀ i, (l.map (v m i)).prod = 1) →
      ∀ i, (l.map (v n i)).prod = 1 := by
  classical
  change ∃ n, ∀ m ≥ n, ∀ l, vanishes v m l → vanishes v n l
  by_contra bad
  have jumps (N : ℕ) : ∃ n > N, ∃ l, vanishes v (n + 1) l ∧ ¬vanishes v n l := by
    by_contra h
    apply bad
    refine ⟨N + 1, fun m hnm l => ?_⟩
    induction m, hnm using Nat.le_induction with
    | base => exact id
    | succ m hm' ih =>
      intro hl
      apply ih
      exact by_contra fun hn => h ⟨m, hm', l, hl, hn⟩
  obtain ⟨φ, hφ, jump⟩ := Nat.exists_strictMono_subsequence jumps
  choose a s hlt good fail minimal using fun i => leading v hc he _ _ (jump i)
  obtain ⟨i, j, hij, f, p, q, ha⟩ := marked_embedding a
  let u := (s i).map (move f p q)
  have h (k) (hk : φ i + 1 ≤ k) : vanishes v k (a j :: u) := by
    apply hm _ k hk
    intro x
    have h := hs _ _ (good i) f p q x
    rw [← ha]
    simpa only [u, move, List.map_cons, List.map_map, Function.comp_def] using h
  have hu (b) (hb : b ∈ u) : key b < key (a j) := by
    obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hb
    rw [← ha]
    exact move_lt _ _ _ (hlt i c hc')
  have hn : φ i + 1 ≤ φ j := hφ hij
  -- Cancel the common leading term. Two copies of the moved tail represent its inverse.
  have aux := minimal j (u ++ u ++ s j) (by
    intro b hb
    simp only [List.mem_append] at hb
    rcases hb with (hb | hb) | hb
    · exact hu b hb
    · exact hu b hb
    · exact hlt j b hb) (by
      intro x
      have h₁ := h (φ j + 1) (by omega) x
      have h₂ := good j x
      simp only [List.map_cons, List.prod_cons] at h₁ h₂
      simp only [List.map_append, List.prod_append, inv_prod v hc he]
      rw [← eq_inv_iff_mul_eq_one.mpr h₁, h₂])
  apply fail j
  intro x
  have h₁ := h (φ j) hn x
  have h₂ := aux x
  simp only [List.map_cons, List.prod_cons] at h₁ ⊢
  simp only [List.map_append, List.prod_append, inv_prod v hc he] at h₂
  rwa [eq_inv_iff_mul_eq_one.mpr h₁]

end

end EquivariantMonomials
