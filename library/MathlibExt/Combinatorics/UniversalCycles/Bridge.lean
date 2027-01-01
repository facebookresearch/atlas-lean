/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Fintype.Powerset

/-!
# Choosing a bridge letter under incidence bounds

Count windows with multiplicity: two different starting indices may have the same partially
filled window. For each specified set, bound the number of letters which would be an
overused extension of that set. Summing these bounds gives a deterministic choice criterion.
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private def load {I V : Type*} [Fintype I] [DecidableEq V] (W : I → Finset V) (s : Finset V) :=
  (Finset.univ.filter fun i ↦ s ⊆ W i).card

private theorem heavy_bound {I V : Type*} [Fintype I] [Fintype V] [DecidableEq V]
    (W : I → Finset V) (s : Finset V) (k h : ℕ) (hw : ∀ i, (W i).card ≤ k) :
    (Finset.univ.filter fun x : V ↦ h ≤ load W (insert x s)).card * h ≤ load W s * k := by
  classical
  let A := Finset.univ.filter fun x : V ↦ h ≤ load W (insert x s)
  let B := Finset.univ.filter fun i : I ↦ s ⊆ W i
  change A.card * h ≤ B.card * k
  apply Finset.card_mul_le_card_mul (fun x i ↦ x ∈ W i)
  · intro x hx
    have heq : B.bipartiteAbove (fun x i ↦ x ∈ W i) x =
        Finset.univ.filter (fun i ↦ insert x s ⊆ W i) := by
      ext i
      simp [B, Finset.insert_subset_iff, and_comm]
    rw [heq]
    exact (Finset.mem_filter.mp hx).2
  · intro i _
    apply le_trans _ (hw i)
    exact Finset.card_le_card fun x hx ↦ (Finset.mem_filter.mp hx).2

/- **Simultaneous choice of a letter with light extensions.** Let $(W_i)_{i\in I}$ be a
finite indexed family of sets of at most $k$ letters on an alphabet of size $n$. Write
$d(s)=|\{i:s\subseteq W_i\}|$. Let $F$ be a set of forbidden letters and $T$ a finite family
of sets, each with a positive integer threshold $h(s)$. If
$|F|+\sum_{s\in T}\lfloor k d(s)/h(s)\rfloor<n$, there exists a letter $x\notin F$
with $d(s\cup\{x\})<h(s)$ for every $s\in T$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(sparse spanning walks; the counting bound is derived here)][glockJoosKuhnOsthus2020]. -/
private theorem exists_light_extension {I : Type*} [Fintype I] {n k : ℕ}
    (W : I → Finset (Fin n)) (hw : ∀ i, (W i).card ≤ k)
    (F : Finset (Fin n)) (T : Finset (Finset (Fin n))) (h : Finset (Fin n) → ℕ)
    (hpos : ∀ s ∈ T, 0 < h s)
    (hroom : F.card + (∑ s ∈ T, (Finset.univ.filter fun i ↦ s ⊆ W i).card * k / h s) < n) :
    ∃ x ∉ F, ∀ s ∈ T, (Finset.univ.filter fun i ↦ insert x s ⊆ W i).card < h s := by
  classical
  let heavy (s : Finset (Fin n)) := Finset.univ.filter fun x : Fin n ↦ h s ≤ load W (insert x s)
  have hlim (s : Finset (Fin n)) (hs : s ∈ T) : (heavy s).card ≤ load W s * k / h s :=
    (Nat.le_div_iff_mul_le (hpos s hs)).mpr (heavy_bound W s k (h s) hw)
  let excluded := F ∪ T.biUnion heavy
  have hlt : excluded.card < n := by
    apply lt_of_le_of_lt (Finset.card_union_le F _) _
    apply lt_of_le_of_lt (Nat.add_le_add_left Finset.card_biUnion_le F.card) _
    exact lt_of_le_of_lt (Nat.add_le_add_left (Finset.sum_le_sum hlim) _) hroom
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show excluded.card < (Finset.univ : Finset (Fin n)).card by simpa using hlt)
  have hnot : x ∉ F ∧ x ∉ T.biUnion heavy := by simpa [excluded] using hx
  refine ⟨x, hnot.1, fun s hs ↦ ?_⟩
  exact lt_of_not_ge fun hge ↦ hnot.2 (Finset.mem_biUnion.mpr
    ⟨s, hs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩)

-- A filled position affects only the windows indexed by R. If the load of s increases,
-- choose an affected window that newly contains s. Its previously filled letters already
-- contained all of s except x, so the light-extension bound is the correct one to use.
private theorem load_after_insert {I V : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    (W : I → Finset V) (R : Finset I) (x : V) (s : Finset V) (C : ℕ)
    (hold : load W s ≤ C) (hlight : ∀ i ∈ R, x ∈ s → s.erase x ⊆ W i → load W s + R.card ≤ C) :
    load (fun i ↦ if i ∈ R then insert x (W i) else W i) s ≤ C := by
  classical
  let old := Finset.univ.filter fun i ↦ s ⊆ W i
  let new := Finset.univ.filter fun i ↦ s ⊆ (if i ∈ R then insert x (W i) else W i)
  change new.card ≤ C
  by_cases h : new ⊆ old
  · exact (Finset.card_le_card h).trans hold
  obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
  have gained := (Finset.mem_filter.mp hi).2
  have hnot : ¬s ⊆ W i := fun hsub ↦ hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩)
  have hR : i ∈ R := by
    by_contra hRi
    exact hnot (by simpa [hRi] using gained)
  have hsub : s ⊆ insert x (W i) := by simpa [hR] using gained
  have hx : x ∈ s := by
    by_contra hx
    exact hnot fun y hy ↦ (Finset.mem_insert.mp (hsub hy)).resolve_left (fun hxy ↦ hx (hxy ▸ hy))
  have herase : s.erase x ⊆ W i := fun y hy ↦
    (Finset.mem_insert.mp (hsub (Finset.mem_erase.mp hy).2)).resolve_left
      (Finset.mem_erase.mp hy).1
  have hu : new ⊆ old ∪ R := by
    intro j hj
    by_cases hjR : j ∈ R
    · exact Finset.mem_union_right _ hjR
    · apply Finset.mem_union_left
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa [hjR] using (Finset.mem_filter.mp hj).2⟩
  exact (Finset.card_le_card hu).trans ((Finset.card_union_le _ _).trans (hlight i hR hx herase))

/-- **A filling step preserving incidence bounds.** Let $(W_i)_{i\in I}$ be finite sets of
at most $k$ letters on an $n$-letter alphabet. Let $R\subseteq I$ be the affected indices,
$F$ the forbidden letters, and $T$ a finite family containing every subset of each $W_i$
with $i\in R$. Write $d(s)=|\{i:s\subseteq W_i\}|$. For $|s|\le r$, suppose
$d(s)\le A(|s|)$. Assign thresholds $h(s)>0$ on $T$, with $h(s)+|R|\le A(|s|+1)+1$
for $|s|<r$ in $T$. If $|F|+\sum_{s\in T}\lfloor k d(s)/h(s)\rfloor<n$, there is
$x\notin F$ with $d(s\cup\{x\})<h(s)$ throughout $T$ such that adjoining $x$ to all
$W_i$ with $i\in R$ preserves every bound $d(s)\le A(|s|)$ for $|s|\le r$.

Source: [S. Glock, F. Joos, D. Kühn and D. Osthus, *Euler tours in hypergraphs*
(arXiv:1808.07720v2, §1.2, Theorem 2, p. 2, target tour problem; here: sparse spanning walks; the
filling criterion is)][glockJoosKuhnOsthus2020]. -/
public theorem exists_bounded_update {I : Type*} [Fintype I] [DecidableEq I] {n k r : ℕ}
    (W : I → Finset (Fin n)) (hw : ∀ i, (W i).card ≤ k) (R : Finset I)
    (F : Finset (Fin n)) (T : Finset (Finset (Fin n))) (h : Finset (Fin n) → ℕ) (A : ℕ → ℕ)
    (hT : ∀ i ∈ R, (W i).powerset ⊆ T)
    (hold : ∀ s : Finset (Fin n), s.card ≤ r → (Finset.univ.filter fun i ↦ s ⊆ W i).card ≤ A s.card)
    (hpos : ∀ s ∈ T, 0 < h s) (hslack : ∀ s ∈ T, s.card < r → h s + R.card ≤ A (s.card + 1) + 1)
    (hroom : F.card + (∑ s ∈ T, (Finset.univ.filter fun i ↦ s ⊆ W i).card * k / h s) < n) :
    ∃ x ∉ F, (∀ s ∈ T, (Finset.univ.filter fun i ↦ insert x s ⊆ W i).card < h s) ∧
      ∀ s : Finset (Fin n), s.card ≤ r →
        (Finset.univ.filter fun i ↦ s ⊆ if i ∈ R then insert x (W i) else W i).card ≤ A s.card := by
  obtain ⟨x, hx, hlt⟩ := exists_light_extension W hw F T h hpos hroom
  refine ⟨x, hx, hlt, fun s hs ↦ load_after_insert W R x s _ (hold s hs) ?_⟩
  intro i hi hxs hsub
  have ht := hT i hi (Finset.mem_powerset.mpr hsub)
  have hl := hlt (s.erase x) ht
  rw [Finset.insert_erase hxs] at hl
  have he : (s.erase x).card + 1 = s.card := Finset.card_erase_add_one hxs
  have hh := hslack (s.erase x) ht (by omega)
  rw [he] at hh
  unfold load
  omega

end MathlibExt.Combinatorics.UniversalCycles
