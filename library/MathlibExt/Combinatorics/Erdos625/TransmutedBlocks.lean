/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.PartitionShuffle
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset

/-- **Nontrivial cells of an overlap table.** For a table $t$, keep the value of each entry of
size at least two and replace every other entry by zero. These are exactly the cells contributing
to $\sum_z\binom{t_z}{2}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The formula above defines the version used here. -/
@[expose] public def overlapCore {K : Type*} (t : K → ℕ) (z : K) :=
  if 2 ≤ t z then t z else 0

private abbrev facts {K : Type*} [Fintype K] (a : K → ℕ) := ∏ k, (a k).factorial
private abbrev U {I : Type*} (a : I → ℕ) := Σ i, Fin (a i)
private def fiber {I : Type*} (a : I → ℕ) (i : I) : {u : U a // u.1 = i} ≃ Fin (a i) where
  toFun x := x.property ▸ x.val.2
  invFun v := ⟨⟨i, v⟩, rfl⟩
  left_inv := by rintro ⟨⟨i, v⟩, rfl⟩; rfl
  right_inv _ := rfl

private theorem total_le {A K : Type*} [Finite A] (u : A → K) (S : Finset K) :
    (∑ z ∈ S, Nat.card {p // u p = z}) ≤ Nat.card A := by
  classical
  let D := Σ z : S, {p // u p = z.val}
  let f (v : D) : A := v.2.val
  have inj : Function.Injective f := by
    rintro ⟨z, p, hp⟩ ⟨z', q, hq⟩ he
    change p = q at he; subst q
    have hz : z = z' := Subtype.ext (hp.symm.trans hq)
    subst z'; rfl
  have h := Nat.card_le_card_of_injective f inj
  change Nat.card (Σ z : S, {p // u p = z.val}) ≤ Nat.card A at h
  rw [Nat.card_sigma, sum_coe_sort S (fun z => Nat.card {p // u p = z})] at h; exact h

private theorem fiber_size {K : Type*} (c : K → ℕ) (k : K) :
    Nat.card {x : U c // x.1 = k} = c k :=
  (Nat.card_congr (fiber c k)).trans (Nat.card_fin _)

private theorem cardU {K : Type*} [Fintype K] (c : K → ℕ) : Nat.card (U c) = ∑ i, c i := by
  rw [Nat.card_sigma]; simp only [Nat.card_fin]

private theorem reciprocal_sum {I J : Type*} [Fintype I] [Fintype J] (a : I → ℕ) (b : J → ℕ)
    (S : Finset (I × J → ℕ)) (hr : ∀ t ∈ S, ∀ i, ∑ j, t (i, j) = a i)
    (hc : ∀ t ∈ S, ∀ j, ∑ i, t (i, j) = b j) (hn : ∑ i, a i = ∑ j, b j) :
    (∑ t ∈ S, ((facts t : ℝ))⁻¹) * (facts a : ℝ) * facts b ≤ (∑ i, a i).factorial := by
  classical
  let p : U a → I := Sigma.fst
  let q : U b → J := Sigma.fst
  let tbl := bijectionOverlapTable p q
  have eq (t : I × J → ℕ) (ht : t ∈ S) : ((facts t : ℝ))⁻¹ * facts a * facts b =
      (Nat.card {e : U a ≃ U b // tbl e = t} : ℝ) := by
    have h := bijection_overlap_table_count p q t (fun i => (hr t ht i).trans (fiber_size a i).symm)
      (fun j => (hc t ht j).trans (fiber_size b j).symm)
    dsimp only [p, q] at h
    simp_rw [fiber_size] at h
    have hd : (0 : ℝ) < facts t := Nat.cast_pos.mpr (prod_pos fun _ _ => Nat.factorial_pos _)
    rw [← div_eq_inv_mul, div_mul_eq_mul_div, div_eq_iff hd.ne']
    exact_mod_cast h.symm
  obtain ⟨e⟩ := Finite.card_eq.mp ((cardU a).trans (hn.trans (cardU b).symm))
  have hcount := (total_le tbl S).trans_eq (Nat.card_congr ((Equiv.refl (U a)).equivCongr e.symm))
  rw [Nat.card_perm, cardU] at hcount
  rw [sum_mul, sum_mul, sum_congr rfl eq]
  exact_mod_cast hcount

private abbrev score {K : Type*} [Fintype K] (d : K → ℕ) := ∑ z, (d z).choose 2
private theorem core_data {K : Type*} [Fintype K] {t d : K → ℕ} (h : overlapCore t = d) :
    (∀ z, d z ≤ t z) ∧ facts t = facts d ∧ score t = score d ∧ facts (t - d) = 1 := by
  subst d
  have cell (z : K) : overlapCore t z ≤ t z ∧ (t z).factorial = (overlapCore t z).factorial ∧
      (t z).choose 2 = (overlapCore t z).choose 2 ∧ (t z - overlapCore t z).factorial = 1 := by
    by_cases h : 2 ≤ t z
    · simp [overlapCore, h]
    · have hz : t z = 0 ∨ t z = 1 := by omega
      rcases hz with hz | hz <;> simp [overlapCore, hz]
  exact ⟨fun z => (cell z).1, prod_congr rfl fun z _ => (cell z).2.1,
    sum_congr rfl fun z _ => (cell z).2.2.1, prod_eq_one fun z _ => (cell z).2.2.2⟩

private abbrev rowSum {I J : Type*} [Fintype J] (d : I × J → ℕ) (i : I) := ∑ j, d (i,j)
private abbrev colSum {I J : Type*} [Fintype I] (d : I × J → ℕ) (j : J) := ∑ i, d (i,j)

private theorem core_extensions {I J : Type*} [Fintype I] [Fintype J] (a : I → ℕ) (b : J → ℕ)
    (S : Finset (I × J → ℕ)) (d : I × J → ℕ) (hr : ∀ t ∈ S, rowSum t = a)
    (hc : ∀ t ∈ S, colSum t = b) (hd : ∀ t ∈ S, overlapCore t = d) (hne : S.Nonempty) :
    (S.card : ℝ) * facts (a - rowSum d) * facts (b - colSum d) ≤
      (∑ i, (a - rowSum d) i).factorial := by
  classical
  let rem (t : I × J → ℕ) := t - d
  let T := S.image rem
  have hle t (ht : t ∈ S) := (core_data (hd t ht)).1
  have hrow t (ht : t ∈ S) (i : I) : rowSum (rem t) i = (a - rowSum d) i := by
    change (∑ j, (t (i,j) - d (i,j))) = a i - _
    rw [sum_tsub_distrib _ (fun j _ => hle t ht (i,j))]
    exact congrArg (· - _) (congrFun (hr t ht) i)
  have hcol t (ht : t ∈ S) (j : J) : colSum (rem t) j = (b - colSum d) j := by
    change (∑ i, (t (i,j) - d (i,j))) = b j - _
    rw [sum_tsub_distrib _ (fun i _ => hle t ht (i,j))]
    exact congrArg (· - _) (congrFun (hc t ht) j)
  obtain ⟨t, ht⟩ := hne
  have hn : (∑ i, (a - rowSum d) i) = ∑ j, (b - colSum d) j := by
    simp_rw [← hrow t ht, ← hcol t ht]; exact sum_comm
  have hr' (v) (hv : v ∈ T) := (mem_image.mp hv).choose_spec
  have h := reciprocal_sum (a - rowSum d) (b - colSum d) T
    (fun v hv i => (hr' v hv).2 ▸ hrow _ (hr' v hv).1 i)
    (fun v hv j => (hr' v hv).2 ▸ hcol _ (hr' v hv).1 j) hn
  have hone (v) (hv : v ∈ T) : facts v = 1 :=
    (hr' v hv).2 ▸ (core_data (hd _ (hr' v hv).1)).2.2.2
  have inj : Set.InjOn rem S := by
    intro t₁ h₁ t₂ h₂ he; funext z
    have h := congrFun he z
    change t₁ z - d z = t₂ z - d z at h
    have ha := hle t₁ h₁ z; have hb := hle t₂ h₂ z; omega
  have he : (∑ v ∈ T, ((facts v : ℝ))⁻¹) = S.card := by
    rw [sum_congr rfl (g := fun _ => (1 : ℝ)) (fun v hv => by simp [hone v hv])]
    simp only [sum_const, nsmul_eq_mul, mul_one, T, card_image_of_injOn inj]
  rw [he] at h; exact h

private abbrev falls {K : Type*} [Fintype K] (a d : K → ℕ) := ∏ k, (a k).descFactorial (d k)
private theorem factor_margin {K : Type*} [Fintype K] (a d : K → ℕ) (h : ∀ k, d k ≤ a k) :
    facts (a - d) * falls a d = facts a := by
  rw [facts, falls, ← prod_mul_distrib]
  exact prod_congr rfl fun k _ => Nat.factorial_mul_descFactorial (h k)

private theorem core_mass_eq {I J : Type*} [Fintype I] [Fintype J] (n : ℕ) (a : I → ℕ) (b : J → ℕ)
    (S : Finset (I × J → ℕ)) (d : I × J → ℕ) (hd : ∀ t ∈ S, overlapCore t = d) :
    overlapTableMass n a b S = (S.card : ℝ) * ((2 : ℝ) ^ score d * facts a * facts b /
      (n.factorial * facts d)) := by
  unfold overlapTableMass
  rw [sum_congr rfl (g := fun _ => (2 : ℝ) ^ score d * facts a * facts b /
    (n.factorial * facts d)) (fun t ht => ?_), sum_const, nsmul_eq_mul]
  obtain ⟨_, hf, hs, _⟩ := core_data (hd t ht)
  rw [← hf, ← hs]; simp only [facts, Nat.cast_prod, score]

/-- **Fixed nontrivial intersection pattern.** Let $S$ be any collection of tables with row
sizes $a_i$ of total $n$ and column sizes $b_j$. Suppose every table in $S$ has the same pattern
$d$ after entries of size one are erased. Write $d_i,d'_j,v$ for its row, column, and grand totals,
$g=\sum_{ij}\binom{d_{ij}}2$, and $(c)_k=c(c-1)\cdots(c-k+1)$. Summing over *all* possible
placements of singleton entries, the collision weight of $S$ is bounded above by
$2^g\prod_i(a_i)_{d_i}\prod_j(b_j)_{d'_j}/((n)_v\prod_{ij}d_{ij}!)$ for $v\le n$.
If $v>n$, no table realizes the prescribed core, $(n)_v=0$, and the quotient is zero by
convention. The resulting bound is $0\le0$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The finite cell weights and bounds for completions of a core are derived here. -/
public theorem fixed_overlap_core_bound {I J : Type*} [Fintype I] [Fintype J] (n : ℕ)
    (a : I → ℕ) (b : J → ℕ) (S : Finset (I × J → ℕ)) (d : I × J → ℕ)
    (ha : ∑ i, a i = n) (hr : ∀ t ∈ S, ∀ i, ∑ j, t (i, j) = a i)
    (hc : ∀ t ∈ S, ∀ j, ∑ i, t (i, j) = b j) (hd : ∀ t ∈ S, overlapCore t = d) :
    overlapTableMass n a b S ≤ (2 : ℝ) ^ (∑ z, (d z).choose 2) *
      (∏ i, ((a i).descFactorial (∑ j, d (i, j)) : ℝ)) *
      (∏ j, ((b j).descFactorial (∑ i, d (i, j)) : ℝ)) /
      ((n.descFactorial (∑ z, d z) : ℝ) * ∏ z, ((d z).factorial : ℝ)) := by
  rw [core_mass_eq n a b S d hd]
  obtain hem | hne := S.eq_empty_or_nonempty
  · rw [hem, card_empty, Nat.cast_zero, zero_mul]; positivity
  obtain ⟨t, ht⟩ := hne
  have hle := (core_data (hd t ht)).1
  have hr' i : rowSum d i ≤ a i := (sum_le_sum (fun j _ => hle (i,j))).trans_eq (hr t ht i)
  have hc' j : colSum d j ≤ b j := (sum_le_sum (fun i _ => hle (i,j))).trans_eq (hc t ht j)
  let v := ∑ z, d z
  have hv : (∑ i, rowSum d i) = v := (Fintype.sum_prod_type d).symm
  have hfit : v ≤ n := hv ▸ (sum_le_sum (fun i _ => hr' i)).trans_eq ha
  have htot : (∑ i, (a - rowSum d) i) = n - v := by
    change (∑ i, (a i - rowSum d i)) = _
    rw [sum_tsub_distrib _ (fun i _ => hr' i), ha, hv]
  have he := core_extensions a b S d (fun u hu => funext (hr u hu))
    (fun u hu => funext (hc u hu)) hd ⟨t, ht⟩
  rw [htot] at he
  let G := (2 : ℝ) ^ score d
  let A := (falls a (rowSum d) : ℝ)
  let B := (falls b (colSum d) : ℝ)
  let D := (facts d : ℝ)
  let N := (n.descFactorial v : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hfit)
  have hD : 0 < D := Nat.cast_pos.mpr (prod_pos fun _ _ => Nat.factorial_pos _)
  have hn : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  change _ ≤ G * (∏ i, ((a i).descFactorial (rowSum d i) : ℝ)) *
    (∏ j, ((b j).descFactorial (colSum d j) : ℝ)) / (N * ∏ z, ((d z).factorial : ℝ))
  simp only [← Nat.cast_prod]
  change (S.card : ℝ) * (G * facts a * facts b / (n.factorial * D)) ≤ G * A * B / (N * D)
  rw [mul_div_assoc', div_le_div_iff₀ (mul_pos hn hD) (mul_pos hN hD)]
  have h₁ := factor_margin a (rowSum d) hr'
  have h₂ := factor_margin b (colSum d) hc'
  have h₃ := Nat.factorial_mul_descFactorial hfit
  rw [← h₁, ← h₂, ← h₃, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  have hpos : 0 ≤ G * A * B * N * D := by dsimp [G, A, B, N, D]; positivity
  nlinarith only [mul_le_mul_of_nonneg_right he hpos]

/-- **Weight of one nontrivial overlap block.** For row size $u$, column size $v$ and intersection
size $x$, put $W(u,v,x)=\binom ux\binom vx x!\,2^{\binom x2}$. The first three factors select
and match the vertices and the last factor counts their shared internal edge constraints.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The formula above defines the version used here. -/
@[expose] public def overlapBlockWeight (u v x : ℕ) :=
  u.choose x * v.choose x * x.factorial * 2 ^ x.choose 2

private theorem split_falls {K : Type*} (k : K → ℕ) (n : ℕ) (T : Finset K) :
    n.descFactorial (∑ z ∈ T, k z) ≤ ∏ z ∈ T, n.descFactorial (k z) := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert z T hz ih =>
    rw [sum_insert hz, prod_insert hz]
    let v := ∑ t ∈ T, k t
    have h := Nat.descFactorial_mul_descFactorial (n := n) (Nat.le_add_left v (k z))
    change _ * n.descFactorial v = n.descFactorial (k z + v) at h
    rw [Nat.add_sub_cancel] at h
    exact h ▸ Nat.mul_le_mul (Nat.descFactorial_le _ (Nat.sub_le n v)) ih

private theorem cell_prod {I J : Type*} [Fintype I] [Fintype J] (a : I → ℕ) (b : J → ℕ)
    (d : I × J → ℕ) : 2 ^ score d * falls a (rowSum d) * falls b (colSum d) ≤
    (∏ z, overlapBlockWeight (a z.1) (b z.2) (d z)) * facts d := by
  let A (z : I × J) := (a z.1).descFactorial (d z)
  let B (z : I × J) := (b z.2).descFactorial (d z)
  have hr : falls a (rowSum d) ≤ ∏ z, A z := by
    rw [Fintype.prod_prod_type]; exact prod_le_prod fun i _ => split_falls _ _ _
  have hc : falls b (colSum d) ≤ ∏ z, B z := by
    rw [Fintype.prod_prod_type_right]; exact prod_le_prod fun j _ => split_falls _ _ _
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ hr) hc).trans_eq
  rw [score, ← prod_pow_eq_pow_sum, ← prod_mul_distrib, ← prod_mul_distrib, facts,
    ← prod_mul_distrib]
  apply prod_congr rfl; intro z hz
  simp only [A, B, Nat.descFactorial_eq_factorial_mul_choose, overlapBlockWeight]; ring

/-- **Cell-product bound for a fixed overlap pattern.** For row and column sizes $a_i,b_j$,
with $\sum_i a_i=n$, let every table in $S$ have these margins and the same nontrivial cells $d$.
If $v=\sum_{ij}d_{ij}\le n$, the total collision weight is at most
$\prod_{ij} W(a_i,b_j,d_{ij})/(n)_v$ with $(n)_v=n!/(n-v)!$. Zero cells have weight one.
For $v>n$ the compatible table set is empty and the falling factorial $(n)_v$ is zero.
The quotient is then zero, so the bound still holds as $0\le0$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The finite cell weights and bounds for completions of a core are derived here. -/
public theorem overlap_core_product_bound {I J : Type*} [Fintype I] [Fintype J] (n : ℕ)
    (a : I → ℕ) (b : J → ℕ) (S : Finset (I × J → ℕ)) (d : I × J → ℕ)
    (ha : ∑ i, a i = n) (hr : ∀ t ∈ S, ∀ i, ∑ j, t (i, j) = a i)
    (hc : ∀ t ∈ S, ∀ j, ∑ i, t (i, j) = b j) (hd : ∀ t ∈ S, overlapCore t = d) :
    overlapTableMass n a b S ≤ (∏ z, (overlapBlockWeight (a z.1) (b z.2) (d z) : ℝ)) /
      n.descFactorial (∑ z, d z) := by
  apply (fixed_overlap_core_bound n a b S d ha hr hc hd).trans
  let D := (facts d : ℝ)
  let N := (n.descFactorial (∑ z, d z) : ℝ)
  let C := ((∏ z, overlapBlockWeight (a z.1) (b z.2) (d z)) : ℕ)
  have hh : (2 : ℝ) ^ score d * (falls a (rowSum d) : ℝ) * (falls b (colSum d) : ℝ) ≤ C * D := by
    dsimp only [C, D]; exact_mod_cast cell_prod a b d
  have hD : 0 < D := Nat.cast_pos.mpr (prod_pos fun _ _ => Nat.factorial_pos _)
  simp only [← Nat.cast_prod] at *
  exact (div_le_div_of_nonneg_right hh (mul_nonneg (Nat.cast_nonneg _) hD.le)).trans_eq
    (mul_div_mul_right (C : ℝ) N hD.ne')

end SimpleGraph.BoundedColoring
