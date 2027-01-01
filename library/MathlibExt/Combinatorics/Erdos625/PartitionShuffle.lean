/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Erdos625.CommonFactor
public import MathlibExt.Combinatorics.Erdos625.OverlapTable
import Mathlib.Tactic

namespace SimpleGraph.BoundedColoring

open Finset

variable {V : Type*} [DecidableEq V] {s : Finset V} {m : Multiset ℕ}

private abbrev F (s : Finset V) (m : Multiset ℕ) := s.profileFamilies m
private abbrev liftPerm (s : Finset V) (e : Equiv.Perm s) : Equiv.Perm V :=
  Equiv.Perm.ofSubtype (p := fun x => x ∈ s) e
private abbrev move (s : Finset V) (e : Equiv.Perm s) (P : Finset (Finset V)) :=
  (liftPerm s e).finsetCongr.finsetCongr P

private theorem member_move {e : Equiv.Perm s} {S : Finset V} {x : s} :
    (e x).val ∈ (liftPerm s e).finsetCongr S ↔ x.val ∈ S := by
  have he : liftPerm s e x.val = (e x).val := Equiv.Perm.ofSubtype_apply_of_mem e x.property
  rw [← he]; exact mem_map' (liftPerm s e).toEmbedding

private theorem preserved (P : F s m) (e : Equiv.Perm s) :
    move s e P.val ∈ s.profileFamilies m := by
  let f := (liftPerm s e).finsetCongr
  have hf (A : Finset V) : (f A).card = A.card := card_map _
  refine ⟨?_, ?_, ?_⟩
  · change ((P.val.val.map f).map card) = m
    rw [Multiset.map_map]; simpa only [Function.comp_def, hf] using P.property.1
  · intro B hB
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hB
    obtain ⟨hne, hs⟩ := P.property.2.1 A hA
    refine ⟨hne.map, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    change liftPerm s e y ∈ s
    rw [Equiv.Perm.ofSubtype_apply_of_mem e (hs hy)]; exact Subtype.property _
  · intro A hA B hB hne
    obtain ⟨S, hS, rfl⟩ := mem_map.mp hA
    obtain ⟨T, hT, rfl⟩ := mem_map.mp hB
    exact (Finset.disjoint_map _).mpr (P.property.2.2 hS hT (fun h => hne (congrArg f h)))

/-- **Action of a vertex permutation on a block family.** Extend a permutation of a finite
vertex set $s$ by the identity on every vertex outside $s$. Send each block $A$ of any finite
family to its image under this extended permutation. Blocks may overlap or contain vertices
outside $s$. This bijective relabeling preserves their sizes and size multiplicities.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The formula above defines the version used here. -/
@[expose] public def permuteBlocks (s : Finset V) (e : Equiv.Perm s) (P : Finset (Finset V)) :=
  (Equiv.Perm.ofSubtype (p := fun x => x ∈ s) e).finsetCongr.finsetCongr P

private def shuffled (s : Finset V) (e : Equiv.Perm s) (P : F s m) : F s m :=
  ⟨permuteBlocks s e P.val, preserved P e⟩

private theorem cover (hm : m.sum = s.card) (P : F s m) : P.val.biUnion id = s := by
  apply eq_of_subset_of_card_le (biUnion_subset.mpr fun B hB => (P.property.2.1 B hB).2)
  change s.card ≤ (P.val.biUnion id).card
  rw [card_biUnion P.property.2.2]
  exact ((congrArg Multiset.sum P.property.1).trans hm).ge

omit [DecidableEq V] in
private theorem choose_block (hm : m.sum = s.card) (P : F s m) (x : s) :
    ∃ A : P.val, x.val ∈ A.val := by
  classical
  obtain ⟨A, hA, hx⟩ := mem_biUnion.mp (show x.val ∈ P.val.biUnion id by rw [cover hm]; exact x.2)
  exact ⟨⟨A, hA⟩, hx⟩

private noncomputable abbrev owner (hm : m.sum = s.card) (P : F s m) (x : s) :=
  (choose_block hm P x).choose
omit [DecidableEq V] in
private theorem eq_owner {P : F s m} (p : s → P.val) (h : ∀ x, x.val ∈ (p x).val)
    {x : s} {A : P.val} : p x = A ↔ x.val ∈ A.val := by
  classical
  refine ⟨fun e => e ▸ h x, fun hx => ?_⟩
  apply Subtype.ext; by_contra hn
  exact Finset.disjoint_left.mp (P.property.2.2 (p x).2 A.2 hn) (h x) hx

private def blockFiber (P : F s m) (p : s → P.val) (hp : ∀ x, x.val ∈ (p x).val) (A : P.val) :
    {x // p x = A} ≃ A.val where
  toFun x := ⟨x.val.val, (eq_owner (P := P) p hp).mp x.property⟩
  invFun y := ⟨⟨y.val, (P.property.2.1 A.val A.property).2 y.property⟩,
    (eq_owner (P := P) p hp).mpr y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

section

omit [DecidableEq V]

/-- **Multiplicity of a block size.** If $P$ is an unordered family of profile $m$, then the
number of its blocks of cardinality $u$ is the multiplicity of $u$ in $m$, whether or not $P$
covers the ambient vertex set.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§2.1, Lemma 2.2 and the unordered count following it)][heckelPanagiotou2024],
for the ordinary profile count.
The finite permutation and table formulas used here retain the multiplicities of block sizes. -/
public theorem profile_block_multiplicity (P : s.profileFamilies m) (u : ℕ) :
    Nat.card {B : P.val // B.val.card = u} = m.count u := by
  classical
  let T := P.val.filter (fun B => u = B.card)
  let e : {B : P.val // B.val.card = u} ≃ T :=
    { toFun := fun B => ⟨B.val.val, mem_filter.mpr ⟨B.val.property, B.property.symm⟩⟩
      invFun := fun B => ⟨⟨B.val, (mem_filter.mp B.property).1⟩, (mem_filter.mp B.property).2.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, ← P.property.1,
    Multiset.count_map]; rfl

private theorem match_blocks (P Q : F s m) :
    ∃ e : P.val ≃ Q.val, ∀ B, (e B).val.card = B.val.card := by
  let f (B : P.val) := B.val.card
  let g (B : Q.val) := B.val.card
  have h (u : ℕ) := (profile_block_multiplicity P u).trans (profile_block_multiplicity Q u).symm
  let piece (u : ℕ) := (Finite.card_eq.mp (h u)).some
  exact ⟨Equiv.ofFiberEquiv (f := f) (g := g) piece, Equiv.ofFiberEquiv_map piece⟩

private theorem realize_labels (hm : m.sum = s.card) (P Q : F s m) :
    ∃ (k : P.val ≃ Q.val) (e : Equiv.Perm s), (∀ B, (k B).val.card = B.val.card) ∧
      ∀ x, owner hm Q (e x) = k (owner hm P x) := by
  obtain ⟨k, hk⟩ := match_blocks P Q
  let p := owner hm P
  let q := owner hm Q
  have hp (x : s) : x.val ∈ (p x).val := (choose_block hm P x).choose_spec
  have hq (x : s) : x.val ∈ (q x).val := (choose_block hm Q x).choose_spec
  have same (C : Q.val) : Nat.card {x // k (p x) = C} = Nat.card {y // q y = C} := by
    let z := Equiv.subtypeEquivRight (fun x : s => (k.eq_symm_apply (y := p x) (x := C)).symm)
    calc
      _ = Nat.card {x // p x = k.symm C} := Nat.card_congr z
      _ = (k.symm C).val.card := by
        rw [Nat.card_congr (blockFiber P p hp (k.symm C)), Nat.card_eq_fintype_card,
          Fintype.card_coe]
      _ = C.val.card := by simpa only [Equiv.apply_symm_apply] using (hk (k.symm C)).symm
      _ = _ := by
        rw [Nat.card_congr (blockFiber Q q hq C), Nat.card_eq_fintype_card, Fintype.card_coe]
  let f (C : Q.val) := (Finite.card_eq.mp (same C)).some
  exact ⟨k, Equiv.ofFiberEquiv f, hk, Equiv.ofFiberEquiv_map f⟩

end

private theorem orbit (hm : m.sum = s.card) (P Q : F s m) :
    ∃ e : Equiv.Perm s, shuffled s e P = Q := by
  obtain ⟨k, e, hk, he⟩ := realize_labels hm P Q
  let f := (liftPerm s e).finsetCongr
  have hB (A : P.val) : f A.val = (k A).val := by
    apply eq_of_subset_of_card_le _ (by rw [hk]; exact (card_map _).ge)
    intro v hv
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hv
    let x : s := ⟨y, (P.property.2.1 A.val A.property).2 hy⟩
    have ha : owner hm P x = A :=
      (eq_owner (owner hm P) (fun z => (choose_block hm P z).choose_spec)).mpr hy
    have hq := (choose_block hm Q (e x)).choose_spec
    change (e x).val ∈ (owner hm Q (e x)).val at hq
    rw [he, ha] at hq
    change liftPerm s e y ∈ _
    rw [Equiv.Perm.ofSubtype_apply_of_mem e x.property]; exact hq
  refine ⟨e, Subtype.ext ?_⟩
  apply eq_of_subset_of_card_le
  · intro B hB'
    obtain ⟨A, hA, rfl⟩ := mem_map.mp hB'
    exact hB ⟨A,hA⟩ ▸ (k ⟨A,hA⟩).property
  · change Q.val.card ≤ (P.val.map f.toEmbedding).card
    rw [card_map]
    simpa only [Fintype.card_coe] using (Fintype.card_congr k).ge

private theorem shuffle_mul (P : F s m) (g h : Equiv.Perm s) :
    shuffled s (g * h) P = shuffled s g (shuffled s h P) := by
  apply Subtype.ext
  change (liftPerm s (g * h)).finsetCongr.finsetCongr P.val = _
  have he : liftPerm s (g * h) = (liftPerm s h).trans (liftPerm s g) :=
    Equiv.Perm.ofSubtype.map_mul g h
  rw [he, ← Equiv.finsetCongr_trans, ← Equiv.finsetCongr_trans]; rfl

private theorem move_fibers (hm : m.sum = s.card) (P A B : F s m) :
    Nat.card {e : Equiv.Perm s // shuffled s e P = A} =
      Nat.card {e : Equiv.Perm s // shuffled s e P = B} := by
  obtain ⟨g, hg⟩ := orbit hm A B
  apply Nat.card_congr ((Equiv.mulLeft g).subtypeEquiv ?_)
  intro e
  change shuffled s e P = A ↔ shuffled s (g * e) P = B
  rw [shuffle_mul, ← hg]
  constructor
  · exact congrArg (shuffled s g)
  · intro hh; apply Subtype.ext
    exact (liftPerm s g).finsetCongr.finsetCongr.injective (congrArg Subtype.val hh)

private theorem sum_by_fibers {A B : Type*} [Fintype A] [Fintype B] (f : A → B) (C : ℕ)
    (h : ∀ b, Nat.card {a // f a = b} = C) (w : B → ℝ) :
    (∑ a, w (f a)) = C * ∑ b, w b := by
  classical
  rw [← Fintype.sum_fiberwise f (fun a => w (f a)), mul_sum]
  apply sum_congr rfl; intro b hb
  have he (a : {a // f a = b}) : w (f a.val) = w b := congrArg w a.property
  simp only [he, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card, h]

open scoped Classical in
/-- **Uniform shuffling of an unordered partition.** If the block sizes sum to $|s|$, a uniform
permutation of $s$ sends a fixed unordered partition of that profile to a uniform partition of
the same profile. Thus the average of any real weight over its shuffled copies equals the average
over the actual unordered partitions, even when several blocks have the same size.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The finite permutation and table formulas used here retain the multiplicities of block sizes. -/
public theorem uniform_profile_shuffle [Fintype V] {s : Finset V} {m : Multiset ℕ}
    (hm : m.sum = s.card) (P : s.profileFamilies m) (w : Finset (Finset V) → ℝ) :
    (∑ e : Equiv.Perm s, w (permuteBlocks s e P.val)) / Nat.card (Equiv.Perm s) =
      (∑ Q : s.profileFamilies m, w Q.val) / Nat.card (s.profileFamilies m) := by
  classical
  let f (e : Equiv.Perm s) := shuffled s e P
  let C := Nat.card {e : Equiv.Perm s // f e = P}
  have hc (Q : F s m) : Nat.card {e : Equiv.Perm s // f e = Q} = C := move_fibers hm P Q P
  have h1 := sum_by_fibers f C hc (fun Q => w Q.val)
  have h0 := sum_by_fibers f C hc (fun _ => 1)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card] at h0
  have hf : Nonempty (F s m) := ⟨P⟩
  have hp : (0 : ℝ) < Nat.card (Equiv.Perm s) := Nat.cast_pos.mpr Nat.card_pos
  have hq : (0 : ℝ) < Nat.card (F s m) := Nat.cast_pos.mpr Nat.card_pos
  apply (div_eq_div_iff hp.ne' hq.ne').mpr
  change (∑ e, w (f e).val) * _ = _
  rw [h1, h0]; ring

private theorem cell_formula (P Q : F s m) (p : s → P.val) (q : s → Q.val)
    (hp : ∀ x, x.val ∈ (p x).val) (hq : ∀ x, x.val ∈ (q x).val)
    (e : Equiv.Perm s) (z : P.val × Q.val) :
    bijectionOverlapTable p q e z = (z.1.val ∩ (liftPerm s e.symm).finsetCongr z.2.val).card := by
  let S := z.1.val ∩ (liftPerm s e.symm).finsetCongr z.2.val
  have iffmem (x : s) : (p x, q (e x)) = z ↔ x.val ∈ S := by
    rw [Prod.ext_iff]; change p x = z.1 ∧ q (e x) = z.2 ↔ _
    rw [eq_owner (P := P) p hp, eq_owner (P := Q) q hq, mem_inter]
    apply and_congr_right; intro hx
    simpa only [Equiv.symm_apply_apply] using
      (member_move (S := z.2.val) (e := e.symm) (x := e x)).symm
  let dec : {x : s // (p x, q (e x)) = z} ≃ S :=
    { toFun := fun x => ⟨x.val.val, (iffmem _).mp x.property⟩
      invFun := fun y => ⟨⟨y.val, (P.property.2.1 z.1.val z.1.property).2
        (mem_inter.mp y.property).1⟩, (iffmem _).mpr y.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [bijectionOverlapTable, ← Fintype.card_subtype, Fintype.card_congr dec, Fintype.card_coe]

private theorem collision_table (P Q : F s m) (p : s → P.val) (q : s → Q.val)
    (hp : ∀ x, x.val ∈ (p x).val) (hq : ∀ x, x.val ∈ (q x).val) (e : Equiv.Perm s) :
    jointPairCount P.val (permuteBlocks s e.symm Q.val) =
      ∑ z, (bijectionOverlapTable p q e z).choose 2 := by
  simp_rw [cell_formula P Q p q hp hq]
  rw [Fintype.sum_prod_type]
  change (∑ A ∈ P.val, ∑ B ∈ Q.val.map (liftPerm s e.symm).finsetCongr.toEmbedding,
    (A ∩ B).card.choose 2) = _
  simp only [sum_map]
  let f (A B : Finset V) := (A ∩ (liftPerm s e.symm).finsetCongr B).card.choose 2
  change (∑ A ∈ P.val, ∑ B ∈ Q.val, f A B) = ∑ A : P.val, ∑ B : Q.val, f A.val B.val
  rw [← sum_coe_sort P.val (fun A => ∑ B ∈ Q.val, f A B)]
  exact sum_congr rfl fun A _ => (sum_coe_sort Q.val (f A.val)).symm

/-- **Collision weight of a collection of intersection tables.** For row sizes $a_i$, column
sizes $b_j$, total size $s$ and a finite collection $S$ of integer matrices, put
$\sum_{t\in S}2^{\sum_{i,j}\binom{t_{ij}}2}\prod_i a_i!\prod_j b_j!/(s!\prod_{i,j}t_{ij}!)$.
For tables with these margins this is their contribution to the collision moment of a uniform
matching of two labeled vertex sets. No truncation of the collision exponent is made.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The formula above defines the version used here. -/
@[expose] public noncomputable def overlapTableMass {I J : Type*} [Fintype I] [Fintype J]
    (s : ℕ) (a : I → ℕ) (b : J → ℕ) (S : Finset (I × J → ℕ)) : ℝ :=
  ∑ t ∈ S, (2 : ℝ) ^ (∑ z, (t z).choose 2) * (∏ i, ((a i).factorial : ℝ)) *
    (∏ j, ((b j).factorial : ℝ)) / ((s.factorial : ℝ) * ∏ z, ((t z).factorial : ℝ))

private noncomputable abbrev W (t : Finset (Finset V)) (R : Finset (Finset V) → Prop)
    (Q : Finset (Finset V)) : ℝ := by
  classical exact if R Q then (2 : ℝ) ^ jointPairCount t Q else 0
private abbrev sz {P : Finset (Finset V)} (A : P) := A.val.card
private abbrev covers (s : Finset V) {m : Multiset ℕ} (P Q : F s m)
    (R : Finset (Finset V) → Prop) (S : Finset (P.val × Q.val → ℕ)) :=
  ∀ B : F s m, R B.val → ∀ k : Q.val ≃ B.val, (∀ C, sz (k C) = sz C) →
    (fun z : P.val × Q.val => (z.1.val ∩ (k z.2).val).card) ∈ S

open scoped Classical in
private theorem row_bound [Fintype V] (hm : m.sum = s.card) (P Q : F s m)
    (R : Finset (Finset V) → Prop) (S : Finset (P.val × Q.val → ℕ))
    (hr : ∀ t ∈ S, ∀ i, ∑ j, t (i, j) = sz i) (hc : ∀ t ∈ S, ∀ j, ∑ i, t (i, j) = sz j)
    (hcover : covers s P Q R S) : (∑ B : F s m, W P.val R B.val) / Nat.card (F s m) ≤
      overlapTableMass s.card sz sz S := by
  classical
  let p := owner hm P
  let q := owner hm Q
  have hp (x : s) : x.val ∈ (p x).val := (choose_block hm P x).choose_spec
  have hq (x : s) : x.val ∈ (q x).val := (choose_block hm Q x).choose_spec
  let t := bijectionOverlapTable p q
  let w (v : P.val × Q.val → ℕ) := (2 : ℝ) ^ ∑ z, (v z).choose 2
  have good (e : Equiv.Perm s) (h : R (permuteBlocks s e.symm Q.val)) : t e ∈ S := by
    let k := Finset.equivMap (liftPerm s e.symm).finsetCongr.toEmbedding Q.val
    have hS := hcover (shuffled s e.symm Q) h k (fun C => card_map _)
    have he : t e = _ := funext (cell_formula P Q p q hp hq e)
    rw [he]; exact hS
  have point (e : Equiv.Perm s) : W P.val R (permuteBlocks s e.symm Q.val) ≤
      if t e ∈ S then w (t e) else 0 := by
    by_cases h : R (permuteBlocks s e.symm Q.val)
    · simp only [W, h, ite_true, good e h, w, t, collision_table P Q p q hp hq, le_refl]
    · simp only [W, h, ite_false]; split_ifs <;> positivity
  have hsize (B : F s m) (v : s → B.val) (hv : ∀ x, x.val ∈ (v x).val) (C : B.val) :
      Nat.card {x // v x = C} = sz C := by
    rw [Nat.card_congr (blockFiber B v hv C), Nat.card_eq_fintype_card, Fintype.card_coe]
  have mass := weighted_overlap_table_sum p q S w
    (fun v hv i => (hr v hv i).trans (hsize P p hp i).symm)
    (fun v hv j => (hc v hv j).trans (hsize Q q hq j).symm)
  simp_rw [hsize P p hp, hsize Q q hq] at mass
  rw [Nat.card_eq_fintype_card (α := ↥s), Fintype.card_coe] at mass
  rw [← uniform_profile_shuffle hm Q (W P.val R)]
  let f (e : Equiv.Perm s) := W P.val R (permuteBlocks s e Q.val)
  have hinv : (∑ e : Equiv.Perm s, f e.symm) = ∑ e, f e :=
    Equiv.sum_comp (Equiv.inv (Equiv.Perm s)) f
  change (∑ e, f e) / _ ≤ _
  rw [← hinv]
  have hs : (∑ e : Equiv.Perm s, f e.symm) ≤
      ∑ e : Equiv.Perm s, if t e ∈ S then w (t e) else 0 := sum_le_sum fun e _ => point e
  apply (div_le_div_of_nonneg_right hs (Nat.cast_nonneg (Equiv.Perm s |> Nat.card))).trans_eq
  exact mass

open scoped Classical in
/-- **Table bound for actual residual partitions.** Let $Q$ be a fixed partition of a finite
set $s$ of profile $m$, and $R$ a relation on pairs of block families. For every partition $P$
of profile $m$, let $S_P$ be a finite collection of tables indexed by $P\times Q$, with row and
column sums the corresponding block sizes. Suppose that whenever $R(P,B)$ holds, the table
$(|A\cap k(C)|)_{A\in P,C\in Q}$ lies in $S_P$ for every size-preserving bijection $k:Q\to B$.
Then the residual average of $1_R2^g$ is at most the average over unordered $P$ of the collision
weight of $S_P$. The table weights contain the full factor $2^{\sum_{A,C}\binom{t_{AC}}2}$.

Source: [A. Heckel and K. Panagiotou, *Colouring random graphs: Tame colourings*
(§6.2.1, Definition 6.6 and Lemma 6.7)][heckelPanagiotou2024],
for size-indexed intersections of ordinary partitions.
The finite permutation and table formulas used here retain the multiplicities of block sizes. -/
public theorem residual_pair_weight_le_tables [Fintype V] {s : Finset V} {m : Multiset ℕ}
    (hm : m.sum = s.card) (Q : s.profileFamilies m)
    (R : Finset (Finset V) → Finset (Finset V) → Prop)
    (S : (P : s.profileFamilies m) → Finset (P.val × Q.val → ℕ))
    (hr : ∀ P, ∀ t ∈ S P, ∀ A, ∑ B, t (A, B) = A.val.card)
    (hc : ∀ P, ∀ t ∈ S P, ∀ B, ∑ A, t (A, B) = B.val.card)
    (hcover : ∀ P B : s.profileFamilies m, R P.val B.val → ∀ k : Q.val ≃ B.val,
      (∀ C, (k C).val.card = C.val.card) →
      (fun z : P.val × Q.val => (z.1.val ∩ (k z.2).val).card) ∈ S P) :
    residualPairWeight s m R ≤ (∑ P : s.profileFamilies m, overlapTableMass s.card
      (fun A : P.val => A.val.card) (fun B : Q.val => B.val.card) (S P)) /
        Nat.card (s.profileFamilies m) := by
  classical
  let N := (Nat.card (F s m) : ℝ)
  have split : residualPairWeight s m R =
      (∑ P : F s m, (∑ B : F s m, W P.val (R P.val) B.val) / N) / N := by
    change (∑ t : F s m × F s m, W t.1.val (R t.1.val) t.2.val) / N ^ 2 = _
    rw [Fintype.sum_prod_type, ← sum_div, div_div, sq]
  rw [split]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun P _ => row_bound hm P Q (R P.val) (S P) (hr P) (hc P) (hcover P)

end SimpleGraph.BoundedColoring
