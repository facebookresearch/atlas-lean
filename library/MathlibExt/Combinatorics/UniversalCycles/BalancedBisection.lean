/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.SigningScale
import MathlibExt.Combinatorics.UniversalCycles.TwinBulk
import Mathlib.Tactic.Linarith

/-!
# Balanced bisections controlling all prescribed local neighborhoods
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem counts {V : Type*} [DecidableEq V] {q : ℕ} (x : Fin q × Bool ↪ V)
    (b : Fin q → Bool) (D : Finset V) :
    let side := fun a : Fin q → Bool ↦ Finset.univ.image fun i ↦ x (i, a i)
    let weight := fun i ↦ (if x (i, true) ∈ D then (1 : ℝ) else 0) -
      (if x (i, false) ∈ D then (1 : ℝ) else 0)
    (∑ i, if b i then weight i else -weight i) =
      ((D ∩ side b).card : ℝ) - (D ∩ side (fun i ↦ !b i)).card := by
  classical
  intro side weight
  have count (a : Fin q → Bool) : ((D ∩ side a).card : ℝ) =
      ∑ i, if x (i, a i) ∈ D then 1 else 0 := by
    rw [Finset.sum_boole]
    have eq : D ∩ side a =
        (Finset.univ.filter fun i ↦ x (i, a i) ∈ D).image (fun i ↦ x (i, a i)) := by
      ext y
      constructor
      · intro h; obtain ⟨yd, ys⟩ := Finset.mem_inter.mp h
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ys
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, yd⟩, rfl⟩
      · intro h; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).2,
          Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
    rw [eq, Finset.card_image_of_injective _ (fun i j h ↦ congrArg Prod.fst (x.injective h))]
  rw [count, count, ← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl
  intro i _; cases b i <;> simp [weight, sub_eq_add_neg]

/-- **Host-dependent simultaneous balanced bisection.** Fix natural $c,h,s$ and
$\epsilon>0$. For some $M>0$ and every $m\ge M$, a population $B$ of at most $cm$ vertices
and a prescribed family of at most $hm^s$ subsets of $B$ have the following bisection.
The smaller half has exactly $\lfloor |B|/2\rfloor$ vertices. For each prescribed $D$ and
either half $H$, $|2|D\cap H|-|D||\le\epsilon(\sqrt{\sqrt m})^3+1$. The additive one
allows an odd population. All tests hold for the same cut, without a union bound over
nodes elsewhere in a tree. Independently flipping pairs suffices; the sampling law need
not be uniform over all balanced cuts.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: sampling vertex sets; balanced local concentration)][glockKuhnLoOsthus2023]. -/
public theorem local_balanced_bisection (c h s : ℕ) (ε : ℝ) (he : 0 < ε) : ∃ M : ℕ, 0 < M ∧
    ∀ m ≥ M, ∀ (V I : Type*) [DecidableEq V] [Fintype I] (B : Finset V) (D : I → Finset V),
      B.card ≤ c * m → Fintype.card I ≤ h * m ^ s → (∀ i, D i ⊆ B) →
      ∃ S ⊆ B, S.card = B.card / 2 ∧ ∀ (i : I) (z : Bool),
        |2 * (((D i ∩ (if z then S else B \ S)).card : ℕ) : ℝ) - (D i).card| ≤
          ε * (Real.sqrt (Real.sqrt m)) ^ 3 + 1 := by
  classical
  obtain ⟨M, pos, sign⟩ := polynomial_signing s c h ε he
  refine ⟨M, pos, ?_⟩
  intro m hm V I dv fi B D small tests sub
  let q := B.card / 2
  obtain ⟨x, image, rem⟩ := pair_exterior_vertices B
  let range := Finset.univ.image x
  let side := fun a : Fin q → Bool ↦ Finset.univ.image fun j ↦ x (j, a j)
  let w (i : I) (j : Fin q) := (if x (j, true) ∈ D i then (1 : ℝ) else 0) -
    (if x (j, false) ∈ D i then (1 : ℝ) else 0)
  have weights (i j) : |w i j| ≤ 1 := by dsimp only [w]; split_ifs <;> norm_num
  obtain ⟨b, discrepancy⟩ := sign m hm (Fin q) I (by
    rw [Fintype.card_fin]; exact (Nat.div_le_self ..).trans small) tests w weights
  let other := fun i ↦ !(b i)
  have put (a : Fin q → Bool) : side a ⊆ range := by
    intro v h; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have size (a : Fin q → Bool) : (side a).card = q := by
    dsimp only [side]
    rw [Finset.card_image_of_injective _ (fun i j h ↦ congrArg Prod.fst (x.injective h))]; simp [q]
  have dis : Disjoint (side b) (side other) := Finset.disjoint_left.mpr fun v h h' ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h; obtain ⟨j, _, eq⟩ := Finset.mem_image.mp h'
    have same := x.injective eq; have ji := congrArg Prod.fst same; change j = i at ji; subst j
    have bad := congrArg Prod.snd same; change (!b i) = b i at bad
    cases hb : b i <;> simp [hb] at bad
  have cover : range = side b ∪ side other := by
    apply Finset.Subset.antisymm _ (Finset.union_subset (put b) (put other))
    intro v hv; obtain ⟨⟨j,z⟩, _, rfl⟩ := Finset.mem_image.mp hv
    by_cases eq : z = b j
    · exact Finset.mem_union_left _ (eq.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · have right : z = other j := by dsimp only [other]; cases z <;> cases h : b j <;> simp_all
      exact Finset.mem_union_right _ (right.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
  refine ⟨side b, (put b).trans image, size b, fun i z ↦ ?_⟩
  have hits := discrepancy i
  change |∑ j, (if b j then w i j else -w i j)| < _ at hits
  rw [show (∑ j, if b j then w i j else -w i j) =
    ((D i ∩ side b).card : ℝ) - (D i ∩ side other).card from counts x b (D i)] at hits
  have partition : D i = (D i ∩ range) ∪ (D i \ range) := by ext; simp
  have lost : (D i \ range).card ≤ 1 :=
    (Finset.card_le_card (Finset.sdiff_subset_sdiff_left _ (sub i))).trans
    (by change (B \ Finset.univ.image x).card ≤ 1; rw [rem]; omega)
  have Dsum := congrArg Finset.card partition
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun v h h' ↦
    (Finset.mem_sdiff.mp h').2 (Finset.mem_inter.mp h).2), cover, Finset.inter_union_distrib_left,
    Finset.card_union_of_disjoint
      (dis.mono Finset.inter_subset_right Finset.inter_subset_right)] at Dsum
  have Dother : D i ∩ (B \ side b) = D i \ side b := by
    ext; simp only [Finset.mem_inter, Finset.mem_sdiff]; grind
  have complement := Finset.card_sdiff_add_card_inter (D i) (side b)
  have dl : ((D i).card : ℝ) =
      (D i ∩ side b).card + (D i ∩ side other).card + (D i \ range).card := by
    rw [cover]; exact_mod_cast Dsum
  have lo : ((D i \ range).card : ℝ) ≤ 1 := by exact_mod_cast lost
  have nn : (0 : ℝ) ≤ (D i \ range).card := Nat.cast_nonneg _
  have cp : ((D i \ side b).card : ℝ) + (D i ∩ side b).card = (D i).card := by
    exact_mod_cast complement
  cases z <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> try rw [Dother]
  all_goals apply abs_le.mpr; constructor <;> linarith [(abs_lt.mp hits).1, (abs_lt.mp hits).2]

end MathlibExt.Combinatorics.UniversalCycles
