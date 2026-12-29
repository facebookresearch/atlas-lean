/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.CyclicProducts.Internal.Streams
import CSLibExt.Complexity.Algebraic.DualMatrixMultiplicationBoundsLeGallUrrutia2018Lower
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Algebra.Field.ZMod

/-!
# Selection on a stage of the stream

A rejected competitor can delete a whole label or just one of its coordinates.
A first-moment estimate for each fixed label permits the latter kind of conflict
to be averaged over all coordinates in that label.
-/

set_option autoImplicit false

namespace Cslib.Complexity.Algebraic.CyclicProducts.Internal

open Finset DualMatrixMultiplicationBoundsWanted

noncomputable section
section Selection

open LeGallUrrutia

variable {n d M : ℕ}

private def live [Fact M.Prime] (B : Finset (ZMod M)) (x : Tri n) : Finset (Seed n M) :=
  univ.filter fun w => hX w x.1 ∈ B ∧ hY w x.2.1 = hX w x.1

private def Blocks (w : Seed n M) (x : Tri n) (L : Finset (Tri n)) : Prop :=
  ∃ y ∈ L, hX w y.1 = hX w x.1 ∧ hY w y.2.1 = hX w x.1

open scoped Classical in
private theorem conflicts [Fact M.Prime] (B : Finset (ZMod M)) (hd : d < M) (x : Tri n)
    (hx : Valid d x) (L : Finset (Tri n)) (hL : ∀ y ∈ L, y ≠ x ∧ Valid d y) :
    #{w ∈ live B x | Blocks w x L} * M ≤ L.card * (B.card * M ^ n) := by
  let bad (y : Tri n) := (live B x).filter fun w =>
    hX w y.1 = hX w x.1 ∧ hY w y.2.1 = hX w x.1
  have sub : {w ∈ live B x | Blocks w x L} ⊆ L.biUnion bad := by
    intro w hw
    obtain ⟨hw, y, hy, he⟩ := mem_filter.mp hw
    exact mem_biUnion.mpr ⟨y, hy, mem_filter.mpr ⟨hw, he⟩⟩
  have bounds (a : Tri n) (ha : Valid d a) : ∀ i, a.1 i < M ∧ a.2.1 i < M := by
    intro i
    have := ha i
    omega
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [sum_mul, ← sum_const_nat (s := L) (f := fun _ => B.card * M ^ n) (fun _ _ => rfl)]
  apply sum_le_sum
  intro y hy
  obtain ⟨hne, hv⟩ := hL y hy
  have ne : x.1 ≠ y.1 ∨ x.2.1 ≠ y.2.1 := by
    by_contra! h
    apply hne
    refine Prod.ext h.1.symm (Prod.ext h.2.symm (funext fun i => ?_))
    have e := hx i
    rw [h.1, h.2] at e
    have := hv i
    omega
  have heq : bad y = univ.filter (fun w : Seed n M => hX w x.1 ∈ B ∧ hY w x.2.1 = hX w x.1 ∧
      hX w y.1 = hX w x.1 ∧ hY w y.2.1 = hX w x.1) := by
    ext w
    simp [bad, live, and_assoc]
  rw [heq]
  exact count_conflict B (bounds x hx) (bounds y hv) ne

private theorem swap_count {A C : Type} (S : Finset A) (T : Finset C) (P : A → C → Prop)
    [∀ a c, Decidable (P a c)] :
    (∑ a ∈ S, #{c ∈ T | P a c}) = ∑ c ∈ T, #{a ∈ S | P a c} := by
  simp_rw [card_eq_sum_ones (filter _ T), card_eq_sum_ones (filter _ S), sum_filter]
  exact sum_comm

open scoped Classical in
private theorem enough_seeds [Fact M.Prime] (B : Finset (ZMod M)) (hd : d < M)
    {P : Type} [Fintype P] [Nonempty P] (x : Tri n) (hx : Valid d x)
    (L : P → Finset (Tri n)) (hL : ∀ p, ∀ y ∈ L p, y ≠ x ∧ Valid d y) (b : ℕ)
    (hdeg : 2 * b * (∑ p, (L p).card) ≤ Fintype.card P * M) :
    B.card * M ^ n ≤ 2 * #{w ∈ live B x | b * #{p | Blocks w x (L p)} ≤ Fintype.card P} := by
  let total := Fintype.card P
  let holes (w : Seed n M) := #{p | Blocks w x (L p)}
  let good := (live B x).filter fun w => b * holes w ≤ total
  have lower : B.card * M ^ n ≤ (live B x).card := count_kept_hash B x.1 x.2.1
  have cap : (∑ w ∈ live B x, holes w) * M ≤ (∑ p, (L p).card) * (B.card * M ^ n) := by
    unfold holes
    rw [swap_count, sum_mul, sum_mul]
    exact sum_le_sum fun p _ => conflicts B hd x hx _ (hL p)
  have mass : 2 * b * (∑ w ∈ live B x, holes w) ≤ total * (live B x).card := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.Prime.pos (Fact.out : M.Prime))
    rw [mul_assoc]
    refine (Nat.mul_le_mul_left _ cap).trans ?_
    rw [← mul_assoc]
    exact (Nat.mul_le_mul hdeg lower).trans (by dsimp [total]; rw [mul_right_comm])
  have bound : (live B x).card * total ≤ good.card * total + b * ∑ w ∈ live B x, holes w := by
    rw [← sum_const_nat (s := live B x) (f := fun _ => total) (fun _ _ => rfl),
      ← sum_const_nat (s := good) (f := fun _ => total) (fun _ _ => rfl)]
    unfold good
    rw [sum_filter, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun w _ => by split <;> omega
  change B.card * M ^ n ≤ 2 * good.card
  apply lower.trans
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := P))
  change (live B x).card * total ≤ 2 * good.card * total
  rw [mul_assoc]
  rw [mul_assoc, mul_comm total] at mass
  omega

open scoped Classical in
private theorem selection [Fact M.Prime] (B : Finset (ZMod M)) (hd : d < M)
    {P : Type} [Fintype P] [Nonempty P] (E : Finset (Tri n)) (hE : ∀ x ∈ E, Valid d x)
    (L : Tri n → P → Finset (Tri n)) (hL : ∀ x ∈ E, ∀ p, ∀ y ∈ L x p, y ≠ x ∧ Valid d y)
    (b : ℕ) (hdeg : ∀ x ∈ E, 2 * b * (∑ p, (L x p).card) ≤ Fintype.card P * M) :
    ∃ (w : Seed n M) (D : Finset (Tri n)), D ⊆ E ∧ E.card * B.card ≤ 2 * M ^ 2 * D.card ∧
      ∀ x ∈ D, w ∈ live B x ∧ b * #{p | Blocks w x (L x p)} ≤ Fintype.card P := by
  let ok (x : Tri n) (w : Seed n M) := w ∈ live B x ∧
    b * #{p | Blocks w x (L x p)} ≤ Fintype.card P
  have count : E.card * (B.card * M ^ n) ≤ 2 * ∑ w, #{x ∈ E | ok x w} := by
    rw [← swap_count, mul_sum,
      ← sum_const_nat (s := E) (f := fun _ => B.card * M ^ n) (fun _ _ => rfl)]
    refine sum_le_sum fun x hx => ?_
    refine (enough_seeds B hd x (hE x hx) (L x) (hL x hx) b (hdeg x hx)).trans ?_
    exact Nat.mul_le_mul_left _ (card_le_card fun w hw => mem_filter.mpr ⟨mem_univ _,
      mem_filter.mp hw⟩)
  have avg : (∑ _ : Seed n M, E.card * B.card) ≤ ∑ w : Seed n M, 2 * M ^ 2 * #{x ∈ E | ok x w} := by
    rw [sum_const, card_univ, smul_eq_mul, ← mul_sum]
    have c : Fintype.card (Seed n M) = M ^ n * M ^ 2 := by simp [Seed, ZMod.card, sq]
    rw [c]
    convert Nat.mul_le_mul_left (M ^ 2) count using 1 <;> ring
  obtain ⟨w, _, hw⟩ := exists_le_of_sum_le univ_nonempty avg
  exact ⟨w, _, filter_subset _ E, hw, fun x hx => (mem_filter.mp hx).2⟩

private theorem equal_colours [Fact M.Prime] (B : Finset (ZMod M))
    (hB : ThreeAPFree (B : Set (ZMod M))) {x y z : Tri n} {w : Seed n M}
    (hx : w ∈ live B x) (hy : w ∈ live B y) (hz : w ∈ live B z)
    (hv : Valid d z) (h : Valid d (x.1, y.2.1, z.2.2)) :
    hX w x.1 = hX w y.1 ∧ hX w x.1 = hX w z.1 := by
  obtain ⟨bx, _⟩ := (mem_filter.mp hx).2
  obtain ⟨by', ey⟩ := (mem_filter.mp hy).2
  obtain ⟨bz, ez⟩ := (mem_filter.mp hz).2
  have line := valid_sum w h hv rfl
  dsimp only at line
  rw [ey, ez] at line
  have e := hB (mem_coe.mpr bx) (mem_coe.mpr bz) (mem_coe.mpr by') line
  rw [e] at line
  exact ⟨e.trans (add_left_cancel line).symm, e⟩

variable {W : Stage} {t a b c : ℕ}

-- All labels below a coarse triple are read from the same three arrays. The two
-- tests on individual faces may exclude different competitors at different points.
private structure Family (n d : ℕ) (W : Stage) (t a b c : ℕ) where
  targets : Finset (Tri n)
  X : Tri n → Face t a b → W.X
  Y : Tri n → Face t b c → W.Y
  Z : Tri n → Face t c a → W.Z
  U : Tri n → Set (Face t b c)
  V : Tri n → Set (Face t c a)
  left : Tri n → Finset (Tri n)
  middle : Tri n → Face t b c → Finset (Tri n)
  right : Tri n → Face t c a → Finset (Tri n)
  valid : ∀ i ∈ targets, Valid d i
  localRead : ∀ i ∈ targets, W.Reads (X i) (Y i) (Z i) (U i) (V i)
  cross : ∀ i ∈ targets, ∀ j ∈ targets, ∀ k ∈ targets,
    ∀ x y z, y ∈ U j → z ∈ V k → W.rel (X i x) (Y j y) (Z k z) →
    Valid d (i.1, j.2.1, k.2.2) ∧
    ((i.1, j.2.1, k.2.2) ∈ left i ∨ i ∈ middle j y ∨ i ∈ right k z ∨ (i = j ∧ j = k))

private def Family.obstacle (f : Family n d W t a b c) (i : Tri n) (p : Point t a b c) :=
  f.left i ∪ (f.middle i (mid p) ∪ f.right i (last p))

private def Family.keepY (f : Family n d W t a b c) (w : Seed n M) (i : Tri n) :
    Set (Face t b c) := {y | y ∈ f.U i ∧ ¬Blocks w i (f.middle i y)}

private def Family.keepZ (f : Family n d W t a b c) (w : Seed n M) (i : Tri n) :
    Set (Face t c a) := {z | z ∈ f.V i ∧ ¬Blocks w i (f.right i z)}

private theorem Family.separate (f : Family n d W t a b c) [Fact M.Prime]
    {B : Finset (ZMod M)} (hB : ThreeAPFree (B : Set (ZMod M))) {w : Seed n M}
    {i j k : Tri n} (hi : i ∈ f.targets) (hj : j ∈ f.targets) (hk : k ∈ f.targets)
    (wi : w ∈ live B i) (wj : w ∈ live B j) (wk : w ∈ live B k)
    (hleft : ¬Blocks w i (f.left i)) (x : Face t a b) {y : Face t b c} {z : Face t c a}
    (hy : y ∈ f.keepY w j) (hz : z ∈ f.keepZ w k) :
    W.rel (f.X i x) (f.Y j y) (f.Z k z) ↔ i = j ∧ j = k ∧ Triangle x y z := by
  constructor
  · intro e
    obtain ⟨hv, choices⟩ := f.cross i hi j hj k hk x y z hy.1 hz.1 e
    obtain ⟨cij, cik⟩ := equal_colours B hB wi wj wk (f.valid k hk) hv
    have ei := (mem_filter.mp wi).2.2
    have ej := (mem_filter.mp wj).2.2
    rcases choices with hl | hm | hr | ⟨rfl, rfl⟩
    · exact (hleft ⟨_, hl, rfl, ej.trans cij.symm⟩).elim
    · exact (hy.2 ⟨_, hm, cij, ei.trans cij⟩).elim
    · exact (hz.2 ⟨_, hr, cik, ei.trans cik⟩).elim
    · exact ⟨rfl, rfl, (f.localRead _ hi x y z hy.1 hz.1).mp e⟩
  · rintro ⟨rfl, rfl, he⟩
    exact (f.localRead _ hi x y z hy.1 hz.1).mpr he

private def expand {I : Type} [Fintype I] (i : I) (x : Face t a b) :
    Face (Fintype.card I * t) a b := (finProdFinEquiv (Fintype.equivFin I i, x.1), x.2)

private def flattenFace (I : Type) [Fintype I] (t a b : ℕ) :
    (I × Face t a b) ≃ Face (Fintype.card I * t) a b :=
  (Equiv.prodAssoc I (Fin t) (Fin a × Fin b)).symm.trans
    (Equiv.prodCongr ((Equiv.prodCongr (Fintype.equivFin I) (Equiv.refl _)).trans finProdFinEquiv)
      (Equiv.refl _))

private theorem expand_triangle {I : Type} [Fintype I] (i j k : I) (x : Face t a b)
    (y : Face t b c) (z : Face t c a) :
    Triangle (expand i x) (expand j y) (expand k z) ↔ i = j ∧ j = k ∧ Triangle x y z := by
  simp only [Triangle, expand, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  tauto

private theorem join_faces {I : Type} [Fintype I]
    {X : I → Face t a b → W.X} {Y : I → Face t b c → W.Y} {Z : I → Face t c a → W.Z}
    {U : I → Set (Face t b c)} {V : I → Set (Face t c a)}
    (h : ∀ i j k, ∀ x y z, y ∈ U j → z ∈ V k →
      (W.rel (X i x) (Y j y) (Z k z) ↔ i = j ∧ j = k ∧ Triangle x y z)) :
    ∃ (L : Face (Fintype.card I * t) a b → W.X) (Y' : Face (Fintype.card I * t) b c → W.Y)
      (D : Face (Fintype.card I * t) c a → W.Z) (U' : Set (Face (Fintype.card I * t) b c))
      (V' : Set (Face (Fintype.card I * t) c a)),
      W.Reads L Y' D U' V' ∧ gaps U' V' = ∑ i, gaps (U i) (V i) := by
  classical
  let ex := flattenFace I t a b
  let ey := flattenFace I t b c
  let ez := flattenFace I t c a
  let U' : Set (Face (Fintype.card I * t) b c) := {y | (ey.symm y).2 ∈ U (ey.symm y).1}
  let V' : Set (Face (Fintype.card I * t) c a) := {z | (ez.symm z).2 ∈ V (ez.symm z).1}
  refine ⟨Function.uncurry X ∘ ex.symm, Function.uncurry Y ∘ ey.symm,
    Function.uncurry Z ∘ ez.symm, U', V', ?_, ?_⟩
  · intro x y z
    obtain ⟨⟨i, x⟩, rfl⟩ := ex.surjective x
    obtain ⟨⟨j, y⟩, rfl⟩ := ey.surjective y
    obtain ⟨⟨k, z⟩, rfl⟩ := ez.surjective z
    simp only [U', V', Set.mem_ofPred_eq, Function.comp_apply, Equiv.symm_apply_apply,
      Function.uncurry_apply_pair]
    intro hy hz
    exact (h i j k x y z hy hz).trans (expand_triangle i j k x y z).symm
  · let e : (I × Point t a b c) ≃ Point (Fintype.card I * t) a b c :=
      (Equiv.prodAssoc I (Fin t) (Fin a × Fin b × Fin c)).symm.trans
        (Equiv.prodCongr
          ((Equiv.prodCongr (Fintype.equivFin I) (Equiv.refl _)).trans finProdFinEquiv)
          (Equiv.refl _))
    have ey' (i : I) (p : Point t a b c) : mid (e (i, p)) = ey (i, mid p) := rfl
    have ez' (i : I) (p : Point t a b c) : last (e (i, p)) = ez (i, last p) := rfl
    unfold gaps
    simp_rw [card_eq_sum_ones (filter _ _), sum_filter]
    rw [← e.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => ?_
    change (if mid (e (i, p)) ∉ U' ∨ last (e (i, p)) ∉ V' then (1 : ℕ) else 0) = _
    rw [ey', ez']
    simp [U', V', mid, last]

open scoped Classical in
private theorem Family.loss_estimate (f : Family n d W t a b c) (w : Seed n M) (i : Tri n) :
    gaps (f.keepY w i) (f.keepZ w i) ≤ gaps (f.U i) (f.V i) +
      #{p | Blocks w i (f.obstacle i p)} := by
  unfold gaps
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro p hp
  rcases mem_filter.mp hp with ⟨_, h⟩
  rw [mem_union, mem_filter, mem_filter]
  by_cases hbad : mid p ∉ f.U i ∨ last p ∉ f.V i
  · exact Or.inl ⟨mem_univ _, hbad⟩
  push Not at hbad
  refine Or.inr ⟨mem_univ _, ?_⟩
  rcases h with h | h
  · obtain ⟨j, hj, he⟩ : Blocks w i (f.middle i (mid p)) :=
      of_not_not fun hn => h ⟨hbad.1, hn⟩
    exact ⟨j, mem_union_right _ (mem_union_left _ hj), he⟩
  · obtain ⟨j, hj, he⟩ : Blocks w i (f.right i (last p)) :=
      of_not_not fun hn => h ⟨hbad.2, hn⟩
    exact ⟨j, mem_union_right _ (mem_union_right _ hj), he⟩

private theorem Family.combine (f : Family n d W t a b c) [Fact M.Prime]
    (B : Finset (ZMod M)) (hB : ThreeAPFree (B : Set (ZMod M))) (hd : d < M)
    (hsize : 0 < t * a * b * c) (bump H : ℕ) (hb : 1 < bump)
    (hL : ∀ i ∈ f.targets, ∀ p, ∀ j ∈ f.obstacle i p, j ≠ i ∧ Valid d j)
    (hdg : ∀ i ∈ f.targets,
      2 * bump * (∑ p, (f.obstacle i p).card) ≤ t * a * b * c * M)
    (hholes : ∀ i ∈ f.targets, bump * gaps (f.U i) (f.V i) ≤ H) :
    ∃ s : ℕ, s ≤ f.targets.card ∧ f.targets.card * B.card ≤ 2 * M ^ 2 * s ∧
      ∃ (X : Face (s * t) a b → W.X) (Y : Face (s * t) b c → W.Y)
        (Z : Face (s * t) c a → W.Z) (U : Set (Face (s * t) b c)) (V : Set (Face (s * t) c a)),
        W.Reads X Y Z U V ∧ bump * gaps U V ≤ s * (H + t * a * b * c) := by
  classical
  have eq : Fintype.card (Point t a b c) = t * a * b * c := by simp [Point, mul_assoc]
  have hp : 0 < Fintype.card (Point t a b c) := eq.symm ▸ hsize
  have : Nonempty (Point t a b c) := Fintype.card_pos_iff.mp hp
  obtain ⟨w, D, hD, hn, hs⟩ := selection B hd f.targets f.valid f.obstacle hL bump
    (by rw [eq]; exact hdg)
  have safe (i : D) : ¬Blocks w i.val (f.left i.val) := by
    intro h
    have all : univ.filter (fun p => Blocks w i.val (f.obstacle i.val p)) = univ := by
      apply eq_univ_of_forall
      intro p
      obtain ⟨j, hj, e⟩ := h
      exact mem_filter.mpr ⟨mem_univ _, j, mem_union_left _ hj, e⟩
    have hw := (hs i i.property).2
    rw [all, card_univ] at hw
    exact (not_lt_of_ge hw) (by simpa using Nat.mul_lt_mul_of_pos_right hb hp)
  have joined := join_faces (W := W) (I := D) (X := fun i => f.X i) (Y := fun i => f.Y i)
    (Z := fun i => f.Z i) (U := fun i => f.keepY w i) (V := fun i => f.keepZ w i)
    (fun i j k x y z hy hz => by
      simpa only [Subtype.val_inj] using f.separate hB (hD i.property) (hD j.property)
        (hD k.property) (hs i i.property).1 (hs j j.property).1 (hs k k.property).1
        (safe i) x hy hz)
  obtain ⟨X, Y, Z, U, V, hread, count⟩ := joined
  refine ⟨Fintype.card D, by simpa using card_le_card hD, by simpa using hn,
    X, Y, Z, U, V, hread, ?_⟩
  rw [count, mul_sum, ← card_univ, ← sum_const_nat (s := univ) (f := fun _ : D => H + t * a * b * c)
    (fun _ _ => rfl)]
  refine sum_le_sum fun i _ => (Nat.mul_le_mul_left bump (f.loss_estimate w i)).trans ?_
  rw [mul_add]
  exact Nat.add_le_add (hholes i (hD i.property)) ((hs i i.property).2.trans_eq eq)

end Selection

namespace Network

open LeGallUrrutia

variable {D : Network} {n k t a b c : ℕ}

private abbrev count (D : Network) (n : ℕ) := Fintype.card (D.Places n)

private def pack (e : D.Code n) : Tri (count D n) :=
  let atPos := (Fintype.equivFin (D.Places n)).symm
  (col .x e ∘ atPos, col .y e ∘ atPos, fun l => col .z e (atPos l) +
    (8 - 2 ^ (D.row (atPos l).1).source.level))

private theorem pack_inj : Function.Injective (pack (D := D) (n := n)) := by
  intro i j h
  apply code_eq
  · funext p
    simpa only [pack, Function.comp_apply, Equiv.symm_apply_apply] using
      congrFun (congrArg Prod.fst h) (Fintype.equivFin _ p)
  · funext p
    simpa only [pack, Function.comp_apply, Equiv.symm_apply_apply] using
      congrFun (congrArg (fun x => x.2.1) h) (Fintype.equivFin _ p)
  · funext p
    have e := congrFun (congrArg (fun x => x.2.2) h) (Fintype.equivFin _ p)
    simp only [pack, Equiv.symm_apply_apply] at e
    exact Nat.add_right_cancel e

private theorem pack_valid (e : D.Code n) : Valid 8 (pack e) := by
  intro l
  let j := (Fintype.equivFin _).symm l
  have ht := (Row.shape_spec (D.active j.1).shape).2.1
  have hb : 2 ^ (D.row j.1).source.level ≤ (8 : ℕ) := Nat.pow_le_pow_right (by decide) ht
  have he := code_degree e j
  change col .x e j + col .y e j + (col .z e j + (8 - 2 ^ (D.row j.1).source.level)) = 8
  omega

private def label (a : D.Deck n) := pack (write a)

private theorem label_inj : Function.Injective (label (D := D) (n := n)) :=
  fun _ _ e => write_inj (pack_inj e)

private def unpackLabel (D : Network) (n : ℕ) : Tri (count D n) → D.Deck n :=
  have : Nonempty (D.Deck n) := Fintype.card_pos_iff.mp (D.deck_pos n)
  Function.invFun label

private theorem decode (a : D.Deck n) : unpackLabel D n (label a) = a := by
  have : Nonempty (D.Deck n) := ⟨a⟩
  exact Function.leftInverse_invFun label_inj a

private def labels (D : Network) (n : ℕ) : Finset (Tri (count D n)) :=
  univ.image (label (D := D) (n := n))

private theorem labels_card : (labels D n).card = Fintype.card (D.Deck n) := by
  rw [labels, card_image_of_injective _ label_inj, card_univ]

private theorem labels_spec {i : Tri (count D n)} (hi : i ∈ labels D n) :
    label (unpackLabel D n i) = i := by
  obtain ⟨d, _, rfl⟩ := mem_image.mp hi
  rw [decode]

private def ylist (R : D.Batch n k t a b c) (i : D.Deck n) (y : Face t (D.B n * b) (D.C n * c)) :=
  sideList false i (wire (feedY R y))

private def zlist (R : D.Batch n k t a b c) (i : D.Deck n) (z : Face t (D.C n * c) (D.A n * a)) :=
  sideList true i (wire (feedZ R z))

private theorem danger (R : D.Batch n k t a b c) (i j l : D.Deck n)
    (x : Face t (D.A n * a) (D.B n * b)) (y : Face t (D.B n * b) (D.C n * c))
    (z : Face t (D.C n * c) (D.A n * a))
    (h : (D.stepStage n (k + 1)).rel (stageX R i x) (stageY R j y) (stageZ R l z)) :
    let q : Tri (count D n) := ((label i).1, (label j).2.1, (label l).2.2)
    Valid 8 q ∧ (q ∈ (leftList i).image pack ∨ label i ∈ (ylist R j y).image pack ∨
      label i ∈ (zlist R l z).image pack ∨ label i = label j ∧ label j = label l) := by
  let m := (stage_relation R i j l x y z).mp h |>.1
  obtain ⟨e, hx, hy, hz⟩ := common_label m
  have he : pack e = ((label i).1, (label j).2.1, (label l).2.2) := by
    simp only [pack, hx, hy, hz]
    rfl
  dsimp only
  rw [← he]
  refine ⟨pack_valid e, ?_⟩
  rcases cross_conflicts m hx hy hz with u | v | w | ⟨rfl, rfl⟩
  · exact Or.inl (mem_image_of_mem _ u)
  · exact Or.inr (Or.inl (mem_image_of_mem _ v))
  · exact Or.inr (Or.inr (Or.inl (mem_image_of_mem _ w)))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

private def layer (R : D.Batch n k t a b c) :
    Family (count D n) 8 (D.stepStage n (k+1)) t (D.A n * a) (D.B n * b) (D.C n * c) where
  targets := labels D n
  X i := stageX R (unpackLabel D n i)
  Y i := stageY R (unpackLabel D n i)
  Z i := stageZ R (unpackLabel D n i)
  U _ := residual ⁻¹' R.u
  V _ := residual ⁻¹' R.v
  left i := (leftList (unpackLabel D n i)).image pack
  middle i y := (ylist R (unpackLabel D n i) y).image pack
  right i z := (zlist R (unpackLabel D n i) z).image pack
  valid i hi := by rw [← labels_spec hi]; exact pack_valid _
  localRead _ _ := one_step R _
  cross i hi j hj l hl x y z _ _ h := by
    simpa only [labels_spec hi, labels_spec hj, labels_spec hl] using
      danger R (unpackLabel D n i) (unpackLabel D n j) (unpackLabel D n l) x y z h

private theorem obstacle_valid (R : D.Batch n k t a b c) (i) (hi : i ∈ (layer R).targets)
    (p) (j) (hj : j ∈ (layer R).obstacle i p) : j ≠ i ∧ Valid 8 j := by
  have exclude {s : Finset (D.Code n)} (hs : j ∈ s.image pack)
      (h : ∀ y ∈ s, y ≠ write (unpackLabel D n i)) : j ≠ i ∧ Valid 8 j := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hs
    exact ⟨fun e => h y hy (pack_inj (e.trans (labels_spec hi).symm)), pack_valid _⟩
  rcases mem_union.mp hj with a | a
  · exact exclude a (fun _ h => (mem_filter.mp h).2.2.1)
  rcases mem_union.mp a with a | a
  · exact exclude a (fun _ h => (mem_filter.mp h).2.2.1)
  · exact exclude a (fun _ h => (mem_filter.mp h).2.2.1)

private theorem obstacle_degree (R : D.Batch n k t a b c) (i) (p) :
    (#((layer R).obstacle i p) : ℝ) ≤ 3 * Real.exp (allowance n) := by
  let q := unpackLabel D n i
  let L := leftList q
  let Y := ylist R q (mid p)
  let Z := zlist R q (last p)
  have bound : ((layer R).obstacle i p).card ≤ L.card + (Y.card + Z.card) :=
    (card_union_le _ _).trans (Nat.add_le_add card_image_le
      ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)))
  have y : (Y.card : ℝ) ≤ Real.exp (allowance n) := side_bound _ q _
  have z : (Z.card : ℝ) ≤ Real.exp (allowance n) := side_bound _ q _
  refine (Nat.cast_le.mpr bound).trans ?_
  push_cast
  linarith [show (L.card : ℝ) ≤ Real.exp (allowance n) from left_bound q]

set_option maxHeartbeats 1200000 in
-- Assemble the dependent face dimensions and lift the gap bound through their product.
private theorem step {M b' : ℕ} [Fact M.Prime] (B' : Finset (ZMod M))
    (hB : ThreeAPFree (B' : Set (ZMod M))) (hM : 8 < M) (hb : 1 < b')
    (hg : 6 * (b' : ℝ) * Real.exp (allowance n) ≤ M)
    (R : D.Batch n k t a b c) (hp : 0 < t * a * b * c)
    (hh : b' * gaps R.u R.v ≤ k * (t * a * b * c)) :
    ∃ s, s ≤ Fintype.card (D.Deck n) ∧ Fintype.card (D.Deck n) * B'.card ≤ 2 * M ^ 2 * s ∧
      ∃ S : D.Batch n (k + 1) (s * t) (D.A n * a) (D.B n * b) (D.C n * c),
        b' * gaps S.u S.v ≤ (k + 1) * (s * t * (D.A n * a) * (D.B n * b) * (D.C n * c)) := by
  let v := D.A n * D.B n * D.C n
  let P := t * (D.A n * a) * (D.B n * b) * (D.C n * c)
  have peq : P = v * (t * a * b * c) := by unfold P v; ring
  have pos : 0 < P := peq.symm ▸ Nat.mul_pos (D.volume_pos _) hp
  have bound (i) (_ : i ∈ (layer R).targets) :
      2 * b' * (∑ p, ((layer R).obstacle i p).card) ≤ P * M := by
    have each (p) : 2 * b' * ((layer R).obstacle i p).card ≤ M := by
      suffices (2 : ℝ) * b' * ((layer R).obstacle i p).card ≤ M by exact_mod_cast this
      refine (mul_le_mul_of_nonneg_left (obstacle_degree R i p) (by positivity)).trans ?_
      linarith
    rw [mul_sum]
    refine (sum_le_sum (fun p _ => each p)).trans ?_
    rw [sum_const, smul_eq_mul, card_univ]
    simp only [Point, Fintype.card_prod, Fintype.card_fin, P, mul_assoc, le_refl]
  have holes (i) (_ : i ∈ (layer R).targets) :
      b' * gaps ((layer R).U i) ((layer R).V i) ≤ k * P := by
    change b' * gaps (residual ⁻¹' R.u : Set (Face t (D.B n * b) (D.C n * c)))
      (residual ⁻¹' R.v : Set (Face t (D.C n * c) (D.A n * a))) ≤ _
    rw [residual_gaps, peq]
    change b' * (v * gaps R.u R.v) ≤ k * (v * (t * a * b * c))
    rw [mul_left_comm, mul_left_comm k]
    exact Nat.mul_le_mul_left v hh
  obtain ⟨s, hs, hn, X', Y', Z', U, V, read, cost⟩ := (layer R).combine B' hB hM pos b'
    (k * P) hb (obstacle_valid R) bound holes
  have count : (layer R).targets.card = Fintype.card (D.Deck n) := labels_card
  rw [count] at hs hn
  refine ⟨s, hs, hn, ⟨X', Y', Z', U, V, read⟩, cost.trans_eq ?_⟩
  unfold P
  ring

/-- For prime `M > 8`, a nonempty three-term-progression-free set `B'` modulo `M`, `b' > 1` and
`M ≥ 6 * b' * exp (allowance n)`, there exists a `d`-step batch with dimensions raised to `d`,
positive count `t ≤ |Deck|^d`, `(|Deck| * |B'|)^d ≤ (2 * M²)^d * t` and `b' * gaps` at most `d`
times the number of points. -/
public theorem many_steps (D : Network) (n d : ℕ) {M b' : ℕ} [Fact M.Prime]
    (B' : Finset (ZMod M)) (hB : ThreeAPFree (B' : Set (ZMod M))) (hBp : 0 < B'.card)
    (hM : 8 < M) (hb : 1 < b') (hg : 6 * (b' : ℝ) * Real.exp (allowance n) ≤ M) :
    ∃ t, 0 < t ∧ t ≤ Fintype.card (D.Deck n) ^ d ∧
      (Fintype.card (D.Deck n) * B'.card) ^ d ≤ (2 * M ^ 2) ^ d * t ∧
      ∃ S : D.Batch n d t (D.A n ^ d) (D.B n ^ d) (D.C n ^ d),
        b' * gaps S.u S.v ≤ d * (t * D.A n ^ d * D.B n ^ d * D.C n ^ d) := by
  induction d with
  | zero =>
    obtain ⟨S, hS⟩ := initial_reading D n
    simp only [pow_zero]
    exact ⟨1, by decide, le_rfl, by simp, S, by simp [hS]⟩
  | succ d ih =>
    obtain ⟨t, ht, hu, hl, R, hR⟩ := ih
    have p : 0 < t * D.A n ^ d * D.B n ^ d * D.C n ^ d := by
      rw [mul_assoc t, mul_assoc t, ← mul_pow, ← mul_pow]
      exact Nat.mul_pos ht (pow_pos (D.volume_pos n) _)
    obtain ⟨s, hs, hn, S, cost⟩ := step B' hB hM hb hg R p hR
    have spos : 0 < s := Nat.pos_of_mul_pos_left ((Nat.mul_pos (D.deck_pos n) hBp).trans_le hn)
    rw [pow_succ' (D.A n) d, pow_succ' (D.B n) d, pow_succ' (D.C n) d,
      pow_succ' (Fintype.card (D.Deck n)) d, pow_succ' (Fintype.card (D.Deck n) * B'.card) d,
      pow_succ' (2 * M ^ 2) d]
    refine ⟨s * t, Nat.mul_pos spos ht, Nat.mul_le_mul hs hu, (Nat.mul_le_mul hn hl).trans_eq ?_,
      S, cost⟩
    ring

end Network
end
end Cslib.Complexity.Algebraic.CyclicProducts.Internal
