/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.ConfigurationPairing
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Pairings for regular graphs

We first exclude loops one stub at a time, and then exclude repeated edges one stub at a time.
In either pass, changing the partner of a bad stub by a switching preserves all previous
restrictions. The count loses a factor of at most `1 + O(1 / n)` at each step for fixed `d`.
-/

noncomputable section

namespace MathlibExt.Combinatorics.RegularPairing

open MathlibExt.GraphTheory.UndirectedConfigurationModelWanted Finset Equiv
variable {n d : ℕ}

private abbrev Stub (n d : ℕ) := HalfEdge (fun _ : Fin n ↦ d)
private abbrev Pairing (n d : ℕ) := Matching (fun _ : Fin n ↦ d)

private lemma card_stub : Fintype.card (Stub n d) = n * d := by
  change Fintype.card (Σ _ : Fin n, Fin d) = _
  simp [Fintype.card_sigma]

private def near (σ : Pairing n d) (x : Stub n d) : Finset (Stub n d) :=
  ((insert x.1 (univ.image (fun i : Fin d ↦ (σ.val ⟨x.1, i⟩).1))) : Finset (Fin n)).biUnion
    fun v ↦ univ.image (fun j : Fin d ↦ (⟨v, j⟩ : Stub n d))

private lemma mem_near (σ : Pairing n d) (x y : Stub n d) :
    y ∈ near σ x ↔ y.1 = x.1 ∨ ∃ z, z.1 = x.1 ∧ (σ.val z).1 = y.1 := by
  obtain ⟨i, a⟩ := x
  obtain ⟨j, b⟩ := y
  simp [near, Sigma.exists, eq_comm (a := i) (b := j)]

private lemma card_near (σ : Pairing n d) (x : Stub n d) :
    #(near σ x) ≤ (d + 1) * d := by
  apply card_biUnion_le.trans
  refine (sum_le_card_nsmul _ _ d fun v _ ↦ card_image_le.trans (by simp)).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_insert_le ..).trans
    (add_le_add_left (card_image_le.trans (by simp)) _))

private def turn (b c : Stub n d) (σ : Pairing n d) : Pairing n d := by
  let e := swap b c
  refine ⟨e.trans (σ.val.trans e), fun x ↦ ⟨?_, ?_⟩⟩
  · intro h
    exact (σ.prop (e x)).1 (by simpa [e] using congrArg e h)
  · simp [e, (σ.prop _).2]

private lemma turn_turn (b c : Stub n d) (σ : Pairing n d) :
    turn b c (turn b c σ) = σ := by
  ext x : 2
  simp [turn]

private def good (check : Prop) (σ : Pairing n d) (x : Stub n d) : Prop :=
  x.1 ≠ (σ.val x).1 ∧ (check → ∀ y : Stub n d,
    y.1 = x.1 → (σ.val y).1 = (σ.val x).1 → y = x)

private def safe (check : Prop) (σ : Pairing n d) : Prop :=
  check → ∀ x, x.1 ≠ (σ.val x).1

private def choices (σ : Pairing n d) (a : Stub n d) : Finset (Stub n d) :=
  let B := near σ a ∪ near σ (σ.val a)
  (B ∪ B.image σ.val)ᶜ

private lemma card_choices (σ : Pairing n d) (a : Stub n d) :
    n * d ≤ #(choices σ a) + 4 * ((d + 1) * d) := by
  let B := near σ a ∪ near σ (σ.val a)
  have hb := (card_union_le (near σ a) (near σ (σ.val a))).trans
    (Nat.add_le_add (card_near σ a) (card_near σ (σ.val a)))
  change #B ≤ _ at hb
  have hu := (card_union_le B (B.image σ.val)).trans (Nat.add_le_add hb (card_image_le.trans hb))
  have hc := card_add_card_compl (B ∪ B.image σ.val)
  rw [card_stub] at hc
  change _ ≤ #((B ∪ B.image σ.val)ᶜ) + _
  omega

private lemma repair {check : Prop} {σ : Pairing n d} {a c : Stub n d}
    (hs : safe check σ) (ha : ¬good check σ a) (hc : c ∈ choices σ a) :
    let b := σ.val a
    let τ := turn b c σ
    τ.val a = c ∧ b ∈ near τ a ∧ safe check τ ∧
      ∀ x, x = a ∨ good check σ x → good check τ x := by
  intro b τ
  let e := σ.val c
  have eb : σ.val b = a := (σ.prop a).2
  have ee : σ.val e = c := (σ.prop c).2
  have ab : a ≠ b := (σ.prop a).1.symm
  have ce : c ≠ e := (σ.prop c).1.symm
  have hh : c ∉ near σ a ∪ near σ b ∧ e ∉ near σ a ∪ near σ b := by
    have h := mem_compl.mp hc
    exact ⟨fun h' ↦ h (mem_union_left _ h'), fun h' ↦
      h (mem_union_right _ (mem_image.mpr ⟨e, h', ee⟩))⟩
  simp only [mem_union, mem_near, not_or, not_exists, not_and] at hh
  obtain ⟨⟨⟨ca, f⟩, cb, _⟩, ⟨ea, _⟩, eb', g⟩ := hh
  have ac : a ≠ c := fun h ↦ ca (congrArg Sigma.fst h.symm)
  have ta : τ.val a = c := by
    change swap b c (σ.val (swap b c a)) = c
    rw [swap_apply_of_ne_of_ne ab ac]; exact swap_apply_left b c
  have tc : τ.val c = a := by simpa only [ta] using (τ.prop a).2
  have tb : τ.val b = e := by
    change swap b c (σ.val (swap b c b)) = e
    rw [swap_apply_left]
    exact swap_apply_of_ne_of_ne (fun h ↦ eb' (congrArg Sigma.fst h)) ce.symm
  have te : τ.val e = b := by simpa only [tb] using (τ.prop b).2
  have outside (x : Stub n d) (xa : x ≠ a) (xb : x ≠ b) (xc : x ≠ c) (xe : x ≠ e) :
      τ.val x = σ.val x := by
    change swap b c (σ.val (swap b c x)) = σ.val x
    rw [swap_apply_of_ne_of_ne xb xc]
    exact swap_apply_of_ne_of_ne (fun h ↦ xa (σ.val.injective h))
      (fun h ↦ xe (σ.val.injective (h.trans ee.symm)))
  have changed (x : Stub n d) (hx : τ.val x ≠ σ.val x) : x = a ∨ x = b ∨ x = c ∨ x = e := by
    by_contra! h
    exact hx (outside x h.1 h.2.1 h.2.2.1 h.2.2.2)
  have fresh (x : Stub n d) (hx : τ.val x ≠ σ.val x) (y : Stub n d) (hy : y.1 = x.1) :
      (σ.val y).1 ≠ (τ.val x).1 := by
    rcases changed x hx with rfl | rfl | rfl | rfl
    · rw [ta]; exact f y hy
    · rw [tb]; exact g y hy
    · rw [tc]; intro h; exact f (σ.val y) h (by rw [(σ.prop y).2, hy])
    · rw [te]; intro h; exact g (σ.val y) h (by rw [(σ.prop y).2, hy])
  have loop (x : Stub n d) (hx : x.1 ≠ (σ.val x).1 ∨ x = a) : x.1 ≠ (τ.val x).1 := by
    by_cases he : τ.val x = σ.val x
    · grind
    rcases changed x he with rfl | rfl | rfl | rfl <;> grind
  refine ⟨ta, ?_, fun h x ↦ loop x (.inl (hs h x)), fun x hx ↦ ⟨loop x ?_, ?_⟩⟩
  · rw [mem_near]
    by_cases h : a.1 = b.1
    · exact .inl h.symm
    have bad : ¬(check → ∀ y : Stub n d, y.1 = a.1 → (σ.val y).1 = b.1 → y = a) :=
      fun h' ↦ ha ⟨h, h'⟩
    push Not at bad
    obtain ⟨_, y, hy, hy', hya⟩ := bad
    refine .inr ⟨y, hy, ?_⟩
    rw [outside y hya (by grind) (by grind) (by grind), hy']
  · exact hx.elim Or.inr (fun h ↦ .inl h.1)
  · intro h y hy hy'
    have ab' : a.1 ≠ b.1 := hs h a
    by_cases h1 : τ.val x = σ.val x
    · have h2 : τ.val y = σ.val y := by
        by_contra ne; exact fresh y ne x hy.symm (h1.symm ▸ hy'.symm)
      rcases hx with rfl | hx
      · exact (cb (congrArg Sigma.fst (ta.symm.trans h1))).elim
      exact hx.2 h y hy (by rw [← h1, ← h2, hy'])
    have h2 : τ.val y ≠ σ.val y := fun eq ↦ fresh x h1 y hy (eq.symm.trans rfl ▸ hy')
    have h3 := changed x h1
    have h4 := changed y h2
    grind

open Classical in
private def admissible (check : Prop) (S : Finset (Stub n d)) : Finset (Pairing n d) :=
  univ.filter fun σ ↦ safe check σ ∧ ∀ x ∈ S, good check σ x

private lemma step_count (check : Prop) (S : Finset (Stub n d)) (a : Stub n d)
    (hn : 8 * ((d + 1) * d) ≤ n * d) :
    #(admissible check S) * (n * d) ≤
      #(admissible check (insert a S)) * (n * d + 2 * ((d + 1) * d)) := by
  classical
  let A := admissible check S
  let B := admissible check (insert a S)
  let D := A.filter fun σ ↦ ¬good check σ a
  have part : #B + #D = #A := by
    have eq : B = A.filter (fun σ ↦ good check σ a) := by
      ext; simp [A, B, admissible, and_left_comm, and_comm]
    rw [eq]; exact card_filter_add_card_filter_not _
  -- For a fixed old pairing the new partner of `a` identifies the switching.
  -- For a fixed new pairing the old partner of `a` is in its small neighborhood.
  let r := fun σ τ : Pairing n d ↦ σ.val a ∈ near τ a ∧
    turn (σ.val a) (τ.val a) τ = σ
  have bound : #D * (n * d / 2 + n * d % 2) ≤ #B * ((d + 1) * d) := by
    apply card_mul_le_card_mul r
    · intro σ hσ
      obtain ⟨hm, ha⟩ := mem_filter.mp hσ
      obtain ⟨hs, hg⟩ := (mem_filter.mp hm).2
      have le : n * d / 2 + n * d % 2 ≤ #(choices σ a) := by
        have := card_choices σ a; omega
      refine le.trans (card_le_card_of_injOn (fun c ↦ turn (σ.val a) c σ) ?_ ?_)
      · intro c hc
        obtain ⟨tc, hb, ht, hp⟩ := repair hs ha hc
        apply (mem_bipartiteAbove _).mpr
        refine ⟨mem_filter.mpr ⟨mem_univ _, ht, fun x hx ↦ hp x ?_⟩, hb, ?_⟩
        · exact (mem_insert.mp hx).imp_right (hg x)
        · rw [tc, turn_turn]
      · intro c hc e he h
        exact (repair hs ha hc).1.symm.trans ((congrArg (fun τ : Pairing n d ↦ τ.val a) h).trans
          (repair hs ha he).1)
    · intro τ _
      refine le_trans (card_le_card_of_injOn (fun σ : Pairing n d ↦ σ.val a) ?_ ?_) (card_near τ a)
      · intro σ hσ; exact ((mem_bipartiteBelow _).mp hσ).2.1
      · intro σ hσ υ hυ he
        have h := ((mem_bipartiteBelow _).mp hσ).2.2
        change σ.val a = υ.val a at he
        rw [← h, he]; exact ((mem_bipartiteBelow _).mp hυ).2.2
  change #A * _ ≤ #B * _
  rw [← part, add_mul, mul_add #B]
  apply Nat.add_le_add_left
  calc
    _ ≤ #D * ((n * d / 2 + n * d % 2) * 2) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ _ := by rw [← mul_assoc, mul_left_comm #B 2, mul_comm 2]; gcongr

private lemma pass_count (check : Prop) (hp : 0 < n * d) (hn : 8 * ((d + 1) * d) ≤ n * d) :
    (#(admissible check (∅ : Finset (Stub n d))) : ℝ) ≤
      #(admissible check (univ : Finset (Stub n d))) * Real.exp (2 * ((d : ℝ) + 1) * d) := by
  let t := 2 * ((d : ℝ) + 1) * d / ↑(n * d)
  have pos : (0 : ℝ) < ↑(n * d) := by exact_mod_cast hp
  have aux (S : Finset (Stub n d)) : (#(admissible check (∅ : Finset (Stub n d))) : ℝ) ≤
      #(admissible check S) * Real.exp t ^ #S := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [card_insert_of_notMem ha, pow_succ', ← mul_assoc]
      refine ih.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp t) (by positivity))
      apply (mul_le_mul_iff_left₀ pos).mp
      have h := (Nat.cast_le (α := ℝ)).mpr (step_count check S a hn)
      rw [Nat.cast_mul] at h
      refine h.trans_eq ?_
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_mul (m := 2), Nat.cast_mul (m := d + 1),
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      dsimp [t]; field_simp; ring
  have h := aux univ
  rw [card_univ, card_stub, ← Real.exp_nat_mul, show ↑(n * d) * t = 2 * ((d : ℝ) + 1) * d by
    dsimp [t]; field_simp] at h
  exact h

/-- The fraction of simple pairings is bounded below independently of the number of vertices.
The factor on the right is the reciprocal of the lower bound. -/
private lemma card_le_simple (hp : 0 < n * d) (hn : 8 * ((d + 1) * d) ≤ n * d) :
    (Fintype.card (Matching (fun _ : Fin n ↦ d)) : ℝ) ≤
      #(univ.filter fun σ : Matching (fun _ : Fin n ↦ d) ↦
        (∀ i, mult σ i i = 0) ∧ ∀ i j, mult σ i j ≤ 1) *
      Real.exp (2 * ((d : ℝ) + 1) * d) ^ 2 := by
  classical
  have first : admissible False (∅ : Finset (Stub n d)) = univ := by
    ext; simp [admissible, safe]
  have next : admissible True (∅ : Finset (Stub n d)) = admissible False univ := by
    ext; simp [admissible, safe, good]
  have incl : admissible True (univ : Finset (Stub n d)) ⊆
      univ.filter fun σ : Pairing n d ↦ (∀ i, mult σ i i = 0) ∧ ∀ i j, mult σ i j ≤ 1 := by
    intro σ h
    have hg (x) := (mem_filter.mp h).2.2 x (mem_univ _)
    refine mem_filter.mpr ⟨mem_univ _, fun i ↦ ?_, fun i j ↦ ?_⟩
    · change #(univ.filter (fun x : Stub n d ↦ x.1 = i ∧ (σ.val x).1 = i)) = 0
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun x hx ↦ (hg x).1
        ((mem_filter.mp hx).2.1.trans (mem_filter.mp hx).2.2.symm)
    · change #(univ.filter (fun x : Stub n d ↦ x.1 = i ∧ (σ.val x).1 = j)) ≤ 1
      apply card_le_one_iff.mpr
      intro x y hx hy
      exact (hg y).2 trivial x ((mem_filter.mp hx).2.1.trans (mem_filter.mp hy).2.1.symm)
        ((mem_filter.mp hx).2.2.trans (mem_filter.mp hy).2.2.symm)
  have h := pass_count False hp hn
  rw [first, card_univ, ← next] at h
  refine h.trans ?_
  rw [sq, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (pass_count True hp hn).trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card incl)) (by positivity))

variable {m p : ℕ}

open Classical in
private def fiber (d : ℕ) (G : SimpleGraph (Fin n)) : Finset (Pairing n d) :=
  univ.filter fun σ ↦ mult σ = G.adjMatrix ℕ

open Classical in
private lemma degree_eq_row (G : SimpleGraph (Fin n)) (i : Fin n) :
    G.degree i = ∑ j, G.adjMatrix ℕ i j := by
  simpa [Matrix.mulVec, dotProduct] using
    (G.adjMatrix_mulVec_const_apply (a := (1 : ℕ)) (v := i)).symm

open Classical in
private lemma fiber_size [NeZero n] (size : ∑ _i : Fin n, d = 2 * m)
    {G : SimpleGraph (Fin n)} (h : G.IsRegularOfDegree d) :
    #(fiber d G) = d.factorial ^ n := by
  classical
  have e := (configurationModel_simple_mass (fun _ : Fin n ↦ d) m size (G.adjMatrix ℕ)
    (fun i j ↦ by simp [G.adj_comm]) (fun i ↦ (degree_eq_row G i).symm.trans (h i))
    (fun i ↦ by simp) (fun i j ↦ by simp; split <;> simp)).1
  rw [prod_const, card_univ, Fintype.card_fin] at e
  refine Eq.trans ?_ e
  unfold fiber
  congr 2

private lemma mult_slots (σ : Pairing n d) (i j : Fin n) :
    mult σ i j = #(univ.filter fun t : Fin d ↦ (σ.val ⟨i, t⟩).1 = j) := by
  change #(univ.filter fun x : Stub n d ↦ x.1 = i ∧ (σ.val x).1 = j) = _
  rw [card_filter, Fintype.sum_sigma, sum_eq_single i]
  · simp only [true_and, card_filter]
  · intro b _ ne; simp [ne]
  · simp

open Classical in
private lemma covers {σ : Pairing n d} (hl : ∀ i, mult σ i i = 0)
    (hs : ∀ i j, mult σ i j ≤ 1) : ∃ G : SimpleGraph (Fin n), G.IsRegularOfDegree d ∧
      σ ∈ fiber d G := by
  classical
  have symm (i j) : mult σ i j = mult σ j i := by
    let cell (i j) := univ.filter (fun x : Stub n d ↦ x.1 = i ∧ (σ.val x).1 = j)
    have hit {k l} {x} (h : x ∈ cell k l) : σ.val x ∈ cell l k := by
      obtain ⟨e, f⟩ := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_univ _, f, by rw [(σ.prop x).2, e]⟩
    change #(cell i j) = #(cell j i)
    exact card_bij (fun x _ ↦ σ.val x) (fun _ ↦ hit) (fun _ _ _ _ he ↦ σ.val.injective he)
      (fun y h ↦ ⟨σ.val y, hit h, (σ.prop y).2⟩)
  obtain ⟨G, hG⟩ : ∃ G, G = SimpleGraph.fromRel (fun i j ↦ mult σ i j = 1) := ⟨_, rfl⟩
  have eq : mult σ = G.adjMatrix ℕ := by
    funext i j
    simp only [hG, SimpleGraph.adjMatrix_apply, SimpleGraph.fromRel_adj, ← symm i j, or_self]
    by_cases h : i = j
    · simp [h, hl]
    · have := hs i j; split <;> omega
  refine ⟨G, fun i ↦ ?_, mem_filter.mpr ⟨mem_univ _, eq⟩⟩
  rw [degree_eq_row, ← eq]
  simp_rw [mult_slots, card_filter]
  rw [sum_comm]; simp

private lemma disjoint_fibers (d : ℕ) (S : Finset (SimpleGraph (Fin n))) :
    (S : Set (SimpleGraph (Fin n))).PairwiseDisjoint (fiber d) := by
  classical
  intro G _ H _ ne
  apply disjoint_left.mpr
  intro σ hG hH
  have e := (mem_filter.mp hG).2.symm.trans (mem_filter.mp hH).2
  apply ne
  ext i j
  have := congrFun (congrFun e i) j
  simp only [SimpleGraph.adjMatrix_apply] at this
  split at this <;> split at this <;> simp_all

/-- Colorings for which the sum of the colors at the partners of each vertex's stubs is zero.
A loop uses two stubs and thus contributes twice. -/
@[expose] public def kernel (p : ℕ) [NeZero p] (σ : Matching (fun _ : Fin n ↦ d)) :
    Finset (Fin n → ZMod p) :=
  univ.filter fun x ↦ ∀ i, ∑ j : Fin d, x (σ.val ⟨i, j⟩).1 = 0

open Classical in
private lemma det_cast (R : Type) [CommRing R] (G : SimpleGraph (Fin n)) :
    Int.castRingHom R (G.adjMatrix ℤ).det = (G.adjMatrix R).det := by
  rw [RingHom.map_det]
  congr 1; ext i j
  change Int.castRingHom R (G.adjMatrix ℤ i j) = _
  simp [apply_ite (Int.castRingHom R)]

open Classical in
private lemma kernel_lower [Fact p.Prime] {G : SimpleGraph (Fin n)}
    (sing : (G.adjMatrix ℚ).det = 0) {σ : Pairing n d} (h : σ ∈ fiber d G) :
    p ≤ #(kernel p σ) := by
  have det : (G.adjMatrix ℤ).det = 0 := by
    apply Int.cast_injective (α := ℚ)
    simpa using (det_cast ℚ G).trans sing
  have det' : (G.adjMatrix (ZMod p)).det = 0 := by rw [← det_cast, det, map_zero]
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr det'
  have key (x : Fin n → ZMod p) (hx : (G.adjMatrix (ZMod p)).mulVec x = 0) : x ∈ kernel p σ := by
    refine mem_filter.mpr ⟨mem_univ _, fun i ↦ ?_⟩
    have eq (j) : G.adjMatrix (ZMod p) i j = (mult σ i j : ZMod p) := by
      rw [(mem_filter.mp h).2]; simp [apply_ite Nat.cast]
    have hi := congrFun hx i
    simp only [Matrix.mulVec, dotProduct, eq, mult_slots, card_filter, Nat.cast_sum, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero, sum_mul, ite_mul, one_mul, zero_mul, Pi.zero_apply] at hi
    rw [sum_comm] at hi
    simpa using hi
  have inj : Function.Injective (fun c : ZMod p ↦ c • v) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
    intro c e he
    exact mul_right_cancel₀ hi (congrFun he i)
  conv_lhs => rw [← ZMod.card p, ← card_univ]
  exact card_le_card_of_injOn (fun c : ZMod p ↦ c • v)
    (fun c _ ↦ key (c • v) (by rw [Matrix.mulVec_smul, hv', smul_zero])) inj.injOn

open Classical in
/-- A bound on the mean number of kernel vectors in the pairing model bounds the singular
fraction in the uniform simple graph model. Here `p` need not depend on the number of vertices. -/
public theorem transfer [Fact p.Prime] (hp : 0 < n * d) (he : Even (n * d))
    (hn : 8 * ((d + 1) * d) ≤ n * d)
    (hmean : (∑ σ : Matching (fun _ : Fin n ↦ d), #(kernel p σ)) ≤
      5 * Fintype.card (Matching (fun _ : Fin n ↦ d))) :
    |(Nat.card {G : SimpleGraph (Fin n) // G.IsRegularOfDegree d ∧ (G.adjMatrix ℚ).det ≠ 0} : ℝ) /
        Nat.card {G : SimpleGraph (Fin n) // G.IsRegularOfDegree d} - 1| ≤
      5 * Real.exp (2 * ((d : ℝ) + 1) * d) ^ 2 / p := by
  have : NeZero n := ⟨fun e ↦ by simp [e] at hp⟩
  obtain ⟨m, hm⟩ := he
  have size : ∑ _i : Fin n, d = 2 * m := by simp [hm, two_mul]
  let A := univ.filter (fun G : SimpleGraph (Fin n) ↦ G.IsRegularOfDegree d)
  let B := A.filter (fun G ↦ (G.adjMatrix ℚ).det = 0)
  let L := d.factorial ^ n
  let R := Real.exp (2 * ((d : ℝ) + 1) * d) ^ 2
  have main : (Fintype.card (Pairing n d) : ℝ) ≤ (#A : ℝ) * L * R := by
    have le := card_le_simple hp hn
    refine le.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [← Nat.cast_mul]
    apply Nat.cast_le.mpr
    refine (card_le_card (t := A.biUnion (fiber d)) ?_).trans_eq ?_
    · intro σ h
      obtain ⟨h₁, h₂⟩ := (mem_filter.mp h).2
      obtain ⟨G, hG, heq⟩ := covers h₁ h₂
      exact mem_biUnion.mpr ⟨G, mem_filter.mpr ⟨mem_univ _, hG⟩, heq⟩
    · rw [card_biUnion (disjoint_fibers _ _), sum_congr rfl
        (fun G hG ↦ fiber_size size (mem_filter.mp hG).2), sum_const, smul_eq_mul]
  have low : #B * L * p ≤ 5 * Fintype.card (Pairing n d) := by
    refine le_trans ?_ hmean
    apply le_trans _ (sum_le_sum_of_subset (subset_univ (B.biUnion (fiber d))))
    rw [sum_biUnion (disjoint_fibers _ _), mul_assoc, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun G hm ↦ ?_
    obtain ⟨hg, hdet⟩ := mem_filter.mp hm
    rw [show L = #(fiber d G) from (fiber_size size (mem_filter.mp hg).2).symm,
      ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun σ h ↦ kernel_lower hdet h
  have posL : (0 : ℝ) < L := by dsimp [L]; positivity
  have posA : (0 : ℝ) < #A := by
    obtain ⟨U, _⟩ := (undirectedConfigurationModel (fun _ : Fin n ↦ d) m size).property
    have : Nonempty (Pairing n d) := U.support_nonempty.to_subtype.map Subtype.val
    have hpos := lt_of_lt_of_le (Nat.cast_pos.mpr Fintype.card_pos) main
    exact lt_of_le_of_ne (Nat.cast_nonneg _) fun h ↦ by
      rw [← h, zero_mul, zero_mul] at hpos; exact hpos.false
  have posp : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have frac : (#B : ℝ) / #A ≤ 5 * R / p := by
    rw [div_le_div_iff₀ posA posp]
    have h := (Nat.cast_le (α := ℝ)).mpr low
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h
    apply (mul_le_mul_iff_left₀ posL).mp
    convert h.trans (mul_le_mul_of_nonneg_left main (by norm_num : (0 : ℝ) ≤ 5)) using 1 <;>
      ring
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  let C := A.filter (fun G ↦ (G.adjMatrix ℚ).det ≠ 0)
  have part : (#B : ℝ) + #C = #A := by
    exact_mod_cast card_filter_add_card_filter_not (s := A) (fun G ↦ (G.adjMatrix ℚ).det = 0)
  have eq : C = univ.filter (fun G : SimpleGraph (Fin n) ↦ G.IsRegularOfDegree d ∧
      (G.adjMatrix ℚ).det ≠ 0) := filter_filter ..
  rw [← eq]
  change |(#C : ℝ) / #A - 1| ≤ _
  rw [show (#C : ℝ) / #A - 1 = -(#B / (#A : ℝ)) by field_simp; linarith,
    abs_neg, abs_of_nonneg (by positivity)]
  exact frac

end MathlibExt.Combinatorics.RegularPairing
