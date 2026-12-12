/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.OddFibonacciIndecomposableNcnnEquivAvoid3213412
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum

/-!
# Matching all interval components

View a partition as its same-block relation and a permutation as its graph. A cut
separates the first vertices from the rest exactly when no relation pair crosses it.
Both classes are closed under concatenation, and a first positive cut separates off an
indecomposable component. Match these components by the indecomposable bijection.
-/

namespace MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted
namespace IntervalComponents

private abbrev Rel (n : ℕ) := Fin n → Fin n → Prop

private def cut {n : ℕ} (r : Rel n) (k : ℕ) : Prop :=
  ∀ x y, r x y → (x.val < k ↔ y.val < k)

private def join {k l : ℕ} (a : Rel k) (b : Rel l) : Rel (k + l) :=
  Fin.addCases (fun x => Fin.addCases (a x) (fun _ => False))
    (fun y => Fin.addCases (fun _ => False) (b y))

private abbrev left {k l : ℕ} (r : Rel (k + l)) : Rel k :=
  fun x y => r (x.castAdd l) (y.castAdd l)

private abbrev right {k l : ℕ} (r : Rel (k + l)) : Rel l :=
  fun x y => r (x.natAdd k) (y.natAdd k)

private lemma join_cut {k l : ℕ} (a : Rel k) (b : Rel l) : cut (join a b) k := by
  intro x y; cases x using Fin.addCases <;> cases y using Fin.addCases <;>
    simp [join, Fin.is_lt]

private lemma join_parts {k l : ℕ} {r : Rel (k + l)} (h : cut r k) :
    join (left r) (right r) = r := by
  funext x y; apply propext
  cases x using Fin.addCases <;> cases y using Fin.addCases <;>
    simp only [join, left, right, Fin.addCases_left, Fin.addCases_right, false_iff, iff_self]
  all_goals intro hr; have e := h _ _ hr; simp at e

private lemma cut_join_left {k l j : ℕ} {a : Rel k} {b : Rel l} (hjk : j ≤ k) :
    cut (join a b) j ↔ cut a j := by
  constructor
  · intro h x y hxy; exact h (x.castAdd l) (y.castAdd l) (by simpa [join] using hxy)
  · intro h x y; cases x using Fin.addCases <;> cases y using Fin.addCases <;>
      simp only [join, Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd,
        false_implies]
    · exact h _ _
    · omega

private abbrev NoEarlier {n : ℕ} (r : Rel n) (k : ℕ) := ∀ j, 0 < j → j < k → ¬ cut r j

private abbrev Prefix (G : {n : ℕ} → Rel n → Prop) (n k : ℕ) :=
  {r : Rel n // G r ∧ NoEarlier r k}

private abbrev Whole (G : {n : ℕ} → Rel n → Prop) (n : ℕ) := {r : Rel n // G r}

private abbrev Multiplicative (G : {n : ℕ} → Rel n → Prop) :=
  ∀ {k l : ℕ} (a : Rel k) (b : Rel l), G (join a b) ↔ G a ∧ G b

-- Among objects with no earlier cut, either k is a cut (and the left side is one
-- component), or the requirement of no earlier cut extends one position further.
private noncomputable def split {G : {n : ℕ} → Rel n → Prop} (hG : Multiplicative G) (k l : ℕ)
    (hk : 0 < k) : Prefix G (k + l) k ≃
      (Prefix G k k × Whole G l) ⊕ Prefix G (k + l) (k + 1) := by
  classical
  let p (x : Prefix G (k + l) k) := cut x.val k
  apply (Equiv.sumCompl p).symm.trans
  apply Equiv.sumCongr
  · refine { toFun := fun x => ?_, invFun := fun w => ?_, left_inv := ?_, right_inv := ?_ }
    · let r := x.val.val
      have e : join (left r) (right r) = r := join_parts x.property
      have good := (hG (left r) (right r)).mp (by rw [e]; exact x.val.property.1)
      exact (⟨left r, good.1, fun j hj hjk h => x.val.property.2 j hj hjk
        (by change cut r j; rw [← e]; exact (cut_join_left hjk.le).mpr h)⟩, ⟨right r, good.2⟩)
    · exact ⟨⟨join w.1.val w.2.val, (hG _ _).mpr ⟨w.1.property.1, w.2.property⟩,
        fun j hj hjk h => w.1.property.2 j hj hjk ((cut_join_left hjk.le).mp h)⟩,
        join_cut w.1.val w.2.val⟩
    · intro x; apply Subtype.ext; apply Subtype.ext; exact join_parts x.property
    · intro w; apply Prod.ext <;> apply Subtype.ext <;> funext x y <;> simp [left, right, join]
  · apply (Equiv.subtypeSubtypeEquivSubtypeInter (fun r : Rel (k + l) => G r ∧ NoEarlier r k)
      (fun r => ¬ cut r k)).trans
    apply Equiv.subtypeEquivRight; intro r
    change (G r ∧ NoEarlier r k) ∧ ¬ cut r k ↔ G r ∧ NoEarlier r (k + 1)
    constructor
    · rintro ⟨⟨hg, h⟩, hc⟩; refine ⟨hg, fun j hj hjk => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hjk) with h' | rfl
      · exact h j hj h'
      · exact hc
    · rintro ⟨hg, h⟩; exact ⟨⟨hg, fun j hj h' => h j hj (by omega)⟩, h k hk (by omega)⟩

private noncomputable def forgetFirst (G : {n : ℕ} → Rel n → Prop) (n : ℕ) :
    Prefix G n 1 ≃ Whole G n := Equiv.subtypeEquivRight fun _ =>
  ⟨And.left, fun h => ⟨h, fun j hj hj' => by omega⟩⟩

private theorem match_components {G H : {n : ℕ} → Rel n → Prop}
    (hG : Multiplicative G) (hH : Multiplicative H)
    (atom : ∀ n, 0 < n → Nonempty (Prefix G n n ≃ Prefix H n n)) (n : ℕ) (hn : 0 < n) :
    Nonempty (Whole G n ≃ Whole H n) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    -- Descend from the case of one component. At a proper cut k the suffix is shorter.
    have step (k : ℕ) (hkn : k ≤ n) : 0 < k → Nonempty (Prefix G n k ≃ Prefix H n k) := by
      apply Nat.decreasingInduction (motive := fun k _ => 0 < k →
        Nonempty (Prefix G n k ≃ Prefix H n k)) _ (atom n) hkn
      intro k hkn next hk
      obtain ⟨e⟩ := next (by omega)
      obtain ⟨a⟩ := atom k hk
      obtain ⟨b⟩ := ih (n - k) (by omega) (by omega)
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkn.le
      simp only [Nat.add_sub_cancel_left] at b
      exact ⟨(split hG k l hk).trans ((Equiv.sumCongr (a.prodCongr b) e).trans
        (split hH k l hk).symm)⟩
    obtain ⟨e⟩ := step 1 hn (by decide)
    exact ⟨(forgetFirst G n).symm.trans (e.trans (forgetFirst H n))⟩

-- Same-block relations: consecutive related vertices are precisely the partition arcs.
private def adjacent {n} (r : Rel n) (a b : Fin n) :=
  r a b ∧ ∀ x, a < x → x < b → ¬ r a x

private def partBad {n} (r : Rel n) (a b c d : Fin n) :=
  (r a c ∧ r b d ∧ ¬ r a b) ∨ (adjacent r a d ∧ adjacent r b c)

private def partGood {n} (r : Rel n) := Equivalence r ∧
  ∀ a b c d, a < b → b < c → c < d → ¬ partBad r a b c d

private lemma equiv_join {k l} (r : Rel k) (s : Rel l) :
    Equivalence (join r s) ↔ Equivalence r ∧ Equivalence s := by
  constructor
  · intro h; constructor
    · convert h.comap (Fin.castAdd l) using 1; funext x y; simp [Function.onFun, join]
    · convert h.comap (Fin.natAdd k) using 1; funext x y; simp [Function.onFun, join]
  · rintro ⟨hr, hs⟩; constructor
    · intro x; cases x using Fin.addCases <;> simp [join, hr.refl, hs.refl]
    · intro x y; cases x using Fin.addCases <;> cases y using Fin.addCases <;>
        simp only [join, Fin.addCases_left, Fin.addCases_right, false_implies]
      all_goals first | exact hr.symm | exact hs.symm
    · intro x y z; cases x using Fin.addCases <;> cases y using Fin.addCases <;>
        cases z using Fin.addCases <;>
        simp only [join, Fin.addCases_left, Fin.addCases_right, false_implies, implies_true]
      all_goals first | exact hr.trans | exact hs.trans

private lemma left_lt {k l} (x y : Fin k) : x.castAdd l < y.castAdd l ↔ x < y := Iff.rfl

private lemma not_right_lt_left {k l} (x : Fin l) (y : Fin k) : ¬ x.natAdd k < y.castAdd l := by
  change ¬ k + x.val < y.val; omega

private lemma adjacent_mixed {k l} (r : Rel k) (s : Rel l) (x : Fin k) (y : Fin l) :
    ¬ adjacent (join r s) (x.castAdd l) (y.natAdd k) := by
  rintro ⟨h, _⟩; simp [join] at h

private lemma adjacent_left {k l} {r : Rel k} {s : Rel l} {a b : Fin k} :
    adjacent (join r s) (a.castAdd l) (b.castAdd l) ↔ adjacent r a b := by
  simp only [adjacent, join, Fin.addCases_left]; apply and_congr_right; intro _
  constructor
  · intro h x; simpa only [left_lt, Fin.addCases_left] using h (x.castAdd l)
  · intro h x; cases x using Fin.addCases
    · simpa only [Fin.addCases_left, left_lt] using h _
    · simp

private lemma adjacent_right {k l} {r : Rel k} {s : Rel l} {a b : Fin l} :
    adjacent (join r s) (a.natAdd k) (b.natAdd k) ↔ adjacent s a b := by
  simp only [adjacent, join, Fin.addCases_right]; apply and_congr_right; intro _
  constructor
  · intro h x; simpa [join] using h (x.natAdd k)
  · intro h x; cases x using Fin.addCases
    · simp
    · simpa only [Fin.natAdd_lt_natAdd_iff, Fin.addCases_right] using h _

-- A crossing or a nested pair of arcs cannot involve both sides of a cut.
private lemma part_mult : Multiplicative @partGood := by
  intro k l r s; simp only [partGood, equiv_join]; constructor
  · rintro ⟨⟨hr, hs⟩, h⟩; constructor
    · refine ⟨hr, fun a b c d => ?_⟩
      simpa [partBad, adjacent_left, join, left_lt] using
        h (a.castAdd l) (b.castAdd l) (c.castAdd l) (d.castAdd l)
    · refine ⟨hs, fun a b c d => ?_⟩
      simpa [partBad, adjacent_right, join] using
        h (a.natAdd k) (b.natAdd k) (c.natAdd k) (d.natAdd k)
  · rintro ⟨⟨hr, ha⟩, ⟨hs, hb⟩⟩; refine ⟨⟨hr, hs⟩, fun a b c d => ?_⟩
    cases a using Fin.addCases <;> cases b using Fin.addCases <;>
      cases c using Fin.addCases <;> cases d using Fin.addCases <;>
      first | (simpa only [partBad, adjacent_left, left_lt, join, Fin.addCases_left] using
                ha _ _ _ _)
            | (simpa only [partBad, adjacent_right, Fin.natAdd_lt_natAdd_iff, join,
                Fin.addCases_right] using hb _ _ _ _)
            | simp [not_right_lt_left, partBad, adjacent_mixed, join]

private abbrev Part (n) := NoncrossingPartition.SetPartition n
private abbrev same {n} (P : Part n) : Rel n := fun x y => P.part x = P.part y

private lemma part_equiv {n} (P : Part n) : Equivalence (same P) :=
  (Setoid.ker P.part).iseqv

private lemma arc_iff {n} (P : Part n) (a b : Fin n) :
    IsPartitionArc P a b ↔ a < b ∧ adjacent (same P) a b := by
  constructor
  · rintro ⟨hab, t, ht, ha, hb, hgap⟩
    have ea := P.part_eq_of_mem ht ha
    refine ⟨hab, ea.trans (P.part_eq_of_mem ht hb).symm, ?_⟩
    intro x hax hxb hx; apply hgap x _ ⟨hax, hxb⟩
    change P.part a = P.part x at hx
    rw [← ea, hx]; exact NoncrossingPartition.mem_part_self ..
  · rintro ⟨hab, he, hgap⟩
    refine ⟨hab, P.part a, NoncrossingPartition.part_mem_parts ..,
      NoncrossingPartition.mem_part_self .., ?_, ?_⟩
    · rw [show P.part a = P.part b from he]; exact NoncrossingPartition.mem_part_self ..
    · rintro x hx ⟨hax, hxb⟩
      exact hgap x hax hxb (P.part_eq_of_mem (NoncrossingPartition.part_mem_parts ..) hx).symm

private lemma part_good_iff {n} (P : Part n) :
    partGood (same P) ↔ IsNoncrossingNonnesting P := by
  constructor
  · rintro ⟨_, h⟩; constructor
    · rintro ⟨a, b, c, d, hab, hbc, hcd, hac, hbd, hne⟩
      exact h a b c d hab hbc hcd (.inl ⟨hac, hbd, hne⟩)
    · rintro a d b c had hbc ⟨hab, hbc', hcd⟩
      exact h a b c d hab hbc' hcd (.inr ⟨((arc_iff ..).mp had).2, ((arc_iff ..).mp hbc).2⟩)
  · rintro ⟨hc, hn⟩; refine ⟨part_equiv P, ?_⟩
    intro a b c d hab hbc hcd bad
    rcases bad with ⟨hac, hbd, hne⟩ | ⟨had, hbc'⟩
    · exact hc ⟨a, b, c, d, hab, hbc, hcd, hac, hbd, hne⟩
    · exact hn a d b c ((arc_iff ..).mpr ⟨hab.trans (hbc.trans hcd), had⟩)
        ((arc_iff ..).mpr ⟨hbc, hbc'⟩) ⟨hab, hbc, hcd⟩

private lemma part_noCut {n} (P : Part n) :
    NoEarlier (same P) n ↔ IsIndecomposablePartition P := by
  apply forall_congr'; intro k; apply forall_congr'; intro _; apply forall_congr'; intro _
  apply not_congr; constructor
  · intro h b hb; obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hb
    have e (y) (hy : y ∈ b) := h x y ((P.part_eq_of_mem hb hx).trans (P.part_eq_of_mem hb hy).symm)
    by_cases h' : x.val < k
    · exact Or.inl fun y hy => (e y hy).mp h'
    · exact Or.inr fun y hy => Nat.le_of_not_gt (fun hh => h' ((e y hy).mpr hh))
  · intro h x y hxy
    have hx := NoncrossingPartition.mem_part_self P x
    have hy : y ∈ P.part x := by
      rw [show P.part x = P.part y from hxy]; exact NoncrossingPartition.mem_part_self ..
    rcases h _ (NoncrossingPartition.part_mem_parts P x) with h' | h'
    · exact ⟨fun _ => h' _ hy, fun _ => h' _ hx⟩
    · exact iff_of_false (Nat.not_lt.mpr (h' _ hx)) (Nat.not_lt.mpr (h' _ hy))

private lemma same_injective (n) : Function.Injective (@same n) := by
  intro P Q eqn
  have parts (x : Fin n) : P.part x = Q.part x := by
    ext y
    rw [P.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _),
      Q.mem_part_iff_part_eq_part (Finset.mem_univ _) (Finset.mem_univ _)]
    exact Iff.of_eq (congrFun (congrFun eqn y) x)
  have blocks (A : Part n) : Set.range A.part = (A.parts : Set _) := by
    simpa only [Finset.coe_univ, Set.image_univ] using
      A.part_surjOn.image_eq_of_mapsTo (fun x _ => NoncrossingPartition.part_mem_parts A x)
  have eq : (P.parts : Set (Finset (Fin n))) = (Q.parts : Set (Finset (Fin n))) := by
    rw [← blocks, ← blocks, funext parts]
  exact Finpartition.ext (Finset.coe_injective eq)

private noncomputable def partModel (n) :
    {P : Part n // IsNoncrossingNonnesting P} ≃ Whole @partGood n := by
  classical
  refine Equiv.ofBijective (fun P => ⟨same P.val, (part_good_iff _).mpr P.property⟩) ⟨?_, ?_⟩
  · intro x y h; exact Subtype.ext (same_injective n (congrArg Subtype.val h))
  · rintro ⟨r, h⟩
    let s : Setoid (Fin n) := ⟨r, h.1⟩
    let P := Finpartition.ofSetoid s
    have eqn : same P = r := by
      funext x y; apply propext
      exact ((P.mem_part_iff_part_eq_part (Finset.mem_univ x) (Finset.mem_univ y)).symm.trans
        Finpartition.mem_part_ofSetoid_iff_rel).trans ⟨h.1.symm, h.1.symm⟩
    exact ⟨⟨P, (part_good_iff P).mp (by rwa [eqn])⟩, Subtype.ext eqn⟩

-- The graph of a permutation is a relation with exactly one entry in each row and column.
private abbrev graph {n} (p : Equiv.Perm (Fin n)) : Rel n := fun x y => p x = y
private def rows {n} (r : Rel n) :=
  (∀ x, ∃ y, r x y) ∧ (∀ x y z, r x y → r x z → y = z)

private lemma exists_add {k l} (p : Fin (k + l) → Prop) :
    (∃ i, p i) ↔ (∃ x : Fin k, p (x.castAdd l)) ∨ ∃ y : Fin l, p (y.natAdd k) := by
  classical
  rw [← not_iff_not]; simp only [not_exists, not_or, Fin.forall_fin_add]

private lemma rows_join {k l} (r : Rel k) (s : Rel l) :
    rows (join r s) ↔ rows r ∧ rows s := by
  simp [rows, Fin.forall_fin_add, exists_add, join, and_and_and_comm]

private lemma flip_join {k l} (r : Rel k) (s : Rel l) :
    Function.swap (join r s) = join (Function.swap r) (Function.swap s) := by
  funext x y
  cases x using Fin.addCases <;> cases y using Fin.addCases <;> simp [Function.swap, join]

-- Keep the chosen positions and their images so an occurrence can be restricted to either side.
private def occurs {n m} (r : Rel n) (π : Fin m → Fin m) :=
  ∃ x y : Fin m → Fin n, StrictMono x ∧ (∀ i j, y i < y j ↔ π i < π j) ∧ ∀ i, r (x i) (y i)

private lemma occurs_graph {n m} (p : Equiv.Perm (Fin n)) (π : Fin m → Fin m) :
    occurs (graph p) π ↔ HasPattern p π := by
  constructor
  · rintro ⟨x, y, hx, hy, h⟩; refine ⟨x, fun _ _ e => hx e, fun i j => ?_⟩
    simpa only [show p (x i) = y i from h i, show p (x j) = y j from h j] using hy i j
  · rintro ⟨x, hx, hy⟩; exact ⟨x, p ∘ x, fun _ _ e => hx _ _ e, hy, fun _ => rfl⟩

-- If the last value is less than the first, an occurrence cannot straddle a cut.
private lemma occurs_join {n k l} {π : Fin (n + 1) → Fin (n + 1)} (hπ : π (Fin.last n) < π 0)
    (r : Rel k) (s : Rel l) : occurs (join r s) π ↔ occurs r π ∨ occurs s π := by
  constructor
  · rintro ⟨x, y, hx, hy, hr⟩
    have hcut (i) := join_cut r s (x i) (y i) (hr i)
    have ends := (hy (Fin.last n) 0).mpr hπ
    by_cases h : (x 0).val < k
    · have last : (x (Fin.last n)).val < k := (hcut _).mpr
        ((show (y (Fin.last n)).val < (y 0).val from ends).trans ((hcut 0).mp h))
      have le (i) : (x i).val < k := lt_of_le_of_lt (hx.monotone (Fin.le_last i)) last
      let X (i) : Fin k := ⟨(x i).val, le i⟩
      let Y (i) : Fin k := ⟨(y i).val, (hcut i).mp (le i)⟩
      refine Or.inl ⟨X, Y, fun _ _ e => hx e, hy, fun i => ?_⟩
      have hi := hr i
      rw [show x i = (X i).castAdd l from Fin.ext rfl,
        show y i = (Y i).castAdd l from Fin.ext rfl] at hi
      simpa only [join, Fin.addCases_left] using hi
    · have ge (i) : k ≤ (x i).val := (Nat.le_of_not_gt h).trans (hx.monotone (Fin.zero_le i))
      have ge' (i) : k ≤ (y i).val :=
        Nat.le_of_not_gt (fun e => (Nat.not_lt.mpr (ge i)) ((hcut i).mpr e))
      let X (i) : Fin l := ⟨(x i).val - k, by have := (x i).isLt; have := ge i; omega⟩
      let Y (i) : Fin l := ⟨(y i).val - k, by have := (y i).isLt; have := ge' i; omega⟩
      have ex (i) : (X i).natAdd k = x i := Fin.ext (Nat.add_sub_of_le (ge i))
      have ey (i) : (Y i).natAdd k = y i := Fin.ext (Nat.add_sub_of_le (ge' i))
      refine Or.inr ⟨X, Y, fun i j e => (Fin.natAdd_lt_natAdd_iff k).mp ?_,
        fun i j => ?_, fun i => ?_⟩
      · simpa only [ex] using hx e
      · rw [← Fin.natAdd_lt_natAdd_iff k, ey, ey]; exact hy i j
      · have hi := hr i; rw [← ex i, ← ey i] at hi; simpa only [join, Fin.addCases_right] using hi
  · rintro (⟨x, y, hx, hy, h⟩ | ⟨x, y, hx, hy, h⟩)
    · exact ⟨fun i => (x i).castAdd l, fun i => (y i).castAdd l, fun _ _ e => hx e,
        fun i j => hy i j, fun i => by simpa [join] using h i⟩
    · exact ⟨fun i => (x i).natAdd k, fun i => (y i).natAdd k,
        fun _ _ e => (Fin.natAdd_lt_natAdd_iff k).mpr (hx e),
        fun i j => (Fin.natAdd_lt_natAdd_iff k).trans (hy i j), fun i => by simpa [join] using h i⟩

private def permGood {n} (r : Rel n) :=
  rows r ∧ rows (Function.swap r) ∧ ¬ occurs r pat321 ∧ ¬ occurs r pat3412

private lemma perm_mult : Multiplicative @permGood := by
  intro _ _ r s
  rw [permGood, rows_join, flip_join, rows_join, occurs_join (π := pat321) (by decide),
    occurs_join (π := pat3412) (by decide)]
  simp only [permGood, not_or]; tauto

private abbrev Avoids {n} (p : Equiv.Perm (Fin n)) := ¬ HasPattern p pat321 ∧ ¬ HasPattern p pat3412

private lemma graph_good {n} (p : Equiv.Perm (Fin n)) : permGood (graph p) ↔ Avoids p := by
  have hr : rows (graph p) := ⟨fun x => ⟨p x, rfl⟩, fun _ _ _ h h' => h.symm.trans h'⟩
  have hs : rows (Function.swap (graph p)) :=
    ⟨fun y => ⟨p.symm y, p.apply_symm_apply y⟩, fun _ _ _ h h' => p.injective (h.trans h'.symm)⟩
  simp only [permGood, hr, hs, true_and, occurs_graph, Avoids]

private noncomputable def permModel (n) :
    {p : Equiv.Perm (Fin n) // Avoids p} ≃ Whole @permGood n := by
  classical
  refine Equiv.ofBijective (fun p => ⟨graph p.val, (graph_good _).mpr p.property⟩) ⟨?_, ?_⟩
  · intro p q e; apply Subtype.ext; apply Equiv.ext; intro x
    have h : graph p.val = graph q.val := congrArg Subtype.val e
    exact Eq.symm ((Iff.of_eq (congrFun (congrFun h x) (p.val x))).mp rfl)
  · rintro ⟨r, h⟩
    choose f hf using h.1.1
    have spec (x y) : r x y ↔ f x = y := ⟨h.1.2 x (f x) y (hf x), fun e => e ▸ hf x⟩
    have surj : Function.Surjective f := fun y => (h.2.1.1 y).imp fun x hx => (spec x y).mp hx
    let p := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr surj, surj⟩
    have eqn : graph p = r := by funext x y; exact propext (spec x y).symm
    exact ⟨⟨p, (graph_good p).mp (by rwa [eqn])⟩, Subtype.ext eqn⟩

-- A permutation mapping the prefix into itself maps it onto itself by finiteness.
private lemma perm_noCut {n} (p : Equiv.Perm (Fin n)) :
    NoEarlier (graph p) n ↔ IsIndecomposablePerm p := by
  apply forall_congr'; intro k; apply forall_congr'; intro _; apply forall_congr'; intro _
  apply not_congr; constructor
  · exact fun h x hx => (h x (p x) rfl).mp hx
  · intro h x y hxy; subst y
    refine ⟨h x, ?_⟩
    let s := {i : Fin n | i.val < k}
    have bij := ((Set.toFinite s).injOn_iff_bijOn_of_mapsTo (f := p) h).mp p.injective.injOn
    intro hx; obtain ⟨z, hz, e⟩ := bij.surjOn hx; exact p.injective e ▸ hz

private noncomputable def restrictModel {n} {G : {n : ℕ} → Rel n → Prop} {A : Type}
    (e : A ≃ Whole G n) (p : A → Prop) (h : ∀ a, p a ↔ NoEarlier (e a).val n) :
    {a // p a} ≃ Prefix G n n :=
  (Equiv.subtypeEquiv e (q := fun r => NoEarlier r.val n) h).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter (@G n) (fun r => NoEarlier r n))

private theorem match_atoms (n : ℕ) (hn : 0 < n) :
    Nonempty (Prefix @partGood n n ≃ Prefix @permGood n n) := by
  let a := restrictModel (partModel n) (fun P => IsIndecomposablePartition P.val)
    (fun P => (part_noCut P.val).symm)
  let b := restrictModel (permModel n) (fun p => IsIndecomposablePerm p.val)
    (fun p => (perm_noCut p.val).symm)
  obtain ⟨ind⟩ := indecomposable_ncnn_equiv_avoid_321_3412 n hn
  exact ⟨a.symm.trans ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans (ind.trans
    ((Equiv.subtypeEquivRight fun _ => and_assoc.symm).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm.trans b))))⟩

end IntervalComponents

open IntervalComponents in
/-- **Corollary 1**: the noncrossing, nonnesting set
partitions of `[n]` are in bijection with `Sₙ(321, 3412)`.

Source: Juan B. Gil, Felix H. Xu, and William Y. Zhu,
"Odd-Indexed Fibonacci Numbers via Pattern-Avoiding
Permutations", INTEGERS 25 (2025), Article A79, Corollary 1. -/
public theorem ncnn_equiv_avoid_321_3412 (n : ℕ) (hn : 1 ≤ n) :
    Nonempty ({P : Finpartition (Finset.univ : Finset (Fin n)) //
        IsNoncrossingNonnesting P} ≃
      {σ : Equiv.Perm (Fin n) // ¬ HasPattern σ pat321 ∧ ¬ HasPattern σ pat3412}) := by
  obtain ⟨e⟩ := match_components part_mult perm_mult match_atoms n hn
  exact ⟨(partModel n).trans (e.trans (permModel n).symm)⟩

end MathlibExt.Combinatorics.Enumerative.OddFibonacciWanted
