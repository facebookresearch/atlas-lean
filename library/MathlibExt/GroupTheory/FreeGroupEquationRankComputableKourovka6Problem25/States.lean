/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FreeGroupEquationRankComputableKourovka6Problem25.Systems
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum

/-!
# Finite descriptions with unbounded implicit alphabets

For a countable alphabet with surjective weights, rename all atoms injectively
by weighted natural numbers. Only the explicit atoms need small indices. A
weight-preserving left inverse on all atoms pulls back even a solution that uses
fresh indices.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.WordCompression

variable {A B V W : Type}

/-- Rename unsigned atoms, retaining the signs. -/
def rename (f : A → B) (w : Word A) := w.map (Prod.map f id)

private lemma rename_eval (f : A → B) (z : V → Word A) (s : Side (A × Bool) V) :
    interpret id (rename f ∘ z) (mapSide (rename f) s) = rename f (interpret id z s) := by
  rw [interpret_mapSide]
  unfold interpret rename
  rw [List.map_flatMap]
  apply List.flatMap_congr
  rintro (w | ⟨v, b⟩) _
  · rfl
  · cases b <;> simp [Sum.elim, FreeGroup.invRev, Function.comp_def, Prod.map]

private lemma rename_red {f : A → B} (hf : Function.Injective f) (w : Word A)
    (h : FreeGroup.IsReduced w) : FreeGroup.IsReduced (rename f w) := by
  rw [FreeGroup.IsReduced, rename, List.isChain_map]
  apply List.IsChain.imp _ h
  exact fun _ _ he h' => he (hf h')

private lemma weight_rename [AddCommMonoid W] (wt : A → W) (wt' : B → W)
    (f : A → B) (h : ∀ a, wt' (f a) = wt a) (w : Word A) :
    weight wt' (rename f w) = weight wt w := by
  simp [weight, rename, Function.comp_def, h]

namespace Equations

/-- A system over weighted natural numbers has small explicit tags when its explicit
letters have indices below `32 * n`. This does not restrict variable images. -/
def SmallTags (q : Equations (ℕ × W) V) (n : ℕ) :=
  ∀ a ∈ (stretches q.sides).flatten, a.1.1 < 32 * n

private lemma index_atoms [Countable A] (l : List A) :
    ∃ f : A → ℕ, Function.Injective f ∧ ∀ a ∈ l, f a < l.length := by
  classical
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat A
  let f (a : A) := if a ∈ l then l.idxOf a else l.length + g a
  refine ⟨f, ?_, ?_⟩
  · intro a b he
    by_cases ha : a ∈ l <;> by_cases hb : b ∈ l <;>
      simp only [f, ha, hb, ↓reduceIte, Nat.add_right_inj] at he
    · exact (List.idxOf_inj ha).mp he
    · have := List.idxOf_lt_length_iff.mpr ha
      omega
    · have := List.idxOf_lt_length_iff.mpr hb
      omega
    · exact hg he
  · intro a ha
    simpa [f, ha] using List.idxOf_lt_length_iff.mpr ha

variable [AddCommMonoid W]

/-- Rename a strict witness over a countable alphabet with weights mapping onto a
commutative additive monoid into the alphabet of weighted natural numbers. The size
and system budgets are unchanged. Only explicit tags are bounded. Any literal solution
of the indicated weights transfers back at the same length bound. -/
theorem reindex [Countable A] {wt : A → W} (onto : Function.Surjective wt)
    {q : Equations A V} {z : V → Word A} {n k : ℕ} (fit : q.Fits n) (h : q.Strict z k) :
    ∃ (t : Equations (ℕ × W) V) (y : V → Word (ℕ × W)), t.Strict y k ∧ t.Fits n ∧
      t.SmallTags n ∧ ∀ j, t.Solution Prod.snd (weight Prod.snd ∘ y) j →
        q.Solution wt (weight wt ∘ z) j := by
  classical
  let l := (stretches q.sides).flatten.map Prod.fst
  obtain ⟨tag, hinj, small⟩ := index_atoms l
  let f (a : A) := (tag a, wt a)
  have hf : Function.Injective f := fun _ _ e => hinj (congrArg Prod.fst e)
  let g : ℕ × W → A := Function.extend f id (fun a => (onto a.2).choose)
  have hg (a) : g (f a) = a := hf.extend_apply id _ a
  have hw (b) : wt (g b) = b.2 := by
    by_cases he : ∃ a, f a = b
    · obtain ⟨a, rfl⟩ := he
      rw [hg]
    · rw [show g b = _ from Function.extend_apply' (f := f) id (fun a => (onto a.2).choose) b he]
      exact (onto b.2).choose_spec
  let t := q.change (mapSide (rename f))
  have hs : t.sides = _ := sides_change q (mapSide (rename f))
  have ht : (stretches t.sides).flatten = rename f (stretches q.sides).flatten := by
    rw [hs, (map_account _ _).2]
    exact List.map_flatten.symm
  refine ⟨t, rename f ∘ z, ?_, ?_, ?_, ?_⟩
  · apply h.transfer _ _ _ (rename_red hf) (rename_eval f z)
    · simpa [rename] using h.size
    · exact fun i => rename_red hf _ (h.reduced i)
  · constructor
    · simpa [hs] using fit.sides_le
    · rw [occurrences, hs, (map_account _ _).1]
      exact fit.vars_le
    · rw [hs, (map_account _ _).2, List.length_map]
      exact fit.stretches_le
    · rw [explicit, ht, rename, List.length_map]
      exact fit.explicit_le
  · intro b hb
    rw [ht] at hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    have htag := small a.1 (List.mem_map_of_mem ha)
    rw [show l.length = q.explicit from List.length_map _] at htag
    exact htag.trans_le fit.explicit_le
  · rintro j ⟨y, hy, len, w⟩
    refine ⟨rename g ∘ y, unchange hy ?_, ?_, ?_⟩
    · have inv (s : Side (A × Bool) V) :
          mapSide (rename g) (mapSide (rename f) s) = s := by
        unfold mapSide
        rw [List.map_map]
        suffices (Sum.map (rename g) (id : V × Bool → V × Bool)) ∘
            (Sum.map (rename f) id) = id by rw [this, List.map_id]
        funext a
        cases a <;> simp [rename, Function.comp_def, Prod.map, hg]
      intro s _ u _ he
      conv_lhs => rw [← inv s, rename_eval]
      conv_rhs => rw [← inv u, rename_eval]
      rw [he]
    · simpa [rename] using len
    · intro i
      rw [Function.comp_apply, weight_rename Prod.snd wt g hw, w]
      exact weight_rename wt Prod.snd f (fun _ => rfl) _

end Equations

private def table (n : ℕ) (f : A → B) (l : List A) (i : Fin n) := (l[i.val]?).map f

private lemma table_inj {n : ℕ} {f : A → B} {l r : List A}
    (hl : l.length ≤ n) (hr : r.length ≤ n)
    (inj : ∀ a ∈ l, ∀ b ∈ r, f a = f b → a = b) (h : table n f l = table n f r) :
    l = r := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < n
  · have he : l[i]?.map f = r[i]?.map f := congrFun h ⟨i, hi⟩
    cases ha : l[i]? <;> cases hb : r[i]? <;>
      simp only [ha, hb, Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at he ⊢
    exact inj _ (List.mem_of_getElem? ha) _ (List.mem_of_getElem? hb) he
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-- A state records a system with bounded explicit tags and a weight for every variable.
The natural indices of letters in a witness are unrestricted. -/
structure State (n : ℕ) (V W : Type) where
  eqns : Equations (ℕ × W) V
  target : V → W
  fit : eqns.Fits n
  small : eqns.SmallTags n

namespace State

variable {n : ℕ}

private abbrev Row (n : ℕ) (V W : Type) :=
  Fin (3 * n) → Option ((Fin (32 * n) → Option ((Fin (32 * n + 1) × W) × Bool)) ⊕ (V × Bool))

private def storeLetter (n : ℕ) (a : (ℕ × W) × Bool) : (Fin (32 * n + 1) × W) × Bool :=
  ((⟨a.1.1 % (32 * n + 1), Nat.mod_lt _ (by omega)⟩, a.1.2), a.2)

private def row (n : ℕ) (s : Side ((ℕ × W) × Bool) V) : Row n V W :=
  table (3 * n) (Sum.map (table (32 * n) (storeLetter n)) id) s

private def record (q : State n V W) :=
  (q.target, table n (Prod.map (row n) (row n)) q.eqns)

private lemma side_length (q : State n V W) {s} (hs : s ∈ q.eqns.sides) : s.length ≤ 3 * n := by
  have sum (t : Side ((ℕ × W) × Bool) V) :
      t.length = (t.filterMap Sum.getLeft?).length + slots t := by
    induction t with
    | nil => rfl
    | cons a t ih =>
      cases a <;> simp [slots, List.filterMap_cons, Sum.getLeft?, Sum.getRight?] at * <;> omega
  have h := (List.sublist_flatten_of_mem hs).length_le
  rw [sum q.eqns.sides.flatten] at h
  have h₁ : (q.eqns.sides.flatten.filterMap Sum.getLeft?).length ≤ 2 * n := q.fit.stretches_le
  have h₂ : slots q.eqns.sides.flatten ≤ n := q.fit.vars_le
  omega

private lemma row_inj (q q' : State n V W) {s t} (hs : s ∈ q.eqns.sides)
    (ht : t ∈ q'.eqns.sides) (he : row n s = row n t) : s = t := by
  apply table_inj (side_length q hs) (side_length q' ht) _ he
  rintro (u | i) hu (v | j) hv e <;>
    simp only [Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq, id_eq, reduceCtorEq] at e ⊢
  · have hu' : u ∈ stretches q.eqns.sides :=
      List.mem_filterMap.mpr ⟨_, List.mem_flatten.mpr ⟨_, hs, hu⟩, rfl⟩
    have hv' : v ∈ stretches q'.eqns.sides :=
      List.mem_filterMap.mpr ⟨_, List.mem_flatten.mpr ⟨_, ht, hv⟩, rfl⟩
    apply table_inj ((List.sublist_flatten_of_mem hu').length_le.trans q.fit.explicit_le)
      ((List.sublist_flatten_of_mem hv').length_le.trans q'.fit.explicit_le) _ e
    rintro ⟨⟨a, w⟩, b⟩ ha ⟨⟨a', w'⟩, b'⟩ ha' hab
    have l : a < 32 * n := q.small _ (List.mem_flatten.mpr ⟨_, hu', ha⟩)
    have r : a' < 32 * n := q'.small _ (List.mem_flatten.mpr ⟨_, hv', ha'⟩)
    simpa [storeLetter, Fin.mk.injEq, Nat.mod_eq_of_lt (Nat.lt_succ_of_lt l),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_lt r)] using hab
  · exact e

private lemma record_inj : Function.Injective (record (n := n) (V := V) (W := W)) := by
  have len (q : State n V W) : q.eqns.length ≤ n := by
    apply le_trans _ q.fit.sides_le
    generalize q.eqns = l
    induction l with
    | nil => exact le_rfl
    | cons e l ih =>
      simp only [Equations.sides, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at *
      omega
  intro q q' h
  have he : q.eqns = q'.eqns := by
    apply table_inj (len q) (len q') _ (congrArg Prod.snd h)
    intro a ha b hb e
    exact Prod.ext (row_inj q q' (List.mem_flatMap.mpr ⟨_, ha, by simp⟩)
      (List.mem_flatMap.mpr ⟨_, hb, by simp⟩) (congrArg Prod.fst e))
      (row_inj q q' (List.mem_flatMap.mpr ⟨_, ha, by simp⟩)
      (List.mem_flatMap.mpr ⟨_, hb, by simp⟩) (congrArg Prod.snd e))
  have ht : q.target = q'.target := congrArg Prod.fst h
  cases q
  cases q'
  simp_all

/-- Size of the padded table space for budget `n`, `v` variables and `w` possible weights. -/
def count (n v w : ℕ) : ℕ :=
  let words := ((32 * n + 1) * w * 2 + 1) ^ (32 * n)
  let rows := (words + v * 2 + 1) ^ (3 * n)
  w ^ v * (rows * rows + 1) ^ n

/-- The number of states on finite variable and weight types is bounded by the number
of padded tables. -/
theorem count_bound [Fintype V] [Fintype W] (n : ℕ) :
    ∃ ft : Fintype (State n V W),
      @Fintype.card _ ft ≤ count n (Fintype.card V) (Fintype.card W) := by
  classical
  let fr : Fintype (Row n V W) := inferInstance
  let ft := Fintype.ofInjective _ (record_inj (n := n) (V := V) (W := W))
  refine ⟨ft, ?_⟩
  simpa [fr, Row, count, Fintype.card_fun] using
    Fintype.card_le_of_injective _ (record_inj (n := n) (V := V) (W := W))

/-- One step restoring both packings multiplies the length bound plus one by at most
this factor. -/
def factor (n : ℕ) := (40 * n * runBound (40 * n) + 1) * 2 + (2 * runBound (40 * n) + 1)

private lemma factor_bound (n j : ℕ) :
    Equations.runCost n (2 * j + 2) + 1 ≤ factor n * (j + 1) := by
  rw [factor, Nat.add_mul, Nat.mul_assoc, Nat.mul_add 2 j, Nat.mul_one]
  unfold Equations.runCost
  have := Nat.le_mul_of_pos_right (2 * runBound (40 * n) + 1) (by omega : 0 < j + 1)
  omega

private lemma descend {S : Type} [Fintype S] (good sol : S → ℕ → Prop) (b : ℕ)
    (base : ∀ t, good t 0 → sol t 0)
    (step : ∀ t k, good t (k + 1) → ∃ u, good u k ∧
      ∀ j, sol u j → ∃ l, sol t l ∧ l + 1 ≤ b * (j + 1))
    (s : S) (h : ∃ k, good s k) :
    ∃ j, sol s j ∧ j + 1 ≤ (b + 1) ^ Fintype.card S := by
  classical
  let before (k : ℕ) := Finset.univ.filter fun t => ∃ j < k, good t j
  have aux (k : ℕ) (t : S) (ht : good t k) :
      ∃ j, sol t j ∧ j + 1 ≤ (b + 1) ^ (before k).card := by
    induction k using Nat.strong_induction_on generalizing t with
    | ind k ih =>
      cases k with
      | zero => exact ⟨0, base t ht, Nat.one_le_pow _ _ (by omega)⟩
      | succ k =>
        obtain ⟨u, hu, up⟩ := step t k ht
        have ex : ∃ j, good u j := ⟨_, hu⟩
        have lt := Nat.lt_succ_of_le (Nat.find_min' ex hu)
        obtain ⟨j, hj, bound⟩ := ih _ lt u (Nat.find_spec ex)
        obtain ⟨l, hl, cost⟩ := up j hj
        have strict : before (Nat.find ex) ⊂ before (k + 1) := by
          constructor
          · intro v hv
            obtain ⟨hv, i, hi, he⟩ := Finset.mem_filter.mp hv
            exact Finset.mem_filter.mpr ⟨hv, i, hi.trans lt, he⟩
          · intro rev
            have mem : u ∈ before (k + 1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, Nat.lt_succ_self _, hu⟩
            obtain ⟨_, i, hi, hg⟩ := Finset.mem_filter.mp (rev mem)
            exact Nat.find_min ex hi hg
        refine ⟨l, hl, cost.trans ?_⟩
        have le := Nat.pow_le_pow_right (Nat.succ_pos b) (Finset.card_lt_card strict)
        rw [pow_succ'] at le
        exact (Nat.mul_le_mul (Nat.le_succ b) bound).trans le
  obtain ⟨k, hk⟩ := h
  obtain ⟨j, hs, hj⟩ := aux k s hk
  exact ⟨j, hs, hj.trans (Nat.pow_le_pow_right (Nat.succ_pos b) (Finset.card_le_univ _))⟩

/-- Length bound for a system with budgets `n`, `v` variables and `w` possible weights. -/
def limit (n v w : ℕ) := (factor n + 1) ^ count n v w

/-- With finitely many variables and weights, a countable alphabet with surjective weights
in a commutative additive monoid killed by two, and system budget `n`, any strict solution
has a bounded literal replacement with the same variable weights. -/
theorem short [Fintype V] [Fintype W] [AddCommMonoid W] [Countable A]
    {wt : A → W} (onto : Function.Surjective wt) (two : ∀ w : W, 2 • w = 0)
    {q : Equations A V} {z : V → Word A} {k : ℕ} (fit : q.Fits n) (h : q.Strict z k) :
    ∃ j ≤ limit n (Fintype.card V) (Fintype.card W), q.Solution wt (weight wt ∘ z) j := by
  classical
  obtain ⟨ft, hcount⟩ := count_bound (V := V) (W := W) n
  let good (s : State n V W) (j : ℕ) :=
    ∃ y, s.eqns.Strict y j ∧ weight Prod.snd ∘ y = s.target
  let sol (s : State n V W) := s.eqns.Solution Prod.snd s.target
  have base (t) (ht : good t 0) : sol t 0 := by
    obtain ⟨y, hy, he⟩ := ht
    exact ⟨y, hy.solves, hy.size, congrFun he⟩
  have step (t) (i) (ht : good t (i + 1)) : ∃ u, good u i ∧
      ∀ j, sol u j → ∃ l, sol t l ∧ l + 1 ≤ factor n * (j + 1) := by
    obtain ⟨y, hy, he⟩ := ht
    obtain ⟨r, b, hr, hf, hb⟩ := Equations.round Prod.snd two t.fit hy
    have sur : Function.Surjective (Prod.snd : ℕ × W → W) := fun w => ⟨(0, w), rfl⟩
    obtain ⟨u, a, ha, hu, hs, back⟩ :=
      Equations.reindex (Equations.roundWeight_surjective sur) hf hr
    refine ⟨⟨u, weight Prod.snd ∘ a, hu, hs⟩, ⟨a, ha, rfl⟩, fun j hj => ⟨_, ?_, factor_bound n j⟩⟩
    unfold sol
    rw [← he]
    exact hb _ (back _ hj)
  obtain ⟨t, y, ht, hf, hs, up⟩ := Equations.reindex onto fit h
  let s : State n V W := ⟨t, weight Prod.snd ∘ y, hf, hs⟩
  obtain ⟨j, hj, bound⟩ := descend good sol (factor n) base step s ⟨k, y, ht, rfl⟩
  exact ⟨j, (Nat.le_succ _).trans (bound.trans (Nat.pow_le_pow_right (Nat.succ_pos _) hcount)),
    up j hj⟩

end State

end MathlibExt.GroupTheory.WordCompression
