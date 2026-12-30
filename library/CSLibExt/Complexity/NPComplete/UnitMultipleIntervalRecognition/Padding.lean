/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Private double stars

To reserve a piece at an old vertex, connect it to the two centres of a double star.
Each centre has `2d - 1` private leaves in addition to the edge between centres.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Switch

/-- A label at a site: the original vertex or a vertex in one of its private double stars.
The last option distinguishes a centre (`none`) from one of its leaves. -/
abbrev Label (d : ℕ) := Σ r : Role, Option (Fin (d - slots r) × Bool × Option (Fin (2*d-1)))

/-- Edges within a padded vertex, including its links to the two centres of each star. -/
def star {d : ℕ} (a b : Label d) : Prop := a.1 = b.1 ∧ match a.2, b.2 with
  | none, none => False
  | none, some (_, _, l) | some (_, _, l), none => l = none
  | some (i, x, l), some (j, y, r) => i.val = j.val ∧
      ((x ≠ y ∧ l = none ∧ r = none) ∨ (x = y ∧ (l = none ↔ r ≠ none)))

variable {S : Type} (W : Wiring S) (d : ℕ)

/-- Switch adjacency on original vertices, with one double star for each reserved piece. -/
def Padded (x y : S × Label d) : Prop :=
  (x.2.2 = none ∧ y.2.2 = none ∧ Edge W (x.1, x.2.1) (y.1, y.2.1)) ∨
    (x.1 = y.1 ∧ star x.2 y.2)

/-- Every vertex of the padded graph is assigned exactly `d` pieces. -/
abbrev Full := Drawing (fun _ : S × Label d => d) (Padded W d)

section Removal

variable {W d}

private abbrev Leaf (d : ℕ) := Fin (2 * d - 1)
private abbrev Res (d : ℕ) (x : S × Role) := Fin (d - slots x.2)

private def old (d : ℕ) (x : S × Role) : S × Label d := (x.1, ⟨x.2, none⟩)

private def branch (x : S × Role) (a : Res d x) (b : Bool) (l : Option (Leaf d)) : S × Label d :=
  (x.1, ⟨x.2, some (a, b, l)⟩)

private def around (x : S × Role) (a : Res d x) (b : Bool) : Option (Leaf d) → S × Label d
  | none => branch x a (!b) none
  | some j => branch x a b (some j)

private theorem center (hd : 2 ≤ d) (D : Full W d) (x : S × Role) (a : Res d x) (b : Bool) :
    Filled D (branch x a b none) (fun u => u ∈ Set.range (around x a b)) := by
  apply filled D (around x a b)
  · simp [Leaf]; omega
  · exact fun _ => Iff.rfl
  · rintro (_ | j) <;> cases b <;> simp [Padded, star, around, branch]
  · rintro (_ | j) (_ | l) <;> cases b <;> simp [Padded, star, around, branch]

-- Moving toward an unrelated vertex from either centre, a piece of the old vertex
-- would have to meet the next neighbour. That neighbour cannot be a private leaf.
private theorem isolated {x : S × Role} {a : Res d x} {D : Full W d} (hd : 2 ≤ d)
    {i j : Fin d} (h : Near (D.loc (old d x) i) (D.loc (branch x a false none) j))
    {y : S × Label d} (hn : ∀ b, branch x a b none ≠ y ∧ ¬ Padded W d (branch x a b none) y)
    {k} : ¬ Near (D.loc (old d x) i) (D.loc y k) := by
  intro g
  let c b := branch x a b none
  let z := D.loc (old d x) i
  let w := D.loc y k
  have move (b : Bool) (p : Fin d) (hp : Near z (D.loc (c b) p)) :
      ∃ q, Near z (D.loc (c (!b)) q) ∧ Near (D.loc (c b) p) (D.loc (c (!b)) q) ∧
        ((w < D.loc (c (!b)) q ∧ D.loc (c (!b)) q < D.loc (c b) p) ∨
          (D.loc (c b) p < D.loc (c (!b)) q ∧ D.loc (c (!b)) q < w)) := by
    have only (l) (u : Fin d) (hu : Near z (D.loc (around x a b l) u)) : l = none := by
      cases l with
      | none => rfl
      | some l =>
        have := D.sound (u := old d x) (v := branch x a b (some l)) (i := i) (j := u)
          (by simp [old, branch]) hu
        simp [Padded, star, old, branch] at this
    have no : ¬ Near (D.loc (c b) p) w := fun hh => (hn b).2 (D.sound (hn b).1 hh)
    obtain ⟨_, _, u, v, ⟨l, rfl⟩, ⟨r, rfl⟩, _, hl, hr, lt, gt⟩ := (center hd D x a b).sides p
    change Near (D.loc (c b) p) _ at hl hr
    change _ < D.loc (c b) p at lt
    change D.loc (c b) p < _ at gt
    have hh : Near z w := g
    unfold Near at no hp hh
    rw [not_and_or] at no
    rcases no with no | no
    · have hh' := hl.1
      have ht : Near z (D.loc (around x a b l) u) := by constructor <;> linarith
      obtain rfl := only l u ht
      exact ⟨u, ht, hl, .inl ⟨by change w < D.loc (around x a b none) u; linarith, lt⟩⟩
    · have hh' := hr.2
      have ht : Near z (D.loc (around x a b r) v) := by constructor <;> linarith
      obtain rfl := only r v ht
      exact ⟨v, ht, hr, .inr ⟨gt, by change D.loc (around x a b none) v < w; linarith⟩⟩
  obtain ⟨q, hq, hpq, ht⟩ := move false j h
  obtain ⟨l, _, hql, ht'⟩ := move true q hq
  have he : j = l := (center hd D x a false).unique (u := c true) ⟨none, rfl⟩ hpq hql.symm
  subst l
  simp only [Bool.not_false, Bool.not_true] at ht ht'
  rcases ht with ht | ht <;> rcases ht' with ht' | ht' <;> linarith

private theorem reserve (hd : 2 ≤ d) (D : Full W d) (x : S × Role) :
    ∃ g : Fin (slots x.2) → Fin d, Function.Injective g ∧
      ∀ y : S × Role, x ≠ y → ∀ i j, Near (D.loc (old d x) i) (D.loc (old d y) j) →
        i ∈ Set.range g := by
  classical
  choose f t h using fun a : Res d x => D.hit (u := old d x) (v := branch x a false none)
    (by simp [old, branch, Padded, star])
  have hi : Function.Injective f := by
    intro a b he
    have hab : a.val ≠ b.val → False := by
      intro ha
      apply isolated hd (h a) (y := branch x b false none) (k := t b)
      · intro c
        simp [branch, Padded, star, ha, show a ≠ b from fun e => ha (congrArg Fin.val e)]
      · rw [he]; exact h b
    exact Fin.ext (not_not.mp hab)
  let T := (Finset.univ.image f)ᶜ
  have hc : Fintype.card ↥T = slots x.2 := by
    have hk : slots x.2 ≤ d := by cases x.2 <;> simp [slots] <;> omega
    simp only [Fintype.card_coe, T, Finset.card_compl, Finset.card_image_of_injective _ hi,
      Finset.card_univ, Res, Fintype.card_fin]
    omega
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, ?_⟩
  intro y hxy i j hij
  have hn : x.1 = y.1 → x.2 ≠ y.2 := fun h1 h2 => hxy (Prod.ext h1 h2)
  have hm : i ∈ T := by
    apply Finset.mem_compl.mpr
    intro hmem
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hmem
    apply isolated hd (h a) (y := old d y) (k := j) _ hij
    intro b
    simp [old, branch, Padded, star]
    tauto
  exact ⟨e.symm ⟨i, hm⟩, by simp⟩

end Removal

/-- For `d ≥ 2`, removing one piece for each private double star from a drawing of the
padded network leaves a drawing with the original piece counts. -/
theorem strip (hd : 2 ≤ d) (D : Full W d) : Nonempty (Realization W) := by
  choose g hi hg using reserve hd D
  refine ⟨⟨fun x i => D.loc (old d x) (g x i), fun x i j h => hi x (D.apart _ _ _ h), ?_, ?_⟩⟩
  · intro x y hxy i j h
    have hn : old d x ≠ old d y := by
      intro he
      exact hxy (congrArg (fun p : S × Label d => (p.1, p.2.1)) he)
    simpa [Padded, old, star] using D.sound hn h
  · intro x y hxy
    have hn : x ≠ y := by
      rintro rfl
      rcases x with ⟨s, r⟩
      cases r <;> simp [Edge, wire, W.moves] at hxy
    obtain ⟨i, j, hij⟩ := D.hit (u := old d x) (v := old d y) (.inl ⟨rfl, rfl, hxy⟩)
    obtain ⟨p, rfl⟩ := hg x y hn i j hij
    obtain ⟨q, rfl⟩ := hg y x hn.symm j _ hij.symm
    exact ⟨p, q, hij⟩

section Construction

variable {d W}

-- Put finitely many bounded sets of coordinates on one line. A pair of coordinates
-- then meets just when they are in the same set and already met there.
private theorem separate {Z I : Type} [Finite I] (p : I → Z × ℝ) :
    ∃ f : I → ℝ, ∀ i j, Near (f i) (f j) ↔ (p i).1 = (p j).1 ∧ Near (p i).2 (p j).2 := by
  classical
  let R := Set.range fun i => (p i).1
  let _ := (Set.finite_range fun i => (p i).1).fintype
  let e (i : I) := Fintype.equivFin R ⟨(p i).1, Set.mem_range_self i⟩
  have eq (i j : I) : e i = e j ↔ (p i).1 = (p j).1 := by
    simp [e, Subtype.ext_iff]
  obtain ⟨m, hm⟩ := (Set.finite_range (fun i => |(p i).2|)).bddAbove
  have bound (i : I) : -(m : ℝ) ≤ (p i).2 ∧ (p i).2 ≤ m :=
    abs_le.mp (hm (Set.mem_range_self i))
  let f (i : I) := ((e i).val : ℝ) * (2 * m + 21) + (p i).2
  have gap (i j) (h : e i < e j) : f i + 20 < f j := by
    have hle : ((e i).val : ℝ) + 1 ≤ (e j).val := by
      exact_mod_cast (show (e i).val + 1 ≤ (e j).val from h)
    have hmul := mul_le_mul_of_nonneg_right hle (show 0 ≤ 2 * m + 21 by linarith [bound i])
    unfold f
    linarith [bound i, bound j]
  refine ⟨f, fun i j => ⟨fun h => ?_, ?_⟩⟩
  · have he : e i = e j := by
      rcases lt_trichotomy (e i) (e j) with hlt | he | hgt
      · exact False.elim ((gap _ _ hlt).not_ge h.2)
      · exact he
      · exact False.elim ((gap _ _ hgt).not_ge h.1)
    refine ⟨(eq i j).mp he, ?_⟩
    unfold Near f at h
    rw [he] at h
    constructor <;> linarith
  · rintro ⟨he, h⟩
    unfold Near at h
    unfold Near f
    rw [(eq i j).mpr he]
    constructor <;> linarith

-- In each private region the two centres start at 30 and 50. Their remaining pieces
-- have a leaf on each side, in separate triples. Only a leaf's first piece is used.
private def peg (b : Bool) : Option (Leaf d) → ℕ → ℕ
  | none, i => if i = 0 then (if b then 50 else 30) else 200 * i + (if b then 100 else 0)
  | some t, _ => if t.val = 0 then (if b then 70 else 10)
      else 200 * ((t.val + 1) / 2) + (if b then 100 else 0) + 40 * (t.val % 2) - 20

private def extra (b : Bool) (l : Option (Leaf d)) (i : ℕ) : Option (Bool × ℕ × ℕ) :=
  match l with
  | none => none
  | some t => if i = 0 then none else some (b, t.val, i)

private theorem peg_root (b : Bool) (l : Option (Leaf d)) (i : ℕ)
    (h : Near 40 (peg b l i)) : l = none := by
  unfold Near at h
  norm_cast at h
  cases l with
  | none => rfl
  | some t => cases b <;> simp only [peg] at h <;> split_ifs at h <;> omega

private theorem peg_only (b c : Bool) (l r : Option (Leaf d)) (i j : ℕ)
    (he : extra b l i = extra c r j) (h : Near (peg b l i) (peg c r j)) :
    (b = c ∧ l = r ∧ i = j) ∨
      (b ≠ c ∧ l = none ∧ r = none) ∨ (b = c ∧ (l = none ↔ r ≠ none)) := by
  unfold Near at h
  norm_cast at h
  cases l <;> cases r <;> cases b <;> cases c <;>
    simp [extra, peg, Fin.ext_iff] at he h ⊢ <;> split_ifs at * <;> simp_all <;> omega

private theorem peg_hit (hd : 2 ≤ d) (b c : Bool) (l r : Option (Leaf d))
    (h : (b ≠ c ∧ l = none ∧ r = none) ∨ (b = c ∧ (l = none ↔ r ≠ none))) :
    ∃ i j : Fin d, extra b l i = extra c r j ∧ Near (peg b l i) (peg c r j) := by
  let z : Fin d := ⟨0, by omega⟩
  have leaf (b : Bool) (t : Leaf d) :
      ∃ i : Fin d, extra (d := d) b none i.val = extra b (some t) z.val ∧
        Near (peg (d := d) b none i.val) (peg b (some t) z.val) := by
    have ht := t.isLt
    refine ⟨⟨(t.val + 1) / 2, by omega⟩, by simp [extra, z], ?_⟩
    unfold Near
    norm_cast
    cases b <;> simp only [peg] <;> split_ifs <;> omega
  rcases h with ⟨hne, rfl, rfl⟩ | ⟨rfl, h⟩
  · exact ⟨z, z, rfl, by cases b <;> cases c <;> simp [Near, peg, z] <;> norm_num⟩
  · cases l <;> cases r <;> simp at h
    · exact (leaf b _).imp fun i hi => ⟨z, hi⟩
    · rename_i t
      obtain ⟨j, he, hj⟩ := leaf b t
      exact ⟨z, j, he.symm, hj.symm⟩

private abbrev Region (S : Type) := Option ((S × Role) × ℕ × Option (Bool × ℕ × ℕ))

private def sitePos (D : Realization W) (v : S × Label d) (i : Fin d) : Region S × ℝ :=
  let x := (v.1, v.2.1)
  match v.2.2 with
  | none => if hi : i.val < slots x.2 then (none, D.loc x ⟨i.val, hi⟩)
      else (some (x, i.val - slots x.2, none), 40)
  | some (a, b, l) => (some (x, a.val, extra b l i), peg b l i)

private def Meet (D : Realization W) (x y : S × Label d) (i j : Fin d) : Prop :=
  (sitePos D x i).1 = (sitePos D y j).1 ∧ Near (sitePos D x i).2 (sitePos D y j).2

private theorem site_only (D : Realization W) (x y : S × Label d) (i j : Fin d)
    (h : Meet D x y i j) : Padded W d x y ∨ (x = y ∧ i = j) := by
  rcases x with ⟨s, r, _ | ⟨a, b, l⟩⟩ <;> rcases y with ⟨t, u, _ | ⟨a', c, l'⟩⟩ <;>
    simp only [Meet, sitePos] at h
  · split_ifs at h with hi hj hj <;> simp only [Option.some.injEq, Prod.mk.injEq,
      false_and, true_and, and_true] at h
    · by_cases he : (s, r) = (t, u)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        have := D.apart _ _ _ h
        have hv := congrArg Fin.val this
        exact .inr ⟨rfl, Fin.ext hv⟩
      · exact .inl (.inl ⟨rfl, rfl, D.sound he h⟩)
    · obtain ⟨⟨⟨rfl, rfl⟩, he⟩, _⟩ := h
      exact .inr ⟨rfl, Fin.ext (by omega)⟩
  · split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq, false_and] at h
    obtain ⟨⟨⟨rfl, rfl⟩, _⟩, hh⟩ := h
    exact .inl (.inr ⟨rfl, rfl, peg_root c l' j hh⟩)
  · split_ifs at h <;> simp only [Option.some.injEq, Prod.mk.injEq, false_and] at h
    obtain ⟨⟨⟨rfl, rfl⟩, _⟩, hh⟩ := h
    exact .inl (.inr ⟨rfl, rfl, peg_root b l i hh.symm⟩)
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨⟨rfl, rfl⟩, ha, he⟩, hh⟩ := h
    obtain rfl := Fin.ext ha
    rcases peg_only b c l l' i j he hh with ⟨rfl, rfl, hij⟩ | h'
    · exact .inr ⟨rfl, Fin.ext hij⟩
    · exact .inl (.inr ⟨rfl, rfl, rfl, h'⟩)

private theorem root_hit (hd : 2 ≤ d) (D : Realization W) (x : S × Role) (a : Res d x) (b : Bool) :
    ∃ i j, Meet D (old d x) (branch x a b none) i j := by
  have ha := a.isLt
  refine ⟨⟨slots x.2 + a.val, by omega⟩, ⟨0, by omega⟩, ?_⟩
  simp only [Meet, sitePos, old, branch, extra, peg, not_lt_of_ge (Nat.le_add_right _ _),
    ↓reduceDIte, Nat.add_sub_cancel_left]
  cases b <;> norm_num [Near]

private theorem site_hit (hd : 2 ≤ d) (D : Realization W) (x y : S × Label d)
    (h : Padded W d x y) : ∃ i j, Meet D x y i j := by
  rcases x with ⟨s, r, _ | ⟨a, b, l⟩⟩ <;> rcases y with ⟨t, u, _ | ⟨a', c, l'⟩⟩ <;>
    simp only [Padded, star, reduceCtorEq, true_and, false_and, and_false, or_false,
      false_or] at h
  · obtain ⟨i, j, hij⟩ := D.hit h
    have hi : i.val < slots r := i.isLt
    have hj : j.val < slots u := j.isLt
    have hr : slots r ≤ d := by cases r <;> simp [slots] <;> omega
    have hu : slots u ≤ d := by cases u <;> simp [slots] <;> omega
    exact ⟨⟨i, by omega⟩, ⟨j, by omega⟩, by simpa [Meet, sitePos, hi, hj] using hij⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h
    exact root_hit hd D (s, r) a' c
  · obtain ⟨rfl, rfl, rfl⟩ := h
    obtain ⟨i, j, he, hn⟩ := root_hit hd D (s, r) a b
    exact ⟨j, i, he.symm, hn.symm⟩
  · obtain ⟨rfl, rfl, ha, h⟩ := h
    obtain ⟨i, j, he, hn⟩ := peg_hit hd b c l l' h
    exact ⟨i, j, by simp [sitePos, ha, he], hn⟩

end Construction

/-- For `d ≥ 2`, a drawing of a finite switch network extends to a drawing with `d` pieces
per vertex by placing the private stars in separate regions. -/
theorem extend [Finite S] (hd : 2 ≤ d) (D : Realization W) : Nonempty (Full W d) := by
  classical
  let _ := Fintype.ofFinite S
  obtain ⟨g, h⟩ := separate (fun p : (S × Label d) × Fin d => sitePos D p.1 p.2)
  refine ⟨⟨fun x i => g (x, i), ?_, ?_, ?_⟩⟩
  · intro x i j hij
    rcases site_only D x x i j ((h _ _).mp hij) with hloop | he
    · rcases x with ⟨s, r, _ | ⟨a, b, l⟩⟩
      · cases r <;> simp [Padded, Edge, wire, W.moves, star] at hloop
      · simp [Padded, star] at hloop
    · exact he.2
  · intro x y hn i j hij
    exact (site_only D x y i j ((h _ _).mp hij)).resolve_right fun he => hn he.1
  · intro x y he
    obtain ⟨i, j, hij⟩ := site_hit hd D x y he
    exact ⟨i, j, (h _ _).mpr hij⟩

end MetaMathlibExt.Complexity.NPComplete.UnitMultipleIntervalRecognition.Switch
