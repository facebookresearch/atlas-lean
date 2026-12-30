/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LatinSquare.Orthogonal
public import MathlibExt.Geometry.ProjectiveCompletionAffinePlane
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Complete families of Latin squares and affine planes

Bose's equivalence uses the affine incidence axioms from
`MathlibExt.Geometry.ProjectiveCompletionAffinePlane`.
Unlike a linear space with variable block sizes, every line here has the prescribed order and
Playfair's parallel axiom holds.
-/

open Function WantedExt.Geometry.ProjectiveCompletionAffinePlaneWanted

namespace IsMOLS

variable {n : ℕ}

-- Two distinguished directions and one for each square.
private abbrev MolsDir (n : ℕ) := Option (Option (Fin (n - 1)))

private def MolsPairs {P : Type} (f : MolsDir n → P → Fin n) : Prop :=
  ∀ ⦃d e⦄, d ≠ e → Bijective (fun x => (f d x, f e x))

private theorem mols_grid_pair {L : Fin (n - 1) → Fin n → Fin n → Fin n} (h : IsMOLS L) :
    ∃ f : MolsDir n → Fin n × Fin n → Fin n, MolsPairs f := by
  let f (d : MolsDir n) (p : Fin n × Fin n) : Fin n :=
    d.elim p.1 fun j => j.elim p.2 fun i => L i p.1 p.2
  refine ⟨f, ?_⟩
  intro d e hde
  apply Finite.injective_iff_bijective.mp
  rintro ⟨x, y⟩ ⟨x', y'⟩ eq
  obtain ⟨hd, he⟩ := Prod.mk.inj eq
  rcases d with _ | (_ | i) <;> rcases e with _ | (_ | j) <;>
    simp only [f, Option.elim] at hd he
  · exact (hde rfl).elim
  · exact Prod.ext hd he
  · subst x'; exact Prod.ext rfl ((h.row j x).1 he)
  · exact Prod.ext he hd
  · exact (hde rfl).elim
  · subst y'; exact Prod.ext ((h.col j y).1 he) rfl
  · subst x'; exact Prod.ext rfl ((h.row i x).1 hd)
  · subst y'; exact Prod.ext ((h.col i y).1 hd) rfl
  · have hij : i ≠ j := fun eq => hde (by rw [eq])
    exact (h.orthogonal hij).1 (Prod.ext hd he)

private theorem mols_agreement {P : Type} (hn : 2 ≤ n) {f : MolsDir n → P → Fin n}
    (h : MolsPairs f) (p q : P) : ∃ d, f d p = f d q := by
  by_cases same : f none p = f none q
  · exact ⟨none, same⟩
  -- The n nonvertical lines through p meet the vertical line through q at distinct points.
  choose r hr using fun i : Option (Fin (n - 1)) =>
    (h (show none ≠ some i by simp)).2 (f none q, f (some i) p)
  have h₀ i : f none (r i) = f none q := (Prod.mk.inj (hr i)).1
  have h₁ i : f (some i) (r i) = f (some i) p := (Prod.mk.inj (hr i)).2
  let g i := f (some none) (r i)
  have inj : Injective g := by
    intro i j eq
    have e : r i = r j := (h (show none ≠ some none by simp)).1
      (Prod.ext ((h₀ i).trans (h₀ j).symm) eq)
    by_contra hij
    have ep : r i = p := (h (show some i ≠ some j by simpa)).1
      (Prod.ext (h₁ i) (by rw [e]; exact h₁ j))
    exact same (ep ▸ h₀ i)
  have bg := (Fintype.bijective_iff_injective_and_card g).2 ⟨inj, by simp; omega⟩
  obtain ⟨i, hi⟩ := bg.2 (f (some none) q)
  have e : r i = q := (h (show none ≠ some none by simp)).1 (Prod.ext (h₀ i) hi)
  exact ⟨some i, (h₁ i).symm.trans (congrArg _ e)⟩

private theorem plane_of_columns {P : Type} (hn : 2 ≤ n) {f : MolsDir n → P → Fin n}
    (h : MolsPairs f) :
    ∃ (B : Type) (_inc : Membership P B), AffinePlane P B ∧
      ∀ l : B, Nat.card {p : P // p ∈ l} = n := by
  let inc : Membership P (MolsDir n × Fin n) := ⟨fun l p => f l.1 p = l.2⟩
  have uniq {p q : P} (hne : p ≠ q) {d e} (hd : f d p = f d q) (he : f e p = f e q) : d = e :=
    by_contra fun hde => hne ((h hde).1 (Prod.ext hd he))
  refine ⟨_, inc, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p q hpq
    obtain ⟨d, hd⟩ := mols_agreement hn h p q
    refine ⟨(d, f d p), ⟨rfl, hd.symm⟩, ?_⟩
    rintro ⟨e, b⟩ ⟨hp : f e p = b, hq : f e q = b⟩
    have := uniq hpq (hp.trans hq.symm) hd
    subst e
    exact Prod.ext rfl hp.symm
  · rintro ⟨d, a⟩ p (off : f d p ≠ a)
    refine ⟨(d, f d p), ⟨rfl, fun q hq hq' => off (Eq.trans (Eq.symm hq') hq)⟩, ?_⟩
    rintro ⟨e, b⟩ ⟨hp : f e p = b, disj⟩
    by_cases eq : d = e
    · subst e; exact Prod.ext rfl hp.symm
    obtain ⟨q, hq⟩ := (h eq).2 (a, b)
    exact (disj q (Prod.mk.inj hq).1 (Prod.mk.inj hq).2).elim
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by simp [a, b]
    have xy := (h (show none ≠ some none by simp)).2
    obtain ⟨p, hp⟩ := xy (a, a)
    obtain ⟨q, hq⟩ := xy (a, b)
    obtain ⟨r, hr⟩ := xy (b, a)
    have hpq : p ≠ q := fun e => hab (by simpa using congrArg Prod.snd (hp.symm.trans (e ▸ hq)))
    have hqr : q ≠ r := fun e => hab (by simpa using congrArg Prod.fst (hq.symm.trans (e ▸ hr)))
    have hpr : f none p ≠ f none r := by rw [(Prod.mk.inj hp).1, (Prod.mk.inj hr).1]; exact hab
    refine ⟨p, q, r, hpq, hqr, fun e => hpr (congrArg _ e), ?_⟩
    rintro ⟨d, c⟩ (u : f d p = c) (v : f d q = c) (w : f d r = c)
    have hd := uniq hpq (u.trans v.symm) ((Prod.mk.inj hp).1.trans (Prod.mk.inj hq).1.symm)
    subst d
    exact hpr (u.trans w.symm)
  · rintro ⟨d, a⟩
    obtain ⟨e, he⟩ := exists_ne d
    let g (p : {p : P // f d p = a}) := f e p.val
    have bg : Bijective g := by
      constructor
      · intro p q eq
        exact Subtype.ext ((h he.symm).1 (Prod.ext (p.property.trans q.property.symm) eq))
      · intro b
        obtain ⟨p, hp⟩ := (h he.symm).2 (a, b)
        exact ⟨⟨p, (Prod.mk.inj hp).1⟩, (Prod.mk.inj hp).2⟩
    exact (Nat.card_congr (Equiv.ofBijective _ bg)).trans (Nat.card_fin n)

private theorem mols_of_labels {P : Type} {f : MolsDir n → P → Fin n} (h : MolsPairs f) :
    ∃ L : Fin (n - 1) → Fin n → Fin n → Fin n, IsMOLS L := by
  let e := Equiv.ofBijective _ (h (show none ≠ some none by simp))
  let L (i : Fin (n - 1)) (x y : Fin n) := f (some (some i)) (e.symm (x, y))
  have row x y : f none (e.symm (x, y)) = x := (Prod.mk.inj (e.apply_symm_apply (x, y))).1
  have col x y : f (some none) (e.symm (x, y)) = y := (Prod.mk.inj (e.apply_symm_apply (x, y))).2
  refine ⟨L, ?_, ?_, ?_⟩
  · intro i x
    apply Finite.injective_iff_bijective.mp
    intro y z eq
    have he : e.symm (x, y) = e.symm (x, z) :=
      (h (show none ≠ some (some i) by simp)).1 (Prod.ext ((row x y).trans (row x z).symm) eq)
    exact (Prod.mk.inj (e.symm.injective he)).2
  · intro i y
    apply Finite.injective_iff_bijective.mp
    intro x z eq
    have he : e.symm (x, y) = e.symm (z, y) := (h (show some none ≠ some (some i) by simp)).1
      (Prod.ext ((col x y).trans (col z y).symm) eq)
    exact (Prod.mk.inj (e.symm.injective he)).1
  · intro i j hij
    exact (h (show some (some i) ≠ some (some j) by simpa)).comp e.symm.bijective

section Coordinates

variable {P B : Type} [Membership P B] [AffinePlane P B]

-- Two lines which are not parallel have exactly one point in common.
private theorem mols_meet {a b : B} (hab : ¬AffineParallel P B a b) :
    ∃! x : P, x ∈ a ∧ x ∈ b := by
  have ex : ∃ x : P, x ∈ a ∧ x ∈ b := by
    by_contra miss
    exact hab (.inr fun x hx hy => miss ⟨x, hx, hy⟩)
  obtain ⟨x, ha, hb⟩ := ex
  refine ⟨x, ⟨ha, hb⟩, ?_⟩
  rintro y ⟨hy, hy'⟩
  by_contra hne
  exact hab (.inl ((AffinePlane.line_unique (LA := B) y x hne).unique ⟨hy, ha⟩ ⟨hy', hb⟩))

-- The lines through o are indexed by points of a line off o and its one parallel through o.
private theorem mols_pencil_index (hn : 2 ≤ n) (size : ∀ l : B, Nat.card {p : P // p ∈ l} = n) :
    ∃ o : P, Nonempty (MolsDir n ≃ {d : B // o ∈ d}) := by
  classical
  obtain ⟨o, p, q, _, hpq, _, tri⟩ := AffinePlane.exists_noncollinear (A := P) (LA := B)
  obtain ⟨l, ⟨hp, hq⟩, _⟩ := AffinePlane.line_unique (LA := B) p q hpq
  have off : o ∉ l := fun ho => tri l ho hp hq
  obtain ⟨b, ⟨ho, disj⟩, ub⟩ := AffinePlane.playfair l o off
  let S := {x : P // x ∈ l}
  let D := {d : B // o ∈ d}
  have diff (x : S) : o ≠ x.val := fun e => off (e.symm ▸ x.property)
  have joins (x : S) : ∃ d : D, x.val ∈ d.val := by
    obtain ⟨d, ⟨hd, hx⟩, _⟩ := AffinePlane.line_unique (LA := B) o x.val (diff x)
    exact ⟨⟨d, hd⟩, hx⟩
  choose J hJ using joins
  have notPar (x : S) : ¬AffineParallel P B l (J x).val := by
    rintro (e | h)
    · exact off (e.symm ▸ (J x).property)
    · exact h x.val x.property (hJ x)
  let g : Option S → D := fun t => t.elim ⟨b, ho⟩ J
  have ne (x : S) : g none ≠ g (some x) := by
    intro e
    have eq : b = (J x).val := congrArg Subtype.val e
    exact disj x.val x.property (eq.symm ▸ hJ x)
  have bg : Bijective g := by
    constructor
    · rintro (_ | x) (_ | y) e
      · rfl
      · exact (ne y e).elim
      · exact (ne x e.symm).elim
      · change J x = J y at e
        have hy : y.val ∈ (J x).val := by rw [e]; exact hJ y
        exact congrArg some (Subtype.ext ((mols_meet (notPar x)).unique
          ⟨x.property, hJ x⟩ ⟨y.property, hy⟩))
    · intro d
      by_cases hd : AffineParallel P B l d.val
      · rcases hd with eq | empty
        · exact (off (eq.symm ▸ d.property)).elim
        exact ⟨none, Subtype.ext (ub d.val ⟨d.property, empty⟩).symm⟩
      obtain ⟨x, ⟨hx, hxd⟩, _⟩ := mols_meet hd
      let y : S := ⟨x, hx⟩
      exact ⟨some y, Subtype.ext ((AffinePlane.line_unique (LA := B) o x (diff y)).unique
        ⟨(J y).property, hJ y⟩ ⟨d.property, hxd⟩)⟩
  have hs : Nat.card S = n := size l
  have : Finite S := Nat.finite_of_card_ne_zero (by omega)
  let : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card] at hs
  have card : Fintype.card (MolsDir n) = Fintype.card (Option S) := by
    simp only [MolsDir, Fintype.card_option, Fintype.card_fin, hs]
    omega
  exact ⟨o, ⟨(Fintype.equivOfCardEq card).trans (Equiv.ofBijective g bg)⟩⟩

private theorem mols_affine_labels (hn : 2 ≤ n) (size : ∀ l : B, Nat.card {p : P // p ∈ l} = n) :
    ∃ f : MolsDir n → P → Fin n, MolsPairs f := by
  classical
  obtain ⟨o, ⟨D⟩⟩ := mols_pencil_index hn size
  have par := (projective_completion_of_affine_plane.{0, 0, 0, 0}.1 P B).1
  let C (d : MolsDir n) := {b : B // AffineParallel P B (D d).val b}
  -- Distinct members of the pencil represent disjoint parallel classes.
  have cross {d e} (hne : d ≠ e) (b : C d) (c : C e) : ¬AffineParallel P B b.val c.val := by
    intro h
    rcases par.trans (par.trans b.property h) (par.symm c.property) with eq | disj
    · exact hne (D.injective (Subtype.ext eq))
    · exact disj o (D d).property (D e).property
  have through (d) (x : P) : ∃ b : C d, x ∈ b.val := by
    by_cases hx : x ∈ (D d).val
    · exact ⟨⟨_, par.refl _⟩, hx⟩
    obtain ⟨b, ⟨hb, hd⟩, _⟩ := AffinePlane.playfair (D d).val x hx
    exact ⟨⟨b, Or.inr hd⟩, hb⟩
  choose line online using through
  have incid (d) (x : P) (b : C d) : line d x = b ↔ x ∈ b.val := by
    refine ⟨fun e => e ▸ online d x, fun hx => ?_⟩
    rcases par.trans (par.symm (line d x).property) b.property with eq | disj
    · exact Subtype.ext eq
    · exact (disj x (online d x) hx).elim
  -- Use any other direction as a transversal to count the lines of a class.
  have labels (d) : Nonempty (C d ≃ Fin n) := by
    obtain ⟨e, hne⟩ := exists_ne d
    let a : C e := ⟨_, par.refl _⟩
    let X := {p : P // p ∈ a.val}
    let g (p : X) := line d p.val
    have bg : Bijective g := by
      constructor
      · intro x y eq
        have hy : y.val ∈ (g x).val := (incid d y.val (g x)).mp eq.symm
        exact Subtype.ext ((mols_meet (cross hne a (g x))).unique
          ⟨x.property, online d x.val⟩ ⟨y.property, hy⟩)
      · intro b
        obtain ⟨p, ⟨ha, hb⟩, _⟩ := mols_meet (cross hne a b)
        exact ⟨⟨p, ha⟩, (incid d p b).mpr hb⟩
    have hx : Nat.card X = n := size a.val
    have : Finite X := Nat.finite_of_card_ne_zero (by omega)
    let : Fintype X := Fintype.ofFinite X
    rw [Nat.card_eq_fintype_card] at hx
    exact ⟨(Equiv.ofBijective g bg).symm.trans (Fintype.equivFinOfCardEq hx)⟩
  let label d := Classical.choice (labels d)
  refine ⟨fun d x => label d (line d x), ?_⟩
  intro d e hne
  have pair : Bijective (fun x => (line d x, line e x)) := by
    apply (bijective_iff_existsUnique _).mpr
    rintro ⟨b, c⟩
    simp only [Prod.mk.injEq, incid]
    exact mols_meet (cross hne b c)
  exact ((label d).prodCongr (label e)).bijective.comp pair

end Coordinates

/-- **Bose's equivalence for affine planes.** Let $n ≥ 2$ be an integer. There is a family
of $n-1$ mutually orthogonal Latin squares of order $n$ if and only if there is an affine
plane of order $n$. The squares use rows, columns and symbols numbered from $0$ to $n-1$.
An affine plane here consists of points, lines and incidence. Any two distinct points
lie on exactly one common line. Through each point outside a line there is exactly one
line disjoint from it. Three distinct noncollinear points exist, and each line contains
exactly $n$ points.

Source: R. C. Bose, *On the application of the properties of Galois fields to the problem of
construction of hyper-Graeco-Latin squares*, Sankhyā 3 (1938). -/
public theorem mols_iff_affinePlane (hn : 2 ≤ n) :
    (∃ L : Fin (n - 1) → Fin n → Fin n → Fin n, IsMOLS L) ↔
      ∃ (P B : Type) (_inc : Membership P B), AffinePlane P B ∧
        ∀ l : B, Nat.card {p : P // p ∈ l} = n := by
  constructor
  · rintro ⟨L, h⟩
    obtain ⟨f, hf⟩ := mols_grid_pair h
    exact ⟨_, plane_of_columns hn hf⟩
  · rintro ⟨P, B, inc, plane, size⟩
    obtain ⟨f, hf⟩ := mols_affine_labels hn size
    exact mols_of_labels hf

end IsMOLS
