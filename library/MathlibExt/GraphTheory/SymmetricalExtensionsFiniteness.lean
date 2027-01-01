/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.FinitelyPresentedGroup

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Finiteness of symmetrical extensions of graphs (Kourovka Notebook Problem 19.98)

Kourovka Notebook, Archive of Solved Problems, Problem 19.98 (V. I. Trofimov): a connected graph `Σ`
is a symmetrical extension of `Γ` by `Δ` if some vertex-transitive group `G` of automorphisms of `Σ`
has an imprimitivity system `σ` with `Σ / σ ≅ Γ` whose blocks span subgraphs isomorphic to `Δ`. (a)
Let `Γ` be a locally finite Cayley graph of a finitely presented group and `Δ` a finite graph. Are
there only finitely many symmetrical extensions of `Γ` by `Δ`? (b) The same for locally finite
`k`-contractible `Γ`.

Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka
Notebook, 21st issue (2026) (not read; unverified), Archive of Solved Problems, Problem 19.98 (V. I.
Trofimov). UnsolvedMath record UM-00701646 (`KOU-19.98`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.

Only part (a) is formalized: part (b) uses Trofimov's `k`-contractibility, which the problem only
cites. The imprimitivity system is a `G`-invariant setoid on the vertices; the quotient graph joins
distinct blocks connected by an edge; blocks span induced subgraphs. The Cayley graph is Mathlib's
`SimpleGraph.mulCayley S` for a finite generating set `S` (`x ≠ y` adjacent when `x⁻¹ y ∈ S ∪ S⁻¹`),
so it is locally finite. "Only finitely many" is up to graph isomorphism: finitely many graphs `Σᵢ`
with every symmetrical extension isomorphic to one of them.

## Proof

Use the product of two free groups on a shift and a toggle. The diagonal shift and the two
separate toggles give matching edges between two-point fibers; the shift in the second factor
alone gives complete bipartite edges. Each fiber is itself an edge. For parameter `m`, the
second toggle exchanges sheets exactly when the first tape has a lamp lit `m` sites behind it.
A triangle detects the nonmatching edges without knowing the projection to the base.
A conjugated toggle gives a matching-edge path between the ends of a fiber, but paths from the
origin shorter than `m / 2` cannot see that lamp. Transitivity gives the same obstruction at
every vertex, so no finite isomorphism catalog can cover all parameters.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.SymmetricalExtensionsFinitenessKourovka19Problem98Wanted

/-- The quotient graph `Σ / σ` of `Σ` by a partition `σ` of its vertex set (a setoid): two distinct
blocks are adjacent when some edge of `Σ` joins them. -/
def quotientGraph {V : Type*} (S : SimpleGraph V) (r : Setoid V) : SimpleGraph (Quotient r) :=
  SimpleGraph.fromRel fun a b => ∃ x y : V, Quotient.mk r x = a ∧ Quotient.mk r y = b ∧ S.Adj x y

/-- `Σ` is a symmetrical extension of `Γ` by `Δ` (Trofimov): `Σ` is connected and some
vertex-transitive group `G` of automorphisms of `Σ` has an imprimitivity system `σ` (a
`G`-invariant partition of the vertices) such that `Σ / σ ≅ Γ` and every block of `σ` spans in `Σ`
an induced subgraph isomorphic to `Δ`. -/
def IsSymmetricalExtension {V W U : Type*} (S : SimpleGraph V) (Γ : SimpleGraph W)
    (Δ : SimpleGraph U) : Prop :=
  S.Connected ∧ ∃ (G : Subgroup (S ≃g S)) (r : Setoid V),
    (∀ x y : V, ∃ g ∈ G, g x = y) ∧ (∀ g ∈ G, ∀ x y : V, r x y ↔ r (g x) (g y)) ∧
    Nonempty (quotientGraph S r ≃g Γ) ∧ ∀ x : V, Nonempty (S.induce {y | r x y} ≃g Δ)

/-- Kourovka 19.98(a) (V. I. Trofimov): for a locally finite Cayley graph `Γ` of a finitely
presented group (Mathlib's `SimpleGraph.mulCayley S` for a finite generating set `S`) and a finite
graph `Δ`, there are only finitely many symmetrical extensions of `Γ` by `Δ` up to isomorphism:
finitely many graphs `Σᵢ` such that every symmetrical extension is isomorphic to one of them. -/
def finitelyManySymmetricalExtensions : Prop :=
  ∀ (H : Type) [Group H], Group.IsFinitelyPresented H → ∀ S : Finset H,
    Subgroup.closure (S : Set H) = ⊤ → ∀ (U : Type) [Finite U] (Δ : SimpleGraph U),
      ∃ (k : ℕ) (V : Fin k → Type) (graphs : ∀ i, SimpleGraph (V i)),
        ∀ (V' : Type) (S' : SimpleGraph V'),
          IsSymmetricalExtension S' (SimpleGraph.mulCayley (S : Set H)) Δ →
            ∃ i, Nonempty (S' ≃g graphs i)

noncomputable section

open scoped commutatorElement

private abbrev B := ZMod 2
private abbrev fgen (i : Fin 4) := FreeGroup.of i
private def rels : Set (FreeGroup (Fin 4)) :=
  {⁅fgen 0, fgen 2⁆, ⁅fgen 0, fgen 3⁆, ⁅fgen 1, fgen 2⁆, ⁅fgen 1, fgen 3⁆}
private instance : Finite rels := by unfold rels; infer_instance
private abbrev H := PresentedGroup rels
private abbrev gen (i : Fin 4) : H := PresentedGroup.of i

private theorem crossComm (i j : Fin 4) (h : ⁅fgen i, fgen j⁆ ∈ rels) :
    Commute (gen i) (gen j) := by
  change Commute (PresentedGroup.mk rels (fgen i)) (PresentedGroup.mk rels (fgen j))
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
  exact PresentedGroup.one_of_mem h

private inductive Move | diag | x | y | cross deriving DecidableEq

private def step : Move → H
  | .diag => gen 0 * gen 2
  | .x => gen 1
  | .y => gen 3
  | .cross => gen 2

private def gens : Finset H := by
  classical
  exact {step .diag, step .x, step .y, step .cross}

private theorem mem_gens {s : H} : s ∈ gens ↔ ∃ i, s = step i := by
  classical
  simp only [gens, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨.diag, rfl⟩
    · exact ⟨.x, rfl⟩
    · exact ⟨.y, rfl⟩
    · exact ⟨.cross, rfl⟩
  · rintro ⟨i, rfl⟩; cases i <;> simp

private theorem generate : Subgroup.closure (gens : Set H) = ⊤ := by
  let K := Subgroup.closure (gens : Set H)
  have h (i : Move) : step i ∈ K := Subgroup.subset_closure (mem_gens.mpr ⟨i, rfl⟩)
  apply top_unique
  intro z _
  apply PresentedGroup.generated_by rels K _ z
  intro i; fin_cases i
  · simpa [step, mul_assoc] using K.mul_mem (h .diag) (K.inv_mem (h .cross))
  · exact h .x
  · exact h .cross
  · exact h .y

-- A tape stores the current height and the lamps toggled on the way there. Only its values at
-- individual sites are needed: finite support for short words is proved by the walk estimate.
@[ext] private structure Tape where
  pos : ℤ
  lamp : ℤ → B

private instance : Group Tape where
  one := ⟨0, fun _ => 0⟩
  mul u v := ⟨u.pos + v.pos, fun i => u.lamp i + v.lamp (i - u.pos)⟩
  inv u := ⟨-u.pos, fun i => -u.lamp (i + u.pos)⟩
  one_mul u := by
    ext i
    · exact zero_add _
    · change 0 + u.lamp (i - 0) = _
      simp
  mul_one u := by
    ext i
    · exact add_zero _
    · exact add_zero _
  mul_assoc u v w := by
    ext i
    · exact add_assoc _ _ _
    · change (_ + _) + w.lamp (i - (u.pos + v.pos)) = _ + (_ + w.lamp (i - u.pos - v.pos))
      rw [← sub_sub, add_assoc]
  inv_mul_cancel u := by
    ext i
    · exact neg_add_cancel _
    · change -u.lamp (i + u.pos) + u.lamp (i - -u.pos) = 0
      rw [sub_neg_eq_add, neg_add_cancel]

private def shift : Tape := ⟨1, fun _ => 0⟩
private def delta (i : ℤ) : B := if i = 0 then 1 else 0
private def toggle : Tape := ⟨0, delta⟩
private theorem pos_mul (u v : Tape) : (u * v).pos = u.pos + v.pos := rfl
private theorem lamp_mul (u v : Tape) (i : ℤ) :
    (u * v).lamp i = u.lamp i + v.lamp (i - u.pos) := rfl
private theorem pos_one : (1 : Tape).pos = 0 := rfl
private theorem lamp_one (i : ℤ) : (1 : Tape).lamp i = 0 := rfl

private def letters {M : Type} [Group M] (a b c d : M) (i : Fin 4) : M :=
  if i = 0 then a else if i = 1 then b else if i = 2 then c else d

private def liftLetters {M : Type} [Group M] (a b c d : M)
    (hac : Commute a c) (had : Commute a d) (hbc : Commute b c) (hbd : Commute b d) : H →* M :=
  PresentedGroup.toGroup (f := letters a b c d) (by
    intro r hr
    simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      simp_all [map_commutatorElement, fgen, letters, commutatorElement_eq_one_iff_commute])

private theorem liftLetters_gen {M : Type} [Group M] (a b c d : M)
    (hac : Commute a c) (had : Commute a d) (hbc : Commute b c) (hbd : Commute b d) (i : Fin 4) :
    liftLetters a b c d hac had hbc hbd (gen i) = letters a b c d i := PresentedGroup.toGroup.of _

private def tapeU := liftLetters shift toggle (1 : Tape) 1 (Commute.one_right _)
  (Commute.one_right _) (Commute.one_right _) (Commute.one_right _)
private def tapeV := liftLetters (1 : Tape) 1 shift toggle (Commute.one_left _)
  (Commute.one_left _) (Commute.one_left _) (Commute.one_left _)

private def tagHom : H →* Multiplicative ℤ :=
  liftLetters (.ofAdd (-6)) (.ofAdd 3) (.ofAdd 7) (.ofAdd 5)
    (Commute.all _ _) (Commute.all _ _) (Commute.all _ _) (Commute.all _ _)
private def tag (h : H) : ℤ := (tagHom h).toAdd
private def stride : Move → ℤ | .diag => 1 | .x => 3 | .y => 5 | .cross => 7
private theorem tag_step (h : H) (i : Move) : tag (h * step i) = tag h + stride i := by
  cases i <;> simp [tag, step, stride, tagHom, map_mul, liftLetters_gen, letters]

private def us : Move → Tape | .diag => shift | .x => toggle | _ => 1
private def vs : Move → Tape | .diag | .cross => shift | .y => toggle | _ => 1
private theorem readU (h : H) (i : Move) : tapeU (h * step i) = tapeU h * us i := by
  rw [map_mul]; congr 1; cases i <;> simp [step, us, tapeU, liftLetters_gen, letters]
private theorem readV (h : H) (i : Move) : tapeV (h * step i) = tapeV h * vs i := by
  rw [map_mul]; congr 1; cases i <;> simp [step, vs, tapeV, liftLetters_gen, letters]

private abbrev P := H × B
private def voltage (m : ℕ) (i : Move) (h : H) : B :=
  if i = .y then (tapeU h).lamp ((tapeU h).pos - m) else 0
private def go (m : ℕ) (i : Move) (p : P) : P := (p.1 * step i, p.2 + voltage m i p.1)
private def thick (p q : P) : Prop := p.1 = q.1 ∨ q.1 = p.1 * step .cross ∨ p.1 = q.1 * step .cross
private def thin (m : ℕ) (p q : P) : Prop :=
  ∃ i : Move, i ≠ .cross ∧ (q = go m i p ∨ p = go m i q)
private def net (m : ℕ) : SimpleGraph P where
  Adj p q := p ≠ q ∧ (thick p q ∨ thin m p q)
  symm := by
    constructor
    rintro p q ⟨h, h' | ⟨i, hi, h'⟩⟩
    · exact ⟨h.symm, Or.inl (by unfold thick at *; tauto)⟩
    · exact ⟨h.symm, Or.inr ⟨i, hi, h'.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def inTriangle {V : Type} (G : SimpleGraph V) (p q : V) : Prop :=
  ∃ w, G.Adj p w ∧ G.Adj q w

private def clean {V : Type} (G : SimpleGraph V) (p q : V) := G.Adj p q ∧ ¬ inTriangle G p q

private inductive Chain {V : Type} (R : V → V → Prop) (p : V) : ℕ → V → Prop
  | nil : Chain R p 0 p
  | snoc {n q r} : Chain R p n q → R q r → Chain R p (n+1) r

private theorem chain_map {V W : Type} {R : V → V → Prop} {T : W → W → Prop} (f : V → W)
    (hf : ∀ {p q}, R p q → T (f p) (f q)) {p q n} (h : Chain R p n q) : Chain T (f p) n (f q) := by
  induction h with
  | nil => exact .nil
  | snoc _ e ih => exact .snoc ih (hf e)

private def spectrum {V : Type} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ p q, G.Adj p q ∧ inTriangle G p q ∧ Chain (clean G) p n q

private theorem triangle_iso {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W} (e : G ≃g J)
    {p q} : inTriangle J (e p) (e q) ↔ inTriangle G p q := by
  constructor
  · rintro ⟨w, hp, hq⟩
    obtain ⟨z, rfl⟩ := e.surjective w
    exact ⟨z, e.map_rel_iff.mp hp, e.map_rel_iff.mp hq⟩
  · rintro ⟨z, hp, hq⟩; exact ⟨e z, e.map_rel_iff.mpr hp, e.map_rel_iff.mpr hq⟩

private theorem spectrum_map {V W : Type} {G : SimpleGraph V} {J : SimpleGraph W} (e : G ≃g J)
    {n} : spectrum G n → spectrum J n := by
  rintro ⟨p, q, ha, ht, hw⟩
  refine ⟨e p, e q, e.map_rel_iff.mpr ha, (triangle_iso e).mpr ht, chain_map e ?_ hw⟩
  intro a b h
  exact ⟨e.map_rel_iff.mpr h.1, fun t => h.2 ((triangle_iso e).mp t)⟩

private theorem finite_obstruction
    (hex : ∀ m, IsSymmetricalExtension (net m) (SimpleGraph.mulCayley (gens : Set H))
      (⊤ : SimpleGraph B)) (upper : ∀ m, ∃ n, spectrum (net m) n)
    (lower : ∀ L, ∃ m, ∀ n ≤ L, ¬ spectrum (net m) n) : ¬ finitelyManySymmetricalExtensions := by
  classical
  intro h
  obtain ⟨k, V, graphs, cover⟩ := h H inferInstance gens generate B ⊤
  let bound (i : Fin k) := if hi : ∃ n, spectrum (graphs i) n then Nat.find hi else 0
  let L := Finset.univ.sup bound
  obtain ⟨m, hm⟩ := lower L
  obtain ⟨i, ⟨e⟩⟩ := cover _ (net m) (hex m)
  obtain ⟨n, hn⟩ := upper m
  have hi : ∃ n, spectrum (graphs i) n := ⟨n, spectrum_map e hn⟩
  have hb : bound i = Nat.find hi := by simp [bound, hi]
  have hL : bound i ≤ L := Finset.le_sup (f := bound) (Finset.mem_univ i)
  exact hm _ (hb ▸ hL) (spectrum_map e.symm (Nat.find_spec hi))

private theorem stride_pos (i : Move) : 0 < stride i := by cases i <;> decide
private theorem stride_inj : Function.Injective stride := by
  intro i j; cases i <;> cases j <;> decide
private theorem stride_odd (i : Move) : stride i % 2 = 1 := by cases i <;> decide
private theorem go_tag (m : ℕ) (i : Move) (p : P) : tag (go m i p).1 = tag p.1 + stride i :=
  tag_step _ _

private theorem go_inj (m : ℕ) (i : Move) : Function.Injective (go m i) := by
  rintro ⟨h, b⟩ ⟨k, c⟩ e
  have hk := congrArg Prod.fst e
  change h * step i = k * step i at hk
  obtain rfl := mul_right_cancel hk
  have bc := congrArg Prod.snd e
  change b + voltage m i h = c + voltage m i h at bc
  rw [add_right_cancel bc]

private theorem thin_symm {m p q} (h : thin m p q) : thin m q p := by
  obtain ⟨i, hi, e⟩ := h; exact ⟨i, hi, e.symm⟩
private theorem thick_symm {p q} (h : thick p q) : thick q p := by unfold thick at *; tauto

private theorem thin_diff {m p q} (h : thin m p q) :
    (tag q.1 - tag p.1) % 2 = 1 ∧ tag q.1 - tag p.1 ≠ 7 ∧ tag q.1 - tag p.1 ≠ -7 := by
  obtain ⟨i, hi, h | h⟩ := h
  · rw [h, go_tag]; cases i <;> simp_all [stride]
  · rw [h, go_tag]; cases i <;> simp_all [stride]

private theorem thick_diff {p q} (h : thick p q) :
    p.1 = q.1 ∨ tag q.1 - tag p.1 = 7 ∨ tag q.1 - tag p.1 = -7 := by
  rcases h with h | h | h
  · exact Or.inl h
  · rw [h, tag_step]; simp [stride]
  · rw [h, tag_step]; simp [stride]

private theorem thick_not_thin {m p q} (ht : thick p q) (hs : thin m p q) : False := by
  have hd := thin_diff hs
  rcases thick_diff ht with h | h | h
  · rw [h] at hd; simp at hd
  · exact hd.2.1 h
  · exact hd.2.2 h

private theorem edge_parity {m p q} (h : (net m).Adj p q) :
    p.1 = q.1 ∨ (tag q.1 - tag p.1) % 2 = 1 := by
  rcases h.2 with ht | hs
  · rcases thick_diff ht with e | e | e
    · exact Or.inl e
    · exact Or.inr (by rw [e]; decide)
    · exact Or.inr (by rw [e]; decide)
  · exact Or.inr (thin_diff hs).1

-- Above any particular base neighbor, a thin edge is a matching.  The distinct positive
-- strides identify not only its generator but also its direction.
private theorem thin_unique {m p q r} (a : thin m p q) (b : thin m p r)
    (h : q.1 = r.1) : q = r := by
  obtain ⟨i, _, a | a⟩ := a <;> obtain ⟨j, _, b | b⟩ := b
  · subst q; subst r
    have e := congrArg tag h
    rw [go_tag, go_tag] at e
    rw [stride_inj (add_left_cancel e)]
  · have e := congrArg tag h
    have ea := congrArg (fun x : P => tag x.1) a
    have eb := congrArg (fun x : P => tag x.1) b
    simp only [go_tag] at ea eb
    have := stride_pos i; have := stride_pos j; omega
  · have e := congrArg tag h
    have ea := congrArg (fun x : P => tag x.1) a
    have eb := congrArg (fun x : P => tag x.1) b
    simp only [go_tag] at ea eb
    have := stride_pos i; have := stride_pos j; omega
  · have e := congrArg (fun x : P => tag x.1) (a.symm.trans b)
    change tag (go m i q).1 = tag (go m j r).1 at e
    rw [go_tag, go_tag, h] at e
    obtain rfl := stride_inj (add_left_cancel e)
    exact go_inj m i (a.symm.trans b)

private theorem unique_over {m p q r} (a : thin m p q) (b : (net m).Adj p r) (h : q.1 = r.1) :
    q = r := by
  rcases b.2 with ht | hs
  · exact False.elim (thick_not_thin (by unfold thick at *; rwa [h]) a)
  · exact thin_unique a hs h

private theorem thin_no_triangle {m p q} (hs : thin m p q) : ¬ inTriangle (net m) p q := by
  rintro ⟨w, a, b⟩
  rcases edge_parity a with ha | ha
  · exact a.ne (unique_over (thin_symm hs) b ha)
  rcases edge_parity b with hb | hb
  · exact b.ne (unique_over hs a hb)
  have := (thin_diff hs).1
  omega

private theorem diff_cross (h : H) : h ≠ h * step .cross := by
  intro e; have he := congrArg tag e; rw [tag_step] at he; simp [stride] at he

private def other (p : P) : P := (p.1, p.2 + 1)
private theorem ne_other (p : P) : p ≠ other p := by
  intro e; have := congrArg Prod.snd e
  change p.2 = p.2 + 1 at this
  simp at this

private theorem thick_triangle {m p q} (_a : (net m).Adj p q) (ht : thick p q) :
    inTriangle (net m) p q := by
  have crossAux (u v : P) (hv : v.1 = u.1 * step .cross) : inTriangle (net m) u v := by
    refine ⟨other u, ⟨ne_other u, Or.inl (Or.inl rfl)⟩, ?_⟩
    refine ⟨fun e => diff_cross u.1 ?_, Or.inl (Or.inr (Or.inr hv))⟩
    exact (congrArg Prod.fst e).symm.trans hv
  rcases ht with h | h | h
  · let w : P := (p.1 * step .cross, 0)
    have f (x : P) (e : x.1 = p.1) : (net m).Adj x w :=
      ⟨fun he => diff_cross p.1 (e.symm.trans (congrArg Prod.fst he)),
        Or.inl (Or.inr (Or.inl (by change p.1 * _ = x.1 * _; rw [e])))⟩
    exact ⟨w, f p rfl, f q h.symm⟩
  · exact crossAux p q h
  · obtain ⟨w, e, f⟩ := crossAux q p h; exact ⟨w, f, e⟩

private theorem clean_iff {m p q} : clean (net m) p q ↔ thin m p q := by
  constructor
  · rintro ⟨a, ht⟩; exact a.2.resolve_left (fun h => ht (thick_triangle a h))
  · intro h
    refine ⟨⟨fun e => ?_, Or.inr h⟩, thin_no_triangle h⟩
    subst q; exact thick_not_thin (Or.inl rfl) h

private def liftEquiv (g : H) (f : H → B) : P ≃ P where
  toFun p := (g * p.1, p.2 + f p.1)
  invFun p := (g⁻¹ * p.1, p.2 - f (g⁻¹ * p.1))
  left_inv p := by simp
  right_inv p := by simp

private def liftIso (m : ℕ) (g : H) (f : H → B)
    (hf : ∀ i, i ≠ .cross → ∀ h, voltage m i h + f (h * step i) = f h + voltage m i (g * h)) :
    net m ≃g net m where
  toEquiv := liftEquiv g f
  map_rel_iff' := by
    intro p q
    let e := liftEquiv g f
    have hth : thick (e p) (e q) ↔ thick p q := by
      simp [thick, e, liftEquiv, mul_assoc]
    have c (i : Move) (hi : i ≠ .cross) (x : P) : go m i (e x) = e (go m i x) := by
      apply Prod.ext
      · exact mul_assoc _ _ _
      · change (x.2 + f x.1) + _ = (x.2 + _) + _
        rw [add_assoc, add_assoc]
        exact congrArg (x.2 + ·) (hf i hi x.1).symm
    have htn : thin m (e p) (e q) ↔ thin m p q := by
      apply exists_congr; intro i; apply and_congr_right; intro hi
      rw [c i hi, c i hi, e.injective.eq_iff, e.injective.eq_iff]
    change (e p ≠ e q ∧ (thick (e p) (e q) ∨ thin m (e p) (e q))) ↔ _
    rw [e.injective.ne_iff, hth, htn]; rfl

private def gauge (m : ℕ) (j : Fin 4) (h : H) : B :=
  if j = 1 then (tapeV h).lamp ((tapeV h).pos - (tapeU h).pos + m) else 0

private theorem gauge_eq (m : ℕ) (j : Fin 4) (i : Move) (hi : i ≠ .cross) (h : H) :
    voltage m i h + gauge m j (h * step i) =
      gauge m j h + voltage m i (gen j * h) := by
  have leftU : tapeU (gen j * h) = letters shift toggle 1 1 j * tapeU h := by
    rw [map_mul]; simp only [tapeU, liftLetters_gen]
  simp only [gauge, voltage, readU, readV, leftU]
  fin_cases j <;> cases i <;>
    simp_all [letters, us, vs, pos_mul, lamp_mul, shift, toggle, delta] <;> grind

private def translations (m : ℕ) : Subgroup H where
  carrier := {g | ∃ e : net m ≃g net m, ∀ p, (e p).1 = g * p.1}
  one_mem' := ⟨RelIso.refl _, fun p => (one_mul p.1).symm⟩
  mul_mem' := by
    rintro g k ⟨e, he⟩ ⟨f, hf⟩
    exact ⟨f.trans e, fun p => by change (e (f p)).1 = _; rw [he, hf, mul_assoc]⟩
  inv_mem' := by
    rintro g ⟨e, he⟩
    refine ⟨e.symm, fun p => ?_⟩
    have h := he (e.symm p); rw [e.apply_symm_apply] at h
    rw [h, inv_mul_cancel_left]

private theorem all_lifts (m : ℕ) (g : H) : g ∈ translations m := by
  apply PresentedGroup.generated_by rels (translations m) _ g
  intro j
  exact ⟨liftIso m (gen j) (gauge m j) (gauge_eq m j), fun _ => rfl⟩

private def coveringGroup (m : ℕ) : Subgroup (net m ≃g net m) where
  carrier := {e | ∃ g : H, ∀ p, (e p).1 = g * p.1}
  one_mem' := ⟨1, fun p => (one_mul p.1).symm⟩
  mul_mem' := by
    rintro e f ⟨g, he⟩ ⟨k, hf⟩
    exact ⟨g * k, fun p => by change (e (f p)).1 = _; rw [he, hf, mul_assoc]⟩
  inv_mem' := by
    rintro e ⟨g, he⟩
    refine ⟨g⁻¹, fun p => ?_⟩
    change (e.symm p).1 = _
    have h := he (e.symm p); rw [e.apply_symm_apply] at h
    rw [h, inv_mul_cancel_left]

private theorem transitive (m : ℕ) (p q : P) : ∃ e ∈ coveringGroup m, e p = q := by
  obtain ⟨e, he⟩ := all_lifts m (q.1 * p.1⁻¹)
  let f := liftIso m 1 (fun _ => q.2 - (e p).2) (by intros; simp [add_comm])
  refine ⟨e.trans f, ⟨q.1 * p.1⁻¹, fun w => ?_⟩, ?_⟩
  · change 1 * (e w).1 = _; rw [one_mul, he]
  · apply Prod.ext
    · change 1 * (e p).1 = _; simp [he]
    · change (e p).2 + (q.2 - (e p).2) = q.2; abel

private abbrev root : P := (1, 0)
private def block : Setoid P := Setoid.ker Prod.fst
private def baseEquiv : Quotient block ≃ H where
  toFun := Quotient.lift Prod.fst (fun _ _ h => h)
  invFun h := Quotient.mk block (h, 0)
  left_inv := by rintro ⟨p⟩; exact Quotient.sound (show p.1 = p.1 from rfl)
  right_inv _ := rfl

private theorem go_ne (m : ℕ) (i : Move) (p : P) : p ≠ go m i p := by
  intro e; have h := congrArg (fun x : P => tag x.1) e
  change tag p.1 = tag (go m i p).1 at h; rw [go_tag] at h
  have := stride_pos i; omega

private theorem go_adj (m : ℕ) (i : Move) (p : P) : (net m).Adj p (go m i p) := by
  refine ⟨go_ne m i p, ?_⟩
  by_cases hi : i = .cross
  · subst i; exact Or.inl (Or.inr (Or.inl rfl))
  · exact Or.inr ⟨i, hi, Or.inl rfl⟩

private theorem cayley_lift {m : ℕ} {h k : H} :
    (SimpleGraph.mulCayley (gens : Set H)).Adj h k ↔
      h ≠ k ∧ ∃ p q : P, p.1 = h ∧ q.1 = k ∧ (net m).Adj p q := by
  rw [SimpleGraph.mulCayley_adj']
  apply and_congr_right; intro hne
  constructor
  · rintro ⟨s, hs, e | e⟩ <;> obtain ⟨i, rfl⟩ := mem_gens.mp hs
    · exact ⟨(h, 0), go m i (h, 0), rfl, e, go_adj m i _⟩
    · exact ⟨go m i (k, 0), (k, 0), e.symm, rfl, (go_adj m i _).symm⟩
  · rintro ⟨p, q, rfl, rfl, a⟩
    rcases a.2 with (he | he | he) | ⟨i, _, he | he⟩
    · exact (hne he).elim
    · exact ⟨_, mem_gens.mpr ⟨.cross, rfl⟩, Or.inl he.symm⟩
    · exact ⟨_, mem_gens.mpr ⟨.cross, rfl⟩, Or.inr he⟩
    · exact ⟨_, mem_gens.mpr ⟨i, rfl⟩, Or.inl (congrArg Prod.fst he).symm⟩
    · exact ⟨_, mem_gens.mpr ⟨i, rfl⟩, Or.inr (congrArg Prod.fst he)⟩

private def quotientIso (m : ℕ) :
    quotientGraph (net m) block ≃g SimpleGraph.mulCayley (gens : Set H) where
  toEquiv := baseEquiv
  map_rel_iff' := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro p q
    have eqv (a b : P) : Quotient.mk block a = Quotient.mk block b ↔ a.1 = b.1 := by
      constructor
      · intro e; exact congrArg baseEquiv e
      · intro e; apply Quotient.sound; exact e
    change (SimpleGraph.mulCayley (gens : Set H)).Adj p.1 q.1 ↔
      (quotientGraph (net m) block).Adj (Quotient.mk block p) (Quotient.mk block q)
    rw [cayley_lift (m := m)]
    let edge (a b : P) := ∃ u v : P, Quotient.mk block u = Quotient.mk block a ∧
      Quotient.mk block v = Quotient.mk block b ∧ (net m).Adj u v
    change _ ↔ Quotient.mk block p ≠ Quotient.mk block q ∧ (edge p q ∨ edge q p)
    simp only [edge, ne_eq, eqv]
    constructor
    · rintro ⟨hn, w⟩; exact ⟨hn, Or.inl w⟩
    · rintro ⟨hn, w | ⟨a, b, ha, hb, h⟩⟩
      · exact ⟨hn, w⟩
      · exact ⟨hn, b, a, hb, ha, h.symm⟩

private def blockIso (m : ℕ) (p : P) : (net m).induce {q | block p q} ≃g (⊤ : SimpleGraph B) where
  toFun q := q.val.2
  invFun b := ⟨(p.1, b), rfl⟩
  left_inv q := Subtype.ext (Prod.ext q.property rfl)
  right_inv _ := rfl
  map_rel_iff' := by
    intro q r
    change (q.val.2 ≠ r.val.2) ↔ (net m).Adj q.val r.val
    have he : q.val.1 = r.val.1 := q.property.symm.trans r.property
    exact ⟨fun h => ⟨fun t => h (congrArg Prod.snd t), Or.inl (Or.inl he)⟩,
      fun h t => h.ne (Prod.ext he t)⟩

private theorem same_reach (m : ℕ) {p q : P} (h : p.1 = q.1) : (net m).Reachable p q := by
  by_cases he : p = q
  · subst q; exact .rfl
  · exact (show (net m).Adj p q from ⟨he, Or.inl (Or.inl h)⟩).reachable

private theorem connected_net (m : ℕ) : (net m).Connected := by
  let K : Subgroup H := {
    carrier := {s | ∀ p : P, (net m).Reachable p (p.1 * s, p.2)}
    one_mem' := fun p => same_reach m (by simp)
    mul_mem' := by
      intro g k hg hk p
      exact (hg p).trans ((hk (p.1 * g, p.2)).trans (same_reach m (mul_assoc _ _ _)))
    inv_mem' := by
      intro g hg p
      exact ((same_reach m (by simp)).trans (hg (p.1 * g⁻¹, p.2)).symm) }
  have hK : Subgroup.closure (gens : Set H) ≤ K := by
    rw [Subgroup.closure_le]
    intro s hs; obtain ⟨i, rfl⟩ := mem_gens.mp hs; intro p
    exact (go_adj m i p).reachable.trans (same_reach m rfl)
  rw [generate] at hK
  refine ⟨fun p q => ?_⟩
  have hg := hK (Subgroup.mem_top (p.1⁻¹ * q.1))
  exact (hg p).trans (same_reach m (by simp))

private theorem extension (m : ℕ) :
    IsSymmetricalExtension (net m) (SimpleGraph.mulCayley (gens : Set H)) (⊤ : SimpleGraph B) := by
  refine ⟨connected_net m, coveringGroup m, block, transitive m, ?_, ⟨quotientIso m⟩,
    fun p => ⟨blockIso m p⟩⟩
  rintro e ⟨g, he⟩ p q
  change p.1 = q.1 ↔ (e p).1 = (e q).1
  rw [he, he, mul_left_cancel_iff]

private def height (p : P) : ℤ := (tapeU p.1).pos
private def lamp (p : P) (j : ℤ) : B := (tapeU p.1).lamp j
private def level (p : P) : ℤ := height p - (tapeV p.1).pos

private theorem go_height (m i p) :
    height (go m i p) = height p + (if i = .diag then 1 else 0) := by
  cases i <;> simp [height, go, readU, us, pos_mul, shift, toggle]
private theorem go_lamp (m i p j) :
    lamp (go m i p) j = lamp p j + (if i = .x then delta (j - height p) else 0) := by
  cases i <;> simp [height, lamp, go, readU, us, lamp_mul, shift, toggle]
private theorem go_level (m i p) :
    level (go m i p) = level p - (if i = .cross then 1 else 0) := by
  unfold level
  rw [go_height]
  cases i <;> simp [go, readV, vs, pos_mul, shift, toggle]
  omega

private theorem level_thin {m p q} (h : thin m p q) : level p = level q := by
  obtain ⟨i, hi, e | e⟩ := h <;> rw [e, go_level] <;> simp [hi]

private theorem thin_estimates {m p q} (h : thin m p q) :
    height p - 1 ≤ height q ∧ height q ≤ height p + 1 ∧
    (∀ j, j < height p → j < height q → lamp q j = lamp p j) ∧
    (lamp p (height p - m) = 0 → q.2 = p.2) := by
  obtain ⟨i, hi, e | e⟩ := h
  · subst q
    rw [go_height]
    refine ⟨by split <;> omega, by split <;> omega, ?_, ?_⟩
    · intro j hj _; rw [go_lamp]; simp [delta, show j - height p ≠ 0 by omega]
    · intro hl; change p.2 + (if i = .y then lamp p (height p - m) else 0) = p.2
      simp [hl]
  · subst p
    rw [go_height]
    refine ⟨by split <;> omega, by split <;> omega, ?_, ?_⟩
    · intro j _ hj; rw [go_lamp]; simp [delta, show j - height q ≠ 0 by omega]
    · intro hl
      change q.2 = q.2 + (if i = .y then lamp q (height q - m) else 0)
      by_cases hy : i = .y
      · subst i
        simp [go_lamp] at hl
        simp [hl]
      · simp [hy]

private theorem small_chain {m n p} (h : Chain (thin m) root n p) :
    -(n : ℤ) ≤ height p ∧ height p ≤ n ∧ (∀ j < -(n : ℤ), lamp p j = 0) ∧
    (2 * n < m → p.2 = 0) := by
  induction h with
  | nil => simp [height, lamp, pos_one, lamp_one]
  | @snoc n q r _ e ih =>
    obtain ⟨hl, hu, hsame, hbit⟩ := thin_estimates e
    obtain ⟨il, iu, lamps, bit⟩ := ih
    refine ⟨by push_cast; omega, by push_cast; omega, ?_, ?_⟩
    · intro j hj
      push_cast at hj
      rw [hsame j (by omega) (by omega), lamps j (by omega)]
    · intro hm
      rw [hbit (lamps _ (by omega)), bit (by omega)]

private theorem level_chain {m p n q} (h : Chain (thin m) p n q) : level p = level q := by
  induction h with
  | nil => rfl
  | snoc _ e ih => exact ih.trans (level_thin e)

private theorem thick_same_level {p q} (ht : thick p q) (hl : level p = level q) : p.1 = q.1 := by
  have aux (u v : P) (h : v.1 = u.1 * step .cross) : level v = level u - 1 := by
    have h' := go_level 0 .cross u
    change (tapeU v.1).pos - (tapeV v.1).pos = _
    rw [h]; exact h'
  rcases ht with e | e | e
  · exact e
  · have := aux p q e; omega
  · have := aux q p e; omega

private theorem lower_spectrum (L : ℕ) : ∃ m, ∀ n ≤ L, ¬ spectrum (net m) n := by
  let m := 2 * L + 1
  refine ⟨m, ?_⟩
  rintro n hn ⟨p, q, ha, ht, hw⟩
  obtain ⟨e, _, he⟩ := transitive m p root
  have wc : Chain (thin m) (e p) n (e q) := chain_map e (by
    intro x y h
    apply clean_iff.mp
    exact ⟨e.map_rel_iff.mpr h.1, fun t => h.2 ((triangle_iso e).mp t)⟩) hw
  rw [he] at wc
  have a := e.map_rel_iff.mpr ha
  have t := (triangle_iso e).mpr ht
  rw [he] at a t
  have hd := a.2.resolve_right (fun s => thin_no_triangle s t)
  have hb := thick_same_level hd (level_chain wc)
  have hz := (small_chain wc).2.2.2 (show 2 * n < m by dsimp [m]; omega)
  exact a.ne (Prod.ext hb hz.symm)

private def linked (m : ℕ) (p q : P) := ∃ n, Chain (thin m) p n q
private theorem follow {m p q r} (a : linked m p q) (b : linked m q r) : linked m p r := by
  obtain ⟨n, h⟩ := b
  induction h with
  | nil => exact a
  | snoc _ e ih => obtain ⟨k, w⟩ := ih; exact ⟨k + 1, w.snoc e⟩
private theorem back {m p q} (a : linked m p q) : linked m q p := by
  obtain ⟨n, h⟩ := a
  induction h with
  | nil => exact ⟨0, .nil⟩
  | snoc _ e ih => exact follow ⟨1, .snoc .nil (thin_symm e)⟩ ih
private theorem single_move (m i p) (hi : i ≠ .cross) : linked m p (go m i p) :=
  ⟨1, .snoc .nil ⟨i, hi, Or.inl rfl⟩⟩

private def drift (n : ℕ) (p : P) : P := (p.1 * step .diag ^ n, p.2)
private theorem drift_zero (p : P) : drift 0 p = p := by simp [drift]
private theorem drift_succ (m n : ℕ) (p : P) : drift (n+1) p = go m .diag (drift n p) := by
  simp [drift, go, voltage, pow_succ, mul_assoc]
private theorem drift_link (m n : ℕ) (p : P) : linked m p (drift n p) := by
  induction n with
  | zero => rw [drift_zero]; exact ⟨0, .nil⟩
  | succ n ih => rw [drift_succ m]; exact follow ih (single_move _ _ _ (by decide))
private theorem drift_height (n : ℕ) (p : P) : height (drift n p) = height p + n := by
  induction n with
  | zero => simp [drift_zero]
  | succ n ih => rw [drift_succ 0, go_height, ih]; simp; omega
private theorem drift_lamp (n : ℕ) (p : P) (j : ℤ) : lamp (drift n p) j = lamp p j := by
  induction n with
  | zero => rw [drift_zero]
  | succ n ih => rw [drift_succ 0, go_lamp, ih]; simp

private def conjugateY (n : ℕ) : H := step .diag ^ n * step .y * (step .diag ^ n)⁻¹
private def delayed (m : ℕ) (p : P) : P :=
  (p.1 * conjugateY m, p.2 + lamp p (height p))
private theorem delayed_link (m : ℕ) (p : P) : linked m p (delayed m p) := by
  have h : go m .y (drift m p) = drift m (delayed m p) := by
    apply Prod.ext
    · change (p.1 * _) * _ = (p.1 * (_ * _ * _⁻¹)) * _
      group
    · change p.2 + lamp (drift m p) (height (drift m p) - m) = p.2 + lamp p (height p)
      rw [drift_lamp, drift_height, add_sub_cancel_right]
  have w := single_move m .y (drift m p) (by decide)
  rw [h] at w
  exact follow (follow (drift_link m m p) w) (back (drift_link m m (delayed m p)))

private theorem commute_delayed (m : ℕ) : Commute (step .x) (conjugateY m) := by
  have h02 := crossComm 0 2 (by simp [rels])
  have h03 := crossComm 0 3 (by simp [rels])
  have h12 := crossComm 1 2 (by simp [rels])
  have h13 := crossComm 1 3 (by simp [rels])
  have e : conjugateY m = gen 2 ^ m * gen 3 * (gen 2 ^ m)⁻¹ := by
    change (gen 0 * gen 2) ^ m * gen 3 * ((gen 0 * gen 2) ^ m)⁻¹ = _
    rw [h02.eq, h02.symm.mul_pow, mul_inv_rev, mul_assoc (gen 2 ^ m), (h03.pow_left m).eq]
    group
  rw [e]; exact ((h12.pow_right m).mul_right h13).mul_right (h12.pow_right m).inv_right

private theorem upper_spectrum (m : ℕ) : ∃ n, spectrum (net m) n := by
  let p := go m .x (delayed m root)
  let q := delayed m (go m .x root)
  have hp : linked m root p := follow (delayed_link m root) (single_move m .x _ (by decide))
  have hq : linked m root q := follow (single_move m .x root (by decide)) (delayed_link m _)
  have hb : p.1 = q.1 := by simpa [p, q, root, go, delayed] using (commute_delayed m).eq.symm
  have h₀ : p.2 = 0 := by simp [p, go, delayed, lamp, root, voltage, lamp_one]
  have h₁ : q.2 = 1 := by
    simp [q, delayed, height, lamp, go, voltage, step, tapeU, liftLetters_gen,
      letters, toggle, delta]
  have ht : thick p q := Or.inl hb
  have a : (net m).Adj p q :=
    ⟨fun e => zero_ne_one (h₀.symm.trans ((congrArg Prod.snd e).trans h₁)), Or.inl ht⟩
  obtain ⟨n, w⟩ := follow (back hp) hq
  exact ⟨n, p, q, a, thick_triangle a ht, chain_map id (fun e => clean_iff.mpr e) w⟩

/--
Resolved false: the Kourovka Archive answers 19.98(a) "No, not always", as follows from the
construction in the proof of Theorem H of de la Salle and Tessera (and (b) likewise, since the
problem notes that every `Γ` in (a) is `k`-contractible). Source: E. I. Khukhro and V. D. Mazurov
(eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st issue
(2026) (not read; unverified), Archive of Solved Problems, Problem 19.98 (V. I. Trofimov); resolution: M. de la Salle and
R. Tessera, Characterizing a vertex-transitive graph by a large ball, J. Topology 12 (2019), 705-743
(arXiv:1508.02247), Theorem H: for a finitely presented H = G ⋊ Q with G finitely generated and
H²(G, ℤ/2ℤ) infinite (e.g. H = F₂ × F₂) and a suitable extension of H by ℤ/2ℤ, there are, for every
R, continuum many pairwise non-isometric vertex-transitive graphs that are R-locally one of its
Cayley graphs; Kourovka Archive, Problem 19.98: (a) No, not always, and (b) No, not always, as
follows from the construction in the proof of Theorem H, https://arxiv.org/abs/1508.02247.
-/
public theorem finitelyManySymmetricalExtensions_refuted :
    ¬ finitelyManySymmetricalExtensions :=
  finite_obstruction extension upper_spectrum lower_spectrum

end

end MathlibExt.GraphTheory.SymmetricalExtensionsFinitenessKourovka19Problem98Wanted
