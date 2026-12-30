/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Guarded.BarDrawing
public import CSLibExt.Complexity.NPComplete.CaterpillarArboricityTwoDefs
import CSLibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Guarded.Certificate
import Mathlib.Basic.Finite.Prod
import Mathlib.Basic.Finite.Sum
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# A copy with regular contacts

Let `G` have a bar drawing on `k` copies of a finite vertex set and four guards. A copy
is irregular (`Irregular`) if any of these events occurs:

* a vertex in it sees at least three guards;
* it witnesses two distinct triples `(p, q, r)` with `p < q` and `r` different from both:
  within the copy, a vertex seeing `p` and `q` shares a neighbour with a vertex seeing `r`;
* for some guards `p < q`, the first common neighbour in the order around `p` is in the copy.

At most `8 + 12 + 6 = 26` copies are irregular (`card_irregular_le`). Suppose only guarded
vertices see guards. In a regular copy, assume each guarded vertex sees exactly two guards,
every edge within the copy joins a guarded to an unguarded vertex, and there is no four-cycle
within the copy. The induced graph of that copy is then a caterpillar forest, with unguarded
degrees at most two (`caterpillar_of_regular`).
-/

public section

namespace MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Internal

open MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo

variable {V : Type*} {k : ℕ} {G : SimpleGraph ((Fin k × V) ⊕ Fin 4)}

/-- The vertex `x` is the guard `r` or lies in the copy `c`. -/
private def InCopy (r : Fin 4) (c : Fin k) (x : (Fin k × V) ⊕ Fin 4) : Prop :=
  x = .inr r ∨ ∃ w, x = .inl (c, w)

/-- Three copies cannot each link a common neighbour of two guards to the same third guard. -/
private theorem no_three_copies (D : BarDrawing G) {p q r : Fin 4} (hpq : p ≠ q) (hrp : r ≠ p)
    (hrq : r ≠ q) {c : Fin 3 → Fin k} (hc : Function.Injective c) {v : Fin 3 → V}
    (hp : ∀ i, G.Adj (.inl (c i, v i)) (.inr p)) (hq : ∀ i, G.Adj (.inl (c i, v i)) (.inr q))
    (hr : ∀ i, Relation.ReflTransGen (fun x y => G.Adj x y ∧ InCopy r (c i) x ∧ InCopy r (c i) y)
      (.inr r) (.inl (c i, v i))) : False := by
  have ne {i j : Fin 3} (hij : i ≠ j) (w w' : V) :
      (.inl (c i, w) : (Fin k × V) ⊕ Fin 4) ≠ .inl (c j, w') := fun h =>
    hij (hc (congrArg Prod.fst (Sum.inl_injective h)))
  have out {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) {x : (Fin k × V) ⊕ Fin 4}
      (hx : InCopy r (c i) x) :
      x ∉ ({.inr p, .inr q, .inl (c j, v j), .inl (c l, v l)} : Set ((Fin k × V) ⊕ Fin 4)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    rcases hx with rfl | ⟨w, rfl⟩
    · exact ⟨fun h => hrp (Sum.inr_injective h), fun h => hrq (Sum.inr_injective h),
        Sum.inr_ne_inl, Sum.inr_ne_inl⟩
    · exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr, ne hij _ _, ne hil _ _⟩
  have link {i j l : Fin 3} (hij : i ≠ j) (hil : i ≠ l) :
      Relation.ReflTransGen (Avoids G {.inr p, .inr q, .inl (c j, v j), .inl (c l, v l)})
        (.inr r) (.inl (c i, v i)) :=
    Relation.ReflTransGen.mono
      (fun x y h => ⟨h.1, out hij hil h.2.1, out hij hil h.2.2⟩) _ _ (hr i)
  exact D.no_three_linked (fun h => hpq (Sum.inr_injective h))
    (ne (i := 0) (j := 1) (by decide) _ _) (ne (i := 0) (j := 2) (by decide) _ _)
    (ne (i := 1) (j := 2) (by decide) _ _) (hp 0).symm (hp 1).symm (hp 2).symm (hq 0).symm
    (hq 1).symm (hq 2).symm (link (by decide) (by decide)) (link (by decide) (by decide))
    (link (by decide) (by decide))

/-- A vertex of `c` sees all guards other than `g`, possibly also `g`. -/
private def SeesThree (G : SimpleGraph ((Fin k × V) ⊕ Fin 4)) (c : Fin k) (g : Fin 4) : Prop :=
  ∃ v, ∀ g', g' ≠ g → G.Adj (.inl (c, v)) (.inr g')

/-- In `c`, a vertex seeing `p, q` shares a neighbour with one seeing `r`, for `i = (p, q, r)`. -/
private def Crosses (G : SimpleGraph ((Fin k × V) ⊕ Fin 4)) (c : Fin k)
    (i : Fin 4 × Fin 4 × Fin 4) : Prop :=
  ∃ a u b, G.Adj (.inl (c, a)) (.inr i.1) ∧ G.Adj (.inl (c, a)) (.inr i.2.1) ∧
    G.Adj (.inl (c, u)) (.inl (c, a)) ∧ G.Adj (.inl (c, u)) (.inl (c, b)) ∧
    G.Adj (.inl (c, b)) (.inr i.2.2)

/-- The first common neighbour around the first guard of the pair belongs to `c`. -/
private def HasFirst (D : BarDrawing G) (c : Fin k) (i : Fin 4 × Fin 4) : Prop :=
  ∃ v, G.Adj (.inl (c, v)) (.inr i.1) ∧ G.Adj (.inl (c, v)) (.inr i.2) ∧
    ∀ z, G.Adj (.inr i.1) z → G.Adj (.inr i.2) z →
      D.pos (.inr i.1) (.inl (c, v)) ≤ D.pos (.inr i.1) z

/-- A copy with a triple contact, two distinct crossing triples, or a first common neighbour. -/
def Irregular (D : BarDrawing G) (c : Fin k) : Prop :=
  (∃ g, SeesThree G c g) ∨
    (∃ p q r p' q' r', p < q ∧ r ≠ p ∧ r ≠ q ∧ p' < q' ∧ r' ≠ p' ∧ r' ≠ q' ∧
      (p, q, r) ≠ (p', q', r') ∧ Crosses G c (p, q, r) ∧ Crosses G c (p', q', r')) ∨
    ∃ p q, p < q ∧ HasFirst D c (p, q)

/-- In a regular copy each vertex misses a guard different from any specified guard `g`. -/
theorem misses_guard_of_regular {D : BarDrawing G} {c : Fin k} (hc : ¬ Irregular D c)
    (v : V) (g : Fin 4) : ∃ g', g' ≠ g ∧ ¬ G.Adj (.inl (c, v)) (.inr g') := by
  by_contra h
  exact hc (.inl ⟨g, v, fun g' hg => not_not.mp fun h' => h ⟨g', hg, h'⟩⟩)

open Classical in
/-- If no three distinct copies are related to `i`, at most two in any given set are. -/
private theorem card_bipartiteBelow_le_two {ι : Type*} {R : Fin k → ι → Prop} {i : ι}
    (h : ∀ c : Fin 3 → Fin k, Function.Injective c → (∀ j, R (c j) i) → False)
    (s : Finset (Fin k)) : (s.bipartiteBelow R i).card ≤ 2 := by
  by_contra hlt
  obtain ⟨c₀, h₀, c₁, h₁, c₂, h₂, h₀₁, h₀₂, h₁₂⟩ := Finset.two_lt_card.mp (not_le.mp hlt)
  rw [Finset.mem_bipartiteBelow] at h₀ h₁ h₂
  refine h ![c₀, c₁, c₂] (fun i j hij => ?_) fun j => ?_
  · fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hij h₀₁
      | exact absurd hij h₀₂
      | exact absurd hij h₁₂
      | exact absurd hij h₀₁.symm
      | exact absurd hij h₀₂.symm
      | exact absurd hij h₁₂.symm
  · fin_cases j
    exacts [h₀.2, h₁.2, h₂.2]

open Classical in
/-- At most 8 copies have a vertex that sees three guards. -/
private theorem card_seesThree_le (D : BarDrawing G) :
    (Finset.univ.filter fun c : Fin k => ∃ g, SeesThree G c g).card ≤ 8 := by
  have three : ∀ g : Fin 4, ∃ p q r : Fin 4, p ≠ q ∧ r ≠ p ∧ r ≠ q ∧ p ≠ g ∧ q ≠ g ∧ r ≠ g := by
    decide
  have h := Finset.card_mul_le_card_mul (SeesThree G) (m := 1) (n := 2)
    (s := Finset.univ.filter fun c : Fin k => ∃ g, SeesThree G c g) (t := Finset.univ)
    (fun c hc => ?_) fun g _ => card_bipartiteBelow_le_two (fun c hc hg => ?_) _
  · simpa using h
  · obtain ⟨g, hg⟩ := (Finset.mem_filter.mp hc).2
    exact Finset.card_pos.mpr ⟨g, (Finset.mem_bipartiteAbove _).mpr ⟨Finset.mem_univ g, hg⟩⟩
  · choose v hv using hg
    obtain ⟨p, q, r, hpq, hrp, hrq, hp, hq, hr⟩ := three g
    exact no_three_copies D hpq hrp hrq hc (fun i => hv i p hp) (fun i => hv i q hq)
      fun i => .single ⟨(hv i r hr).symm, .inl rfl, .inr ⟨v i, rfl⟩⟩

/-- The pairs of a pair of guards and a third guard. -/
private def crossings : Finset (Fin 4 × Fin 4 × Fin 4) :=
  Finset.univ.filter fun i => i.1 < i.2.1 ∧ i.2.2 ≠ i.1 ∧ i.2.2 ≠ i.2.1

open Classical in
/-- At most 12 copies witness two crossing triples, since each triple occurs at most twice. -/
private theorem card_crosses_le (D : BarDrawing G) :
    (Finset.univ.filter fun c : Fin k => ∃ i ∈ crossings, ∃ j ∈ crossings, i ≠ j ∧
      Crosses G c i ∧ Crosses G c j).card ≤ 12 := by
  have h := Finset.card_mul_le_card_mul (Crosses G) (m := 2) (n := 2)
    (s := Finset.univ.filter fun c : Fin k => ∃ i ∈ crossings, ∃ j ∈ crossings, i ≠ j ∧
      Crosses G c i ∧ Crosses G c j) (t := crossings)
    (fun c hc => ?_) fun i hi => card_bipartiteBelow_le_two (fun c hc hi' => ?_) _
  · have h₁ : crossings.card = 12 := by decide
    omega
  · obtain ⟨i, hi, j, hj, hij, h₁, h₂⟩ := (Finset.mem_filter.mp hc).2
    exact Finset.one_lt_card.mpr ⟨i, (Finset.mem_bipartiteAbove _).mpr ⟨hi, h₁⟩, j,
      (Finset.mem_bipartiteAbove _).mpr ⟨hj, h₂⟩, hij⟩
  · obtain ⟨hpq, hrp, hrq⟩ := (Finset.mem_filter.mp hi).2
    choose a u b hp hq hua hub hr using hi'
    exact no_three_copies D hpq.ne hrp hrq hc hp hq fun i =>
      .head ⟨(hr i).symm, .inl rfl, .inr ⟨b i, rfl⟩⟩
        (.head ⟨(hub i).symm, .inr ⟨b i, rfl⟩, .inr ⟨u i, rfl⟩⟩
          (.single ⟨hua i, .inr ⟨u i, rfl⟩, .inr ⟨a i, rfl⟩⟩))

/-- The pairs of guards. -/
private def guardPairs : Finset (Fin 4 × Fin 4) := Finset.univ.filter fun i => i.1 < i.2

open Classical in
/-- At most 6 copies have a vertex that comes first for a pair of guards. -/
private theorem card_hasFirst_le [Finite V] (D : BarDrawing G) :
    (Finset.univ.filter fun c : Fin k => ∃ i ∈ guardPairs, HasFirst D c i).card ≤ 6 := by
  have h := Finset.card_mul_le_card_mul (HasFirst D) (m := 1) (n := 1)
    (s := Finset.univ.filter fun c : Fin k => ∃ i ∈ guardPairs, HasFirst D c i) (t := guardPairs)
    (fun c hc => ?_) fun i _ => Finset.card_le_one.mpr fun c hc c' hc' => ?_
  · have h₁ : guardPairs.card = 6 := by decide
    omega
  · obtain ⟨i, hi, h₁⟩ := (Finset.mem_filter.mp hc).2
    exact Finset.card_pos.mpr ⟨i, (Finset.mem_bipartiteAbove _).mpr ⟨hi, h₁⟩⟩
  · obtain ⟨-, v, hp, hq, hmin⟩ := (Finset.mem_bipartiteBelow _).mp hc
    obtain ⟨-, v', hp', hq', hmin'⟩ := (Finset.mem_bipartiteBelow _).mp hc'
    by_contra hcc
    exact D.pos_ne hp.symm hp'.symm
      (fun h => hcc (congrArg Prod.fst (Sum.inl_injective h)))
      (le_antisymm (hmin _ hp'.symm hq'.symm) (hmin' _ hp.symm hq.symm))

open Classical in
/-- A finite bar drawing with four guards has at most 26 irregular copies. -/
theorem card_irregular_le [Finite V] (D : BarDrawing G) :
    (Finset.univ.filter fun c : Fin k => Irregular D c).card ≤ 26 := by
  let S₁ := Finset.univ.filter fun c : Fin k => ∃ g, SeesThree G c g
  let S₂ := Finset.univ.filter fun c : Fin k => ∃ i ∈ crossings, ∃ j ∈ crossings, i ≠ j ∧
    Crosses G c i ∧ Crosses G c j
  let S₃ := Finset.univ.filter fun c : Fin k => ∃ i ∈ guardPairs, HasFirst D c i
  have h : (S₁ ∪ S₂ ∪ S₃).card ≤ 26 := by
    have h₁ : S₁.card ≤ 8 := card_seesThree_le D
    have h₂ : S₂.card ≤ 12 := card_crosses_le D
    have h₃ : S₃.card ≤ 6 := card_hasFirst_le D
    have h₄ := Finset.card_union_le (S₁ ∪ S₂) S₃
    have h₅ := Finset.card_union_le S₁ S₂
    omega
  refine (Finset.card_le_card fun c hc => ?_).trans h
  simp only [S₁, S₂, S₃, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases (Finset.mem_filter.mp hc).2 with
    h | ⟨p, q, r, p', q', r', a₁, a₂, a₃, b₁, b₂, b₃, hne, h, h'⟩ | ⟨p, q, hpq, h⟩
  · exact .inl (.inl h)
  · exact .inl (.inr ⟨(p, q, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₁, a₂, a₃⟩,
      (p', q', r'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, b₁, b₂, b₃⟩, hne, h, h'⟩)
  · exact .inr ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩, h⟩

/-- A regular finite copy as above is a caterpillar forest with unguarded degrees at most two. -/
theorem caterpillar_of_regular [Finite V] (D : BarDrawing G) {guarded : V → Prop} {c : Fin k}
    (hc : ¬ Irregular D c) (hguard : ∀ c v g, G.Adj (.inl (c, v)) (.inr g) → guarded v)
    (htwo : ∀ v, guarded v → ∃ p q, p < q ∧ ∀ g, G.Adj (.inl (c, v)) (.inr g) ↔ g = p ∨ g = q)
    (hbip : ∀ v w, G.Adj (.inl (c, v)) (.inl (c, w)) → (guarded v ↔ ¬ guarded w))
    (hC4 : ∀ u u' a b, u ≠ u' → a ≠ b → G.Adj (.inl (c, u)) (.inl (c, a)) →
      G.Adj (.inl (c, u)) (.inl (c, b)) → G.Adj (.inl (c, u')) (.inl (c, a)) →
      G.Adj (.inl (c, u')) (.inl (c, b)) → False) :
    IsCaterpillarForest (G.comap fun v => (.inl (c, v) : (Fin k × V) ⊕ Fin 4)) ∧
      ∀ u, ¬ guarded u → ∀ s : Finset V,
        (∀ w ∈ s, (G.comap fun v => (.inl (c, v) : (Fin k × V) ⊕ Fin 4)).Adj u w) →
          s.card ≤ 2 := by
  classical
  have differ : ∀ p q p' q' : Fin 4, p < q → p' < q' → (p, q) ≠ (p', q') → ∃ r r' : Fin 4,
      (r = p' ∨ r = q') ∧ r ≠ p ∧ r ≠ q ∧ (r' = p ∨ r' = q) ∧ r' ≠ p' ∧ r' ≠ q' := by
    decide
  -- The two guards that a guarded vertex sees, and its position around the first of them.
  have hblock (v : V) : ∃ i : Fin 4 × Fin 4, guarded v →
      i.1 < i.2 ∧ ∀ g, G.Adj (.inl (c, v)) (.inr g) ↔ g = i.1 ∨ g = i.2 := by
    by_cases hv : guarded v
    · obtain ⟨p, q, hpq, h⟩ := htwo v hv
      exact ⟨(p, q), fun _ => ⟨hpq, h⟩⟩
    · exact ⟨(0, 0), fun h => absurd h hv⟩
  choose block hblock using hblock
  have hfst (v : V) (hv : guarded v) : G.Adj (.inl (c, v)) (.inr (block v).1) :=
    ((hblock v hv).2 _).mpr (.inl rfl)
  have hsnd (v : V) (hv : guarded v) : G.Adj (.inl (c, v)) (.inr (block v).2) :=
    ((hblock v hv).2 _).mpr (.inr rfl)
  have hinl {v w : V} (h : v ≠ w) : (.inl (c, v) : (Fin k × V) ⊕ Fin 4) ≠ .inl (c, w) :=
    fun h' => h (congrArg Prod.snd (Sum.inl_injective h'))
  have hg {u a : V} (hu : ¬ guarded u) (h : G.Adj (.inl (c, u)) (.inl (c, a))) : guarded a :=
    not_not.mp fun ha => hu ((hbip u a h).mpr ha)
  -- The neighbours of a vertex that is not guarded see the same guards.
  have same (u a b : V) (hu : ¬ guarded u) (ha : G.Adj (.inl (c, u)) (.inl (c, a)))
      (hb : G.Adj (.inl (c, u)) (.inl (c, b))) : block a = block b := by
    have hga := hg hu ha
    have hgb := hg hu hb
    by_contra hne
    obtain ⟨r, r', h₁, h₂, h₃, h₄, h₅, h₆⟩ := differ (block a).1 (block a).2 (block b).1
      (block b).2 (hblock a hga).1 (hblock b hgb).1 hne
    refine hc (.inr (.inl ⟨_, _, r, _, _, r', (hblock a hga).1, h₂, h₃, (hblock b hgb).1, h₅, h₆,
      fun h => hne ?_, ⟨a, u, b, hfst a hga, hsnd a hga, ha, hb, ((hblock b hgb).2 r).mpr h₁⟩,
      ⟨b, u, a, hfst b hgb, hsnd b hgb, hb, ha, ((hblock a hga).2 r').mpr h₄⟩⟩))
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.1
  -- A vertex that is not guarded has at most two neighbours.
  have two (u a b d : V) (hu : ¬ guarded u) (ha : G.Adj (.inl (c, u)) (.inl (c, a)))
      (hb : G.Adj (.inl (c, u)) (.inl (c, b))) (hd : G.Adj (.inl (c, u)) (.inl (c, d))) :
      a = b ∨ a = d ∨ b = d := by
    by_contra h
    simp only [not_or] at h
    obtain ⟨hab, had, hbd⟩ := h
    have hga := hg hu ha
    have hgb := hg hu hb
    have hgd := hg hu hd
    have eb := same u a b hu ha hb
    have ed := same u a d hu ha hd
    have link {x y z : V} (hx : G.Adj (.inl (c, u)) (.inl (c, x)))
        (hy : G.Adj (.inl (c, u)) (.inl (c, y))) (hz : G.Adj (.inl (c, u)) (.inl (c, z)))
        (hxy : x ≠ y) (hxz : x ≠ z) : Relation.ReflTransGen
          (Avoids G {.inr (block a).1, .inr (block a).2, .inl (c, y), .inl (c, z)})
          (.inl (c, u)) (.inl (c, x)) := by
      refine .single ⟨hx, ?_, ?_⟩ <;>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      · exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr, hy.ne, hz.ne⟩
      · exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr, hinl hxy, hinl hxz⟩
    exact D.no_three_linked (fun h => (hblock a hga).1.ne (Sum.inr_injective h)) (hinl hab)
      (hinl had) (hinl hbd) (hfst a hga).symm (eb ▸ hfst b hgb).symm (ed ▸ hfst d hgd).symm
      (hsnd a hga).symm (eb ▸ hsnd b hgb).symm (ed ▸ hsnd d hgd).symm (link ha hb hd hab had)
      (link hb ha hd (Ne.symm hab) hbd) (link hd ha hb (Ne.symm had) (Ne.symm hbd))
  have hpos (a b : V) (ha : guarded a) (hb : guarded b) (hab : block a = block b)
      (h : D.pos (.inr (block a).1) (.inl (c, a)) = D.pos (.inr (block b).1) (.inl (c, b))) :
      a = b := by
    by_contra hne
    refine D.pos_ne (hfst a ha).symm (hab ▸ hfst b hb).symm (hinl hne) ?_
    rw [h, hab]
  -- The first vertex for the two guards is not in the copy, so it comes before the neighbours of a
  -- vertex that is not guarded, and nothing comes between them.
  have hnext (u a b z : V) (hu : ¬ guarded u) (ha : G.Adj (.inl (c, u)) (.inl (c, a)))
      (hb : G.Adj (.inl (c, u)) (.inl (c, b))) (hz : guarded z) (hza : block z = block a)
      (hlt : D.pos (.inr (block a).1) (.inl (c, a)) < D.pos (.inr (block z).1) (.inl (c, z))) :
      D.pos (.inr (block b).1) (.inl (c, b)) ≤ D.pos (.inr (block z).1) (.inl (c, z)) := by
    have hga := hg hu ha
    have hgb := hg hu hb
    have eb := same u a b hu ha hb
    rw [hza] at hlt ⊢
    rw [← eb]
    by_contra hzb
    have hzb' := not_le.mp hzb
    obtain ⟨z₀, h₁, h₂, h₃⟩ : ∃ z₀, G.Adj (.inr (block a).1) z₀ ∧ G.Adj (.inr (block a).2) z₀ ∧
        D.pos (.inr (block a).1) z₀ < D.pos (.inr (block a).1) (.inl (c, a)) := by
      by_contra hno
      refine hc (.inr (.inr
        ⟨_, _, (hblock a hga).1, a, hfst a hga, hsnd a hga, fun z h h' => ?_⟩))
      exact not_lt.mp fun h'' => hno ⟨z, h, h', h''⟩
    have hpz : G.Adj (.inr (block a).1) (.inl (c, z)) := (hza ▸ hfst z hz).symm
    have hqz : G.Adj (.inr (block a).2) (.inl (c, z)) := (hza ▸ hsnd z hz).symm
    have hpb : G.Adj (.inr (block a).1) (.inl (c, b)) := (eb ▸ hfst b hgb).symm
    have ne {x y : (Fin k × V) ⊕ Fin 4}
        (h : D.pos (.inr (block a).1) x < D.pos (.inr (block a).1) y) : y ≠ x := fun e => by
      rw [e] at h
      exact lt_irrefl _ h
    have hu₀ : (.inl (c, u) : (Fin k × V) ⊕ Fin 4) ≠ z₀ := fun e =>
      hu (hguard c u (block a).1 (e ▸ h₁.symm))
    have huz : (.inl (c, u) : (Fin k × V) ⊕ Fin 4) ≠ .inl (c, z) := hinl fun e => hu (e ▸ hz)
    have mem {x : V} (h : (.inl (c, x) : (Fin k × V) ⊕ Fin 4) ≠ z₀)
        (h' : (.inl (c, x) : (Fin k × V) ⊕ Fin 4) ≠ .inl (c, z)) :
        (.inl (c, x) : (Fin k × V) ⊕ Fin 4) ∉ ({.inr (block a).1, .inr (block a).2, z₀,
          .inl (c, z)} : Set ((Fin k × V) ⊕ Fin 4)) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨Sum.inl_ne_inr, Sum.inl_ne_inr, h, h'⟩
    exact D.not_separated (fun h => (hblock a hga).1.ne (Sum.inr_injective h)) h₁ hpz h₂ hqz
      (hfst a hga).symm hpb Sum.inl_ne_inr Sum.inl_ne_inr
      (.head ⟨ha.symm, mem (ne h₃) (ne hlt).symm, mem hu₀ huz⟩
        (.single ⟨hb, mem hu₀ huz, mem (ne (h₃.trans (hlt.trans hzb'))) (ne hzb')⟩)) h₃ hlt hzb'
  refine ⟨?_, fun u hu s hs => ?_⟩
  · obtain ⟨r, hr⟩ := exists_spineRanks_of_positions
      (H := G.comap fun v => (.inl (c, v) : (Fin k × V) ⊕ Fin 4)) hbip hpos two same hnext hC4
    exact hr.isCaterpillarForest
  · by_contra hlt
    obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := Finset.two_lt_card.mp (not_le.mp hlt)
    rcases two u a b d hu (hs a ha) (hs b hb) (hs d hd) with h | h | h
    exacts [hab h, had h, hbd h]

end MetaMathlibExt.Complexity.NPComplete.WeakRectangleVisibilityRecognition.Internal
