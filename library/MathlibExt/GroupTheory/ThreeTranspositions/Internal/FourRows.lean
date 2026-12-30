/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Range

/-!
# Four-colour differences in the neighbourhood of a reflection

Use two binary coordinates for the coefficients of `1` and `ω`, with `ω² = ω + 1`.
The choice of `ω` can be reversed separately in each row.
-/

namespace MathlibExt.GroupTheory.ThreeTranspositions.Internal.FourRows

private abbrev F := Bool × Bool

private def O : F := (false, false)
private def I : F := (true, false)
/- Coordinatewise sum over the two-element field. -/
@[expose] public def add (x y : Bool × Bool) : Bool × Bool := (x.1 ^^ y.1, x.2 ^^ y.2)
/- Multiplication by `ω` on the first argument and `ω²` on the second, followed by addition. -/
@[expose] public def mix (x y : Bool × Bool) : Bool × Bool :=
  ((x.2 ^^ y.1) ^^ y.2, (x.1 ^^ x.2) ^^ y.1)

/- Change the orientation of a four-valued row when the first argument is true. -/
@[expose] public def turn (b : Bool) (x : Bool × Bool) : Bool × Bool :=
  if b then (x.1 ^^ x.2, x.2) else x

variable {X : Type} {j : X → X → F} {g : X → X}

private def delta (j : X → X → F) (g : X → X) (x t : X) := add (j x t) (j x (g t))

private def block (j : X → X → F) (g : X → X) (x t u : X) :=
  delta j g x t = delta j g x u

private structure Plane (j : X → X → F) (g : X → X) (x y w v : X) : Prop where
  other : (j x w).2 = true ∧ (j x v).2 = true
  cover : ∀ k, (j k x).2 = true ∨ (j k y).2 = true ∨ (j k w).2 = true ∨ (j k v).2 = true
  combine : ∃ a b c d : Bool, ∀ t,
    turn c (delta j g w t) = mix (turn a (delta j g x t)) (turn b (delta j g y t)) ∧
    turn d (delta j g v t) = mix (turn b (delta j g y t)) (turn a (delta j g x t))

private structure Rows (j : X → X → F) (g : X → X) : Prop where
  invol : Function.Involutive g
  transport : ∀ x, ∃ b, ∀ t, j (g x) t = turn b (j x (g t))
  rich_sym : ∀ x y, (j x y).2 = true ↔ (j y x).2 = true
  rich_at : ∀ x, ∃ y, (j x y).2 = true
  fixed : ∃ k, g k = k
  support : ∀ x t, delta j g x t = O ↔ g x = x ∨ g t = t
  planes : ∀ x y, (j x y).2 = true → ∃ w v, Plane j g x y w v

private lemma zero_turn : ∀ b x, turn b x = O ↔ x = O := by decide
private lemma turn_inj : ∀ b x y, turn b x = turn b y ↔ x = y := by decide

-- For nonzero arguments, the zero tests on the two combinations determine
-- which of the three possible ratios occurs.
private lemma compare : ∀ a b c d : F,
    (a = O ↔ c = O) → (b = O ↔ d = O) →
    (mix a b = O ↔ mix c d = O) → (mix b a = O ↔ mix d c = O) →
    a ≠ O → b ≠ O → (a = c ↔ b = d) := by
  have same : ∀ a b d : F, a ≠ O → b ≠ O → d ≠ O →
      (mix a b = O ↔ mix a d = O) → (mix b a = O ↔ mix d a = O) → b = d := by decide
  intro a b c d ac bd h k ha hb
  constructor
  · rintro rfl
    exact same _ _ _ ha hb (mt bd.mpr hb) h k
  · rintro rfl
    exact same _ _ _ hb ha (mt ac.mpr ha) k h

namespace Rows

variable (s : Rows j g) {x y : X}
include s

private lemma zeros (x t u : X) (ht : g t ≠ t) (hu : g u ≠ u) (b : Bool) :
    turn b (delta j g x t) = O ↔ turn b (delta j g x u) = O := by
  simp only [zero_turn, s.support, ht, hu]

private lemma pair (hx : g x ≠ x) (hy : g y ≠ y) (h : (j x y).2 = true)
    (t u : X) (ht : g t ≠ t) (hu : g u ≠ u) : block j g x t u ↔ block j g y t u := by
  obtain ⟨w, v, p⟩ := s.planes x y h
  obtain ⟨a, b, c, d, m⟩ := p.combine
  have fw := s.zeros w t u ht hu c
  have fv := s.zeros v t u ht hu d
  rw [(m t).1, (m u).1] at fw
  rw [(m t).2, (m u).2] at fv
  unfold block
  rw [← turn_inj a, ← turn_inj b (delta j g y t)]
  apply compare _ _ _ _ (s.zeros x t u ht hu a) (s.zeros y t u ht hu b) fw fv
  · simp only [ne_eq, zero_turn, s.support, hx, ht, or_self, not_false_eq_true]
  · simp only [ne_eq, zero_turn, s.support, hy, ht, or_self, not_false_eq_true]

private lemma binary (hx : g x ≠ x) (hy : g y ≠ y) (t u : X)
    (ht : g t ≠ t) (hu : g u ≠ u) (ne : ¬ (block j g x t u ↔ block j g y t u)) :
    delta j g x y = I := by
  have n : (j x y).2 ≠ true := fun e => ne (s.pair hx hy e t u ht hu)
  have n' : (j x (g y)).2 ≠ true := by
    intro e
    have my : g (g y) ≠ g y := by rwa [s.invol y, ne_eq, eq_comm]
    have l := s.pair hx my e t u ht hu
    -- Reversing the test pair in a difference does not change the result.
    have eq : block j g (g y) t u ↔ block j g y t u := by
      obtain ⟨b, tr⟩ := s.transport y
      have m : ∀ v, delta j g (g y) v = turn b (delta j g y v) := by
        intro v
        rw [delta, tr, tr, s.invol v, delta]
        exact (show ∀ b a c, add (turn b c) (turn b a) = turn b (add a c) by decide) _ _ _
      rw [block, block, m, m, turn_inj]
    exact ne (l.trans eq)
  have d : delta j g x y ≠ O := fun e => ((s.support x y).mp e).elim hx hy
  exact (show ∀ a b : F, a.2 ≠ true → b.2 ≠ true → add a b ≠ O → add a b = I
    by decide) _ _ n n' d

private lemma no_fixed_edge (hx : g x ≠ x) (hy : g y ≠ y) {t u : X}
    (ht : g t ≠ t) (hu : g u ≠ u) (ne : ¬ (block j g x t u ↔ block j g y t u))
    {k : X} (hk : g k = k) (rx : (j x k).2 = true) : False := by
  obtain ⟨w, v, p⟩ := s.planes x k rx
  obtain ⟨a, b, c, d, h⟩ := p.combine
  have f := (h y).1
  rw [s.binary hx hy t u ht hu ne, (s.support k y).mpr (Or.inl hk)] at f
  have high : (delta j g w y).2 = true :=
    (show ∀ a b c x, turn c x = mix (turn a I) (turn b O) → x.2 = true by decide) _ _ _ _ f
  have mw : g w ≠ w := by
    intro e
    rw [(s.support w y).mpr (Or.inl e)] at high
    contradiction
  have np : ¬ (block j g w t u ↔ block j g y t u) := fun eq =>
    ne ((s.pair hx mw p.other.1 t u ht hu).trans eq)
  rw [s.binary mw hy t u ht hu np] at high
  contradiction

private lemma uniform (hx : g x ≠ x) (hy : g y ≠ y) (t u : X) :
    block j g x t u ↔ block j g y t u := by
  have test (v : X) (hv : g v ≠ v) : delta j g v t = O ↔ g t = t := by
    rw [s.support]; exact or_iff_right hv
  by_cases ht : g t = t
  · rw [block, block, (test x hx).mpr ht, (test y hy).mpr ht, eq_comm,
      eq_comm (a := O) (b := delta j g y u), s.support, s.support, or_iff_right hx,
      or_iff_right hy]
  by_cases hu : g u = u
  · rw [block, block, (s.support x u).mpr (Or.inr hu), (s.support y u).mpr (Or.inr hu),
      test x hx, test y hy]
  by_contra ne
  have all (a : X) (ha : g a ≠ a) (k : X) (hk : g k = k) (e : (j a k).2 = true) : False := by
    by_cases b : block j g a t u ↔ block j g x t u
    · exact s.no_fixed_edge ha hy ht hu (fun q => ne (b.symm.trans q)) hk e
    exact s.no_fixed_edge ha hx ht hu b hk e
  obtain ⟨a, xa⟩ := s.rich_at x
  have ma : g a ≠ a := fun eq => all x hx a eq xa
  obtain ⟨w, v, p⟩ := s.planes x a xa
  have mw : g w ≠ w := fun eq => all x hx w eq p.other.1
  have mv : g v ≠ v := fun eq => all x hx v eq p.other.2
  obtain ⟨k, hk⟩ := s.fixed
  rcases p.cover k with l | l | l | l
  · exact all x hx k hk ((s.rich_sym _ _).mp l)
  · exact all a ma k hk ((s.rich_sym _ _).mp l)
  · exact all w mw k hk ((s.rich_sym _ _).mp l)
  · exact all v mv k hk ((s.rich_sym _ _).mp l)

end Rows

/- Finiteness from four-valued neighbourhood rows. The two coordinates encode
commutation and the choice of orientation. The plane law is imposed only on
pairs with nonbinary label, and may use a separate orientation for each row. -/
public theorem finiteOfFourRows {V : Type} (N : Set V) (r : V → V → V) (e : V) (en : e ∉ N)
    (j : N → N → Bool × Bool) (S : Set N) (fin : S.Finite)
    (sym : ∀ x y, (j x y).2 = true ↔ (j y x).2 = true)
    (rich : ∀ x, ∃ y, (j x y).2 = true)
    (planes : ∀ x y, (j x y).2 = true → ∃ w v, (j x w).2 = true ∧ (j x v).2 = true ∧
      (∀ k, (j k x).2 = true ∨ (j k y).2 = true ∨ (j k w).2 = true ∨ (j k v).2 = true) ∧
      ∃ a b c d, ∀ t u,
        let D := fun i => add (j i t) (j i u)
        turn c (D w) = mix (turn a (D x)) (turn b (D y)) ∧
        turn d (D v) = mix (turn b (D y)) (turn a (D x)))
    (inj : ∀ t u, (∀ x, j x t = j x u) → t = u)
    (base : ∀ x : N, ∃ v : N, r x e = v.val ∧ ∀ t u, j x t = j x u → j v t = j v u)
    (inside : ∀ x y : N, ∀ h : r x y ∈ N, ∀ t u,
      j x t = j x u → j y t = j y u → j ⟨r x y, h⟩ t = j ⟨r x y, h⟩ u)
    (outside : ∀ z ∉ N, z ≠ e → ∃ g : N → N, Function.Involutive g ∧ (∃ k, g k = k) ∧
      (∀ x, ∃ b, ∀ t, j (g x) t = turn b (j x (g t))) ∧
      (∀ x t, j x t = j x (g t) ↔ g x = x ∨ g t = t) ∧
      (∀ x y : N, z = r x y → g x = y ∧ x ≠ y) ∧
      ∀ x : N, r x z = z ∨ r x z = (g x).val)
    (generate : ∀ W : Set V, e ∈ W → (∀ x ∈ S, (x : N).val ∈ W) →
      (∀ x ∈ S, ∀ y ∈ W, r (x : N).val y ∈ W) → ∀ y, y ∈ W) : Finite V := by
  classical
  have : Finite S := fin
  let key (t : N) (x : S) := j x.val t
  have eq (t u : N) (h : key t = key u) : t = u := by
    let good (x : N) := j x t = j x u
    let W := {z : V | (∃ x : N, good x ∧ x.val = z) ∨ z = e ∨
      (z ∉ N ∧ z ≠ e ∧ ∃ x y : N, good x ∧ good y ∧ z = r x y)}
    have gs (x : N) (hx : x ∈ S) : good x := congrFun h ⟨x, hx⟩
    have start (x : N) (hx : x ∈ S) : x.val ∈ W := Or.inl ⟨x, gs x hx, rfl⟩
    have step (x : N) (hx : x ∈ S) (z : V) (hz : z ∈ W) : r x z ∈ W := by
      have gx := gs x hx
      rcases hz with ⟨y, gy, rfl⟩ | rfl | ⟨far, ne, v, w, gv, gw, vw⟩
      · by_cases mem : r x y ∈ N
        · exact Or.inl ⟨⟨r x y, mem⟩, inside x y mem t u gx gy, rfl⟩
        by_cases m : r x y = e
        · exact Or.inr (Or.inl m)
        exact Or.inr (Or.inr ⟨mem, m, x, y, gx, gy, rfl⟩)
      · obtain ⟨v, ev, rule⟩ := base x
        exact Or.inl ⟨v, rule t u gx, ev.symm⟩
      obtain ⟨g, inv, fix, tr, supp, recover, rule⟩ := outside z far ne
      rcases rule x with keep | hit
      · rw [keep]; exact Or.inr (Or.inr ⟨far, ne, v, w, gv, gw, vw⟩)
      refine Or.inl ⟨g x, ?_, hit.symm⟩
      by_cases moved : g x = x
      · rwa [moved]
      have rows : Rows j g := by
        refine ⟨inv, tr, sym, rich, fix, ?_, ?_⟩
        · intro a b
          rw [delta, show ∀ a b : F, add a b = O ↔ a = b by decide, supp]
        · intro a b ab
          obtain ⟨l, m, i, k, cov, f₁, f₂, f₃, f₄, law⟩ := planes a b ab
          exact ⟨l, m, ⟨i, k⟩, cov, f₁, f₂, f₃, f₄, fun z => law z (g z)⟩
      obtain ⟨fv, diff⟩ := recover v w vw
      have mv : g v ≠ v := by rw [fv]; exact diff.symm
      obtain ⟨l, vl⟩ := tr v
      rw [fv] at vl
      obtain ⟨m, xm⟩ := tr x
      unfold good at gv gw gx ⊢
      rw [vl, vl, turn_inj] at gw
      have bv : block j g v t u := by rw [block, delta, delta, gv, gw]
      have bx := (rows.uniform moved mv t u).mpr bv
      rw [block, delta, delta, gx, show ∀ a b c : F, add a b = add a c ↔ b = c by decide] at bx
      rw [xm, xm, bx]
    apply inj
    intro x
    have mem : x.val ∈ W := generate W (Or.inr (Or.inl rfl)) start step x.val
    rcases mem with ⟨v, gv, eq⟩ | eq | ⟨n, _⟩
    · exact (show v = x from Subtype.ext eq) ▸ gv
    · exact (en (eq ▸ x.property)).elim
    · exact (n x.property).elim
  have : Finite N := Finite.of_injective key (fun {t u} h => eq t u h)
  let W := insert e ((N : Set V) ∪ Set.range (fun p : N × N => r p.1 p.2))
  have start (x : N) (_ : x ∈ S) : x.val ∈ W := Set.mem_insert_of_mem _ (Or.inl x.property)
  have step (x : N) (_ : x ∈ S) (z : V) (hz : z ∈ W) : r x z ∈ W := by
    by_cases b : z = e
    · obtain ⟨v, ev, _⟩ := base x
      rw [b, ev]; exact Set.mem_insert_of_mem _ (Or.inl v.property)
    by_cases mem : z ∈ N
    · exact Set.mem_insert_of_mem _ (Or.inr ⟨(x, ⟨z, mem⟩), rfl⟩)
    obtain ⟨g, _, _, _, _, _, rule⟩ := outside z mem b
    rcases rule x with h | h
    · rwa [h]
    · rw [h]; exact Set.mem_insert_of_mem _ (Or.inl (g x).property)
  have fw : W.Finite := ((Set.toFinite N).union (Set.finite_range _)).insert e
  exact Finite.of_injective (fun z => (⟨z, generate W (Set.mem_insert e _) start step z⟩ : W))
    (fun _ _ h => congrArg Subtype.val h)

end MathlibExt.GroupTheory.ThreeTranspositions.Internal.FourRows
