/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# BOUNDED POST CORRESPONDENCE PROBLEM is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SR11] BOUNDED POST CORRESPONDENCE PROBLEM
(reference: [Constable, Hunt, and Sahni, 1974]; generic transformation);
R. L. Constable, H. B. Hunt III and S. Sahni, "On the computational complexity of scheme
equivalence", Technical Report 74-201, Department of Computer Science, Cornell University
(1974), hdl:1813/6041, proof of Proposition 2.21.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.BoundedPostCorrespondenceDefs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Decidability.PCPBinary
import Mathlib.Tactic.DeriveFintype

/-!
# SAT reduces to bounded Post correspondence

The reduction preserves the decision on every bit string. For a unary 3-COLOR encoding of
length `m` from `Cslib.Complexity.Karp.reduceCol`, the output instance has the bound
`K = (m + 1) * (m + 2) * (m + 5) + 3` on the number of dominoes in a solution.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BoundedPostCorrespondence

open Cslib.Decidability.Post Cslib.Decidability.Rewriting
open Cslib.Complexity.Karp BitstringEncoding ComplexityTheory

private abbrev Color := Fin 3
private abbrev Edge := ℕ × ℕ
private abbrev Bits := List Bool

private inductive Token where
  | left | right | tick | stop
  | paint (c : Color)
  | pass (c : Color)
  | skip (c : Color)
  deriving Fintype

open Token

private abbrev Row := List Token

private def rules : List (Rule Token) :=
  (List.finRange 3).flatMap fun c =>
    [([left], [left, pass c]), ([pass c, right], [right]),
     ([pass c, tick], [skip c]), ([skip c, tick], [tick, skip c]),
     ([skip c, stop], [stop, pass c]), ([pass c, stop], [paint c, pass c])] ++
    (List.finRange 3).flatMap fun d =>
      ([pass c, paint d], [paint d, pass c]) ::
        if c = d then [] else [([left, paint c, paint d], [left])]

private theorem mem_rules (p : Rule Token) : p ∈ rules ↔ ∃ c : Color,
    p = ([left], [left, pass c]) ∨ p = ([pass c, right], [right]) ∨
    p = ([pass c, tick], [skip c]) ∨ p = ([skip c, tick], [tick, skip c]) ∨
    p = ([skip c, stop], [stop, pass c]) ∨ p = ([pass c, stop], [paint c, pass c]) ∨
    ∃ d : Color, p = ([pass c, paint d], [paint d, pass c]) ∨
      c ≠ d ∧ p = ([left, paint c, paint d], [left]) := by
  simp [rules]

private theorem rules_ne : NonemptyRules rules := by
  intro p hp
  rcases (mem_rules p).mp hp with ⟨c, rfl | rfl | rfl | rfl | rfl | rfl | ⟨d, rfl | ⟨_, rfl⟩⟩⟩ <;>
    simp

/-! ### Reading a word backwards through rewrites -/

-- The arguments are the colors of the remaining vertices, a unary counter and the first
-- endpoint's color (if the second endpoint is being read).
private abbrev Test := (ℕ → Color) → ℕ → Option Color → Prop

private def emit (a : Color) (next : Test) (f : ℕ → Color) : Option Color → Prop
  | none => next f 0 (some a)
  | some b => b ≠ a ∧ next f 0 none

private def prepend (c : Color) (f : ℕ → Color) : ℕ → Color
  | 0 => c
  | n + 1 => f n

private def readToken (a : Token) (next : Test) (f : ℕ → Color) (k : ℕ) (b : Option Color) : Prop :=
  match a with
  | left => ∃ g, next g 0 none
  | right => True
  | tick => next f (k + 1) b
  | stop => emit (f k) next f b
  | paint c => k = 0 ∧ emit c next f b
  | pass c => next (prepend c f) k b
  | skip c => next (prepend c f) (k + 1) b

private def accepts (w : Row) : Test := w.foldr readToken (fun _ _ _ => True)

private theorem step_sound {x y : Row} (hs : Step rules x y) : accepts y ≤ accepts x := by
  obtain ⟨u, v, hp⟩ := hs
  rw [List.append_assoc, List.append_assoc]
  induction u with
  | nil =>
    intro f k b
    rcases (mem_rules _).mp hp with
      ⟨c, h | h | h | h | h | h | ⟨d, h | ⟨hne, h⟩⟩⟩ <;> cases h
    · exact fun ⟨g, hg⟩ => ⟨prepend c g, hg⟩
    · exact fun _ => trivial
    · exact id
    · exact id
    · cases b <;> exact id
    · rintro ⟨rfl, h⟩
      cases b <;> exact h
    · cases b <;> exact id
    · exact fun ⟨g, hg⟩ => ⟨g, rfl, rfl, hne, hg⟩
  | cons a u ih =>
    intro f k b
    cases a <;> cases b <;>
      simp only [List.cons_append, accepts, List.foldr_cons, readToken, emit] <;>
      first | exact id | exact ih _ _ _ | exact And.imp_right (ih _ _ _) |
        exact And.imp_right (And.imp_right (ih _ _ _)) | exact Exists.imp (fun g => ih g _ _)

private def unary (u : ℕ) : Row := List.replicate u tick ++ [stop]

private def symbol (b : Bool) : Token := if b then tick else stop

private def initial (x : Bits) : Row := left :: ((x.dropWhile id).tail.map symbol ++ [right])

private theorem initial_eq (n : ℕ) (es : List Edge) :
    initial (encodeE n es) = left :: ((edgeBits es).map symbol ++ [right]) := by
  rw [initial, encodeE_eq, GraphColoring.Hardness.dropWhile_unary]
  rfl

private theorem edge_cons (u v : ℕ) (es : List Edge) :
    (edgeBits ((u, v) :: es)).map symbol = unary u ++ (unary v ++ (edgeBits es).map symbol) := by
  simp [edgeBits, unary, symbol, List.append_assoc]

private theorem accepts_unary (u : ℕ) (w : Row) (f : ℕ → Color) (k : ℕ) (b : Option Color) :
    accepts (unary u ++ w) f k b ↔ emit (f (k + u)) (accepts w) f b := by
  induction u generalizing k with
  | zero => rfl
  | succ u ih =>
    rw [unary, List.replicate_succ, List.cons_append, List.cons_append, ← Nat.add_assoc,
      Nat.add_right_comm k u 1]
    exact ih (k + 1)

private theorem sound {n : ℕ} {es : List Edge}
    (h : Derives rules (initial (encodeE n es)) [left, right]) : ∃ f, ColProper f es := by
  have mono {x y : Row} (hd : Derives rules x y) : accepts y ≤ accepts x := by
    induction hd with
    | refl => exact le_rfl
    | tail _ hs ih => exact (step_sound hs).trans ih
  have hmono := mono h
  rw [initial_eq] at hmono
  obtain ⟨f, hf⟩ : ∃ f, accepts ((edgeBits es).map symbol ++ [right]) f 0 none :=
    hmono (fun _ => 0) 0 none ⟨fun _ => 0, trivial⟩
  refine ⟨f, ?_⟩
  clear h hmono
  induction es with
  | nil => simp [ColProper]
  | cons e es ih =>
    obtain ⟨u, v⟩ := e
    rw [edge_cons, List.append_assoc, List.append_assoc, accepts_unary, zero_add, emit,
      accepts_unary, zero_add, emit] at hf
    exact fun e he => (List.mem_cons.mp he).elim (fun he => he.symm ▸ hf.1) (ih hf.2 e)

/-! ### Counting steps and bounding the widths of intermediate words -/

private inductive Walk (w : ℕ) : ℕ → Row → Row → Prop where
  | refl {x n} : Walk w n x x
  | head {x y z n} : x.length ≤ w → Step rules x y → Walk w n y z → Walk w (n + 1) x z

namespace Walk

variable {x y z : Row} {m n w W : ℕ}

theorem weaken (h : Walk w n x y) (hw : w ≤ W) (hn : n ≤ m) : Walk W m x y := by
  induction h generalizing m with
  | refl => exact .refl
  | head hx hs _ ih =>
    cases m with
    | zero => omega
    | succ m => exact .head (hx.trans hw) hs (ih (by omega))

theorem trans (h : Walk w n x y) (h' : Walk w m y z) : Walk w (n + m) x z := by
  induction h with
  | refl => exact h'.weaken le_rfl (by omega)
  | head hx hs _ ih => rw [Nat.succ_add]; exact .head hx hs (ih h')

theorem context (h : Walk w n x y) (l r : Row) :
    Walk (l.length + w + r.length) n (l ++ x ++ r) (l ++ y ++ r) := by
  induction h with
  | refl => exact .refl
  | head hx hs _ ih =>
    exact .head (by simp only [List.length_append]; omega) ((hs.append_left l).append_right r) ih

theorem single (h : (x, y) ∈ rules) : Walk x.length 1 x y :=
  .head le_rfl (Step.of_mem h) .refl

end Walk

-- A pass across a block is nonexpanding, and takes at most one step per symbol.
private def Cross (c : Color) (x y : Row) : Prop :=
  y.length ≤ x.length ∧ Walk (x.length + 1) x.length (pass c :: x) (y ++ [pass c])

private theorem Cross.append {c : Color} {x y a b : Row} (h : Cross c x y) (g : Cross c a b) :
    Cross c (x ++ a) (y ++ b) := by
  refine ⟨by simpa using Nat.add_le_add h.1 g.1, ?_⟩
  have f := h.2.context [] a
  have s := g.2.context y []
  simp only [List.nil_append, List.append_nil, List.cons_append, List.append_assoc,
    List.length_nil, zero_add, add_zero] at f s
  rw [List.length_append, List.append_assoc]
  exact (f.weaken (by omega : x.length + 1 + a.length ≤ x.length + a.length + 1) le_rfl).trans
    (s.weaken (by have := h.1; omega) le_rfl)

private theorem skip_unary (c : Color) (u : ℕ) :
    Walk ((unary u).length + 1) (unary u).length (skip c :: unary u) (unary u ++ [pass c]) := by
  induction u with
  | zero => exact Walk.single ((mem_rules _).mpr ⟨c, .inr (.inr (.inr (.inr (.inl rfl))))⟩)
  | succ u ih =>
    rw [show unary (u + 1) = tick :: unary u by simp [unary, List.replicate_succ],
      List.length_cons, List.cons_append]
    refine .head (y := tick :: skip c :: unary u) le_rfl ?_ ?_
    · exact (Step.of_mem (show ([skip c, tick], [tick, skip c]) ∈ rules from
        (mem_rules _).mpr ⟨c, .inr (.inr (.inr (.inl rfl)))⟩)).append_right (unary u)
    · simpa [Nat.add_comm] using ih.context [tick] []

private def field (f : ℕ → Color) (i u : ℕ) : Row :=
  if u < i then [paint (f u)] else unary (u - i)

private theorem cross_field (f : ℕ → Color) (i u : ℕ) :
    Cross (f i) (field f i u) (field f (i + 1) u) := by
  rcases lt_trichotomy u i with h | rfl | h
  · rw [field, ite_eq_left h, field, ite_eq_left (by omega)]
    have hm : ([pass (f i), paint (f u)], [paint (f u), pass (f i)]) ∈ rules := by
      refine (mem_rules _).mpr ⟨f i, ?_⟩
      iterate 6 right
      exact ⟨f u, .inl rfl⟩
    exact ⟨le_rfl, Walk.single hm⟩
  · simp only [field, lt_self_iff_false, ↓reduceIte, Nat.sub_self, Nat.lt_succ_self]
    have hm : ([pass (f u), stop], [paint (f u), pass (f u)]) ∈ rules := by
      refine (mem_rules _).mpr ⟨f u, ?_⟩
      iterate 5 right
      exact .inl rfl
    exact ⟨le_rfl, Walk.single hm⟩
  · rw [field, ite_eq_right (by omega), field, ite_eq_right (by omega),
      show unary (u - i) = tick :: unary (u - (i + 1)) by
        rw [show u - i = u - (i + 1) + 1 by omega]; simp [unary, List.replicate_succ]]
    refine ⟨by simp, .head le_rfl ?_ ((skip_unary _ _).weaken (by simp) le_rfl)⟩
    exact (Step.of_mem (show ([pass (f i), tick], [skip (f i)]) ∈ rules from
      (mem_rules _).mpr ⟨f i, .inr (.inr (.inl rfl))⟩)).append_right _

private def line (f : ℕ → Color) (i : ℕ) (es : List Edge) : Row :=
  es.flatMap fun e => field f i e.1 ++ field f i e.2

private theorem cross_line (f : ℕ → Color) (i : ℕ) (es : List Edge) :
    Cross (f i) (line f i es) (line f (i + 1) es) := by
  induction es with
  | nil => exact ⟨le_rfl, .refl⟩
  | cons e es ih => exact ((cross_field f i e.1).append (cross_field f i e.2)).append ih

private def wrap (x : Row) : Row := left :: (x ++ [right])

private theorem sweep (c : Color) {x y : Row} (h : Cross c x y) :
    Walk (x.length + 3) (x.length + 2) (wrap x) (wrap y) := by
  have hi : ([left], [left, pass c]) ∈ rules := (mem_rules _).mpr ⟨c, .inl rfl⟩
  have ho : ([pass c, right], [right]) ∈ rules := (mem_rules _).mpr ⟨c, .inr (.inl rfl)⟩
  refine .head (by simp [wrap]) ((Step.of_mem hi).append_right (x ++ [right])) ?_
  have a := h.2.context [left] [right]
  have b := (Walk.single ho).context (left :: y) []
  simp only [List.cons_append, List.nil_append, List.append_assoc, List.append_nil,
    List.length_cons, List.length_nil] at a b
  exact (a.weaken (by omega : 0 + 1 + (x.length + 1) + (0 + 1) ≤ x.length + 3) le_rfl).trans
    (b.weaken (by have := h.1; omega) le_rfl)

private theorem passes (f : ℕ → Color) (n : ℕ) (es : List Edge) :
    let x := (edgeBits es).map symbol
    (line f n es).length ≤ x.length ∧
      Walk (x.length + 3) (n * (x.length + 2)) (wrap x) (wrap (line f n es)) := by
  dsimp only
  induction n with
  | zero =>
    have hz : line f 0 es = (edgeBits es).map symbol := by
      induction es with
      | nil => rfl
      | cons e es ih =>
        obtain ⟨u, v⟩ := e
        rw [edge_cons, ← ih]
        simp [line, field, List.append_assoc]
    rw [hz]
    exact ⟨le_rfl, .refl⟩
  | succ n ih =>
    have h := cross_line f n es
    rw [Nat.succ_mul]
    exact ⟨h.1.trans ih.1, ih.2.trans ((sweep _ h).weaken (Nat.add_le_add_right ih.1 _)
      (Nat.add_le_add_right ih.1 _))⟩

private theorem eat {f : ℕ → Color} {n : ℕ} {es : List Edge} (hf : ColProper f es)
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    let x := line f n es
    Walk (x.length + 3) x.length (wrap x) [left, right] := by
  dsimp only
  induction es with
  | nil => exact .refl
  | cons e es ih =>
    obtain ⟨hu, hv⟩ := hb e List.mem_cons_self
    have he : ([left, paint (f e.1), paint (f e.2)], [left]) ∈ rules := by
      refine (mem_rules _).mpr ⟨f e.1, ?_⟩
      iterate 6 right
      exact ⟨_, .inr ⟨hf e List.mem_cons_self, rfl⟩⟩
    have ht := ih (fun a ha => hf a (List.mem_cons_of_mem _ ha))
      (fun a ha => hb a (List.mem_cons_of_mem _ ha))
    rw [show line f n (e :: es) = paint (f e.1) :: paint (f e.2) :: line f n es by
      simp [line, field, hu, hv], List.length_cons, List.length_cons]
    exact .head (by simp [wrap]) ((Step.of_mem he).append_right (line f n es ++ [right]))
      (ht.weaken (by omega) (by omega))

/-! ### The cost of the correspondence solution -/

private def system (x : Row) := (rules, x, [left, right])

-- Each rewrite uses one rule card, one separator, and copies of the untouched letters.
private theorem walk_cards {z x : Row} {w n : ℕ} (h : Walk w n x [left, right])
    (hx : ∀ t ∈ x, t ∈ symbols (system z)) :
    ∃ s : List (Domino (Sym Token)), (∀ d ∈ s, d ∈ toMPCP (system z)) ∧
      top s = lift x ++ star :: bottom s ∧ s.length ≤ n * (w + 2) + 1 := by
  generalize ht : [left, right] = t at h
  induction h with
  | @refl x n =>
    subst x
    refine ⟨[finalCard [left, right]], ?_, by simp [top, bottom, finalCard], by simp⟩
    intro d hd
    rw [List.mem_singleton.mp hd]
    exact mem_toMPCP.mpr (.inr (.inl rfl))
  | @head x y t n hw hs _ ih =>
    obtain ⟨s, hm, he, hl⟩ := ih (mem_symbols_of_step (I := system z) hs hx) ht
    obtain @⟨l, r, u, v, hr⟩ := hs
    have cp (a : Token) (ha : a ∈ u ∨ a ∈ v) : copyCard a ∈ toMPCP (system z) := by
      exact mem_toMPCP.mpr (.inr (.inr (.inr (.inr ⟨a, hx a (by simp; tauto), rfl⟩))))
    refine ⟨u.map copyCard ++ [ruleCard (l, r)] ++ v.map copyCard ++ [sepCard] ++ s, ?_, ?_, ?_⟩
    · intro d hd
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hd
      rcases hd with (((⟨a, ha, rfl⟩ | rfl) | ⟨a, ha, rfl⟩) | rfl) | hd
      · exact cp a (.inl ha)
      · exact mem_toMPCP.mpr (.inr (.inr (.inr (.inl ⟨_, hr, rfl⟩))))
      · exact cp a (.inr ha)
      · exact mem_toMPCP.mpr (.inr (.inr (.inl rfl)))
      · exact hm _ hd
    · simp only [top, bottom, List.flatMap_append, List.flatMap_cons, List.flatMap_nil]
      rw [← top, ← top, ← top, ← bottom, ← bottom, ← bottom]
      simp only [top_map_copyCard, bottom_map_copyCard, ruleCard, sepCard, he,
        Cslib.Decidability.Rewriting.lift, List.map_append, List.append_assoc,
        List.nil_append, List.cons_append]
    · simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
        Nat.succ_mul] at hw ⊢
      omega

private abbrev Mark := Cslib.Decidability.Post.Sym (Sym Token)
private def cards (x : Row) := toPCP (toMPCP (system x))

private theorem solve_cards {x : Row} {w n : ℕ} (h : Walk w n x [left, right]) :
    ∃ s, IsSolution (cards x) s ∧ s.length ≤ n * (w + 2) + 3 := by
  obtain ⟨s, hm, he, hl⟩ := walk_cards (z := x) h (fun a ha => by simp [symbols, system, ha])
  refine ⟨startDomino (startCard x) :: (s.map mapDomino ++ [endDomino]),
    ⟨List.cons_ne_nil _ _, ?_, ?_⟩, by simp only [List.length_cons, List.length_append,
      List.length_map, List.length_nil]; omega⟩
  · intro d hd
    simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_nil_iff, or_false] at hd
    rcases hd with rfl | ⟨a, ha, rfl⟩ | rfl
    · exact mem_toPCP.mpr (.inl rfl)
    · exact mem_toPCP.mpr (.inr (.inl ⟨_, hm a ha, rfl⟩))
    · exact mem_toPCP.mpr (.inr (.inr rfl))
  · have hs : (startCard x).1 ++ top s = (startCard x).2 ++ bottom s := by
      simp [startCard, he]
    have hstar := starBefore_append_star ((startCard x).1 ++ top s)
    conv at hstar => rhs; rw [hs]
    simp only [top_cons, bottom_cons]
    rw [top, bottom, List.flatMap_append, List.flatMap_append, ← top, ← bottom]
    simpa [top_map_mapDomino, bottom_map_mapDomino, startDomino,
      endDomino, starBefore, starAfter, List.append_assoc] using
      congrArg (· ++ [endMark]) hstar

noncomputable section

private def code (a : Mark) : List ℕ := [(Fintype.equivFin Mark a).val]
private def number (d : Domino Mark) : Domino ℕ := (d.1.flatMap code, d.2.flatMap code)

private def budget (m : ℕ) := (m + 1) * (m + 2) * (m + 5) + 3

private def target (x : Bits) : BoundedPostCorrespondenceInstance :=
  (Fintype.card Mark, (cards (initial x)).map number ++
    List.replicate (budget x.length) (number endDomino), budget x.length)

private theorem available (x : Bits) (d : Domino ℕ) :
    d ∈ (target x).2.1 ↔ d ∈ (cards (initial x)).map number := by
  refine ⟨fun h => ?_, fun h => List.mem_append_left _ h⟩
  rcases List.mem_append.mp h with h | h
  · exact h
  · rw [(List.mem_replicate.mp h).2]
    exact List.mem_map.mpr ⟨endDomino, mem_toPCP.mpr (.inr (.inr rfl)), rfl⟩

private theorem valid (x : Bits) : WellFormed (target x) := by
  refine ⟨fun d hd => ?_, by simp [target, budget], by simp [target]⟩
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp ((available _ _).mp hd)
  have ho (l : List Mark) : ∀ i ∈ l.flatMap code, i < Fintype.card Mark := by
    intro i hi
    obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hi
    rw [List.mem_singleton.mp hb]
    exact Fin.isLt _
  exact ⟨ho a.1, ho a.2⟩

private theorem feasible {n : ℕ} {es : List Edge} (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    BoundedPostCorrespondenceFeasible (target (encodeE n es)) ↔ ∃ f, ColProper f es := by
  let x := encodeE n es
  let m := x.length
  constructor
  · rintro ⟨s, ⟨hs, hm, he⟩, _⟩
    have hi : Function.Injective (fun l : List Mark => l.flatMap code) := by
      let f := Fin.val ∘ Fintype.equivFin Mark
      have hf : (fun l : List Mark => l.flatMap code) = List.map f := by
        funext l
        induction l <;> simp_all [code, f]
      rw [hf]
      exact List.map_injective_iff.mpr (Fin.val_injective.comp (Fintype.equivFin Mark).injective)
    have hp : PCP (cards (initial x)) := (pcp_map_iff hi _).mp
      ⟨s, hs, fun d hd => (available x d).mp (hm d hd), he⟩
    exact sound ((sr_iff_mpcp_toMPCP (I := system (initial x))).mpr
      (mpcp_of_pcp_toPCP (nonemptyWords_toMPCP rules_ne) hp))
  · rintro ⟨f, hf⟩
    obtain ⟨hl, hw⟩ := passes f n es
    have hsize : n + ((edgeBits es).map symbol).length + 1 = m := by
      simp [m, x, encodeE_eq, Nat.add_comm, Nat.add_left_comm]
    have walk : Walk (m + 3) ((m + 1) * (m + 2)) (initial x) [left, right] := by
      rw [show initial x = wrap ((edgeBits es).map symbol) from initial_eq n es, Nat.succ_mul]
      have first := hw.weaken (W := m + 3) (by omega)
        (Nat.mul_le_mul (show n ≤ m by omega) (show _ ≤ m + 2 by omega))
      exact first.trans ((eat hf hb).weaken (by omega) (by omega))
    obtain ⟨s, ⟨hs, hm, he⟩, hk⟩ := solve_cards walk
    refine ⟨mapInstance (fun l => l.flatMap code) s, ⟨by simpa [mapInstance] using hs, ?_, ?_⟩, ?_⟩
    · intro d hd
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
      exact (available x _).mpr (List.mem_map.mpr ⟨a, hm a ha, rfl⟩)
    · rw [top_map_flatMap, bottom_map_flatMap, he]
    · simpa only [mapInstance, List.length_map, target, budget] using hk

/-! ### Polynomial time on the actual bit strings -/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize)

-- Skip the graph order, then emit a fixed block for each symbol of the initial word.
private theorem polyInitial (g : Token → Bits) : IsPolyTime fun x => (initial x).flatMap g := by
  let step (header b : Bool) := (header && b, if header then [] else g (symbol b))
  have scan_eq (x : Bits) (q : Bool) : scan step (fun _ => g right) q x =
      ((if q then (x.dropWhile id).tail else x).map symbol).flatMap g ++ g right := by
    induction x generalizing q with
    | nil => simp [scan]
    | cons b x ih => cases q <;> cases b <;> simp [scan, step, ih, List.append_assoc]
  have h := polyAppend (polyConst (g left)) (polyScan step (fun _ => g right) true)
  simpa only [initial, List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
    scan_eq, ↓reduceIte] using h

-- Only the start card has a variable bottom word. Both of its starred versions use this code.
private theorem polyBottom : IsPolyTime fun x =>
    bitEncode ((starAfter (startCard (initial x)).2).flatMap code) := by
  simp only [bitEncode_eq_flatMap, startCard, starAfter, Cslib.Decidability.Rewriting.lift,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.flatMap_map, List.flatMap_assoc]
  exact polyAppend (polyAppend (polyConst _) (polyInitial _)) (polyConst _)

private theorem polyCards : IsPolyTime fun x => bitEncode ((cards (initial x)).map number) := by
  have h₁ : IsPolyTime fun x => bitEncode (number (startDomino (startCard (initial x)))) :=
    polyPack (polyConst _) (polyAppend (polyConst _) polyBottom)
  have h₂ : IsPolyTime fun x => bitEncode (number (mapDomino (startCard (initial x)))) :=
    polyPack (polyConst _) polyBottom
  let rest (x : Bits) := finalCard [left, right] :: sepCard ::
    (rules.map ruleCard ++ (symbols (system (initial x))).map copyCard)
  have h₃ : IsPolyTime fun x =>
      bitEncode ((List.map mapDomino (rest x) ++ [endDomino]).map number) := by
    simp only [rest, symbols, system, bitEncode_eq_flatMap, List.map_append, List.flatMap_append,
      List.flatMap_map, List.flatMap_cons]
    exact polyAppend (polyAppend (polyConst _) (polyAppend (polyConst _) (polyAppend (polyConst _)
      (polyAppend (polyAppend (polyConst _) (polyInitial _)) (polyConst _))))) (polyConst _)
  exact polyPack h₁ (polyPack h₂ h₃)

open Polynomial in
private theorem polyBudget : IsPolyTime fun x : Bits => List.replicate (budget x.length) false := by
  convert polySize ((X + C 1) * (X + C 2) * (X + C 5) + C 3) using 2 with s
  simp [budget]

private theorem polyPadding : IsPolyTime fun x : Bits =>
    bitEncode (List.replicate (budget x.length) (number endDomino)) := by
  let d := number endDomino
  let step (_ : Unit) (_ : Bool) := ((), delimit (bitEncode d))
  have he (n : ℕ) : scan step (fun _ => []) () (List.replicate n false) =
      bitEncode (List.replicate n d) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, scan, List.replicate_succ, ih]; rfl
  simpa only [Function.comp_def, he] using polyBudget.comp (polyScan step (fun _ => []) ())

-- On an edgeless graph the coloring transducer's first field is the binary graph order.
private theorem polyBoundCode : IsPolyTime fun x : Bits => bitEncode (budget x.length) := by
  let step (_ : Unit) (_ : Bool) := ((), [true])
  have unaryGraph (k : ℕ) : scan step (fun _ => [false]) () (List.replicate k false) =
      encodeE k [] := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ, scan, ih]; simp [step, encodeE, List.replicate_succ]
  have he (k : ℕ) : firstFrame (GraphColoring.Transducer.convF (encodeE k [])) = bitEncode k := by
    rw [GraphColoring.Hardness.convF_encodeE]
    exact firstFrame_delimit (bitEncode k) (bitEncode (([] : List Edge), (3 : ℕ)))
  simpa only [Function.comp_def, unaryGraph, he] using
    ((polyBudget.comp (polyScan step (fun _ => [false]) ())).comp
      GraphColoring.Transducer.isPolyTime_convF).comp polyFirstFrame

private theorem polyTarget : IsPolyTime fun x => bitEncode (target x) := by
  have hl : IsPolyTime fun x => bitEncode ((target x).2.1) := by
    simpa only [target, bitEncode_eq_flatMap, List.flatMap_append] using
      polyAppend polyCards polyPadding
  exact polyPack (polyConst (bitEncode (Fintype.card Mark))) (polyPack hl polyBoundCode)

/-- **SAT reduces to BOUNDED POST CORRESPONDENCE PROBLEM.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SR11]; Constable, Hunt and Sahni
(1974). -/
public theorem satDec_polyManyOneRed_boundedPostCorrespondence :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec boundedPostCorrespondenceDec := by
  classical
  refine ⟨_, isPolyTime_reduceCol.comp polyTarget, ?_⟩
  intro x
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he, Bool.eq_iff_iff,
    col3Dec_encodeE_eq_true, and_iff_right hr, colorable_iff_exists_colProper hb]
  simp only [boundedPostCorrespondenceDec, bitDecode_bitEncode, decide_eq_true_eq,
    valid, true_and, feasible hr]

end

end MetaMathlibExt.Complexity.NPComplete.BoundedPostCorrespondence
