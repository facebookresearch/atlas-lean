/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal.LetterHeights
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Solving a cut equation in the coordinate group of `[x, y] d = 1`

Internal helpers for `MathlibExt.GroupTheory.FreeGroupImplicitFunction.Commutator`. In this file
`[x, y]` is `x⁻¹ y⁻¹ x y`.

The coordinate group is the quotient of the free group on the constants and two letters `x`, `y` by
the normal closure of `[x, y] d`. A solution of a cut equation there gives a solution at every pair
of parameters with `[x, y] d = 1`. `production` finds one from a picture of the cut equation at a
single solution: the intervals are read along paths in a graph that carries heights, where long
variables join the same vertices in all their occurrences, and short letters follow exact steps in a
strip.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal

open MathlibExt.GroupTheory.FreeGroupEquationsDecidableKourovka1Problem18Wanted
open FreeGroup (of)

variable {r : ℕ}

/-! ### The coordinate group -/

-- The constants in the free group on the constants and two letters.
def iC : FreeGroup (Fin r) →* FreeGroup (Fin r ⊕ Fin 2) := FreeGroup.map Sum.inl

-- The word `[x, y] d` in the two letters.
def commRel (d : FreeGroup (Fin r)) : FreeGroup (Fin r ⊕ Fin 2) :=
  (of (Sum.inr 0))⁻¹ * (of (Sum.inr 1))⁻¹ * of (Sum.inr 0) * of (Sum.inr 1) * iC d

-- The map onto the coordinate group.
abbrev qmk (d : FreeGroup (Fin r)) :=
  QuotientGroup.mk' (Subgroup.normalClosure {commRel d})

-- The value of a word at `x 0` and `x 1`.
def pairEval (x : Env r) : FreeGroup (Fin r ⊕ Fin 2) →* FreeGroup (Fin r) :=
  FreeGroup.lift (Sum.elim of ![x 0, x 1])

private theorem pairEval_iC (x : Env r) (a : FreeGroup (Fin r)) : pairEval x (iC a) = a := by
  have h : (pairEval x).comp iC = MonoidHom.id _ :=
    FreeGroup.ext_hom _ _ fun i => by simp [pairEval, iC]
  exact DFunLike.congr_fun h a

-- Evaluation at a solution factors through the coordinate group.
theorem normalClosure_le_ker {d : FreeGroup (Fin r)} {x : Env r} (hx : CommSolves d x) :
    Subgroup.normalClosure {commRel d} ≤ (pairEval x).ker := by
  refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.mpr ?_)
  rw [SetLike.mem_coe, MonoidHom.mem_ker, commRel, _root_.map_mul, pairEval_iC]
  simpa [pairEval, CommSolves] using hx

-- The value of a word with constants when the unknowns are words `Z` in the constants and the two
-- letters.
def valG (Z : ℕ → FreeGroup (Fin r ⊕ Fin 2)) (w : Equation r) :
    FreeGroup (Fin r ⊕ Fin 2) :=
  FreeGroup.lift (Sum.elim (fun a => of (Sum.inl a)) Z) (FreeGroup.mk w)

-- The parameter of an interval, as a letter with its sign.
def labelG (e : Interval r) : FreeGroup (Fin r ⊕ Fin 2) :=
  bif e.2.1 then of (Sum.inr e.1) else (of (Sum.inr e.1))⁻¹

-- The words `Z` solve the cut equation in the coordinate group.
def CoordCut (d : FreeGroup (Fin r)) (C : Cuts r) (Z : ℕ → FreeGroup (Fin r ⊕ Fin 2)) :
    Prop :=
  ∀ e ∈ C.intervals, labelG e * (valG Z e.2.2)⁻¹ ∈ Subgroup.normalClosure {commRel d}

theorem pairEval_valG (u : Env r) (Z : ℕ → FreeGroup (Fin r ⊕ Fin 2))
    (w : Equation r) : pairEval u (valG Z w) = value (fun k => pairEval u (Z k)) w := by
  have h : (pairEval u).comp (FreeGroup.lift (Sum.elim (fun a => of (Sum.inl a)) Z)) =
      FreeGroup.lift (Sum.elim FreeGroup.of fun k => pairEval u (Z k)) :=
    FreeGroup.ext_hom _ _ fun t => by
      rcases t with a | k
      · simp [pairEval]
      · simp
  exact DFunLike.congr_fun h (FreeGroup.mk w)

theorem pairEval_labelG (u : Env r) (e : Interval r) :
    pairEval u (labelG e) = face u e.1 e.2.1 := by
  obtain ⟨j, _ | _, w⟩ := e <;> fin_cases j <;> simp [labelG, face, pairEval]

/-! ### Potentials on a graph with labels in the coordinate group -/

namespace Transport

open CutNetwork

variable {V : Type} {d : FreeGroup (Fin r)}

-- The coordinate group.
abbrev Fibre (d : FreeGroup (Fin r)) :=
  FreeGroup (Fin r ⊕ Fin 2) ⧸ Subgroup.normalClosure {commRel d}

-- A letter of a word with constants.
abbrev Atom (r : ℕ) := (Fin r ⊕ ℕ) × Bool

-- The element `g`, or its inverse when the sign is `false`.
def signed {H : Type} [Group H] (b : Bool) (g : H) := bif b then g else g⁻¹

-- A graph with two labels in the coordinate group on each edge (`seam`). Each long variable has a
-- start, a stop, and a first label (`reading`). The other variables have fixed values.
private structure Diagram (d : FreeGroup (Fin r)) (V : Type) where
  root : V
  long : ℕ → Bool
  start : ℕ → V
  stop : ℕ → V
  reading : ℕ → Fibre d
  fixed : ℕ → FreeGroup (Fin r)
  seam : V → V → Fibre d → Fibre d → Prop

-- The values of the variables, corrected at both ends of a long variable by the potential `P`.
private def adjusted (D : Diagram d V) (P : V → Fibre d) (i : ℕ) : Fibre d :=
  bif D.long i then (P (D.start i))⁻¹ * D.reading i * P (D.stop i)
  else qmk d (iC (D.fixed i))

-- The letter `l` leads from the vertex `v` to `w` with the first label `a`.
private def Match (D : Diagram d V) (v w : V) (a : Fibre d) (l : Atom r) : Prop :=
  match l.1 with
  | .inl b => D.seam v w a (signed l.2 (qmk d (of (.inl b))))
  | .inr i =>
    if D.long i then
      v = (bif l.2 then D.start i else D.stop i) ∧
      w = (bif l.2 then D.stop i else D.start i) ∧ a = signed l.2 (D.reading i)
    else D.seam v w a (signed l.2 (qmk d (iC (D.fixed i))))

-- A path from vertex to vertex that reads the letters of a word, with the product of its first
-- labels.
private inductive Reads (D : Diagram d V) : V → V → Fibre d → Equation r → Prop
  | nil (v : V) : Reads D v v 1 []
  | cons {v w u a b l s} (hl : Match D v w a l) (hs : Reads D w u b s) :
      Reads D v u (a * b) (l :: s)

-- The value of a word with constants in the coordinate group.
private def row (d : FreeGroup (Fin r)) (Z : ℕ → Fibre d) (s : Equation r) : Fibre d :=
  FreeGroup.lift (Sum.elim (fun b => qmk d (of (.inl b))) Z) (FreeGroup.mk s)

-- A potential turns the first label of a letter into its value.
private theorem match_adjusted (D : Diagram d V) (P : V → Fibre d)
    (hs : ∀ v w a b, D.seam v w a b → a * P w = P v * b)
    {v w a l} (h : Match D v w a l) :
    a * P w = P v * row d (adjusted D P) [l] := by
  obtain ⟨b | i, s⟩ := l
  · apply hs
    simpa only [row, FreeGroup.lift_mk, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Sum.elim_inl, Match, signed] using h
  · cases hlong : D.long i
    · apply hs
      cases s <;> simpa [row, FreeGroup.lift_mk, Match, adjusted, signed, hlong] using h
    · cases s <;> simp only [Match, hlong, ↓reduceIte, signed, Bool.cond_true,
        Bool.cond_false] at h
      all_goals
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp [row, FreeGroup.lift_mk, adjusted, hlong, mul_assoc]

-- The same for a path.
private theorem reads_adjusted (D : Diagram d V) (P : V → Fibre d)
    (hs : ∀ v w a b, D.seam v w a b → a * P w = P v * b)
    {v w a s} (h : Reads D v w a s) :
    a * P w = P v * row d (adjusted D P) s := by
  induction h with
  | nil => simp [row]
  | @cons v w u a b l s hl h ih =>
    have hrow : row d (adjusted D P) (l :: s) =
        row d (adjusted D P) [l] * row d (adjusted D P) s := by
      simp only [row, ← _root_.map_mul, FreeGroup.mul_mk, List.singleton_append]
    rw [mul_assoc, ih, ← mul_assoc, match_adjusted D P hs hl, hrow, mul_assoc]

-- The two labels of every closed walk are conjugates of equal powers of one element, as
-- `transport_powers` needs.
private def Compatible (D : Diagram d V) : Prop :=
  ∀ v, ∃ x y c : Fibre d, (v = D.root → x = y) ∧ ∀ a b, Walk D.seam v v a b →
    ∃ n : ℤ, a = x * c ^ n * x⁻¹ ∧ b = y * c ^ n * y⁻¹

-- This holds if the root has time `0`, and the edges are walks over a line that read two pairs of
-- letters with the same commutator.
private theorem compatible_of_track (D : Diagram d V) (T : Track V) (R : V → Fibre d)
    {x y X Y : Fibre d} (hc : x⁻¹ * y⁻¹ * x * y = X⁻¹ * Y⁻¹ * X * Y)
    (h₀ : T.time D.root = 0)
    (h : ∀ v w a b, D.seam v w a b → Walk (T.Step R x y X Y) v w a b) : Compatible D := by
  intro v
  obtain ⟨s, t, g, hst, hw⟩ := T.loops R hc (T.Step R x y X Y)
    (fun _ _ _ _ he => he) D.root h₀ v
  exact ⟨s, t, g, hst, fun a b h' => hw a b (h'.collapse h)⟩

-- Each interval of the cut equation is read along a closed path at the root.
private def Develops (D : Diagram d V) (C : Cuts r) : Prop :=
  ∀ e ∈ C.intervals, Reads D D.root D.root (qmk d (labelG e)) e.2.2

-- A graph with compatible labels that reads all intervals gives a solution in the coordinate group.
private theorem coordCut_of_diagram (C : Cuts r) (D : Diagram d V)
    (hc : Compatible D) (hd : Develops D C) :
    ∃ Z : ℕ → FreeGroup (Fin r ⊕ Fin 2), CoordCut d C Z := by
  obtain ⟨P, hp, hs⟩ := transport_powers D.root D.seam hc
  have hx (i : ℕ) : ∃ w, qmk d w = adjusted D P i :=
    QuotientGroup.mk'_surjective _ _
  choose Z hz using hx
  have hm : (qmk d).comp (FreeGroup.lift (Sum.elim (fun a : Fin r => of (Sum.inl a)) Z)) =
      FreeGroup.lift (Sum.elim (fun b => qmk d (of (.inl b))) (adjusted D P)) := by
    apply FreeGroup.ext_hom
    rintro (a | i) <;> simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of,
      Sum.elim_inl, Sum.elim_inr, hz]
  refine ⟨Z, fun e he => ?_⟩
  have hr := reads_adjusted D P hs (hd e he)
  rw [hp, mul_one, one_mul] at hr
  apply (QuotientGroup.eq_one_iff _).mp
  change qmk d _ = 1
  rw [_root_.map_mul, _root_.map_inv, mul_inv_eq_one, hr, valG, ← MonoidHom.comp_apply, hm]
  rfl

end Transport

/-! ### A graph with heights in a strip -/

open CutNetwork Transport

section Strips

variable {V : Type} {d : FreeGroup (Fin r)}

-- The value of a word in two letters at `α` and `β`.
def twoVal {H : Type} [Group H] (α β : H) : FreeGroup (Fin 2) →* H :=
  FreeGroup.lift ![α, β]

private theorem twoVal_symbol {H : Type} [Group H] (α β : H) (i : Bool) :
    twoVal α β (symbol (FreeGroup.of 0) (FreeGroup.of 1) i) = symbol α β i := by
  cases i <;> simp [twoVal, symbol]

-- A chain of vertices with exact heights: a step with a letter goes up by `a` or down by `b`, and a
-- step without a letter keeps the height.
def Steps (S : Strip) (f : V → ℤ) : V → List (V × Option Bool) → Prop
  | _, [] => True
  | u, (v, none) :: rest => f v = f u ∧ Steps S f v rest
  | u, (v, some c) :: rest => f v = (bif c then f u - S.b else f u + S.a) ∧ Steps S f v rest

-- The letters of a chain.
def chainWord : List (V × Option Bool) → FreeGroup (Fin 2)
  | [] => 1
  | (_, none) :: rest => chainWord rest
  | (_, some c) :: rest => symbol (FreeGroup.of 0) (FreeGroup.of 1) c * chainWord rest

-- If all heights fit the strip, then a chain with exact heights is a walk, and its two labels are
-- the values of its letters, corrected at both ends.
private theorem walk_of_steps (S : Strip) (f : V → ℤ) (hf : ∀ v, S.Fits (f v))
    {H : Type} [Group H] (R : V → H) (α β A B : H) :
    ∀ (u : V) (cs : List (V × Option Bool)), Steps S f u cs →
      Walk ((S.track f).Step R α β A B) u ((cs.map Prod.fst).getLastD u)
        ((R u)⁻¹ * twoVal α β (chainWord cs) * R ((cs.map Prod.fst).getLastD u))
        ((R u)⁻¹ * twoVal A B (chainWord cs) * R ((cs.map Prod.fst).getLastD u))
  | u, [], _ => by
    convert Walk.nil (E := (S.track f).Step R α β A B) u using 1 <;> simp [chainWord]
  | u, (v, none) :: rest, ⟨hv, hrest⟩ => by
    have hp : (S.track f).Step R α β A B u v ((R u)⁻¹ * R v) ((R u)⁻¹ * R v) :=
      .inr ⟨by simp [Strip.track, hv], rfl, by simp [Strip.track, hv], rfl, rfl⟩
    have hw := (Walk.edge hp).seq (walk_of_steps S f hf R α β A B v rest hrest)
    rw [List.map_cons, List.getLastD_cons]
    convert hw using 1 <;> simp [chainWord, mul_assoc]
  | u, (v, some c) :: rest, ⟨hv, hrest⟩ => by
    have hal := S.alignment (hf u) (hf v) hv
    dsimp only at hal
    obtain ⟨ht, hdir⟩ := hal
    have he : (S.track f).Step R α β A B u v ((R u)⁻¹ * symbol α β c * R v)
        ((R u)⁻¹ * symbol A B c * R v) := .inl ⟨ht, rfl, by rw [hdir], by rw [hdir]⟩
    have hw := (Walk.edge he).seq (walk_of_steps S f hf R α β A B v rest hrest)
    rw [List.map_cons, List.getLastD_cons]
    convert hw using 1 <;> simp [chainWord, twoVal_symbol, mul_assoc]

-- The value of a short letter: the constant, or the fixed value of the variable, inverted if the
-- sign is `false`.
def target (d : FreeGroup (Fin r)) (fixed : ℕ → FreeGroup (Fin r)) (l : Atom r) :
    Fibre d :=
  match l.1 with
  | .inl c => signed l.2 (qmk d (of (.inl c)))
  | .inr i => signed l.2 (qmk d (iC (fixed i)))

-- A chain from `v` to `w`, or from `w` to `v`, that reads the word `g` or its inverse, where `g`
-- has the value `t` after the corrections at both ends.
def ShortCert (St : V → List (V × Option Bool) → Prop) (R : V → Fibre d) (A B : Fibre d)
    (v w : V) (g : FreeGroup (Fin 2)) (t : Fibre d) : Prop :=
  (∃ cs : List (V × Option Bool),
    (St v cs ∧ (cs.map Prod.fst).getLastD v = w ∧ g = chainWord cs) ∨
    (St w cs ∧ (cs.map Prod.fst).getLastD w = v ∧ g = (chainWord cs)⁻¹)) ∧
  (R v)⁻¹ * twoVal A B g * R w = t

-- The path of an interval: each letter is short and has a chain, or it is a long variable and joins
-- its two vertices. The word `g` collects the words of the chains, inverted for chains that run
-- backwards, and the words `lw` of the long variables, inverted if the sign is `false`.
inductive Dev (St : V → List (V × Option Bool) → Prop) (R : V → Fibre d) (A B : Fibre d)
    (long : ℕ → Bool) (start stop : ℕ → V) (lw : ℕ → FreeGroup (Fin 2))
    (fixed : ℕ → FreeGroup (Fin r)) : V → V → FreeGroup (Fin 2) → Equation r → Prop
  | nil (v : V) : Dev St R A B long start stop lw fixed v v 1 []
  | short {v w u : V} {g h : FreeGroup (Fin 2)} {l : Atom r} {s : Equation r}
      (hl : ∀ i, l.1 = .inr i → long i = false)
      (hc : ShortCert St R A B v w g (target d fixed l))
      (hs : Dev St R A B long start stop lw fixed w u h s) :
      Dev St R A B long start stop lw fixed v u (g * h) (l :: s)
  | long {u : V} {h : FreeGroup (Fin 2)} {i : ℕ} {b : Bool} {s : Equation r}
      (hlong : long i = true)
      (hs : Dev St R A B long start stop lw fixed (bif b then stop i else start i) u h s) :
      Dev St R A B long start stop lw fixed (bif b then start i else stop i) u
        ((bif b then lw i else (lw i)⁻¹) * h) ((Sum.inr i, b) :: s)

-- The graph whose edges are walks with exact steps.
private def syncDiagram (S : Strip) (f : V → ℤ) (R : V → Fibre d) (α β A B : Fibre d) (root : V)
    (long : ℕ → Bool) (start stop : ℕ → V) (lw : ℕ → FreeGroup (Fin 2))
    (fixed : ℕ → FreeGroup (Fin r)) : Diagram d V where
  root := root
  long := long
  start := start
  stop := stop
  reading i := (R (start i))⁻¹ * twoVal α β (lw i) * R (stop i)
  fixed := fixed
  seam := Walk ((S.track f).Step R α β A B)

-- A chain gives an edge of this graph.
private theorem seam_of_short (S : Strip) (f : V → ℤ) (hf : ∀ v, S.Fits (f v))
    (R : V → Fibre d) (α β A B : Fibre d) {v w : V} {g : FreeGroup (Fin 2)} {t : Fibre d}
    (h : ShortCert (Steps S f) R A B v w g t) :
    Walk ((S.track f).Step R α β A B) v w ((R v)⁻¹ * twoVal α β g * R w) t := by
  obtain ⟨⟨cs, hcs⟩, ht⟩ := h
  rcases hcs with ⟨hst, hlast, rfl⟩ | ⟨hst, hlast, rfl⟩
  · have hw := walk_of_steps S f hf R α β A B v cs hst
    rw [hlast] at hw
    rw [← ht]
    exact hw
  · have hw := (walk_of_steps S f hf R α β A B w cs hst).rev
    rw [hlast] at hw
    rw [← ht]
    convert hw using 1 <;> simp [mul_assoc]

-- The path of an interval is read in this graph.
private theorem reads_of_dev (S : Strip) (f : V → ℤ) (hf : ∀ v, S.Fits (f v))
    (R : V → Fibre d) (α β A B : Fibre d) (root : V) (long : ℕ → Bool) (start stop : ℕ → V)
    (lw : ℕ → FreeGroup (Fin 2)) (fixed : ℕ → FreeGroup (Fin r)) {v w : V}
    {g : FreeGroup (Fin 2)} {s : Equation r}
    (h : Dev (Steps S f) R A B long start stop lw fixed v w g s) :
    Reads (syncDiagram S f R α β A B root long start stop lw fixed) v w
      ((R v)⁻¹ * twoVal α β g * R w) s := by
  induction h with
  | nil v =>
    convert Reads.nil (D := syncDiagram S f R α β A B root long start stop lw fixed) v using 1
    simp
  | @short v w u g h l s hl hc hs ih =>
    have hm : Match (syncDiagram S f R α β A B root long start stop lw fixed) v w
        ((R v)⁻¹ * twoVal α β g * R w) l := by
      obtain ⟨c | i, b⟩ := l
      · exact seam_of_short S f hf R α β A B hc
      · have hli := hl i rfl
        simp only [Match, syncDiagram, hli, Bool.false_eq_true, ↓reduceIte]
        exact seam_of_short S f hf R α β A B hc
    convert Reads.cons hm ih using 1
    simp only [_root_.map_mul, mul_assoc, mul_inv_cancel_left]
  | @long u h i b s hlong hs ih =>
    have hm : Match (syncDiagram S f R α β A B root long start stop lw fixed)
        (bif b then start i else stop i) (bif b then stop i else start i)
        ((R (bif b then start i else stop i))⁻¹ * twoVal α β (bif b then lw i else (lw i)⁻¹) *
          R (bif b then stop i else start i)) (Sum.inr i, b) := by
      simp only [Match, syncDiagram, hlong, ↓reduceIte, true_and]
      cases b <;> simp [signed, mul_assoc]
    convert Reads.cons hm ih using 1
    simp only [_root_.map_mul, mul_assoc, mul_inv_cancel_left]

-- **Solving a cut equation in the coordinate group.** Let all intervals of a cut equation have
-- closed paths over a strip at the root, which has height `0` and no correction. Let the words of
-- the two parameters give the two letters `x` and `y`, and let the two pairs of letters have the
-- same commutator. Then the cut equation has a solution in the coordinate group.
theorem production (C : Cuts r) (S : Strip) (f : V → ℤ) (hf : ∀ v, S.Fits (f v))
    (R : V → Fibre d) (α β A B : Fibre d) (root : V) (long : ℕ → Bool) (start stop : ℕ → V)
    (lw : ℕ → FreeGroup (Fin 2)) (fixed : ℕ → FreeGroup (Fin r))
    (cw : Fin 2 → FreeGroup (Fin 2))
    (hc : α⁻¹ * β⁻¹ * α * β = A⁻¹ * B⁻¹ * A * B) (hroot : f root = 0) (hR : R root = 1)
    (hcw : ∀ j, twoVal α β (cw j) = qmk d (of (Sum.inr j)))
    (hdev : ∀ e ∈ C.intervals, Dev (Steps S f) R A B long start stop lw fixed root root
      (bif e.2.1 then cw e.1 else (cw e.1)⁻¹) e.2.2) :
    ∃ Z : ℕ → FreeGroup (Fin r ⊕ Fin 2), CoordCut d C Z := by
  let D := syncDiagram S f R α β A B root long start stop lw fixed
  refine coordCut_of_diagram C D
    (compatible_of_track D (S.track f) R hc (S.time_zero hroot) fun _ _ _ _ h => h)
    (fun e he => ?_)
  have hr : Reads D D.root D.root ((R root)⁻¹ *
      twoVal α β (bif e.2.1 then cw e.1 else (cw e.1)⁻¹) * R root) e.2.2 :=
    reads_of_dev S f hf R α β A B root long start stop lw fixed (hdev e he)
  rw [hR, inv_one, one_mul, mul_one] at hr
  have hl : qmk d (labelG e) = twoVal α β (bif e.2.1 then cw e.1 else (cw e.1)⁻¹) := by
    obtain ⟨j, b, w⟩ := e
    cases b <;> simp [labelG, hcw]
  rw [hl]
  exact hr

-- A path stays a path for a weaker condition on its chains.
theorem Dev.mono {St St' : V → List (V × Option Bool) → Prop}
    (hm : ∀ u cs, St u cs → St' u cs) {R : V → Fibre d} {A B : Fibre d} {long : ℕ → Bool}
    {start stop : ℕ → V} {lw : ℕ → FreeGroup (Fin 2)} {fixed : ℕ → FreeGroup (Fin r)} {v w : V}
    {g : FreeGroup (Fin 2)} {s : Equation r}
    (h : Dev St R A B long start stop lw fixed v w g s) :
    Dev St' R A B long start stop lw fixed v w g s := by
  induction h with
  | nil v => exact .nil v
  | short hl hc hs ih =>
    obtain ⟨⟨cs, hcs⟩, ht⟩ := hc
    refine .short hl ⟨⟨cs, ?_⟩, ht⟩ ih
    rcases hcs with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact .inl ⟨hm _ _ h1, h2, h3⟩
    · exact .inr ⟨hm _ _ h1, h2, h3⟩
  | long hlong hs ih => exact .long hlong ih

/-! ### Approximate steps -/

-- A chain with approximate heights, with an error of at most `e` in each step.
def ASteps (a b e : ℤ) (f : V → ℤ) : V → List (V × Option Bool) → Prop
  | _, [] => True
  | u, (v, none) :: rest => |f v - f u| ≤ e ∧ ASteps a b e f v rest
  | u, (v, some c) :: rest => |f v - f u - (bif c then -b else a)| ≤ e ∧ ASteps a b e f v rest

-- The same, with all vertices in a finite set.
def SuppSteps (a b e : ℤ) (f : V → ℤ) (supp : Finset V) (u : V)
    (cs : List (V × Option Bool)) : Prop :=
  u ∈ supp ∧ (∀ q ∈ cs, q.1 ∈ supp) ∧ ASteps a b e f u cs

-- Approximate steps are exact for the heights `g` if `g` makes all approximate differences on the
-- finite set exact.
theorem steps_of_suppSteps (S : Strip) {a b e : ℤ} (hSa : S.a = a) (hSb : S.b = b)
    (f g : V → ℤ) (supp : Finset V) (hstep : ∀ u ∈ supp, ∀ v ∈ supp, ∀ i j : ℤ, |i| + |j| ≤ 1 →
      |f v - f u - (i * a + j * b)| ≤ e → g v = g u + (i * a + j * b)) :
    ∀ (u : V) (cs : List (V × Option Bool)), SuppSteps a b e f supp u cs → Steps S g u cs
  | _, [], _ => trivial
  | u, (v, none) :: rest, ⟨hu, hcs, h, hr⟩ => by
    have hv : v ∈ supp := hcs _ List.mem_cons_self
    refine ⟨by simpa using hstep u hu v hv 0 0 (by decide) (by simpa using h),
      steps_of_suppSteps S hSa hSb f g supp hstep v rest
        ⟨hv, fun q hq => hcs q (List.mem_cons_of_mem _ hq), hr⟩⟩
  | u, (v, some c) :: rest, ⟨hu, hcs, h, hr⟩ => by
    have hv : v ∈ supp := hcs _ List.mem_cons_self
    refine ⟨?_, steps_of_suppSteps S hSa hSb f g supp hstep v rest
      ⟨hv, fun q hq => hcs q (List.mem_cons_of_mem _ hq), hr⟩⟩
    cases c
    · simpa [hSa] using hstep u hu v hv 1 0 (by decide) (by simpa using h)
    · have := hstep u hu v hv 0 (-1) (by decide) (by simpa [sub_eq_add_neg] using h)
      simp only [Bool.cond_true, hSb]
      omega

end Strips

/-! ### The letters of a twisted solution in the coordinate group -/

-- The word of an entry of a twisted solution, in the free group on two letters.
def letterWord (p : ℕ → ℕ) (l : ℕ) (j : Fin 2) : FreeGroup (Fin 2) :=
  ((genLetters p l j).map FreeGroup.of).prod

-- The value of a substitution.
private theorem prod_flatMap_of (σ : Fin 2 → List (Fin 2)) (W : List (Fin 2)) :
    ((W.flatMap σ).map FreeGroup.of).prod =
      FreeGroup.lift (fun k => ((σ k).map FreeGroup.of).prod) ((W.map FreeGroup.of).prod) := by
  induction W with
  | nil => simp
  | cons c W ih => simp [List.flatMap_cons, ih]

-- For every list of twists there are two letters whose twisted words are given elements, and these
-- letters have the same commutator as the given elements.
private theorem inverse_twist_pair {H : Type} [Group H] (X₀ X₁ : H) :
    ∀ ts : List (Bool × ℕ), ∃ α β : H,
      (∀ j : Fin 2, twoVal α β (((twWords ts j).map FreeGroup.of).prod) = ![X₀, X₁] j) ∧
      α⁻¹ * β⁻¹ * α * β = X₀⁻¹ * X₁⁻¹ * X₀ * X₁
  | [] => ⟨X₀, X₁, fun j => by fin_cases j <;> simp [twWords, twoVal], rfl⟩
  | (bb, n) :: ts => by
    obtain ⟨α', β', h, hc⟩ := inverse_twist_pair X₀ X₁ ts
    cases bb with
    | false =>
      refine ⟨α', (α' ^ n)⁻¹ * β', fun j => ?_, ?_⟩
      · have hm : (twoVal α' ((α' ^ n)⁻¹ * β')).comp
            (FreeGroup.lift (fun k => ((twSubst (false, n) k).map FreeGroup.of).prod)) =
            twoVal α' β' := by
          apply FreeGroup.ext_hom
          intro k
          fin_cases k
          · simp [twSubst_false_zero, twoVal]
          · simp [twSubst_false_one, twoVal, List.map_replicate, List.prod_replicate]
        rw [twWords, prod_flatMap_of, ← MonoidHom.comp_apply, hm, h j]
      · rw [← hc]
        group
    | true =>
      refine ⟨(β' ^ n)⁻¹ * α', β', fun j => ?_, ?_⟩
      · have hm : (twoVal ((β' ^ n)⁻¹ * α') β').comp
            (FreeGroup.lift (fun k => ((twSubst (true, n) k).map FreeGroup.of).prod)) =
            twoVal α' β' := by
          apply FreeGroup.ext_hom
          intro k
          fin_cases k
          · simp [twSubst_true_zero, twoVal, List.map_replicate, List.prod_replicate]
          · simp [twSubst_true_one, twoVal]
        rw [twWords, prod_flatMap_of, ← MonoidHom.comp_apply, hm, h j]
      · rw [← hc]
        group

-- The coordinate group has two elements for which the words of a twisted solution are `x` and `y`.
-- They have the same commutator as the entries of the first solution.
theorem formal_pair {d : FreeGroup (Fin r)} {x : Env r} (hx : CommSolves d x) (p : ℕ → ℕ)
    (l : ℕ) :
    ∃ α β : Fibre d, (∀ j, twoVal α β (letterWord p l j) = qmk d (of (Sum.inr j))) ∧
      α⁻¹ * β⁻¹ * α * β = (qmk d (iC (x 0)))⁻¹ * (qmk d (iC (x 1)))⁻¹ * qmk d (iC (x 0)) *
        qmk d (iC (x 1)) := by
  obtain ⟨α, β, h, hc⟩ := inverse_twist_pair (qmk d (of (Sum.inr 0))) (qmk d (of (Sum.inr 1)))
    (twistList p l)
  refine ⟨α, β, fun j => ?_, ?_⟩
  · rw [letterWord, genLetters_eq_twWords, h j]
    fin_cases j <;> rfl
  · have hrel : (qmk d (of (Sum.inr 0)))⁻¹ * (qmk d (of (Sum.inr 1)))⁻¹ * qmk d (of (Sum.inr 0)) *
        qmk d (of (Sum.inr 1)) * qmk d (iC d) = 1 := by
      simp only [← _root_.map_inv, ← _root_.map_mul]
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure rfl)
    have hb : (qmk d (iC (x 0)))⁻¹ * (qmk d (iC (x 1)))⁻¹ * qmk d (iC (x 0)) *
        qmk d (iC (x 1)) * qmk d (iC d) = 1 := by
      simp only [← _root_.map_inv, ← _root_.map_mul]
      rw [show (x 0)⁻¹ * (x 1)⁻¹ * x 0 * x 1 * d = 1 from hx, _root_.map_one, _root_.map_one]
    rw [hc]
    exact mul_right_cancel (hrel.trans hb.symm)

end MathlibExt.GroupTheory.FreeGroupImplicitFunction.Internal
