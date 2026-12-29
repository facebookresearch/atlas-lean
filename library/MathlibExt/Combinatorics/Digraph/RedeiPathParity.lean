/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Digraph.TournamentScoreSequence
public import MathlibExt.GraphTheory.ColouringTournamentsOWR4791Problem014LocalToGlobalColouringHolds
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Rédei's tournament theorem

Hamilton paths are ordered vertex listings. The parity argument first works with any relation:
cut a permutation into nonempty directed blocks. Swapping the first two blocks cancels every
multi-block decomposition. Grouping decompositions instead by their concatenation detects the
paths of the complementary relation. This also controls the effect of reversing one arc.
-/
namespace Digraph.Redei
open MathlibExt.GraphTheory.ColouringTournamentsOWR4791Problem014Wanted
open Finset Function
variable {V : Type*} [DecidableEq V]

/-- **Directed Hamilton listings of an inventory.** Keep the permutations in which every
successive pair is a forward arc. With no repeated labels these are paths on precisely the
indicated vertices, counted as ordered lists (not modulo reversal or cyclic rotation).

Source: T. Schweser, M. Stiebitz and B. Toft, *The Tournament Theorem of Rédei revisited*,
arXiv:2510.10659v2 (2026), [§1, p. 1](https://arxiv.org/pdf/2510.10659v2#page=1). -/
@[expose] public def paths (D : Digraph V) [DecidableRel D.Adj] (l : List V) : Finset (List V) :=
    l.permutations'.toFinset.filter (fun w => w.IsChain D.Adj)

/-- **Membership in the directed path count.** A listing is counted precisely when it uses
the inventory with the right multiplicities and follows the given orientation at every step.

Source: T. Schweser, M. Stiebitz and B. Toft, *The Tournament Theorem of Rédei revisited*,
arXiv:2510.10659v2 (2026), [§1, p. 1](https://arxiv.org/pdf/2510.10659v2#page=1). -/
public theorem mem_paths (D : Digraph V) [DecidableRel D.Adj] {l w : List V} :
    w ∈ paths D l ↔ w.Perm l ∧ w.IsChain D.Adj := by
  simp [paths, List.mem_permutations']

-- A code records the unfinished first block (without its first label) and the
-- remaining blocks. At a forward adjacency we may either cut or continue.

private abbrev Code (V : Type*) := List V × List (List V)

private def splitAt (b : V) (c : Code V) : Code V := ([], (b :: c.1) :: c.2)

private def glue (b : V) (c : Code V) : Code V := (b :: c.1, c.2)

private def codes (r : V → V → Prop) [DecidableRel r] : V → List V → Finset (Code V)
  | _, [] => {([], [])}
  | a, b :: l =>
    let S := codes r b l
    (S.image (splitAt b)) ∪ (if r a b then S.image (glue b) else ∅)

omit [DecidableEq V] in
private lemma split_inj (b : V) : Injective (splitAt b) := by
  rintro ⟨s, t⟩ ⟨u, v⟩ h; simpa [splitAt] using h

omit [DecidableEq V] in
private lemma glue_inj (b : V) : Injective (glue b) := by
  rintro ⟨s, t⟩ ⟨u, v⟩ h; simpa [glue] using h

private lemma dis (S : Finset (Code V)) (b : V) : Disjoint (S.image (splitAt b)) (S.image
    (glue b)) := by
  apply Finset.disjoint_left.mpr
  rintro x h e
  obtain ⟨p, _, rfl⟩ := mem_image.mp h
  obtain ⟨q, _, eq⟩ := mem_image.mp e
  exact List.cons_ne_nil _ _ (congrArg (fun c : Code V => c.1) eq)

private lemma code_parity (r : V → V → Prop) [DecidableRel r] (a : V) (l : List V) :
    ((codes r a l).card : ZMod 2) = if (a :: l).IsChain (fun x y => ¬r x y) then 1 else 0 := by
  induction l generalizing a with
  | nil => simp [codes]
  | cons b l ih =>
    rw [codes]; simp only [List.isChain_cons_cons]; by_cases e : r a b
    · simp only [e, ite_true, not_true_eq_false, false_and, ite_false, card_union_of_disjoint
        (dis _ _), card_image_of_injective _ (split_inj _), card_image_of_injective _
          (glue_inj _), Nat.cast_add]
      exact CharTwo.add_self_eq_zero _
    · simpa [e, card_image_of_injective _ (split_inj _)] using ih b

private def chunks (r : V → V → Prop) [DecidableRel r] : List V → Finset (List (List V))
  | [] => {[]}
  | a :: l => (codes r a l).image (fun c => (a :: c.1) :: c.2)

private lemma chunks_parity (r : V → V → Prop) [DecidableRel r] (l : List V) :
    ((chunks r l).card : ZMod 2) = if l.IsChain (fun x y => ¬r x y) then 1 else 0 := by
  cases l with
  | nil => simp [chunks]
  | cons a l =>
    rw [chunks, card_image_of_injective _ (by rintro ⟨i, j⟩ ⟨k, h⟩ e; simpa using e)]
    exact code_parity ..

private def Clean (r : V → V → Prop) (p : List (List V)) := ∀ b ∈ p, b ≠ [] ∧ b.IsChain r

omit [DecidableEq V] in
private lemma cons_clean (r : V → V → Prop) (b : List V) (p : List (List V)) : Clean r
    (b :: p) ↔ (b ≠ [] ∧ b.IsChain r) ∧ Clean r p := by
  simp [Clean]

private lemma code_spec (r : V → V → Prop) [DecidableRel r] (a : V) (l s : List V) (p : List
    (List V)) : (s, p) ∈ codes r a l ↔ s ++ p.flatten = l ∧ (a :: s).IsChain r ∧ Clean r p := by
  induction l generalizing a s p with
  | nil =>
    simp only [codes, mem_singleton, Prod.mk.injEq, List.append_eq_nil_iff, List.flatten_eq_nil_iff]
    constructor
    · rintro ⟨rfl, rfl⟩; simp [Clean]
    · rintro ⟨⟨rfl, flat⟩, _, clean⟩; cases p with
      | nil => simp
      | cons x xs =>
        simp only [List.mem_cons, forall_eq_or_imp] at flat
        exact ((clean x List.mem_cons_self).1 flat.1).elim
  | cons b l ih =>
    rw [codes, mem_union]; constructor
    · rintro (e | e)
      · obtain ⟨⟨t, u⟩, m, eq⟩ := mem_image.mp e
        cases eq
        obtain ⟨eq, ch, clean⟩ := (ih ..).mp m
        exact ⟨by simp [eq], by simp, (cons_clean ..).mpr ⟨⟨by simp, ch⟩, clean⟩⟩
      · split at e
        · rename_i ab
          obtain ⟨⟨t, u⟩, m, eq⟩ := mem_image.mp e
          cases eq
          obtain ⟨eq, ch, clean⟩ := (ih ..).mp m
          exact ⟨by simp [eq], List.isChain_cons_cons.mpr ⟨ab, ch⟩, clean⟩
        · contradiction
    · rintro ⟨eq, ch, clean⟩; cases s with
      | nil =>
        left; cases p with
        | nil => simp at eq
        | cons t u =>
          obtain ⟨⟨live, ok⟩, rest⟩ := (cons_clean ..).mp clean; cases t with
          | nil => contradiction
          | cons x t =>
            simp only [List.flatten_cons, List.cons_append, List.nil_append, List.cons.injEq] at eq
            obtain ⟨rfl, eq⟩ := eq; exact mem_image.mpr ⟨(t, u), (ih ..).mpr ⟨eq, ok, rest⟩, rfl⟩
      | cons x s =>
        simp only [List.cons_append, List.cons.injEq] at eq
        obtain ⟨rfl, eq⟩ := eq
        obtain ⟨ab, rest⟩ := List.isChain_cons_cons.mp ch
        right; rw [ite_eq_left ab]; exact mem_image.mpr ⟨(s, p), (ih ..).mpr ⟨eq, rest, clean⟩, rfl⟩

private lemma chunks_spec (r : V → V → Prop) [DecidableRel r] (w : List V) (p : List (List V)) :
    p ∈ chunks r w ↔ p.flatten = w ∧ Clean r p := by
  cases w with
  | nil =>
    simp only [chunks, mem_singleton, List.flatten_eq_nil_iff]; constructor
    · rintro rfl; simp [Clean]
    · rintro ⟨flat, h⟩; cases p with
      | nil => rfl
      | cons x xs =>
        simp only [List.mem_cons, forall_eq_or_imp] at flat
        exact ((h x List.mem_cons_self).1 flat.1).elim
  | cons a l =>
    rw [chunks]; constructor
    · intro m
      obtain ⟨⟨s, t⟩, h, rfl⟩ := mem_image.mp m
      obtain ⟨eq, ch, clean⟩ := (code_spec ..).mp h
      exact ⟨by simp [eq], (cons_clean ..).mpr ⟨⟨by simp, ch⟩, clean⟩⟩
    · rintro ⟨eq, clean⟩; cases p with
      | nil => simp at eq
      | cons x t =>
        obtain ⟨⟨live, ch⟩, cl⟩ := (cons_clean ..).mp clean; cases x with
        | nil => contradiction
        | cons b s =>
          simp only [List.flatten_cons, List.cons_append, List.cons.injEq] at eq
          obtain ⟨rfl, eq⟩ := eq; exact mem_image.mpr ⟨(s, t), (code_spec ..).mpr ⟨eq, ch, cl⟩, rfl⟩

private def allCuts (D : Digraph V) [DecidableRel D.Adj] (l : List V) :=
    l.permutations'.toFinset.biUnion (chunks D.Adj)

private lemma cuts_mem (D : Digraph V) [DecidableRel D.Adj] {l : List V} {p : List (List V)} :
    p ∈ allCuts D l ↔ p.flatten.Perm l ∧ Clean D.Adj p := by
  rw [allCuts, mem_biUnion]; constructor
  · rintro ⟨w, wm, pm⟩
    obtain ⟨rfl, ok⟩ := (chunks_spec ..).mp pm
    exact ⟨List.mem_permutations'.mp (List.mem_toFinset.mp wm), ok⟩
  · rintro ⟨perm, cl⟩
    exact ⟨_, List.mem_toFinset.mpr (List.mem_permutations'.mpr perm), (chunks_spec ..).mpr ⟨rfl,
      cl⟩⟩

private def swap : List (List V) → List (List V)
  | x :: y :: ps => y :: x :: ps
  | p => p

private lemma cuts_count (D : Digraph V) [DecidableRel D.Adj] (l : List V) (nd : l.Nodup) (live :
    l ≠ []) : ((allCuts D l).card : ZMod 2) = (paths D l).card := by
  classical
  let S := allCuts D l
  let M := S.filter (fun p => 2 ≤ p.length); let N := S.filter (fun p => ¬2 ≤ p.length)
  have total : M.card + N.card = S.card := card_filter_add_card_filter_not ..
  -- Swapping the first two nonempty blocks has no fixed point: their labels are disjoint.
  have long {p : List (List V)} (pm : p ∈ M) : ∃ a b ps, p = a :: b :: ps := by
    have z := (mem_filter.mp pm).2
    cases p with
    | nil => simp at z
    | cons a p =>
      cases p with
      | nil => simp at z
      | cons b ps => exact ⟨_, _, _, rfl⟩
  have stay (p : List (List V)) (pm : p ∈ M) : swap p ∈ M := by
    obtain ⟨a, b, ps, rfl⟩ := long pm
    obtain ⟨perm, cl⟩ := (cuts_mem D).mp (mem_filter.mp pm).1; rw [cons_clean, cons_clean] at cl
    apply mem_filter.mpr
    refine ⟨(cuts_mem D).mpr ⟨?_, (cons_clean ..).mpr ⟨cl.2.1, (cons_clean ..).mpr ⟨cl.1,
      cl.2.2⟩⟩⟩, by simp [swap]⟩
    change (b ++ (a ++ ps.flatten)).Perm l; exact (List.perm_append_comm_assoc ..).trans perm
  have free (p : List (List V)) (pm : p ∈ M) : swap p ≠ p := by
    obtain ⟨a, b, ps, rfl⟩ := long pm; intro eq; obtain rfl := (List.cons.inj eq).1
    obtain ⟨perm, cl⟩ := (cuts_mem D).mp (mem_filter.mp pm).1
    have nz := (cl _ List.mem_cons_self).1
    have pair := (List.nodup_flatten.mp (perm.nodup_iff.mpr nd)).2
    have dis := (List.pairwise_cons.mp pair).1 _ List.mem_cons_self
    cases b with
    | nil => contradiction
    | cons x t => exact List.disjoint_left.mp dis List.mem_cons_self List.mem_cons_self
  have even : (M.card : ZMod 2) = 0 := by
    have h := Finset.sum_involution (s := M) (f := fun _ => (1 : ZMod 2)) (fun p _ => swap p)
      (fun _ _ => by decide) (fun p pm _ => free p pm) stay (fun p pm => by
        obtain ⟨_, _, _, rfl⟩ := long pm; rfl)
    simpa using h
  have eq : N = (paths D l).image (fun w => [w]) := by
    ext p; constructor
    · intro m
      obtain ⟨sm, short⟩ := mem_filter.mp m; obtain ⟨perm, cl⟩ := (cuts_mem D).mp sm; cases p with
      | nil => exact (live (List.Perm.nil_eq perm).symm).elim
      | cons w rest => cases rest with
        | nil => exact mem_image.mpr ⟨w, (mem_paths D).mpr ⟨by simpa using
          perm, (cl w List.mem_cons_self).2⟩, rfl⟩
        | cons z zs => simp at short
    · intro m; obtain ⟨w, wm, rfl⟩ := mem_image.mp m; obtain ⟨perm, ok⟩ := (mem_paths D).mp wm
      have nz : w ≠ [] := fun e => live (List.Perm.nil_eq (e ▸ perm)).symm
      exact mem_filter.mpr ⟨(cuts_mem D).mpr ⟨by simpa using
        perm, (cons_clean ..).mpr ⟨⟨nz, ok⟩, by simp [Clean]⟩⟩, by simp⟩
  change (S.card : ZMod 2) = _
  rw [← total, Nat.cast_add, even, zero_add, eq, card_image_of_injective _ (by intro x y h; exact
    (List.cons.inj h).1)]

/-- **Berge's complementary-path parity.** For any finite inventory without repeats, the
number of directed spanning paths following a relation has the same parity as the number
using only absent arcs. Loops do not affect the count. Both sides count the empty list once.

Source: C. Berge, *Graphes et hypergraphes*, Dunod, 1970 (not read; unverified), as Berge's Stronger
Theorem; T. Schweser, M. Stiebitz and B. Toft, *The Tournament Theorem of Rédei revisited*,
arXiv:2510.10659v2 (2026), [Thm. 1.2, p. 2; §§2–4, pp. 3–5](https://arxiv.org/pdf/2510.10659v2#page=2); arcwise complement: reverse oriented pairs and exchange bidirected and missing pairs. -/
public theorem complement_parity (D : Digraph V) [DecidableRel D.Adj] (l : List V) (nd :
    l.Nodup) : (paths D l).card ≡ (paths (⟨fun x y => ¬D.Adj x y⟩ : Digraph V) l).card [MOD 2] := by
  classical
  cases l with
  | nil => simp [paths, List.permutations', filter_singleton]; rfl
  | cons a t =>
    let l := a :: t; let C : Digraph V := ⟨fun x y => ¬D.Adj x y⟩
    apply ZMod.natCast_eq_natCast_iff _ _ _ |>.mp
    change ((paths D l).card : ZMod 2) = (paths C l).card
    rw [← cuts_count D l nd (List.cons_ne_nil a t), allCuts, card_biUnion]
    · simp only [Nat.cast_sum, chunks_parity]
      change _ = ((l.permutations'.toFinset.filter (fun w => w.IsChain C.Adj)).card : ZMod 2)
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      apply sum_congr rfl; intro w _; split <;> simp_all
    · intro x _ y _ ne
      apply disjoint_left.mpr
      intro s sx sy; exact ne (((chunks_spec ..).mp sx).1.symm.trans ((chunks_spec ..).mp sy).1)

private def Uses (w : List V) (a b : V) := ∃ s t : List V, w = s ++ a :: b :: t

omit [DecidableEq V] in
private lemma respects (r : V → V → Prop) (w : List V) :
    w.IsChain r ↔ ∀ a b, Uses w a b → r a b := by
  rw [List.isChain_iff_forall_rel_of_append_cons_cons]
  exact ⟨fun h a b ⟨_, _, eq⟩ => h eq, fun h {_ _ _ _} eq => h _ _ ⟨_, _, eq⟩⟩

private lemma uses_lt {w : List V} (nd : w.Nodup) {a b : V} (used : Uses w a b) :
    w.idxOf a < w.idxOf b := by
  obtain ⟨s, t, rfl⟩ := used; obtain ⟨_, tail, dis⟩ := List.nodup_append'.mp nd
  have na : a ∉ s := fun m => List.disjoint_left.mp dis m List.mem_cons_self
  have nb : b ∉ s := fun m => List.disjoint_left.mp dis m
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have ne : a ≠ b := fun e => tail.notMem (e ▸ List.mem_cons_self)
  rw [List.idxOf_append_of_notMem na, List.idxOf_append_of_notMem nb]; simp [ne]

omit [DecidableEq V] in
private lemma uses_ne {w : List V} (nd : w.Nodup) {a b : V} (used : Uses w a b) : a ≠ b := by
  classical exact fun e => (e ▸ uses_lt nd used).false

private lemma rev_paths (D : Digraph V) [DecidableRel D.Adj] (l : List V) : (paths
    (⟨fun x y => D.Adj y x⟩ : Digraph V) l).card = (paths D l).card := by
  let E : Digraph V := ⟨fun x y => D.Adj y x⟩
  let _ : DecidableRel E.Adj := fun x y => inferInstanceAs (Decidable (D.Adj y x))
  have eq : (paths D l).image List.reverse = paths E l := by
    ext w; constructor
    · intro m
      obtain ⟨p, pm, rfl⟩ := mem_image.mp m
      obtain ⟨perm, chain⟩ := (mem_paths D).mp pm
      exact (mem_paths E).mpr ⟨(List.reverse_perm _).trans perm, List.isChain_reverse.mpr chain⟩
    · intro m
      obtain ⟨perm, chain⟩ := (mem_paths E).mp m
      exact mem_image.mpr ⟨w.reverse, (mem_paths D).mpr ⟨(List.reverse_perm _).trans perm,
        List.isChain_reverse.mpr chain⟩, List.reverse_reverse _⟩
  rw [← eq, card_image_of_injective _ (fun _ _ h => List.reverse_inj.mp h)]

/-- **Complementary choices for uncommitted pairs.** Two tournaments on the same labels may
disagree on many pairs. If their union allows both directions of a disputed pair and their
intersection allows neither, the two resulting Hamilton-path counts agree modulo two.

Source: T. Schweser, M. Stiebitz and B. Toft, *The Tournament Theorem of Rédei revisited*,
arXiv:2510.10659v2 (2026), [Thm. 1.2, p. 2 and §4, p. 5](https://arxiv.org/pdf/2510.10659v2#page=5), complete mixed graph specialization. -/
public theorem union_inter_parity (D E : Digraph V) [DecidableRel D.Adj] [DecidableRel E.Adj]
    (l : List V) (nd : l.Nodup)
    (t : IsTournament D) (s : IsTournament E) :
    (paths (⟨fun x y => D.Adj x y ∨ E.Adj x y⟩ : Digraph V) l).card ≡ (paths
      (⟨fun x y => D.Adj x y ∧ E.Adj x y⟩ : Digraph V) l).card [MOD 2] := by
  classical
  let U : Digraph V := ⟨fun x y => D.Adj x y ∨ E.Adj x y⟩
  let I : Digraph V := ⟨fun x y => D.Adj x y ∧ E.Adj x y⟩
  let C : Digraph V := ⟨fun x y => ¬U.Adj x y⟩; let B : Digraph V := ⟨fun x y => C.Adj y x⟩
  have eq : paths B l = paths I l := by
    ext w
    rw [mem_paths, mem_paths]
    apply and_congr_right
    intro pm
    rw [respects, respects]
    apply forall_congr'; intro x; apply forall_congr'; intro y; apply imp_congr_right; intro u
    have ne := uses_ne (pm.nodup_iff.mpr nd) u
    change ¬(D.Adj y x ∨ E.Adj y x) ↔ D.Adj x y ∧ E.Adj x y
    rw [t.2 x y ne, s.2 x y ne, not_or]
  have par := complement_parity U l nd; change (paths U l).card ≡ (paths C l).card [MOD 2] at par
  change (paths U l).card ≡ (paths I l).card [MOD 2]; rw [← eq, rev_paths C l]; exact par

private def Pair (a b x y : V) := x = a ∧ y = b ∨ x = b ∧ y = a

omit [DecidableEq V] in
private lemma once {w : List V} (nd : w.Nodup) {a b x y z v : V} (xy : Uses w x y) (zv :
    Uses w z v) (h : Pair a b x y) (k : Pair a b z v) : x = z ∧ y = v := by
  classical
  have lo := uses_lt nd xy
  have hi := uses_lt nd zv
  unfold Pair at h k
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases k with ⟨rfl, rfl⟩ | ⟨rfl,
    rfl⟩ <;> first | exact ⟨rfl, rfl⟩ | omega

/-- **Reversing one tournament arc preserves Hamilton-path parity.** The assertion compares
two tournaments agreeing outside one unordered pair. Paths allowed by their union belong to
at least one of them: a simple vertex listing cannot traverse the pair in both directions.

Source: T. Schweser, M. Stiebitz and B. Toft, *The Tournament Theorem of Rédei revisited*,
arXiv:2510.10659v2 (2026), [§1, p. 2, reduction by an edge reversal](https://arxiv.org/pdf/2510.10659v2#page=2). -/
public theorem reversal_parity (D E : Digraph V) [DecidableRel D.Adj] [DecidableRel E.Adj] (l :
    List V) (nd : l.Nodup)
    (t : IsTournament D) (s : IsTournament E) (a b : V) (away : ∀ x y, ¬(x = a ∧ y = b ∨ x = b ∧
      y = a) → (D.Adj x y ↔ E.Adj x y)) : (paths D l).card ≡ (paths E l).card [MOD 2] := by
  classical
  let U : Digraph V := ⟨fun x y => D.Adj x y ∨ E.Adj x y⟩
  let I : Digraph V := ⟨fun x y => D.Adj x y ∧ E.Adj x y⟩
  have uEq : paths U l = paths D l ∪ paths E l := by
    ext w; rw [mem_paths, mem_union, mem_paths, mem_paths]; constructor
    · rintro ⟨perm, chain⟩; by_cases all : w.IsChain D.Adj; · exact Or.inl ⟨perm, all⟩
      right
      refine ⟨perm, ?_⟩
      rw [respects] at all chain ⊢; push Not at all; obtain ⟨x, y, adj, no⟩ := all
      have yes := (chain x y adj).resolve_left no; have here : Pair a b x y := by
        by_contra dif; exact no ((away x y dif).mpr yes)
      intro z v step; by_cases there : Pair a b z v
      · obtain ⟨rfl, rfl⟩ := once (perm.nodup_iff.mpr nd) adj step here there; exact yes
      · exact (chain z v step).elim (fun h => (away z v there).mp h) id
    · rintro (⟨pm, h⟩ | ⟨pm, h⟩)
      · exact ⟨pm, h.imp (fun _ _ e => Or.inl e)⟩
      · exact ⟨pm, h.imp (fun _ _ e => Or.inr e)⟩
  have iEq : paths I l = paths D l ∩ paths E l := by
    ext w
    simp only [mem_inter, mem_paths, respects]
    change (_ ∧ ∀ x y, Uses w x y → D.Adj x y ∧ E.Adj x y) ↔ _; grind
  have count := card_union_add_card_inter (paths D l) (paths E l); rw [← uEq, ← iEq] at count
  have par := union_inter_parity D E l nd t s
  change (paths U l).card ≡ (paths I l).card [MOD 2] at par
  unfold Nat.ModEq at par ⊢; omega

private def chosen (ps : List (V × V)) (x y : V) := (x, y) ∈ ps ∨ (y, x) ∈ ps

private instance decChosen (ps : List (V × V)) (x y : V) : Decidable (chosen ps x y) := by
  unfold chosen; infer_instance

private def blend (D E : Digraph V) (ps : List (V × V)) : Digraph V :=
    ⟨fun x y => if chosen ps x y then E.Adj x y else D.Adj x y⟩

private instance decBlend (D E : Digraph V) [DecidableRel D.Adj] [DecidableRel E.Adj] (ps :
    List (V × V)) : DecidableRel (blend D E ps).Adj :=
  fun x y => by change Decidable (if _ then _ else _); infer_instance

private lemma blend_tourn {D E : Digraph V} (t : IsTournament D) (s : IsTournament E) (ps :
    List (V × V)) : IsTournament (blend D E ps) := by
  constructor
  · intro v
    change ¬(if chosen ps v v then E.Adj v v else D.Adj v v)
    split <;> first | exact t.1 v | exact s.1 v
  · intro x y ne; have sym : chosen ps x y ↔ chosen ps y x := or_comm
    change (if chosen ps x y then E.Adj x y else D.Adj x y) ↔
      ¬(if chosen ps y x then E.Adj y x else D.Adj y x)
    by_cases b : chosen ps x y
    · simpa [b, sym.mp b] using s.2 x y ne
    · simpa [b, mt sym.mpr b] using t.2 x y ne

private lemma switches {D E : Digraph V} [DecidableRel D.Adj] [DecidableRel E.Adj] (t :
    IsTournament D) (s : IsTournament E) (l : List V) (nd : l.Nodup) (ps : List (V × V)) :
      (paths D l).card ≡ (paths (blend D E ps) l).card [MOD 2] := by
  induction ps with
  | nil =>
    have eq : blend D E [] = D := by ext x y; simp [blend, chosen]
    simp only [eq]; rfl
  | cons p ps ih =>
    apply ih.trans (reversal_parity _ _ l nd (blend_tourn t s _) (blend_tourn t s _) p.1 p.2 ?_)
    intro x y different
    change (if chosen ps x y then _ else _) ↔ (if chosen (p :: ps) x y then _ else _)
    have eq : chosen (p :: ps) x y ↔ chosen ps x y := by
      rcases p with ⟨a, b⟩; simp only [chosen, List.mem_cons, Prod.mk.injEq] at *; tauto
    simp only [eq]

omit [DecidableEq V] in
private lemma used_mem {w : List V} {a b : V} (h : Uses w a b) : a ∈ w ∧ b ∈ w := by
  obtain ⟨s, t, rfl⟩ := h; simp

private lemma same_paths {D E : Digraph V} [DecidableRel D.Adj] [DecidableRel E.Adj] (l :
    List V) (same : ∀ x ∈ l, ∀ y ∈ l, D.Adj x y ↔ E.Adj x y) : paths D l = paths E l := by
  ext w
  rw [mem_paths, mem_paths]
  apply and_congr_right
  intro pm
  rw [respects, respects]
  apply forall_congr'; intro x; apply forall_congr'; intro y; apply imp_congr_right; intro u
  exact same x (pm.mem_iff.mp (used_mem u).1) y (pm.mem_iff.mp (used_mem u).2)

/-- **All tournament orientations have the same path-count parity.** Patch the arcs one
unordered pair at a time. Only pairs from the inventory matter, so the proof also works
on any finite induced subtournament of a larger vertex type.

Source: T. Schweser, M. Stiebitz and B. Toft, *The Tournament Theorem of Rédei revisited*,
arXiv:2510.10659v2 (2026), [§1, p. 2](https://arxiv.org/pdf/2510.10659v2#page=2), passage from arc reversals to the transitive tournament. -/
public theorem tournament_parity_invariant (D E :
    Digraph V) [DecidableRel D.Adj] [DecidableRel E.Adj] (t : IsTournament D) (s : IsTournament E)
      (l : List V) (nd : l.Nodup) : (paths D l).card ≡ (paths E l).card [MOD 2] := by
  let ps := l.flatMap (fun x => l.map (Prod.mk x))
  have eq : paths (blend D E ps) l = paths E l := by
    apply same_paths
    intro x xm y ym
    have m : chosen ps x y := Or.inl (List.mem_flatMap.mpr ⟨x, xm, List.mem_map.mpr ⟨y, ym, rfl⟩⟩)
    simp [blend, m]
  rw [← eq]; exact switches t s l nd ps

private def inc (l : List V) (x y : V) := l.idxOf x < l.idxOf y

private instance transInc (l : List V) : IsTrans V (inc l) := ⟨fun _ _ _ a b => a.trans b⟩

private lemma ordered (l : List V) (nd : l.Nodup) : l.Pairwise (inc l) := by
  apply List.isChain_iff_pairwise.mp; exact (respects _ l).mpr (fun _ _ u => uses_lt nd u)

private def reference (D : Digraph V) (l : List V) : Digraph V :=
    ⟨fun x y => if x ∈ l ∧ y ∈ l then inc l x y else D.Adj x y⟩

private instance decReference (D : Digraph V) [DecidableRel D.Adj] (l : List V) : DecidableRel
    (reference D l).Adj := fun x y => by unfold reference inc; infer_instance

private lemma idx_ne {l : List V} {x y : V} (xm : x ∈ l) (ym : y ∈ l) (ne : x ≠ y) :
    l.idxOf x ≠ l.idxOf y := by
  intro eq; have h := congrArg (fun k => l[k]?) eq; simp [List.getElem?_idxOf, xm, ym, ne] at h

private lemma reference_tourn {D : Digraph V} (t : IsTournament D) (l : List V) : IsTournament
    (reference D l) := by
  constructor
  · intro v; simp [reference, inc, t.1]
  · intro x y ne; by_cases x' : x ∈ l <;> by_cases y' : y ∈ l
    · simp [reference, inc, x', y']; have := idx_ne x' y' ne; omega
    all_goals simpa [reference, x', y'] using t.2 x y ne

/-- **The increasing tournament has exactly one spanning path.** On a repetition-free
inventory, orienting arcs by first position forces the sole listing to be that inventory.
With repeated labels the count can instead be zero.
This is the reference count for the oddness theorem.

Source: T. Schweser, M. Stiebitz and B. Toft, *The Tournament Theorem of Rédei revisited*,
arXiv:2510.10659v2 (2026), [§1, p. 2](https://arxiv.org/pdf/2510.10659v2#page=2), transitive tournament case. -/
public theorem unique_increasing (D : Digraph V) [DecidableRel D.Adj] (l : List V) (nd :
    l.Nodup) (forward : ∀ x ∈ l, ∀ y ∈ l, D.Adj x y ↔ l.idxOf x < l.idxOf y) : paths D l = {l} := by
  ext w; rw [mem_paths, mem_singleton]; constructor
  · rintro ⟨perm, ch⟩
    have good : w.IsChain (inc l) := (respects _ w).mpr (fun x y h => (forward x (perm.mem_iff.mp
      (used_mem h).1) y (perm.mem_iff.mp (used_mem h).2)).mp ((respects _ w).mp ch x y h))
    exact perm.eq_of_pairwise (fun a b _ _ u v => ((u : inc l a b).not_gt v).elim)
      (List.isChain_iff_pairwise.mp good) (ordered l nd)
  · rintro rfl
    exact ⟨List.Perm.refl _, (respects _ _).mpr (fun x y h => (forward x (used_mem h).1 y
      (used_mem h).2).mpr (uses_lt nd h))⟩

/-- **Rédei's tournament theorem.** On every finite inventory of distinct tournament vertices,
the number of directed Hamilton paths of the induced tournament is odd. In particular it
is positive; neither strong connectivity nor an orientation outside the tournament axiom
is needed. A singleton contributes one listing; the empty inventory has the empty listing.

Source: L. Rédei, "Ein kombinatorischer Satz", Acta Sci. Math. (Szeged) 7 (1934), 39–43
(not read; unverified); T. Schweser, M. Stiebitz and B. Toft, *The Tournament Theorem of Rédei
revisited*, arXiv:2510.10659v2 (2026), [§1, pp. 1–2](https://arxiv.org/pdf/2510.10659v2#page=1). -/
public theorem odd_paths (D : Digraph V) [DecidableRel D.Adj] (t : IsTournament D) (l : List V)
    (nd : l.Nodup) : Odd (paths D l).card := by
  let E := reference D l; have h := tournament_parity_invariant D E t (reference_tourn t l) l nd
  have eq := unique_increasing E l nd (fun x xm y ym => by simp [E, reference, inc, xm, ym])
  rw [eq, card_singleton] at h; rw [Nat.odd_iff]; exact h

omit [DecidableEq V] in
/-- **A Hamilton path on the original tournament labels.** Odd cardinality gives a listing
of the entire inventory using every label once and following a directed edge at every step.

Source: T. Schweser, M. Stiebitz and B. Toft, *The Tournament Theorem of Rédei revisited*,
arXiv:2510.10659v2 (2026), [§1, p. 2](https://arxiv.org/pdf/2510.10659v2#page=2), existence consequence. -/
public theorem exists_path (D : Digraph V) (t : IsTournament D) (l : List V) (nd : l.Nodup) :
    ∃ w : List V, w.Perm l ∧ w.IsChain D.Adj := by
  classical
  have h := odd_paths D t l nd
  have pos := h.pos; obtain ⟨w, m⟩ := card_pos.mp pos; exact ⟨w, (mem_paths D).mp m⟩

/-- **Boolean tournament-matrix specialization.** The score-sequence library's hypothesis
on `Fin n` implies odd cardinality for actual directed Hamilton paths; the statement counts
orders and does not depend on choosing or fixing a list of score values.

Source: L. Rédei, "Ein kombinatorischer Satz", Acta Sci. Math. (Szeged) 7 (1934), 39–43
(not read; unverified); T. Schweser, M. Stiebitz and B. Toft, *The Tournament Theorem of Rédei
revisited*, arXiv:2510.10659v2 (2026), [§1, pp. 1–2](https://arxiv.org/pdf/2510.10659v2#page=1). -/
public theorem boolean_tournament {n : ℕ} (T : Fin n → Fin n → Bool) (h :
    MathlibExt.GraphTheory.TournamentScoreSequenceWanted.IsTournament T) : Odd (paths
      (Digraph.mk' T) (List.finRange n)).card := by
  apply odd_paths _ _ _ (List.nodup_finRange n); constructor
  · intro v; simp [h.1 v]
  · intro x y ne
    have diff := h.2 x y ne
    change T x y = true ↔ ¬T y x = true; cases a : T x y <;> cases b : T y x <;> simp_all

private noncomputable def tails (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) (a : V) :=
    S.toList.permutations'.toFinset.filter (fun w => (a :: w).IsChain D.Adj)

private lemma tails_mem (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) (a : V) (w :
    List V) : w ∈ tails D S a ↔ w.Nodup ∧ (∀ x, x ∈ w ↔ x ∈ S) ∧ (a :: w).IsChain D.Adj := by
  simp only [tails, mem_filter, List.mem_toFinset, List.mem_permutations']; constructor
  · rintro ⟨p, h⟩; exact ⟨p.nodup_iff.mpr S.nodup_toList, fun x => p.mem_iff.trans mem_toList, h⟩
  · rintro ⟨nd, m, h⟩
    exact ⟨(List.perm_ext_iff_of_nodup nd S.nodup_toList).mpr (fun x =>
      (m x).trans mem_toList.symm), h⟩

private lemma cons_tail (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) (a b : V) (t :
    List V) : b :: t ∈ tails D S a ↔ b ∈ S ∧ D.Adj a b ∧ t ∈ tails D (S.erase b) b := by
  rw [tails_mem, tails_mem]; constructor
  · rintro ⟨nd, m, ch⟩; obtain ⟨ab, good⟩ := List.isChain_cons_cons.mp ch
    refine ⟨(m b).mp List.mem_cons_self, ab, nd.of_cons, ?_, good⟩; intro x; constructor
    · intro xm
      exact mem_erase.mpr ⟨fun e => nd.notMem (e ▸ xm), (m x).mp (List.mem_cons_of_mem _ xm)⟩
    · intro xm
      exact (List.mem_cons.mp ((m x).mpr (mem_erase.mp xm).2)).resolve_left (mem_erase.mp xm).1
  · rintro ⟨bm, ab, nd, m, ch⟩
    refine ⟨List.nodup_cons.mpr ⟨fun h => (mem_erase.mp ((m b).mp h)).1 rfl, nd⟩, ?_,
      List.isChain_cons_cons.mpr ⟨ab, ch⟩⟩
    intro x; simp only [List.mem_cons, m, mem_erase]; by_cases eq : x = b <;> simp_all

private lemma split_tails (D : Digraph V) [DecidableRel D.Adj] {S : Finset V} (live :
    S.Nonempty) (a : V) :
    (tails D S a).card = ∑ b ∈ S.filter (D.Adj a), (tails D (S.erase b) b).card := by
  let row (b : V) := (tails D (S.erase b) b).image (b :: ·)
  have eq : tails D S a = (S.filter (D.Adj a)).biUnion row := by
    ext w; rw [mem_biUnion]; constructor
    · intro m; cases w with
      | nil =>
        obtain ⟨b, bm⟩ := live
        exact (List.not_mem_nil (((tails_mem D S a []).mp m).2.1 b |>.mpr bm)).elim
      | cons b t =>
        obtain ⟨bm, ab, tm⟩ := (cons_tail ..).mp m
        exact ⟨b, mem_filter.mpr ⟨bm, ab⟩, mem_image.mpr ⟨t, tm, rfl⟩⟩
    · rintro ⟨b, bm, w⟩
      obtain ⟨t, tm, rfl⟩ := mem_image.mp w
      obtain ⟨bs, ab⟩ := mem_filter.mp bm; exact (cons_tail ..).mpr ⟨bs, ab, tm⟩
  rw [eq, card_biUnion]
  · apply sum_congr rfl
    intro b _; exact card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2)
  · intro b _ c _ ne
    apply disjoint_left.mpr
    rintro w m h
    obtain ⟨u, _, rfl⟩ := mem_image.mp m
    obtain ⟨v, _, eq⟩ := mem_image.mp h; exact ne (List.cons.inj eq).1.symm

/-- **Count completions from a fixed vertex.** Choose the next unused out-neighbor and erase
it from the remaining inventory. The empty remainder contributes one way to stop. Fuel at
least the size of the remaining set suffices; the recursion does not construct permutations.

Source: T. Schweser, M. Stiebitz and B. Toft, *The Tournament Theorem of Rédei revisited*,
arXiv:2510.10659v2 (2026), [§1, p. 1](https://arxiv.org/pdf/2510.10659v2#page=1), first-step counting recurrence derived from the directed path definition. -/
@[expose] public def completions (D : Digraph V) [DecidableRel D.Adj] : ℕ → Finset V → V → ℕ
  | 0, S, _ => if S = ∅ then 1 else 0
  | n + 1, S, a => if S = ∅ then 1 else ∑ b ∈ S.filter (D.Adj a), completions D n (S.erase b) b

/-- **Exact specification of the completion counter.** With fuel at least the size of the
remaining set, the count equals the number of tails using each remaining label once and
following forward arcs from the chosen start. The start must lie outside the remainder
for the *whole* listing to be simple; the function does not check this.

Source: T. Schweser, M. Stiebitz and B. Toft, *The Tournament Theorem of Rédei revisited*,
arXiv:2510.10659v2 (2026), [§1, p. 1](https://arxiv.org/pdf/2510.10659v2#page=1); finite enumeration refinement derived here. -/
public theorem completions_spec (D : Digraph V) [DecidableRel D.Adj] (n : ℕ) (S : Finset V) (a :
    V) (cap : S.card ≤ n) : completions D n S a = (S.toList.permutations'.toFinset.filter
      (fun w => (a :: w).IsChain D.Adj)).card := by
  change _ = (tails D S a).card; induction n generalizing S a with
  | zero =>
    have e := card_eq_zero.mp (Nat.le_zero.mp cap)
    subst S; simp [completions, tails, List.permutations', filter_singleton]
  | succ n ih =>
    by_cases e : S = ∅
    · subst S; simp [completions, tails, List.permutations', filter_singleton]
    · rw [split_tails D (nonempty_iff_ne_empty.mpr e) a, completions]
      simp only [e, ite_false]
      apply sum_congr rfl
      intro b bm; exact ih _ _ (by have := card_erase_add_one (mem_filter.mp bm).1; omega)

/-- **Hamilton paths counted by their first vertex.** For a nonempty inventory without
repeated labels, sum over each first vertex and erase it before counting its completions.
The result equals the number of directed listings of the inventory.

Source: T. Schweser, M. Stiebitz and B. Toft, *The Tournament Theorem of Rédei revisited*,
arXiv:2510.10659v2 (2026), [§1, pp. 1–2](https://arxiv.org/pdf/2510.10659v2#page=1); endpoint-refined count derived here. -/
public theorem first_sum (D : Digraph V) [DecidableRel D.Adj] {l : List V} (nd : l.Nodup) (live :
    l ≠ []) :
    (paths D l).card = ∑ a ∈ l.toFinset, completions D l.length (l.toFinset.erase a) a := by
  let S := l.toFinset; let row (a : V) := (tails D (S.erase a) a).image (a :: ·)
  have eq : paths D l = S.biUnion row := by
    ext w; rw [mem_paths, mem_biUnion]; constructor
    · rintro ⟨pm, ch⟩; cases w with
      | nil => exact (live (List.Perm.nil_eq pm).symm).elim
      | cons a w =>
        have nw := pm.nodup_iff.mpr nd
        refine ⟨a, List.mem_toFinset.mpr (pm.mem_iff.mp List.mem_cons_self), mem_image.mpr ⟨w,
          (tails_mem ..).mpr ⟨nw.of_cons, ?_, ch⟩, rfl⟩⟩
        intro x
        rw [mem_erase]
        change _ ↔ _ ∧ x ∈ l.toFinset
        rw [List.mem_toFinset, ← pm.mem_iff, List.mem_cons]
        by_cases e : x = a <;> simp_all [nw.notMem]
    · rintro ⟨a, am, h⟩
      obtain ⟨t, tm, rfl⟩ := mem_image.mp h; obtain ⟨nt, m, ch⟩ := (tails_mem ..).mp tm
      refine ⟨(List.perm_ext_iff_of_nodup (List.nodup_cons.mpr ⟨fun h => (mem_erase.mp
        ((m a).mp h)).1 rfl, nt⟩) nd).mpr ?_, ch⟩
      intro x
      rw [List.mem_cons, m, mem_erase]
      change (_ ∨ _ ∧ x ∈ l.toFinset) ↔ _
      rw [List.mem_toFinset]; have al := List.mem_toFinset.mp am; by_cases e : x = a <;> simp_all
  rw [eq, card_biUnion]
  · apply sum_congr rfl
    intro a _
    have cap := (card_le_card (erase_subset a l.toFinset)).trans_eq (List.toFinset_card_of_nodup nd)
    rw [completions_spec D _ _ _ cap]
    exact card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2)
  · intro a _ b _ ne
    apply disjoint_left.mpr
    intro w x y
    obtain ⟨t, _, rfl⟩ := mem_image.mp x
    obtain ⟨u, _, e⟩ := mem_image.mp y; exact ne (List.cons.inj e).1.symm

omit [DecidableEq V] in
/-- **Odd cardinality of all directed Hamilton paths of a finite tournament.** Count the
vertex lists that visit every vertex exactly once, with no inventory, endpoints, ordering
or decidability instances supplied by the caller. The empty vertex type has one empty path.

Source: L. Rédei, "Ein kombinatorischer Satz", Acta Sci. Math. (Szeged) 7 (1934), 39–43
(not read; unverified); T. Schweser, M. Stiebitz and B. Toft, *The Tournament Theorem of Rédei
revisited*, arXiv:2510.10659v2 (2026), [§1, pp. 1–2](https://arxiv.org/pdf/2510.10659v2#page=1). -/
public theorem odd_hamilton_paths [Finite V] (D : Digraph V) (t : IsTournament D) :
    Odd (Nat.card {w : List V // w.Nodup ∧ (∀ v, v ∈ w) ∧ w.IsChain D.Adj}) := by
  classical
  let _ := Fintype.ofFinite V
  let l : List V := (univ : Finset V).toList
  let S := paths D l
  have iff (w : List V) : w ∈ S ↔ w.Nodup ∧ (∀ v, v ∈ w) ∧ w.IsChain D.Adj := by
    rw [mem_paths]; constructor
    · rintro ⟨pm, ch⟩
      exact ⟨pm.nodup_iff.mpr univ.nodup_toList, fun v => pm.mem_iff.mpr (mem_toList.mpr
        (mem_univ v)), ch⟩
    · rintro ⟨nd, all, ch⟩
      refine ⟨(List.perm_ext_iff_of_nodup nd univ.nodup_toList).mpr ?_, ch⟩; intro v; simp [all]
  let e := Equiv.subtypeEquivRight iff
  have eq := Nat.card_congr e; rw [Nat.card_eq_fintype_card, Fintype.card_coe] at eq
  rw [← eq]; exact odd_paths D t l univ.nodup_toList

end Digraph.Redei
