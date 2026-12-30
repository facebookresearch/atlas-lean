/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.MarkCode
public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Charts

/-!
# Testing a triple of interpolation coefficients

Enumerate the pairs of macro points once for the horizontal coordinates and again
for each center to test the collinearity exception of `Clean`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code

variable {X : Type} {c : X → Word} {n : X → ℕ} {t : ∀ x, Coeff (n x)}

private theorem each (hn : Counts c n) (p : ∀ x, Mark (n x) → Prop)
    (h : Checks (push c (blocks ∘ n)) (fun u => p u.1 ((serial _).symm u.2))) :
    Checks c (fun x => ∀ a, p x a) := by
  have m : Counts c (blocks ∘ n) := (hn.mul (hn.depth.add (num _ 2))).add hn.pairs
  exact (allFin m (fun x i => p x ((serial _).symm i)) h).congr
    fun _ => (serial _).symm.surjective.forall.symm

private theorem current (c : X → Word) (n : X → ℕ) :
    Marked (n := n ∘ Sigma.fst) (push c (blocks ∘ n)) (fun u => (serial _).symm u.2) :=
  (index c (blocks ∘ n)).congr fun _ => by simp only [Equiv.apply_symm_apply]

private theorem distinct (hn : Counts c n) (ht : Params c t) : Checks c (fun x =>
    Function.Injective (fun a => (macroPt (t x) a).1)) := by
  change Checks c (fun x => ∀ a b, (macroPt (t x) a).1 = (macroPt (t x) b).1 → a = b)
  apply each hn
  let m := blocks ∘ n
  apply each (hn.up m)
  let s := blocks ∘ n ∘ (@Sigma.fst X fun x => Fin (m x))
  have h := (hn.up m).up s
  have k := (ht.up m).up s
  have a := (current c n).up s
  have b := current (push c m) (n ∘ Sigma.fst)
  exact ((a.point h k).1.eq (b.point h k).1).imp (a.eq b)

private theorem exception (hn : Counts c n) (ht : Params c t)
    {e : ∀ x, Slot (n x)} (he : Counts c (fun x => (e x).val))
    {a b : ∀ x, Mark (n x)} (ha : Marked c a) (hb : Marked c b) : Checks c (fun x =>
      Sum.inr (e x) ≠ a x → Sum.inr (e x) ≠ b x → a x ≠ b x →
      area (macroPt (t x) (.inr (e x))) (macroPt (t x) (a x)) (macroPt (t x) (b x)) = 0 →
      (a x = .inl (hub (e x).lo) ∧ b x = .inl (hub (e x).hi)) ∨
      (a x = .inl (hub (e x).hi) ∧ b x = .inl (hub (e x).lo))) := by
  have l := poleIndex (u := fun x => (e x).lo) hn (lo (e := e) hn he)
  have r := poleIndex (u := fun x => (e x).hi) hn (hi (e := e) hn he)
  have u := center (e := e) hn he
  have z := ((u.point hn ht).area (ha.point hn ht) (hb.point hn ht)).eq (int _ 0)
  have ends := ((ha.eq l).both (hb.eq r)).either ((ha.eq r).both (hb.eq l))
  exact (u.eq ha).neg.imp ((u.eq hb).neg.imp ((ha.eq hb).neg.imp (z.imp ends)))

/-- Test both clauses of `Clean` by polynomial loops over centers and macro points. -/
theorem Params.clean (ht : Params c t) (hn : Counts c n) : Checks c (fun x => Clean (t x)) := by
  let P (x : X) := ∀ e : Slot (n x), ∀ a b, Sum.inr e ≠ a → Sum.inr e ≠ b → a ≠ b →
    area (macroPt (t x) (.inr e)) (macroPt (t x) a) (macroPt (t x) b) = 0 →
    (a = .inl (hub e.lo) ∧ b = .inl (hub e.hi)) ∨ (a = .inl (hub e.hi) ∧ b = .inl (hub e.lo))
  suffices h : Checks c P from ((distinct hn ht).both h).congr fun _ =>
    ⟨fun w => ⟨w.1,w.2⟩,fun w => ⟨w.inj,w.only⟩⟩
  unfold P
  apply allFin hn.pairs
  let m := pairsCount ∘ n
  let s (u : Σ x, Fin (m x)) := blocks (n u.1)
  let z (u : Σ y, Fin (s y)) := s u.1
  apply each (hn.up m)
  apply each ((hn.up m).up s)
  exact exception (e := fun u => u.1.1.2) (((hn.up m).up s).up z) (((ht.up m).up s).up z)
    (((index c m).up s).up z) ((current (push c m) (n ∘ Sigma.fst)).up z)
    (current (push (push c m) s) (fun u => n u.1.1))

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Code
