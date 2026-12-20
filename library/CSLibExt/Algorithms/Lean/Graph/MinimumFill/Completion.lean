/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Charges

/-!
# Attainment and minimality for a fixed elimination order

The neighbors of a pivot in the completed graph form a clique in the remaining tail:
any two are connected via that pivot once it becomes an allowed internal vertex. In the
other direction any augmentation supporting the same order must contain these forced
connections, even when it introduces extra edges not needed by our construction.
-/

public section
namespace Cslib.Algorithms.Lean.MinimumFill
open Finset Relation.PivotClosure
variable {n : ℕ}

/-- **Perfect elimination on a listed suffix.** At each pivot, its distinct neighbors
among the later vertices must be adjacent in the *final augmented graph*.

Source: repository `MinimumFillInFeasible` later-neighbor clique condition. -/
@[expose] def Perfect (H : Fin n → Fin n → Prop) : List (Fin n) → Prop
  | [] => True
  | v::q => (∀ a ∈ q, ∀ b ∈ q, a ≠ b → H v a → H v b → H a b) ∧ Perfect H q

private theorem transfer {H G : Fin n → Fin n → Prop} {l : List (Fin n)} (ok : Perfect H l)
    (agree : ∀ a ∈ l, ∀ b ∈ l, H a b ↔ G a b) : Perfect G l := by
  induction l with
  | nil => trivial
  | cons v q ih =>
    have tail (a) (m : a ∈ q) (b) (h : b ∈ q) := agree a (.tail _ m) b (.tail _ h)
    refine ⟨?_,ih ok.2 tail⟩; intro a ma b mb diff ha hb
    exact (tail _ ma _ mb).mp (ok.1 a ma b mb diff ((agree _ (.head _) _ (.tail _ ma)).mpr ha)
      ((agree _ (.head _) _ (.tail _ mb)).mpr hb))

private theorem grow {E : Edges n} {v : Fin n} {q : List (Fin n)} (fresh : v ∉ q) {a b : Fin n} :
    Via (fun x y => (x, y) ∈ E) (univ \ q.toFinset) a b ↔
      Via (fun x y => (x, y) ∈ E) (univ \ (v::q).toFinset) a b ∨
        Via (fun x y => (x, y) ∈ E) (univ \ (v::q).toFinset) a v ∧
        Via (fun x y => (x, y) ∈ E) (univ \ (v::q).toFinset) v b := by
  have erase : (v::q).toFinset.erase v = q.toFinset := by simp [fresh]
  exact erase ▸ after (E := E) (T := (v::q).toFinset) (v := v)

private theorem contains_residual {E : Edges n} (sym : ∀ a b, (a, b) ∈ E → (b, a) ∈ E)
    {l : List (Fin n)} (nd : l.Nodup) {a b} (ma : a ∈ l) (mb : b ∈ l) (diff : a ≠ b)
    (path : Via (fun x y => (x, y) ∈ E) (univ \ l.toFinset) a b) : Link E (forced E l) a b := by
  induction l with
  | nil => cases ma
  | cons v q ih =>
    obtain ⟨fresh,nq⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ma with rfl|am
    · exact (link_head sym fresh ((List.mem_cons.mp mb).resolve_left diff.symm)).mpr path
    rcases List.mem_cons.mp mb with rfl|bm
    · have back := (link_head sym fresh am).mpr (path.flip sym)
      rcases back with e|p
      · exact .inl (sym _ _ e)
      · exact .inr ((key_swap ..) ▸ p)
    · have av : a ≠ v := fun e => fresh (e ▸ am)
      have bv : b ≠ v := fun e => fresh (e ▸ bm)
      apply (link_tail av bv).mpr
      exact ih nq am bm ((grow fresh).mpr (.inl path))

/-- **The reconstructed edge set actually supports the proposed order.** If `E` is
symmetric and `l` has no repeated vertices, then `l` is perfect for `Link E (forced E l)`.

Source: later-neighbor clique induction using restricted internal paths. -/
theorem forced_perfect {E : Edges n} (sym : ∀ a b, (a, b) ∈ E → (b, a) ∈ E) {l} (nd : l.Nodup) :
    Perfect (Link E (forced E l)) l := by
  induction l with
  | nil => trivial
  | cons v q ih =>
    obtain ⟨fresh,nq⟩ := List.nodup_cons.mp nd
    have neq (a) (m : a ∈ q) : a ≠ v := fun e => fresh (e ▸ m)
    refine ⟨?_,transfer (ih nq) (fun a ma b mb => (link_tail (neq _ ma) (neq _ mb)).symm)⟩
    intro a ma b mb diff ha hb
    apply (link_tail (neq _ ma) (neq _ mb)).mpr; apply contains_residual sym nq ma mb diff
    exact (grow fresh).mpr (.inr ⟨((link_head sym fresh ma).mp ha).flip sym,
      (link_head sym fresh mb).mp hb⟩)

/-- **Any graph extending the current restricted connections and supporting the given
order contains every charged pair.** Let `E` be symmetric, `l` have no repeated vertices,
and `H` be a symmetric relation for which `l` is perfect. Suppose `H a b` holds for all
distinct `a, b` in `l` joined by an `E`-walk whose internal vertices all lie outside `l`.
Then `H` holds on every pair in `forced E l`.

Source: induction using the perfect elimination condition of the competitor graph. -/
theorem forced_le {E : Edges n} (sym : ∀ a b, (a, b) ∈ E → (b, a) ∈ E) {H : Fin n → Fin n → Prop}
    (rev : ∀ a b, H a b → H b a) {l : List (Fin n)} (nd : l.Nodup) (ok : Perfect H l)
    (dom : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → Via (fun x y => (x, y) ∈ E) (univ \ l.toFinset) a b → H a b) :
    ∀ e ∈ forced E l, H e.1 e.2 := by
  induction l with
  | nil => simp [forced]
  | cons v q ih =>
    obtain ⟨fresh,nq⟩ := List.nodup_cons.mp nd; intro e mem; rcases mem_union.mp mem with m|tail
    · obtain ⟨a,ma,diff,path,_,rfl⟩ := mem_star.mp m
      have hit := dom _ (.head _) _ (List.mem_toFinset.mp ma) diff.symm path
      unfold key; split <;> simp_all
    · apply ih nq ok.2 _ _ tail; intro a ma b mb diff path
      have neq (x) (h : x ∈ q) : v ≠ x := fun e => fresh (e.symm ▸ h)
      rcases (grow fresh).mp path with direct|⟨av,vb⟩
      · exact dom _ (.tail _ ma) _ (.tail _ mb) diff direct
      · exact ok.1 _ ma _ mb diff (dom _ (.head _) _ (.tail _ ma) (neq _ ma) (av.flip sym))
          (dom _ (.head _) _ (.tail _ mb) (neq _ mb) vb)

end Cslib.Algorithms.Lean.MinimumFill
