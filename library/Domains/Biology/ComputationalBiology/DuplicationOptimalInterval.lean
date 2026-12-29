/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.DuplicationOptimalReconciliations
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Minimal
import Mathlib.Order.Preorder.Finite

/-!
# The interval of duplication-optimal reconciliations

For any species labelling of the gene leaves, `duplicationOptimalInterval` gives both
endpoints of the interval. The lower endpoint is specified by the labels below each vertex,
the upper one by its values at speciations, at the root and along parent-child edges.
-/

namespace Domains.Biology.ComputationalBiology.DuplicationOptimalReconciliations

open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted
  (RootedBinTree IsReconciliation IsLCAReconciliation IsDup dupIndicator gd lca_optimal
    ancestors_comparable ancestor_succ child_le child_internal descendants_induction)
open WantedExt.Biology.ComputationalBiology.LCAReconciliationWanted renaming le_refl → treeRefl,
  le_trans → treeTrans, le_antisymm → treeAntisymm

variable {G S : Type*} [Fintype G] [Fintype S] (TG : RootedBinTree G) (TS : RootedBinTree S)
  (lab : G → S)

private theorem exists_gene_leaf (u : G) : ∃ x, TG.IsLeaf x ∧ TG.Le x u := by
  induction u using descendants_induction TG with
  | step u ih =>
    by_cases hu : TG.IsLeaf u
    · exact ⟨u, hu, treeRefl TG u⟩
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hu
    obtain ⟨x, hx, hxc⟩ := ih c hc
    exact ⟨x, hx, treeTrans TG hxc (child_le TG hc)⟩

-- Relate the leaf-set definition to the recursive predicate on the images of children.
private theorem isLCA_of_leaf_lub (M : G → S)
    (hM : ∀ u s, TS.Le (M u) s ↔ ∀ x, TG.IsLeaf x → TG.Le x u → TS.Le (lab x) s) :
    IsLCAReconciliation TG TS lab M := by
  classical
  have below (x u : G) (h : TG.Le x u) : x = u ∨ ∃ c ∈ TG.children u, TG.Le x c := by
    obtain ⟨k | k, hk⟩ := h
    · exact .inl (Option.some.inj hk)
    rw [ancestor_succ] at hk
    obtain ⟨c, hxc, hc⟩ := Option.bind_eq_some_iff.mp hk
    exact .inr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, k, hxc⟩
  have bound (u : G) := (hM u _).mp (treeRefl TS (M u))
  constructor
  · intro u hu
    refine treeAntisymm TS ((hM u _).mpr ?_) (bound u u hu (treeRefl TG u))
    intro x _ hx
    rcases below x u hx with rfl | ⟨c, hc, -⟩
    · exact treeRefl TS _
    · exact (child_internal TG hc hu).elim
  · intro u hu
    constructor
    · intro c hc
      exact (hM c _).mpr fun x hx hxc => bound u x hx (treeTrans TG hxc (child_le TG hc))
    · intro s hs
      refine (hM u s).mpr fun x hx hxu => ?_
      rcases below x u hxu with rfl | ⟨c, hc, hxc⟩
      · exact (hu hx).elim
      · exact (hM c s).mp (hs c hc) x hx hxc

/-- **Interval of duplication-optimal reconciliations.** For finite rooted binary gene and
species trees $G,S$, label each gene leaf by a species leaf. Labels may repeat; values of the
labelling on internal vertices do not matter. Order vertices by descent ($x ≤ y$ means that
$x$ is at or below $y$). Reconciliations are monotone maps extending the leaf labels, ordered
pointwise. There are reconciliations $M,M^*$ with the following properties.

* $M$ maps each vertex to the least common ancestor of its descendant leaf labels, including
  the vertex itself for a leaf. It is the least reconciliation.
* The duplication indicator $δ_f(u)$ is zero on leaves. At an internal vertex it is one exactly
  when a child has the same image as its parent or the least common ancestor of the two child
  images is strictly below the parent's image. A zero forces $f(u)=M(u)$ and disjoint sets of
  species leaves below the two child images. A strict increase over $M(u)$ forces a one.
* For comparable reconciliations the indicators are ordered in the same direction, with
  equality at every vertex exactly for equal sums (duplication costs).
* $M^*$ agrees with $M$ wherever $δ_M$ vanishes. A duplication at the root maps to the species
  root. At any other duplication, the image equals the parent's image if the parent is a
  duplication, and otherwise is the greatest vertex at or above $M(u)$ strictly below the
  parent's image. These duplication tests use $M$.
* A reconciliation minimises duplication cost exactly when it belongs to $[M,M^*]$.
  The greatest optimum $M^*$ is the unique maximal optimum.

Source: [T. Wu and L. Zhang, *Structural properties of the reconciliation space and their
applications in enumerating nearly-optimal reconciliations between a gene tree and a species
tree* (Lemma 1, Theorem 2, Corollary 4 and
Theorem 5)][wuZhang2011reconciliation] (not read; unverified). -/
public theorem duplicationOptimalInterval (hlab : ∀ x, TG.IsLeaf x → TS.IsLeaf (lab x)) :
    let order : PartialOrder S :=
      { le := TS.Le
        le_refl := treeRefl TS
        le_trans := fun _ _ _ => treeTrans TS
        le_antisymm := fun _ _ => treeAntisymm TS }
    let R := {f : G → S // IsReconciliation TG TS lab f}
    let δ := fun f : R => dupIndicator TG TS f.val
    let opt := {f : R | ∀ g : R, gd TG TS f.val ≤ gd TG TS g.val}
    ∃ M Mstar : R,
      (∀ u, IsLUB (lab '' {x | TG.IsLeaf x ∧ TG.Le x u}) (M.val u)) ∧
      IsLCAReconciliation TG TS lab M.val ∧ IsLeast Set.univ M ∧
      (∀ (f : R) u, TG.IsLeaf u → δ f u = 0) ∧
      (∀ (f : R) u, ∀ a ∈ TG.children u, ∀ b ∈ TG.children u, a ≠ b →
        ∃ s, IsLUB {f.val a, f.val b} s ∧
          (δ f u = 1 ↔ f.val u = f.val a ∨ f.val u = f.val b ∨ s < f.val u)) ∧
      (∀ (f : R) u, δ f u = 0 → f.val u = M.val u ∧
        ∀ a ∈ TG.children u, ∀ b ∈ TG.children u, a ≠ b →
          Disjoint {x | TS.IsLeaf x ∧ x ≤ f.val a} {x | TS.IsLeaf x ∧ x ≤ f.val b}) ∧
      (∀ (f : R) u, M.val u < f.val u → δ f u = 1) ∧
      (∀ f g : R, f ≤ g → (∀ u, δ f u ≤ δ g u) ∧
        ((∀ u, δ f u = δ g u) ↔ gd TG TS f.val = gd TG TS g.val)) ∧
      Mstar.val = mStar TG TS M.val ∧
      (∀ u, δ M u = 0 → Mstar.val u = M.val u) ∧
      (δ M TG.root = 1 → Mstar.val TG.root = TS.root) ∧
      (∀ u p, TG.parent u = some p → δ M u = 1 → δ M p = 1 → Mstar.val u = Mstar.val p) ∧
      (∀ u p, TG.parent u = some p → δ M u = 1 → δ M p = 0 →
        IsGreatest (Set.Ico (M.val u) (Mstar.val p)) (Mstar.val u)) ∧
      (∀ f : R, f ∈ opt ↔ M ≤ f ∧ f ≤ Mstar) ∧ opt = Set.Icc M Mstar ∧
      IsGreatest opt Mstar ∧ ∀ f, Maximal (· ∈ opt) f ↔ f = Mstar := by
  classical
  intro order R δ opt
  -- The upper bounds of a nonempty set are comparable along one path to the root.
  have lub (A : Set S) (hA : A.Nonempty) : ∃ s, IsLUB A s := by
    have hroot : TS.root ∈ upperBounds A := fun x _ => TS.reach_root x
    obtain ⟨s, hs⟩ := (upperBounds A).toFinite.exists_minimal ⟨_, hroot⟩
    refine ⟨s, hs.1, ?_⟩
    intro t ht
    obtain ⟨x, hx⟩ := hA
    exact (ancestors_comparable TS (hs.1 hx) (ht hx)).elim id (hs.2 ht)
  have point (u : G) : ∃ s, IsLUB (lab '' {x | TG.IsLeaf x ∧ TG.Le x u}) s :=
    lub _ (Set.Nonempty.image lab (exists_gene_leaf TG u))
  obtain ⟨m, hm⟩ := Classical.axiomOfChoice point
  have hM : IsLCAReconciliation TG TS lab m := by
    apply isLCA_of_leaf_lub
    intro u s
    rw [show TS.Le (m u) s ↔ s ∈ upperBounds (lab '' {x | TG.IsLeaf x ∧ TG.Le x u}) from
      isLUB_iff_le_iff.mp (hm u) s]
    constructor
    · intro h x hx hxu
      exact @h (lab x) ⟨x, ⟨hx, hxu⟩, rfl⟩
    · rintro h _ ⟨x, ⟨hx, hxu⟩, rfl⟩
      exact h x hx hxu
  obtain ⟨hrec, hleast⟩ := isReconciliation_lca_and_le hM
  obtain ⟨hstar, -, -, hcost⟩ := isReconciliation_mStar hM
  let M : R := ⟨m, hrec⟩
  let Mstar : R := ⟨mStar TG TS m, hstar⟩
  have interval (f : R) : f ∈ opt ↔ M ≤ f ∧ f ≤ Mstar := by
    rw [show M ≤ f ∧ f ≤ Mstar ↔ _ from ((gdOptimal_iff hM).1 f.val f.property).symm]
    exact ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.val g.property⟩
  have greatest : IsGreatest opt Mstar := by
    refine ⟨fun f => ?_, fun f hf => ((interval f).mp hf).2⟩
    exact hcost.le.trans (lca_optimal TG TS lab hlab m hM f.val f.property).1
  have zero (f : R) (u : G) : δ f u = 0 ↔ ¬ IsDup TG TS f.val u := by
    simp [δ, dupIndicator]
  have one (f : R) (u : G) : δ f u = 1 ↔ IsDup TG TS f.val u := by
    simp [δ, dupIndicator]
  obtain ⟨fixed, root, copy, cap, -⟩ := mStar_spec hM
  refine ⟨M, Mstar, hm, hM, ⟨Set.mem_univ _, fun f _ => hleast _ f.property⟩,
    fun f u hu => (zero f u).mpr fun h => h.1 hu, ?_, ?_, ?_,
    fun f g h => dupIndicator_le_of_le f.property g.property h, rfl,
    fun u h => fixed u ((zero M u).mp h), fun h => root ((one M _).mp h),
    fun u p hp hu hd => copy u p hp ((one M u).mp hu) ((one M p).mp hd), ?_,
    interval, Set.ext interval, greatest, fun _ => greatest.maximal_iff⟩
  · intro f u a ha b hb hab
    obtain ⟨s, hs⟩ := lub {f.val a, f.val b} ⟨_, Set.mem_insert _ _⟩
    refine ⟨s, hs, ?_⟩
    rw [one, isDup_iff ha hb hab]
    refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
    · rintro ⟨t, hat, hbt, htu, hne⟩
      have hst : s ≤ t := by
        apply hs.2
        intro y hy
        rcases Set.mem_insert_iff.mp hy with rfl | hy
        · exact hat
        · exact Set.mem_singleton_iff.mp hy ▸ hbt
      exact lt_of_le_of_lt hst (lt_of_le_of_ne htu hne)
    · intro h
      exact ⟨s, hs.1 (Set.mem_insert _ _), hs.1 (by simp), h.le, h.ne⟩
  · intro f u h
    obtain ⟨heq, hdis⟩ := eq_lca_and_disjoint_of_not_isDup hM f.property ((zero f u).mp h)
    refine ⟨heq, fun a ha b hb hab => Set.disjoint_left.mpr ?_⟩
    exact fun x hx hy => hdis a ha b hb hab x hx.1 ⟨hx.2, hy.2⟩
  · intro f u h
    apply (one f u).mpr
    by_contra hn
    exact h.ne' (eq_lca_and_disjoint_of_not_isDup hM f.property hn).1
  · intro u p hp hu hd
    obtain ⟨hl, hr, hne, hmax⟩ := cap u p hp ((one M u).mp hu) ((zero M p).mp hd)
    exact ⟨⟨hl, lt_of_le_of_ne hr hne⟩, fun s hs => hmax s hs.1 hs.2.le hs.2.ne⟩

end Domains.Biology.ComputationalBiology.DuplicationOptimalReconciliations
