/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Hyperspace.AnchoredCompacta
public import MathlibExt.Topology.Hyperspace.WhitneySize
public import Mathlib.Topology.Path
import Mathlib.Order.Zorn
import Mathlib.Tactic

/-! # Order arcs in the hyperspace of nonempty compacta -/

public noncomputable section

open Set Topology TopologicalSpace Function
open scoped unitInterval

namespace VietorisGrowth

private lemma sweep {T : Type*} [TopologicalSpace T] [PartialOrder T] [OrderClosedTopology T]
    [CompactSpace T] {a b : T} (lo : ∀ x, a ≤ x) (hi : ∀ x, x ≤ b) (ab : a < b)
    (mid : ∀ x y : T, x < y → ∃ z, x < z ∧ z < y) (w : C(T, ℝ)) (sw : StrictMono w) :
    ∃ f : C(I, T), f 0 = a ∧ f 1 = b ∧ StrictMono f ∧
      ∀ t : I, w (f t) = (1 - t.val) * w a + t.val * w b := by
  classical
  obtain ⟨c, hm, _⟩ := (IsChain.empty (r := (· ≤ · : T → T → Prop))).exists_maxChain
  have force {x : T} (h : ∀ y ∈ c, x ≤ y ∨ y ≤ x) : x ∈ c :=
    (hm.2 (hm.1.insert fun y hy _ ↦ h y hy) (subset_insert ..)).symm ▸ mem_insert x c
  have ac := force (x := a) (fun y _ ↦ Or.inl (lo y))
  have bc := force (x := b) (fun y _ ↦ Or.inr (hi y))
  have cc : IsClosed c := isClosed_of_closure_subset (fun x hx ↦ force (fun y hy ↦ by
    have H := closure_minimal (show c ⊆ Iic y ∪ Ici y from fun z hz ↦ hm.1.total hz hy)
      (isClosed_Iic.union isClosed_Ici); exact H hx))
  let := isCompact_iff_compactSpace.mp cc.isCompact
  let W : C(c, ℝ) := ⟨fun k ↦ w k.val, w.continuous.comp continuous_subtype_val⟩
  have reflects {x y : c} (h : W x ≤ W y) : x.val ≤ y.val := by
    rcases hm.1.total x.prop y.prop with le | le; · exact le
    exact le_of_eq ((le.lt_or_eq.resolve_left fun lt ↦ (sw lt).not_ge h).symm)
  have emb := W.continuous.isClosedEmbedding (show Injective W from fun _ _ e ↦
    Subtype.ext ((reflects e.le).antisymm (reflects e.ge)))
  let R := range W
  -- A missing real level would leave consecutive members of the maximal chain.
  have fills : Icc (w a) (w b) ⊆ R := by
    intro r hr; by_contra no
    have compact : IsCompact R := isCompact_range W.continuous
    obtain ⟨l,⟨⟨x,hx⟩,lr⟩,maxL⟩ := (compact.inter_right (isClosed_Iic (a := r))).exists_isGreatest
      (show (R ∩ Iic r).Nonempty from ⟨w a, ⟨⟨a, ac⟩, rfl⟩, hr.1⟩)
    obtain ⟨u, ⟨⟨y, hy⟩, ru⟩, minU⟩ := (compact.inter_right (isClosed_Ici (a := r))).exists_isLeast
      (show (R ∩ Ici r).Nonempty from ⟨w b, ⟨⟨b, bc⟩, rfl⟩, hr.2⟩)
    subst l; subst u
    have lt : x.val < y.val := lt_of_le_of_ne (reflects (lr.trans ru)) (fun eq ↦ by
      have eq' : W x = W y := congrArg w eq; exact no ⟨x, lr.antisymm (eq' ▸ ru)⟩)
    -- An interpolant between those neighbors is comparable to the entire chain.
    obtain ⟨z, xz, zy⟩ := mid _ _ lt
    have zc := force (x := z) (fun v hv ↦ by
      let t : c := ⟨v, hv⟩; rcases le_total (W t) r with h | h
      · exact Or.inr ((reflects (maxL ⟨mem_range_self t, h⟩)).trans xz.le)
      · exact Or.inl (zy.le.trans (reflects (minU ⟨mem_range_self t, h⟩))))
    rcases le_total (w z) r with h | h
    · exact (sw xz).not_ge (maxL ⟨⟨⟨z, zc⟩, rfl⟩, h⟩)
    · exact (sw zy).not_ge (minU ⟨⟨⟨z, zc⟩, rfl⟩, h⟩)
  let v (t : I) := (1 - t.val) * w a + t.val * w b
  have hlt := sw ab
  have vals (t : I) : v t ∈ R := fills (by dsimp [v]; constructor <;> nlinarith [t.prop.1,t.prop.2])
  let e := emb.isEmbedding.toHomeomorph
  let path (t : I) := e.symm ⟨v t, vals t⟩
  have eq (t) : W (path t) = v t := congrArg Subtype.val (e.apply_symm_apply ⟨v t, vals t⟩)
  have cont : Continuous v := by unfold v; fun_prop
  have cp : Continuous path := e.symm.continuous.comp (cont.subtype_mk _)
  refine ⟨⟨fun t ↦ (path t).val, continuous_subtype_val.comp cp⟩, ?_, ?_, ?_, eq⟩
  · change (path 0).val = a; apply congrArg Subtype.val (a₂ := (⟨a, ac⟩ : c)); apply emb.injective
    simpa [v, W] using eq 0
  · change (path 1).val = b; apply congrArg Subtype.val (a₂ := (⟨b, bc⟩ : c)); apply emb.injective
    simpa [v, W] using eq 1
  · intro s t st; have h : W (path s) < W (path t) := by
      have pos : 0 < t.val - s.val := sub_pos.mpr st
      rw [eq, eq]; dsimp [v]; nlinarith [mul_pos (sub_pos.mpr hlt) pos]
    exact lt_of_le_of_ne (reflects h.le) fun e ↦ h.ne (congrArg w e)

local notation "K(" X ")" => NonemptyCompacts X

/-- **An order arc with prescribed affine size.**

Let $A\subsetneq B$ be nonempty compacta in a Hausdorff space, with each component of $B$
meeting $A$. Given any continuous real size strictly increasing on the interval of compacta
between them, there is a strictly inclusion-increasing continuous arc from $A$ to $B$.
Every member has all its components meeting $A$, and its size at time $t$ is
$(1-t)w(A)+t w(B)$.

Source: The marked parametrization and the intermediate component condition are derived
here. F. Corona-Vázquez, R. A. Quiñones-Estrella, J. Sánchez-Martínez and H. Villanueva,
[*Hyperspaces $C(p,X)$ of finite graphs*](https://arxiv.org/pdf/1905.00564v1), §2, p. 4,
defines order arcs and points to existence for nested subcontinua. -/
theorem affine_arc {X : Type*} [TopologicalSpace X] [T2Space X] {A B : K(X)} (ab : A < B)
    (h : anchored (A : Set X) B) (w : C(K(X), ℝ)) (sw : StrictMonoOn w (Icc A B)) :
    ∃ f : C(I, K(X)), f 0 = A ∧ f 1 = B ∧ StrictMono f ∧
      ∀ t : I, anchored (A : Set X) (f t) ∧ w (f t) = (1 - t.val) * w A + t.val * w B := by
  let S := {K : K(X) | A ≤ K ∧ K ≤ B ∧ anchored (A : Set X) K}
  let : CompactSpace S := isCompact_iff_compactSpace.mp (compact_family A B)
  let a : S := ⟨A, le_rfl, ab.le, fun x hx ↦ ⟨x, hx, mem_connectedComponentIn hx⟩⟩
  let b : S := ⟨B, ab.le, le_rfl, h⟩
  obtain ⟨f, start, finish, mono, size⟩ := sweep (a := a) (b := b) (fun x ↦ x.prop.1)
    (fun x ↦ x.prop.2.1) ab (fun x y xy ↦ by
      obtain ⟨z, xz, zy, za⟩ := intermediate x.prop.1 xy x.prop.2.2 y.prop.2.2
      exact ⟨⟨z, x.prop.1.trans xz.le, zy.le.trans y.prop.2.1, za⟩, xz, zy⟩)
    (w.comp ⟨Subtype.val, continuous_subtype_val⟩)
    (fun {x y} lt ↦ sw ⟨x.prop.1, x.prop.2.1⟩ ⟨y.prop.1, y.prop.2.1⟩ lt)
  exact ⟨⟨fun t ↦ (f t).val, continuous_subtype_val.comp f.continuous⟩, congrArg Subtype.val start,
    congrArg Subtype.val finish, fun _ _ st ↦ mono st, fun t ↦ ⟨(f t).prop.2.2, size t⟩⟩

private lemma metric_sweep {X : Type*} [MetricSpace X] {A B : K(X)} (ab : A < B)
    (h : anchored (A : Set X) B) : ∃ f : C(I, K(X)), f 0 = A ∧ f 1 = B ∧ StrictMono f ∧
      ∀ t, anchored (A : Set X) (f t) := by
  have sep := (NonemptyCompacts.isCompact_subsets_of_isCompact B.isCompact).isSeparable
  obtain ⟨w, sw, _, _⟩ := whitney_size (Iic B) sep
  obtain ⟨f, h₀, h₁, g, fam⟩ := affine_arc ab h w (sw.mono Icc_subset_Iic_self)
  exact ⟨f, h₀, h₁, g, fun t ↦ (fam t).1⟩

/-- **Component criterion for hyperspace order arcs.**

For nonempty compact sets $A\subsetneq B$ in any metric space, there is a continuous
strictly inclusion-increasing arc from $A$ to $B$ if and only if every connected component
of $B$ meets $A$. This same condition is equivalent to existence of an ordinary path
from $A$ to $B$ confined to compact subsets of $B$. No local connectedness, connectedness
or separability of the ambient space is assumed.

Source: The order-arc component criterion is classical. F. Corona-Vázquez,
R. A. Quiñones-Estrella, J. Sánchez-Martínez and H. Villanueva,
[*Hyperspaces $C(p,X)$ of finite graphs*](https://arxiv.org/pdf/1905.00564v1), §2, p. 4,
defines order arcs and points to existence for nested subcontinua, not the full criterion. -/
theorem criterion {X : Type*} [MetricSpace X] {A B : K(X)} (ab : A < B) :
    ((∃ f : C(I, K(X)), f 0 = A ∧ f 1 = B ∧ StrictMono f) ↔ anchored (A : Set X) B) ∧
    ((∃ p : Path A B, ∀ t, p t ≤ B) ↔ anchored (A : Set X) B) := by
  have path {p : Path A B} (h : ∀ t, p t ≤ B) : anchored (A : Set X) B := by
    have test := confined p.toContinuousMap 0 1 (fun t ↦ (p.target.symm ▸ h t : p t ≤ p 1))
    simpa using test
  refine ⟨⟨?_, fun a ↦ ?_⟩, ⟨fun ⟨_, h⟩ ↦ path h, fun a ↦ ?_⟩⟩
  · rintro ⟨f, h₀, h₁, inc⟩
    exact path (p := ⟨f, h₀, h₁⟩) fun t ↦ h₁ ▸ inc.monotone (show t ≤ 1 from t.prop.2)
  · obtain ⟨f, h₀, h₁, inc, _⟩ := metric_sweep ab a; exact ⟨f, h₀, h₁, inc⟩
  · obtain ⟨f, h₀, h₁, inc, _⟩ := metric_sweep ab a
    exact ⟨⟨f, h₀, h₁⟩, fun t ↦ h₁ ▸ inc.monotone (show t ≤ 1 from t.prop.2)⟩

/-- **Order arcs of subcontinua.**

For two properly nested nonempty compact connected subsets of a metric space, there is
a continuous strictly inclusion-increasing family joining them, all of whose values are
connected. No path connectedness of either endpoint is needed.

Source: Classical order-arc existence for nested subcontinua, as recalled by
F. Corona-Vázquez, R. A. Quiñones-Estrella, J. Sánchez-Martínez and H. Villanueva,
[*Hyperspaces $C(p,X)$ of finite graphs*](https://arxiv.org/pdf/1905.00564v1), §2, p. 4. -/
theorem continuum_arc {X : Type*} [MetricSpace X] {A B : K(X)} (ab : A < B)
    (ca : IsPreconnected (A : Set X)) (cb : IsPreconnected (B : Set X)) :
    ∃ f : C(I, K(X)), f 0 = A ∧ f 1 = B ∧ StrictMono f ∧ ∀ t, IsConnected (f t : Set X) := by
  obtain ⟨a, ha⟩ := A.nonempty
  have h : anchored (A : Set X) B := fun x hx ↦
    ⟨a, ha, cb.subset_connectedComponentIn hx Subset.rfl (ab.le ha)⟩
  obtain ⟨f, start, fin, inc, anc⟩ := metric_sweep ab h
  refine ⟨f, start, fin, inc, fun t ↦ ⟨(f t).nonempty, ?_⟩⟩
  have sub : A ≤ f t := start ▸ inc.monotone (show (0:I) ≤ t from t.prop.1)
  have eq : (f t : Set X) = connectedComponentIn (f t : Set X) a := by
    apply subset_antisymm _ (connectedComponentIn_subset ..); intro x hx
    obtain ⟨z, hz, cz⟩ := anc t x hx
    have za := ca.subset_connectedComponentIn hz sub ha
    have xa := (connectedComponentIn_eq cz).trans (connectedComponentIn_eq za)
    exact xa ▸ mem_connectedComponentIn hx
  rw [eq]; exact isPreconnected_connectedComponentIn

end VietorisGrowth
