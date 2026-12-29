/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.CWComplex.TreeContraction
public import Mathlib.Topology.CWComplex.Classical.Finite
public import Mathlib.Topology.CompactOpen
public import Mathlib.Tactic

/-! # Straight segments realizing a finite bipartite tree -/
public noncomputable section

open Function Metric Set Topology
namespace MarkedSphereGraph
namespace SegmentGraph
local notation "I" => unitInterval
variable {L J : Type}

private abbrev Bary (L J : Type) :=
  (L → ℝ) × (J → ℝ)

private def delta {A : Type} (a : A) (u : ℝ) (x : A) : ℝ := by
  classical exact if x = a then u else 0

private lemma delta_at {A : Type} (a : A) (s : ℝ) : delta a s a = s := by simp [delta]

private lemma delta_eq {A : Type} {a b : A} {s t : ℝ} (h : delta a s = delta b t)
    (nz : s ≠ 0) : a = b ∧ s = t := by
  have e := congrFun h a; rw [delta_at] at e
  by_cases ab : a = b
  · subst b; exact ⟨rfl, e.trans (delta_at ..)⟩
  · exact (nz (by simpa [delta, ab] using e)).elim

-- Embed the two vertex classes on different coordinate axes.
private def pt : L ⊕ J → Bary L J
  | .inl i => (delta i 1, 0)
  | .inr j => (0, delta j 1)

private def arc (a : L × J) (s : ℝ) : Bary L J :=
  (delta a.1 (1 - s), delta a.2 s)

private lemma arcC (a : L × J) : Continuous (arc a) := by
  apply Continuous.prodMk <;> apply continuous_pi <;> intro i <;> simp only [delta] <;>
      split_ifs <;>
    fun_prop

private lemma delta_zero {A : Type} (a : A) : delta a 0 = 0 := by funext x; simp [delta]

private lemma arc0 (a : L × J) : arc a 0 = pt (.inl a.1) := by
  simp [arc, pt, delta_zero]

private lemma arc1 (a : L × J) : arc a 1 = pt (.inr a.2) := by
  simp [arc, pt, delta_zero]

private lemma pt_inj : Injective (@pt L J) := by
  rintro (i | j) (k | l) e
  · exact congrArg Sum.inl (delta_eq (congrArg Prod.fst e) one_ne_zero).1
  · have h := congrFun (congrArg Prod.fst e) i
    exact (one_ne_zero ((delta_at i 1).symm.trans h)).elim
  · have h := congrFun (congrArg Prod.snd e) j
    exact (one_ne_zero ((delta_at j 1).symm.trans h)).elim
  · exact congrArg Sum.inr (delta_eq (congrArg Prod.snd e) one_ne_zero).1

private lemma arc_eq {a b : L × J} {s t : ℝ} (h : arc a s = arc b t)
    (hs : 0 < s ∧ s < 1) : a = b ∧ s = t := by
  have et := delta_eq (congrArg Prod.snd h) hs.1.ne'
  have ei := delta_eq (congrArg Prod.fst h) (sub_ne_zero.mpr hs.2.ne.symm)
  exact ⟨Prod.ext ei.1 et.1, et.2⟩

private lemma nonvertex (a : L × J) {s : ℝ} (hs : 0 < s ∧ s < 1) (v : L ⊕ J) :
    arc a s ≠ pt v := by
  rcases v with i | j
  · intro h
    exact hs.1.ne' ((delta_at a.2 s).symm.trans (congrFun (congrArg Prod.snd h) a.2))
  · intro h
    exact
      hs.2.ne.symm
        (sub_eq_zero.mp
          ((delta_at a.1 (1 - s)).symm.trans (congrFun (congrArg Prod.fst h) a.1)))

variable (F : Set (L × J))

/-- The segment realization of an incidence set `F ⊆ L × J` in
$(L\to\mathbb R)\times(J\to\mathbb R)$: the unit coordinate point of each sheet and each junction,
together with, for each incidence $(i,j)\in F$, the straight segment from the point of $i$ to the
point of $j$. -/
def carrier : Set ((L → ℝ) × (J → ℝ)) :=
  range pt ∪ ⋃ e : F, range (fun t : I ↦ arc e.val t.val)

/-- The point of the segment realization for a sheet or junction label. -/
def vertex (v : L ⊕ J) : carrier F :=
  ⟨pt v, Or.inl ⟨v, rfl⟩⟩

/-- The segment of an incidence $(i,j)$, parametrized by the unit interval from the point of $i$ to
the point of $j$. -/
def segment (e : F) : C(I, carrier F) :=
  ⟨fun t ↦ ⟨arc e.val t.val, Or.inr (mem_iUnion.mpr ⟨e, t, rfl⟩)⟩,
    ((arcC e.val).comp continuous_subtype_val).subtype_mk _⟩

lemma ends (e : F) :
    (segment F e) 0 = vertex F (.inl e.val.1) ∧
      segment F e 1 = vertex F (.inr e.val.2) :=
  ⟨Subtype.ext (arc0 _), Subtype.ext (arc1 _)⟩

private def walkMap (e : F) (u : Fin 1 → ℝ) : Bary L J :=
  arc e.val ((u 0 + 1) / 2)

private abbrev Cells (F : Set (L × J)) : ℕ → Type
  | 0 => L ⊕ J
  | 1 => F
  | _ + 2 => Empty

private def eval (d : ℕ) (c : Cells F d) (u : Fin d → ℝ) : Bary L J :=
  match d, c, u with
  | 0, c, _ => pt c
  | 1, c, u => walkMap F c u
  | _ + 2, c, _ => c.elim

private lemma cc (d : ℕ) (c : Cells F d) : Continuous (eval F d c) := by
  match d, c with
  | 0, _ => exact continuous_const
  | 1, c =>
    exact
      (arcC c.val).comp
        (((continuous_apply (0 : Fin 1)).add continuous_const).div_const _)
  | _ + 2, c => exact c.elim

private lemma in_ball (u : Fin 1 → ℝ) :
    u ∈ ball 0 1 ↔ 0 < (u 0 + 1) / 2 ∧ (u 0 + 1) / 2 < 1 := by
  rw [mem_ball_zero_iff]; have eq : ‖u‖ = |u 0| := by simp [Pi.norm_def]
  rw [eq, abs_lt]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

private lemma inject (d : ℕ) (c : Cells F d) : InjOn (eval F d c) (ball 0 1) := by
  intro u _ v _ h
  match d, c with
  | 0, _ => exact Subsingleton.elim _ _
  | 1, c =>
    have e := congrFun (congrArg Prod.snd h) c.val.2
    change delta c.val.2 _ c.val.2 = delta c.val.2 _ c.val.2 at e
    rw [delta_at, delta_at] at e; funext i; fin_cases i; change u 0 = v 0; linarith
  | _ + 2, c => exact c.elim

-- On an open edge, a single barycentric coordinate recovers its parameter.
private def chart (d : ℕ) (c : Cells F d) : PartialEquiv (Fin d → ℝ) (Bary L J) :=
  InjOn.toPartialEquiv (eval F d c) (ball 0 1) (inject F d c)

private lemma invC (d : ℕ) (c : Cells F d) :
    ContinuousOn (chart F d c).symm (chart F d c).target := by
  match d, c with
  | 0, c =>
    exact
      (continuous_const (y := (0 : Fin 0 → ℝ))).continuousOn.congr
        (fun _ _ ↦ Subsingleton.elim _ _)
  | 1, c =>
    let read (z : Bary L J) (_ : Fin 1) : ℝ := 2 * z.2 c.val.2 - 1
    have h : Continuous read :=
      continuous_pi
        (fun _ ↦
          (continuous_const.mul ((continuous_apply _).comp continuous_snd)).sub
            continuous_const)
    apply h.continuousOn.congr; rintro _ ⟨u, hu, rfl⟩
    rw [show (chart F 1 c).symm (eval F 1 c u) = u from (chart F 1 c).left_inv hu]
    funext i; fin_cases i; change u 0 = 2 * delta c.val.2 _ c.val.2 - 1; rw [delta_at]
    ring
  | _ + 2, c => exact c.elim

private lemma zero_image (v : L ⊕ J) : eval F 0 v '' closedBall 0 1 = {pt v} := by
  change (fun _ : Fin 0 → ℝ ↦ pt v) '' closedBall 0 1 = _
  exact (nonempty_closedBall.mpr zero_le_one).image_const _

private lemma one_image (e : F) :
    eval F 1 e '' closedBall 0 1 = range (fun t : I ↦ arc e.val t.val) := by
  ext z; constructor
  · rintro ⟨u, hu, rfl⟩
    have h : |u 0| ≤ 1 := by simpa [mem_closedBall_zero_iff, Pi.norm_def] using hu
    exact
      ⟨⟨(u 0 + 1) / 2, by rcases abs_le.mp h with ⟨a, b⟩; constructor <;> linarith⟩,
        rfl⟩
  · rintro ⟨s, rfl⟩; let u : Fin 1 → ℝ := fun _ ↦ 2 * s.val - 1; refine ⟨u, ?_, ?_⟩
    · have hu : ‖u‖ = |2 * s.val - 1| := by simp [u, Pi.norm_def]
      rw [mem_closedBall_zero_iff, hu, abs_le]
      constructor <;> linarith [s.property.1, s.property.2]
    · change arc e.val ((2 * s.val - 1 + 1) / 2) = _; congr 1; ring

private lemma chart_disjoint :
    (univ : Set (Σ d, Cells F d)).PairwiseDisjoint
      (fun c ↦ eval F c.1 c.2 '' ball 0 1) := by
  intro ⟨n, c⟩ _ ⟨m, d⟩ _ ne; apply disjoint_left.mpr; rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, e⟩
  match n, c, m, d with
  | 0, c, 0, d => exact ne (congrArg (Sigma.mk 0) (pt_inj e).symm)
  | 0, c, 1, d => exact nonvertex d.val ((in_ball _).mp hw) c e
  | 1, c, 0, d => exact nonvertex c.val ((in_ball _).mp hv) d e.symm
  | 1, c, 1, d =>
    exact ne (congrArg (Sigma.mk 1) (Subtype.ext (arc_eq e ((in_ball _).mp hw)).1.symm))
  | _ + 2, c, _, _ => exact c.elim
  | _, _, _ + 2, d => exact d.elim

private lemma bound (d : ℕ) (c : Cells F d) :
    MapsTo (eval F d c) (sphere 0 1)
      (⋃ (k < d) (j : Cells F k), eval F k j '' closedBall 0 1) := by
  intro u h
  match d, c with
  | 0, _ => simp [Pi.norm_def] at h
  | 1, e =>
    have hu : |u 0| = 1 := by simpa [Pi.norm_def, mem_sphere_zero_iff_norm] using h
    apply mem_iUnion.mpr; refine ⟨0, mem_iUnion.mpr ⟨by decide, ?_⟩⟩
    rcases (abs_eq (by norm_num : 0 ≤ (1 : ℝ))).mp hu with h | h
    · apply mem_iUnion.mpr; refine ⟨.inr e.val.2, ?_⟩; rw [zero_image]
      change arc e.val ((u 0 + 1) / 2) = _; rw [h]; norm_num; exact arc1 _
    · apply mem_iUnion.mpr; refine ⟨.inl e.val.1, ?_⟩; rw [zero_image]
      change arc e.val ((u 0 + 1) / 2) = _; rw [h]; norm_num; exact arc0 _
  | _ + 2, c => exact c.elim

private lemma exhaust :
    (⋃ d, ⋃ c : Cells F d, eval F d c '' closedBall 0 1) = carrier F := by
  ext z; constructor
  · intro h; obtain ⟨d, hd⟩ := mem_iUnion.mp h; obtain ⟨c, hc⟩ := mem_iUnion.mp hd
    match d, c with
    | 0, c => rw [zero_image] at hc; exact .inl ⟨c, hc.symm⟩
    | 1, c => rw [one_image] at hc; exact .inr (mem_iUnion.mpr ⟨c, hc⟩)
    | _ + 2, c => exact c.elim
  · rintro (⟨v, rfl⟩ | h)
    · exact
        mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨v, (zero_image F v).symm ▸ mem_singleton _⟩⟩
    · obtain ⟨e, he⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨e, (one_image F e).symm ▸ he⟩⟩

variable [Finite L] [Finite J]

private lemma finiteCells (d : ℕ) : Finite (Cells F d) := by
  match d with
  | 0 => exact inferInstanceAs (Finite (L ⊕ J))
  | 1 => exact inferInstanceAs (Finite F)
  | _ + 2 => exact inferInstanceAs (Finite Empty)

omit [Finite L] [Finite J] in
private lemma highCells : ∀ᶠ d in Filter.atTop, IsEmpty (Cells F d) :=
  Filter.eventually_atTop.mpr
    ⟨2, fun d h ↦ by
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h; rw [Nat.add_comm]
      exact (inferInstance : IsEmpty Empty)⟩

@[implicit_reducible]
private def cw : CWComplex (carrier F) :=
  CWComplex.mkFinite _ _ (chart F) (highCells F) (finiteCells F) (fun _ _ ↦ rfl)
    (fun d c ↦ (cc F d c).continuousOn) (invC F) (chart_disjoint F) (bound F)
    (exhaust F)

private def adjacent : L ⊕ J → L ⊕ J → Prop
  | .inl i, .inr j | .inr j, .inl i => (i, j) ∈ F
  | _, _ => False

/-- The bipartite incidence graph on $L\oplus J$: a sheet $i$ and a junction $j$ are adjacent
exactly when $(i,j)\in F$. -/
def graph : SimpleGraph (L ⊕ J) where
  Adj := adjacent F
  symm := ⟨by rintro (i | j) (k | l) h <;> exact h⟩
  loopless := ⟨by rintro (i | j) h <;> exact h⟩

omit [Finite L] [Finite J] in
lemma adjacent_iff (i : L) (j : J) : (graph F).Adj (.inl i) (.inr j) ↔ (i, j) ∈ F := by
  unfold graph; rfl

omit [Finite L] [Finite J] in
lemma same_side (i k : L) (j l : J) :
    ¬ (graph F).Adj (.inl i) (.inl k) ∧ ¬ (graph F).Adj (.inr j) (.inr l) :=
  ⟨id, id⟩

private def CW (d : ℕ) (i : Cells F d) :
    letI := cw F
    Topology.CWComplex.cell (carrier F) d :=
  i

private lemma link {e : F} {a b : L ⊕ J} :
    letI := cw F
    (CWComplex.OneSkeletonGraph (carrier F)).IsLink (CW F 1 e) (CW F 0 a) (CW F 0 b) ↔
      (Sum.inl e.val.1 = a ∧ Sum.inr e.val.2 = b) ∨
        (.inl e.val.1 = b ∧ .inr e.val.2 = a) := by
  let _ : CWComplex (carrier F) := cw F
  rw [CWComplex.OneSkeletonGraph.isLink_iff_pair,
    Topology.RelCWComplex.cellFrontier_one_eq, image_pair]
  change
    ({arc e.val ((-1 + 1) / 2), arc e.val ((1 + 1) / 2)} : Set (Bary L J)) =
        {pt a, pt b} ↔
      _
  norm_num; rw [arc0, arc1]
  simp only [pair_eq_pair_iff, pt_inj.eq_iff]

private lemma simple :
    letI := cw F
    (CWComplex.OneSkeletonGraph (carrier F)).Simple := by
  let _ : CWComplex (carrier F) := cw F
  refine { not_isLoopAt := ?_, eq_of_isLink := ?_ }
  · intro e a h
    change
      (CWComplex.OneSkeletonGraph (carrier F)).IsLink (CW F 1 e) (CW F 0 a)
        (CW F 0 a) at h
    rcases (link F).mp h with ⟨u, v⟩ | ⟨u, v⟩ <;> exact Sum.inl_ne_inr (u.trans v.symm)
  · intro e f a b h k
    change
      (CWComplex.OneSkeletonGraph (carrier F)).IsLink (CW F 1 e) (CW F 0 a)
        (CW F 0 b) at h
    change
      (CWComplex.OneSkeletonGraph (carrier F)).IsLink (CW F 1 f) (CW F 0 a)
        (CW F 0 b) at k
    rcases (link F).mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      rcases (link F).mp k with ⟨ku, kv⟩ | ⟨ku, kv⟩
    · exact
        Subtype.ext
          (Prod.ext (Sum.inl.inj (hu.trans ku.symm)) (Sum.inr.inj (hv.trans kv.symm)))
    · exact (Sum.inl_ne_inr (hu.trans kv.symm)).elim
    · exact (Sum.inl_ne_inr (hu.trans kv.symm)).elim
    · exact
        Subtype.ext
          (Prod.ext (Sum.inl.inj (hu.trans ku.symm)) (Sum.inr.inj (hv.trans kv.symm)))

private def ident :
    letI := cw F
    (CWComplex.OneSkeletonGraph (carrier F)).toSimpleGraph ≃g graph F := by
  let _ : CWComplex (carrier F) := cw F
  let v : (CWComplex.OneSkeletonGraph (carrier F)).vertexSet ≃ (L ⊕ J) :=
    ⟨fun x ↦ x.val, fun x ↦ ⟨CW F 0 x, mem_univ _⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine { toEquiv := v, map_rel_iff' := ?_ }; intro x y; constructor
  · intro h; rcases x with ⟨i | j, _⟩ <;> rcases y with ⟨k | l, _⟩
    · exact (False.elim h)
    · exact ⟨(fun e ↦ by cases e), ⟨(i, l), h⟩, (link F).mpr (.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨(fun e ↦ by cases e), ⟨(k, j), h⟩, (link F).mpr (.inr ⟨rfl, rfl⟩)⟩
    · exact (False.elim h)
  · rintro ⟨_, e, h⟩
    change
      (CWComplex.OneSkeletonGraph (carrier F)).IsLink (CW F 1 e) (CW F 0 x.val)
        (CW F 0 y.val) at h
    rcases (link F).mp h with ⟨a, b⟩ | ⟨a, b⟩
    · change (graph F).Adj x.val y.val; rw [← a, ← b]; exact e.property
    · change (graph F).Adj x.val y.val; rw [← a, ← b]; exact e.property

/-- **A finite bipartite segment tree contracts to any vertex.**

Take one vertex for each member of two finite sets and draw a straight segment for each
incidence, using the two respective coordinate vectors as its endpoints. If the bipartite graph
is a tree, its realization contracts to any chosen vertex through maps fixing that vertex.

Source: The tree contraction follows A. Hatcher, [Algebraic
Topology](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002;
author's online edition, PDF dated 26 October 2022, §1.A, proof of Proposition 1A.1, printed p. 84.
The coordinate model is derived toward Chapter 0, Exercise 21, printed p. 19. -/
lemma rooted_contraction (tree : (graph F).IsTree) (root : L ⊕ J) :
    Nonempty
      ((ContinuousMap.id (carrier F)).HomotopyRel (.const _ (vertex F root))
        {vertex F root}) := by
  let _ : CWComplex (carrier F) := cw F; let _ := simple F
  have h := (ident F).isTree_iff.mpr tree
  exact
    CWComplex.exists_contraction_to_vertex_of_isTree
      (fun _ ↦ (inferInstance : IsEmpty Empty)) h (CW F 0 root)

private abbrev dirSum :=
  (Σ _ : L ⊕ J, Unit) ⊕ (Σ _ : F, I)

private def join : C(dirSum F, carrier F) :=
  ⟨Sum.elim (fun v ↦ vertex F v.1) (fun p ↦ segment F p.1 p.2),
    (continuous_sigma
          (fun v : L ⊕ J ↦
            (continuous_const : Continuous (fun _ : Unit ↦ vertex F v)))).sumElim
      (continuous_sigma (fun e : F ↦ (segment F e).continuous))⟩

-- Compactness and the Hausdorff coordinate space give the quotient topology.
private lemma joinQ : IsQuotientMap (join F) := by
  apply IsQuotientMap.of_surjective_continuous _ (join F).continuous; rintro ⟨z, h⟩
  rcases h with ⟨v, rfl⟩ | h
  · exact ⟨.inl ⟨v, ()⟩, rfl⟩
  · obtain ⟨e, t, rfl⟩ := mem_iUnion.mp h; exact ⟨.inr ⟨e, t⟩, rfl⟩

private lemma open_t {t : I} (h : t ≠ 0 ∧ t ≠ 1) : 0 < t.val ∧ t.val < 1 :=
  ⟨lt_of_le_of_ne t.property.1 (fun e ↦ h.1 (Subtype.ext e.symm)),
    lt_of_le_of_ne t.property.2 (fun e ↦ h.2 (Subtype.ext e))⟩

lemma glue {Z : Type} [TopologicalSpace Z] (a : L ⊕ J → Z) (g : F → C(I, Z))
    (h : ∀ e : F, g e 0 = a (.inl e.val.1) ∧ g e 1 = a (.inr e.val.2)) :
    ∃ f : C(carrier F, Z),
      (∀ v, f (vertex F v) = a v) ∧ ∀ e t, f (segment F e t) = g e t := by
  let B : C(dirSum F, Z) :=
    ⟨Sum.elim (fun v ↦ a v.1) (fun p ↦ g p.1 p.2),
      (continuous_sigma
            (fun v : L ⊕ J ↦
              (continuous_const : Continuous (fun _ : Unit ↦ a v)))).sumElim
        (continuous_sigma (fun e : F ↦ (g e).continuous))⟩
  have nf (u : dirSum F) :
    (∃ v : L ⊕ J, join F u = vertex F v ∧ B u = a v) ∨
      ∃ (e : F) (t : I),
        0 < t.val ∧ t.val < 1 ∧ join F u = segment F e t ∧ B u = g e t := by
    rcases u with ⟨v, _⟩ | ⟨e, t⟩
    · exact .inl ⟨v, rfl, rfl⟩
    · by_cases h0 : t = 0
      · subst t; exact .inl ⟨_, (ends F e).1, (h e).1⟩
      · by_cases h1 : t = 1
        · subst t; exact .inl ⟨_, (ends F e).2, (h e).2⟩
        · have op := open_t ⟨h0, h1⟩; exact .inr ⟨e, t, op.1, op.2, rfl, rfl⟩
  have fac : FactorsThrough B (join F) := by
    intro x y e
    rcases nf x with ⟨v, xv, fx⟩ | ⟨a, t, lo, hi, xa, fx⟩ <;>
      rcases nf y with ⟨w, yw, fy⟩ | ⟨b, s, ls, hs, yb, fy⟩
    · have eq := pt_inj (congrArg Subtype.val (xv.symm.trans (e.trans yw)))
      exact fx.trans (eq ▸ fy.symm)
    · exact
        (nonvertex b.val ⟨ls, hs⟩ v
            (congrArg Subtype.val (yb.symm.trans (e.symm.trans xv)))).elim
    · exact
        (nonvertex a.val ⟨lo, hi⟩ w
            (congrArg Subtype.val (xa.symm.trans (e.trans yw)))).elim
    · have eq := arc_eq (congrArg Subtype.val (xa.symm.trans (e.trans yb))) ⟨lo, hi⟩
      have ab : a = b := Subtype.ext eq.1; have ts : t = s := Subtype.ext eq.2; subst b
      subst s; exact fx.trans fy.symm
  let f := (joinQ F).lift B fac
  have ev (v : dirSum F) : f (join F v) = B v :=
    DFunLike.congr_fun ((joinQ F).lift_comp B fac) v
  exact ⟨f, fun v ↦ ev (.inl ⟨v, ()⟩), fun e t ↦ ev (.inr ⟨e, t⟩)⟩

lemma covers (z : carrier F) : (∃ v, vertex F v = z) ∨ ∃ e t, segment F e t = z := by
  obtain ⟨⟨v, _⟩ | ⟨e, t⟩, h⟩ := (joinQ F).surjective z
  · exact .inl ⟨v, h⟩
  · exact .inr ⟨e, t, h⟩

omit [Finite L] [Finite J] in
lemma exists_spanning {E : Set (L × J)} (hc : (graph E).Connected) :
    ∃ T : Set (L × J), T ⊆ E ∧ (graph T).IsTree := by
  obtain ⟨H, le, ht⟩ := hc.exists_isTree_le
  let T : Set (L × J) := {p | H.Adj (.inl p.1) (.inr p.2)}
  have eq : graph T = H := by
    ext a b; rcases a with i | j <;> rcases b with k | l
    · exact ⟨False.elim, fun h ↦ False.elim (le h)⟩
    · rfl
    · exact H.adj_comm _ _
    · exact ⟨False.elim, fun h ↦ False.elim (le h)⟩
  exact ⟨T, fun _ h ↦ le h, eq ▸ ht⟩

end SegmentGraph
end MarkedSphereGraph
